defmodule Muro.Emit.V.Session do
  @moduledoc false

  alias Muro.Emit.Name
  alias Muro.IR.Rep
  alias Muro.IR.Session, as: IRSession

  @doc false
  def compile(book, path, used) when is_list(book) and is_binary(path) do
    sessions = Enum.filter(book, &(Map.get(&1, :kind) == :session and is_binary(&1.name)))

    if sessions == [] do
      {:ok, ""}
    else
      case IRSession.lower(book, Path.basename(path), []) do
        {:error, msg} ->
          {:error, session_error(msg, hd(sessions).name)}

        {:ok, ir} ->
          templates = IRSession.templates(ir)
          emit_all(sessions, ir, book, templates, used)
      end
    end
  end

  defp session_error(msg, name) when is_binary(msg) do
    if String.starts_with?(msg, "v: ") and String.contains?(msg, " in ") do
      msg
    else
      "v: session in #{name}"
    end
  end

  defp session_error(_, name), do: "v: session in #{name}"

  defp emit_all(sessions, ir, book, templates, used) do
    {chunks, _used} =
      Enum.map_reduce(sessions, used, fn sess, used ->
        case one(sess, ir, book, templates, used) do
          {:ok, src, used} -> {src, used}
          {:error, _} = err -> throw(err)
        end
      end)

    shared = shared_enums()
    {:ok, shared <> "\n\n" <> Enum.join(chunks, "\n\n")}
  catch
    {:error, _} = err -> err
  end

  defp one(sess, ir, book, templates, used) do
    entry = Enum.find(ir.sessions, &(&1.name == sess.name)) || sess

    lowered =
      IRSession.lower_machine(
        %{name: entry.name, params: entry.params, proto: entry.proto},
        prefix: "v",
        jumps: :templates,
        key: :node,
        scrut: :named,
        templates: templates,
        duals: ir.duals
      )

    cond do
      lowered.errors != [] or lowered.start_error != nil ->
        {:error, "v: session in #{sess.name}"}

      true ->
        render_machine(lowered.machine, sess.name, book, used)
    end
  end

  defp render_machine(machine, name, book, used) do
    with :ok <- jumps_ok?(machine),
         {:ok, info} <- payloads(machine, book) do
      spelled = Muro.Emit.V.fn_base(Name.spell(name, Muro.Emit.V.forbidden()))
      {sp, used} = Name.claim(spelled, used)
      {state_t, used} = Name.claim(Muro.Emit.V.type_base(sp <> "_state"), used)
      {res_t, used} = Name.claim(Muro.Emit.V.type_base(sp <> "_res"), used)
      {init_f, used} = Name.claim(sp <> "_init", used)
      {step_f, used} = Name.claim(sp <> "_step", used)
      {act_f, used} = Name.claim(sp <> "_act", used)
      {ok_f, used} = Name.claim(sp <> "_ok", used)
      {no_f, used} = Name.claim(sp <> "_no", used)

      {labels, used} =
        Enum.map_reduce(machine.states, used, fn st, used ->
          {ident, used} = Name.claim("s_" <> String.downcase(st.label), used)
          {{st.id, ident}, used}
        end)

      labels = Map.new(labels)

      src = """
      // #{sp} is one end of session #{name}.
      // alloc: none
      pub enum #{state_t} {
      \tinvalid
      #{enum_fields(machine.states, labels)}\tdone
      \tstuck
      }

      pub struct #{res_t} {
      pub:
      \tstate #{state_t}
      \taction Muro__action
      \torigin Muro__origin
      }

      fn #{act_f}(st #{state_t}) Muro__action {
      \treturn match st {
      \t\t.invalid { .invalid }
      #{act_arms(machine.states, labels, info)}\t\t.done { .done }
      \t\t.stuck { .stuck }
      \t}
      }

      fn #{ok_f}(next #{state_t}) #{res_t} {
      \treturn #{res_t}{state: next, action: #{act_f}(next), origin: .ok}
      }

      fn #{no_f}(st #{state_t}, origin Muro__origin) #{res_t} {
      \treturn #{res_t}{state: st, action: #{act_f}(st), origin: origin}
      }

      // alloc: none
      pub fn #{init_f}() #{state_t} {
      \treturn #{start_expr(machine.start, labels)}
      }

      // alloc: none
      pub fn #{step_f}(st #{state_t}, dir Muro__dir, pay Muro__pay, tag u64) #{res_t} {
      \treturn match st {
      \t\t.invalid { #{no_f}(st, .unexpected) }
      \t\t.done { #{no_f}(st, .unexpected) }
      \t\t.stuck { #{no_f}(st, .unexpected) }
      #{step_arms(machine.states, labels, info, ok_f, no_f)}\t}
      }
      """

      {:ok, String.trim(src), used}
    end
  end

  defp jumps_ok?(machine) do
    bad =
      Enum.any?(machine.states, fn st ->
        jump?(st.dest) or jump?(st.left) or jump?(st.right)
      end)

    if bad, do: {:error, "v: session in #{machine.name}"}, else: :ok
  end

  defp jump?(nil), do: false
  defp jump?({:at, _, jumps}), do: jumps != []
  defp jump?({:done, jumps}), do: jumps != []
  defp jump?({:stuck, jumps}), do: jumps != []

  defp jump?({:case, _, arms, jumps}),
    do: jumps != [] or Enum.any?(arms, fn {_, d} -> jump?(d) end)

  defp jump?(_), do: false

  defp payloads(machine, book) do
    Enum.reduce_while(machine.states, {:ok, %{}}, fn st, {:ok, acc} ->
      case payload_info(st, book) do
        {:ok, info} -> {:cont, {:ok, Map.put(acc, st.id, info)}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, _} = ok -> ok
      {:error, _} -> {:error, "v: session in #{machine.name}"}
    end
  end

  defp payload_info(%{kind: kind}, _book) when kind in [:choose, :branch, :isend, :irecv] do
    pay = if kind in [:isend, :irecv], do: :bit, else: :pick
    {:ok, %{kind: kind, pay: pay, ctors: [], bound: nil, dest: nil}}
  end

  defp payload_info(%{kind: kind, ty: ty, bound: bound, dest: dest} = st, book) do
    with {:ok, pay, ctors} <- pay_of(ty, book),
         {:ok, bound} <- bound_of(bound) do
      {:ok, %{kind: kind, pay: pay, ctors: ctors, bound: bound, dest: dest}}
    else
      _ -> {:error, st}
    end
  end

  defp pay_of(:pick, _book), do: {:ok, :pick, []}
  defp pay_of(:bit, _book), do: {:ok, :bit, []}
  defp pay_of(:unit, _book), do: {:ok, :unit, []}
  defp pay_of(:nat, _book), do: {:ok, :nat, []}

  defp pay_of({:dat, name, _}, book), do: data_pay(name, book)
  defp pay_of({:data, name}, book), do: data_pay(name, book)
  defp pay_of({:data, name, _}, book), do: data_pay(name, book)
  defp pay_of(_, _), do: :error

  defp data_pay(name, book) do
    case Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name)) do
      nil ->
        :error

      d ->
        if Rep.enum_data?(d) do
          {:ok, :data, Enum.map(d.ctors, & &1.name)}
        else
          :error
        end
    end
  end

  defp bound_of(nil), do: {:ok, nil}
  defp bound_of(n) when is_integer(n) and n >= 0, do: {:ok, n}
  defp bound_of(_), do: :error

  defp enum_fields(states, labels) do
    Enum.map_join(states, "", fn st -> "\t#{Map.fetch!(labels, st.id)}\n" end)
  end

  defp act_arms(states, labels, info) do
    Enum.map_join(states, "", fn st ->
      kind = info |> Map.fetch!(st.id) |> Map.fetch!(:kind)
      "\t\t.#{Map.fetch!(labels, st.id)} { .#{action_name(kind)} }\n"
    end)
  end

  defp action_name(kind) when kind in [:send, :dsend, :esend, :isend], do: "send"
  defp action_name(kind) when kind in [:recv, :drecv, :erecv, :irecv], do: "recv"
  defp action_name(:choose), do: "choose"
  defp action_name(:branch), do: "branch"
  defp action_name(_), do: "stuck"

  defp start_expr({:at, id}, labels), do: ".#{Map.fetch!(labels, id)}"
  defp start_expr(:done, _labels), do: ".done"
  defp start_expr(:stuck, _labels), do: ".stuck"
  defp start_expr(_, _), do: ".stuck"

  defp step_arms(states, labels, info, ok_f, no_f) do
    Enum.map_join(states, "", fn st ->
      ident = Map.fetch!(labels, st.id)
      body = step_body(st, Map.fetch!(info, st.id), labels, ok_f, no_f)
      "\t\t.#{ident} {\n#{indent(body, 3)}\n\t\t}\n"
    end)
  end

  defp step_body(st, info, labels, ok_f, no_f) do
    dir = if info.kind in [:send, :dsend, :esend, :isend, :choose], do: "send", else: "recv"
    pay = pay_name(info.pay)

    head = """
    if dir != .#{dir} {
    \treturn #{no_f}(st, .unexpected)
    }
    if pay != .#{pay} {
    \treturn #{no_f}(st, .payload)
    }
    """

    head <> rest_body(st, info, labels, ok_f, no_f)
  end

  defp pay_name(:pick), do: "pick"
  defp pay_name(:bit), do: "bit"
  defp pay_name(:data), do: "data"
  defp pay_name(:nat), do: "nat"
  defp pay_name(:unit), do: "unit"

  defp rest_body(st, info, labels, ok_f, no_f) do
    cond do
      info.kind in [:choose, :branch, :isend, :irecv] ->
        split_body(st, labels, ok_f, no_f)

      info.ctors != [] and match?({:case, _, _, _}, info.dest) ->
        case_body(info, labels, ok_f, no_f)

      true ->
        plain_body(info, labels, ok_f, no_f)
    end
  end

  defp split_body(st, labels, ok_f, no_f) do
    """
    if tag == u64(0) {
    \treturn #{go(st.left, labels, ok_f, no_f)}
    }
    if tag == u64(1) {
    \treturn #{go(st.right, labels, ok_f, no_f)}
    }
    return #{no_f}(st, .index)
    """
    |> String.trim()
  end

  defp case_body(%{ctors: ctors, dest: {:case, _, arms, _}}, labels, ok_f, no_f) do
    indexed = Enum.with_index(ctors)

    arms_src =
      Enum.map_join(indexed, "\n", fn {ctor, i} ->
        dest = Enum.find_value(arms, fn {name, d} -> if name == ctor, do: d end)

        cond do
          dest == nil ->
            """
            if tag == u64(#{i}) {
            \treturn #{no_f}(st, .arm)
            }
            """
            |> String.trim()

          true ->
            """
            if tag == u64(#{i}) {
            \treturn #{go(dest, labels, ok_f, no_f)}
            }
            """
            |> String.trim()
        end
      end)

    n = length(ctors)

    """
    #{arms_src}
    if tag < u64(#{n}) {
    \treturn #{no_f}(st, .arm)
    }
    return #{no_f}(st, .index)
    """
    |> String.trim()
  end

  defp plain_body(info, labels, ok_f, no_f) do
    range =
      cond do
        info.ctors != [] ->
          """
          if tag >= u64(#{length(info.ctors)}) {
          \treturn #{no_f}(st, .index)
          }
          """

        is_integer(info.bound) ->
          """
          if tag > u64(#{info.bound}) {
          \treturn #{no_f}(st, .bound)
          }
          """

        true ->
          ""
      end

    """
    #{range}return #{go(info.dest, labels, ok_f, no_f)}
    """
    |> String.trim()
  end

  defp go({:at, id, _}, labels, ok_f, _no_f), do: "#{ok_f}(.#{Map.fetch!(labels, id)})"
  defp go({:at, id}, labels, ok_f, _no_f), do: "#{ok_f}(.#{Map.fetch!(labels, id)})"
  defp go({:done, _}, _labels, ok_f, _no_f), do: "#{ok_f}(.done)"
  defp go(:done, _labels, ok_f, _no_f), do: "#{ok_f}(.done)"
  defp go({:stuck, _}, _labels, ok_f, _no_f), do: "#{ok_f}(.stuck)"
  defp go(:stuck, _labels, ok_f, _no_f), do: "#{ok_f}(.stuck)"
  defp go(_other, _labels, _ok_f, no_f), do: "#{no_f}(st, .unexpected)"

  defp indent(text, n) do
    pad = String.duplicate("\t", n)

    text
    |> String.trim()
    |> String.split("\n")
    |> Enum.map_join("\n", &(pad <> &1))
  end

  defp shared_enums do
    """
    pub enum Muro__dir {
    \tsend
    \trecv
    }

    pub enum Muro__pay {
    \tpick
    \tdata
    \tnat
    \tunit
    \tbit
    }

    pub enum Muro__origin {
    \tok
    \tpayload
    \tbound
    \tindex
    \tarm
    \tunexpected
    }

    pub enum Muro__action {
    \tsend
    \trecv
    \tchoose
    \tbranch
    \tdone
    \tstuck
    \tinvalid
    }
    """
    |> String.trim()
  end
end
