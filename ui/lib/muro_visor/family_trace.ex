defmodule MuroVisor.FamilyTrace do
  @moduledoc """
  A recorded family run, as JSON.

  The file is a JSON array. Each event is a list or an object.

  A list is one of:

      ["arrive", key, kind, index]
      ["resolved", id]
      ["withdraw", id]
      ["revert", id]
      ["rerun", id]
      ["meet", id]
      ["skip", key, index]
      ["drop", key]
      ["skip_below", index]
      ["close_keys"]

  An object carries the same fields and an `"op"`:

      {"op": "arrive", "key": "site", "kind": "front", "index": 0}
      {"op": "resolved", "id": 0}
      {"op": "close_keys"}

  `key` and `kind` are strings. `kind` is the constructor name in the
  book, and it is not empty. `index` and `id` are integers. A negative
  integer is kept: `Muro.Family.Step` refuses it. A float is refused
  here. This is the family relation. A session step is not an event in
  this file. The path is expanded from the working directory of
  `mix muro.ui`, the same way a synthesis report is.
  """

  @doc """
  Read one family trace.

  `{:error, "no such trace"}` when the path is missing.
  `{:error, "trace: " <> _}` when the file cannot be read.
  `{:error, "the trace is not JSON"}` when the body is not JSON.
  `{:error, "the trace is not a JSON array"}` when the value is not an array.
  `{:error, "the trace is not a family event"}` when an element is not one
  of the events above.
  """
  def load(path) when is_binary(path) do
    case File.read(path) do
      {:ok, body} -> decode(body)
      {:error, :enoent} -> {:error, "no such trace"}
      {:error, reason} -> {:error, "trace: #{inspect(reason)}"}
    end
  end

  @doc "Decode one family trace from a JSON body."
  def decode(body) when is_binary(body) do
    case Jason.decode(body) do
      {:ok, list} when is_list(list) -> decode_events(list)
      {:ok, _other} -> {:error, "the trace is not a JSON array"}
      {:error, _reason} -> {:error, "the trace is not JSON"}
    end
  end

  defp decode_events(list) do
    list
    |> Enum.reduce_while({:ok, []}, fn item, {:ok, acc} ->
      case one(item) do
        {:ok, event} -> {:cont, {:ok, [event | acc]}}
        :error -> {:halt, {:error, "the trace is not a family event"}}
      end
    end)
    |> case do
      {:ok, events} -> {:ok, Enum.reverse(events)}
      {:error, _msg} = err -> err
    end
  end

  defp one(["arrive", key, kind, index]) when is_binary(key) and is_integer(index),
    do: kind_event(key, kind, index)

  defp one(["resolved", id]) when is_integer(id), do: {:ok, {:resolved, id}}
  defp one(["withdraw", id]) when is_integer(id), do: {:ok, {:withdraw, id}}
  defp one(["revert", id]) when is_integer(id), do: {:ok, {:revert, id}}
  defp one(["rerun", id]) when is_integer(id), do: {:ok, {:rerun, id}}
  defp one(["meet", id]) when is_integer(id), do: {:ok, {:meet, id}}

  defp one(["skip", key, index]) when is_binary(key) and is_integer(index),
    do: {:ok, {:skip, key, index}}

  defp one(["drop", key]) when is_binary(key), do: {:ok, {:drop, key}}
  defp one(["skip_below", index]) when is_integer(index), do: {:ok, {:skip_below, index}}
  defp one(["close_keys"]), do: {:ok, {:close_keys}}

  defp one(%{"op" => "arrive", "key" => key, "kind" => kind, "index" => index})
       when is_binary(key) and is_integer(index),
       do: kind_event(key, kind, index)

  defp one(%{"op" => "resolved", "id" => id}) when is_integer(id), do: {:ok, {:resolved, id}}
  defp one(%{"op" => "withdraw", "id" => id}) when is_integer(id), do: {:ok, {:withdraw, id}}
  defp one(%{"op" => "revert", "id" => id}) when is_integer(id), do: {:ok, {:revert, id}}
  defp one(%{"op" => "rerun", "id" => id}) when is_integer(id), do: {:ok, {:rerun, id}}
  defp one(%{"op" => "meet", "id" => id}) when is_integer(id), do: {:ok, {:meet, id}}

  defp one(%{"op" => "skip", "key" => key, "index" => index})
       when is_binary(key) and is_integer(index),
       do: {:ok, {:skip, key, index}}

  defp one(%{"op" => "drop", "key" => key}) when is_binary(key), do: {:ok, {:drop, key}}

  defp one(%{"op" => "skip_below", "index" => index}) when is_integer(index),
    do: {:ok, {:skip_below, index}}

  defp one(%{"op" => "close_keys"}), do: {:ok, {:close_keys}}

  defp one(_other), do: :error

  defp kind_event(key, kind, index) when is_binary(kind) and kind != "" do
    {:ok, {:arrive, key, kind, index}}
  end

  defp kind_event(_key, _kind, _index), do: :error
end
