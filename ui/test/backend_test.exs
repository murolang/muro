defmodule MuroVisor.BackendTest do
  use MuroVisor.ConnCase, async: false

  @backends [:otp, :elixir, :c, :rust, :zig]

  test "switching among the five backends redraws that outline and does not check", %{conn: conn} do
    path = example("meet.muro")
    assert {:ok, stamp} = MuroVisor.Book.open(path)
    counter = count_checks()

    {:ok, view, html} = live(conn, "/")
    book = book()
    assert_outline(html, book, path, :otp)
    assert checks(counter) == 0
    assert text_of(html, "#book-stamp") =~ to_string(stamp)

    seen = %{otp: text_of(html, "#outline")}

    order = [:c, :elixir, :rust, :zig, :otp, :rust, :c, :zig, :elixir, :otp]

    seen =
      Enum.reduce(order, seen, fn backend, seen ->
        view |> element("#backend-#{backend}") |> render_click()
        html = render(view)
        assert_outline(html, book, path, backend)
        assert text_of(html, "#book-stamp") =~ to_string(stamp)
        assert book() == book
        assert checks(counter) == 0

        text = text_of(html, "#outline")

        case Map.fetch(seen, backend) do
          {:ok, earlier} -> assert text == earlier
          :error -> :ok
        end

        Map.put(seen, backend, text)
      end)

    assert Map.keys(seen) |> Enum.sort() == Enum.sort(@backends)
    assert seen.otp =~ "handle_info"
    refute seen.c =~ "handle_info"
    assert text_of(render(view), "#outline-backend") == "otp"
    refute seen.elixir =~ "backend:"
    refute seen.elixir == seen.otp
  end

  test "the Elixir backend outlines a book with no session, and a refused backend restores on switch back",
       %{conn: conn} do
    path = example("half_ok.muro")
    assert {:ok, _stamp} = MuroVisor.Book.open(path)
    counter = count_checks()
    {:ok, view, html} = live(conn, "/")
    book = book()

    assert_outline(html, book, path, :otp)
    otp = text_of(html, "#outline")
    assert checks(counter) == 0

    for backend <- [:elixir, :c, :elixir, :zig, :rust, :otp] do
      view |> element("#backend-#{backend}") |> render_click()
      html = render(view)
      assert checks(counter) == 0
      assert_outline(html, book, path, backend)
    end

    assert text_of(render(view), "#outline") == otp

    fail_path = example("may-fail-free.muro")
    assert {:ok, _stamp} = MuroVisor.Book.open(fail_path)
    fail_checks = checks(counter)
    {:ok, view, html} = live(conn, "/")
    fail_book = book()

    assert_outline(html, fail_book, fail_path, :otp)
    fail_otp = text_of(html, "#outline")
    assert {:error, msg} = emitted(fail_book, fail_path, :c)
    assert msg =~ "c:mayfail"

    for backend <- [:c, :elixir, :c, :otp] do
      view |> element("#backend-#{backend}") |> render_click()
      html = render(view)
      assert checks(counter) == fail_checks

      if backend == :c do
        assert String.trim(text_of(html, "#outline")) == msg
        refute text_of(html, "#outline") =~ "backend:"
      else
        assert_outline(html, fail_book, fail_path, backend)
      end
    end

    assert text_of(render(view), "#outline") == fail_otp
    assert checks(counter) == fail_checks
  end

  defp assert_outline(html, book, path, backend) do
    assert {:ok, outline} = emitted(book, path, backend)
    text = text_of(html, "#outline")
    assert text_of(html, "#outline-backend") == to_string(backend)
    refute text =~ "backend:"
    assert text =~ "names: #{Enum.join(outline.names, ", ")}"

    for sig <- outline.signatures do
      params = sig |> Map.get(:params, []) |> Enum.map_join(", ", &param/1)
      lays = Map.get(sig, :param_layouts, [])
      assert text =~ "#{sig.name}(#{params}) #{inspect(sig.layout)} #{inspect(lays)}"
    end

    assert text =~ "layouts:\n"

    for lay <- outline.layouts do
      assert text =~ "#{Map.get(lay, :name)} #{inspect(Map.get(lay, :layout))}"
    end

    for clause <- outline.clauses do
      assert text =~ clause
    end
  end

  defp emitted(book, path, :elixir) do
    Muro.Emit.outline(:elixir, Muro.Prelude.for_emit(book), path)
  end

  defp emitted(book, path, backend) do
    stem =
      path
      |> Path.basename()
      |> String.trim_trailing(".muro")
      |> String.replace("-", "_")

    Muro.Emit.outline(backend, Muro.Prelude.for_emit(book), stem)
  end

  defp param(name) when is_binary(name), do: name
  defp param(other), do: inspect(other)

  defp count_checks do
    {:ok, agent} = Agent.start_link(fn -> 0 end)
    :ok = Muro.Check.check_hook(fn -> Agent.update(agent, &(&1 + 1)) end)

    on_exit(fn ->
      Muro.Check.check_hook(nil)
      if Process.alive?(agent), do: Agent.stop(agent)
    end)

    agent
  end

  defp checks(agent), do: Agent.get(agent, & &1)
end
