defmodule Muro.Emit.Order do
  @moduledoc false

  # One inspect for text that is hashed or parsed across Elixir versions.
  # Elixir 1.18 stops a collection at 50 items. Elixir 1.20 stops at 200.
  # Either limit prints `...` and the digest moves. Map key order follows
  # the VM. These options print the whole term, with maps sorted.

  @opts [
    limit: :infinity,
    printable_limit: :infinity,
    charlists: :as_lists,
    custom_options: [sort_maps: true]
  ]

  def inspect(term), do: Kernel.inspect(term, @opts)

  def key(term), do: :erlang.term_to_binary(term, [:deterministic])

  def sort(list) when is_list(list), do: Enum.sort_by(list, &key/1)
end
