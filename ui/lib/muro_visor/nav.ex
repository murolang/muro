defmodule MuroVisor.Nav do
  @moduledoc false

  use Phoenix.Component

  attr :families, :list, required: true
  attr :current, :string, default: nil
  attr :trace, :string, default: nil

  @doc "One link per keyed family, in book order."
  def families(assigns) do
    ~H"""
    <.link
      :for={fam <- @families}
      id={"view-family-#{fam.dom}"}
      class={@current == fam.name && "current"}
      patch={href(fam, @current, @trace)}
    >
      {fam.name}
    </.link>
    """
  end

  defp href(fam, current, trace) when current == fam.name and is_binary(trace) and trace != "" do
    fam.href <> "&trace=" <> URI.encode_www_form(trace)
  end

  defp href(fam, _current, _trace), do: fam.href
end
