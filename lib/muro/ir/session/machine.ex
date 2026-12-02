defmodule Muro.IR.Session.Machine do
  @moduledoc """
  One end of a session lowered to states (`Muro.IR.Session.machine/2`).

  `entry` is the transition the end starts with, and `start` is that
  transition as a resting position: `{:at, id}` when it reaches a state
  with no jump, `:done` when it ends, and `:stuck` otherwise. `states`
  are sorted by id. `notes` holds what a backend's payload hook returned,
  by state id.
  """

  defstruct name: nil, params: [], start: :stuck, entry: {:stuck, []}, states: [], notes: %{}

  @type t :: %__MODULE__{}
end
