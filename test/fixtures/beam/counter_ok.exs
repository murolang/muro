%{
  module: Muro.BeamFixtures.CounterOk,
  init: 0,
  clients: [
    c1: [
      {:call, {:inc, 1}, expect: {:ok, _}},
      {:cast, {:inc, 1}}
    ],
    c2: [
      {:call, {:inc, 1}, expect: {:ok, _}}
    ]
  ],
  invariant: fn state -> state.value >= 0 and length(state.history) == state.value end,
  ensures: fn state -> state.value == 3 end
}
