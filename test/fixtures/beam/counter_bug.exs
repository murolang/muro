%{
  module: Muro.BeamFixtures.CounterBug,
  init: 0,
  clients: [
    c1: [
      {:call, :get},
      {:case_reply,
       [
         {0, [{:call, {:put, 1}, expect: :ok}]},
         {1, [{:call, {:put, 2}, expect: :ok}]}
       ]}
    ],
    c2: [
      {:call, :get},
      {:case_reply,
       [
         {0, [{:call, {:put, 1}, expect: :ok}]},
         {1, [{:call, {:put, 2}, expect: :ok}]}
       ]}
    ]
  ],
  invariant: fn state -> state.value >= 0 end,
  ensures: fn state -> state.value == 2 end
}
