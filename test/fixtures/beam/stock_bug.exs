%{
  module: :stock_bug,
  init: 1,
  clients: [
    c1: [
      {:call, :available},
      {:case_reply,
       [
         {true, [{:call, :reserve, expect: :ok}]},
         {false, []}
       ]}
    ],
    c2: [
      {:call, :available},
      {:case_reply,
       [
         {true, [{:call, :reserve, expect: :ok}]},
         {false, []}
       ]}
    ]
  ],
  invariant: fn state -> state.stock >= 0 end,
  ensures: fn state -> state.stock == 0 end
}
