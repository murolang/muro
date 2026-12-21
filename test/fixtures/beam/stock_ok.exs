%{
  module: :stock_ok,
  init: 1,
  clients: [
    c1: [{:call, :reserve}],
    c2: [{:call, :reserve}]
  ],
  invariant: fn state -> state.stock >= 0 end,
  ensures: fn state -> state.stock == 0 end
}
