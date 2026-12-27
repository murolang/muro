%{
  module: :record_stock,
  init: 1,
  clients: [
    c1: [
      {:call, :reserve},
      {:cast, :restock}
    ],
    c2: [
      {:call, :reserve},
      {:call, :available}
    ]
  ],
  invariant: fn state -> elem(state, 0) == :st and elem(state, 1) >= 0 end,
  ensures: fn state -> elem(state, 1) >= 0 end
}
