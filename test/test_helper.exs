# The 4-queens certificate and the three heavy HalfCheetah wide-integer IRDiff
# books are tagged :slow. `mix test --only slow` includes them: an included tag
# is not excluded.
# The keyed-slots script is about 171649 states. Family-graph tests
# share one explore of a given meeting and script.
Application.put_env(:muro, :family_graph_cache, true)

Code.require_file("support/family_lasso.exs", __DIR__)

# Every temp directory a test, or the code under test, makes lives under
# one directory that this run removes when it ends. See `Muro.TestTmp`.
Muro.TestTmp.install()

# :gpu needs an adapter. `mix test --only gpu` includes it.
ExUnit.start(exclude: [:slow, :gpu])
