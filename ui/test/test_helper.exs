# Every temp file a test makes lives under one directory that this run
# removes when it ends, so a test does not have to remove what it makes.
# A directory left by a run that was killed is removed by a later run once
# the process that made it is gone. See `Muro.TestTmp`.
Code.require_file(Path.expand("../../test/support/test_tmp.ex", __DIR__))
Muro.TestTmp.install(prefix: "muro-visor-test")

ExUnit.start()
