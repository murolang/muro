# Every temp file a test makes lives under one directory that this run
# removes when it ends, so a test does not have to remove what it makes.
tmp_root = Path.join(System.tmp_dir!(), "muro-visor-test-" <> System.pid())
File.rm_rf!(tmp_root)
File.mkdir_p!(tmp_root)
System.put_env("TMPDIR", tmp_root)
ExUnit.after_suite(fn _result -> File.rm_rf(tmp_root) end)

ExUnit.start()
