# Drive one emitted fsm module. One JSON object per line, one reply per line.
import importlib.util
import json
import sys

path = sys.argv[1]
spec = importlib.util.spec_from_file_location("muro_fsm", path)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
states = {}


def reply(obj):
    sys.stdout.write(json.dumps(obj, ensure_ascii=True) + "\n")
    sys.stdout.flush()


def tag(value):
    if value is None:
        return {"t": "none"}
    if type(value) is bool:
        return {"t": "bool", "v": value}
    if type(value) is int:
        return {"t": "int", "v": value}
    if isinstance(value, str):
        return {"t": "str", "v": value}
    if isinstance(value, tuple):
        return {"t": "tuple", "v": [tag(item) for item in value]}
    if isinstance(value, list):
        return {"t": "list", "v": [tag(item) for item in value]}
    if isinstance(value, dict):
        if is_state(value):
            return {"t": "state"}
        return {"t": "dict", "v": [[tag(key), tag(item)] for key, item in value.items()]}
    return {"t": "str", "v": repr(value)}


def is_state(value):
    keys = set(value)
    if {"k", "p", "e", "r", "s"} <= keys:
        return True
    if {"n", "by", "id", "departed", "floor"} <= keys:
        return True
    if keys == {"k", "g"} or keys == {"f", "s", "k"}:
        return True
    return False


def untag(value):
    kind = value["t"]
    if kind == "none":
        return None
    if kind == "bool":
        return value["v"]
    if kind == "int":
        return value["v"]
    if kind == "str":
        return value["v"]
    if kind == "tuple":
        return tuple(untag(item) for item in value["v"])
    if kind == "list":
        return [untag(item) for item in value["v"]]
    if kind == "dict":
        return {untag(key): untag(item) for key, item in value["v"]}
    if kind == "state":
        return states[value["sid"]]
    raise ValueError("bad tag " + kind)


def state_of(cmd):
    if "sid" in cmd:
        return states[cmd["sid"]]
    return untag(cmd["raw"])


def maybe_save(cmd, result):
    save = cmd.get("save")
    if not save:
        return
    op = cmd["op"]
    if op in ("init", "g_init", "cf_init", "f_new"):
        states[save] = result
        return
    if not isinstance(result, tuple):
        return
    if op in ("step", "down", "g_step", "cf_shared", "cf_step", "f_skip", "f_drop_key", "f_skip_below"):
        if result[0] == "ok":
            states[save] = result[1]
        return
    if op == "f_arrive" and result[0] in ("open", "held"):
        states[save] = result[2]
        return
    if op in ("f_resolved", "f_withdraw", "finish", "f_finish") and result[0] == "ok":
        states[save] = result[2]


def call(cmd):
    op = cmd["op"]
    if op == "init":
        args = untag(cmd["args"])
        return mod.init(cmd["name"], *args)
    if op == "step":
        return mod.step(cmd["name"], state_of(cmd), cmd["dir"], untag(cmd["value"]))
    if op == "down":
        if "reason" in cmd:
            return mod.down(cmd["name"], state_of(cmd), untag(cmd["reason"]))
        return mod.down(cmd["name"], state_of(cmd))
    if op == "expected":
        return mod.expected(cmd["name"], state_of(cmd))
    if op == "done":
        return mod.done(cmd["name"], state_of(cmd))
    if op == "trace":
        kwargs = {"complete": cmd.get("complete", False)}
        if "args" in cmd:
            kwargs["args"] = untag(cmd["args"])
        return mod.trace(cmd["name"], untag(cmd["events"]), **kwargs)
    if op == "g_init":
        return mod.g_init(cmd["name"])
    if op == "g_step":
        return mod.g_step(cmd["name"], state_of(cmd), untag(cmd["event"]))
    if op == "g_expected":
        return mod.g_expected(cmd["name"], state_of(cmd))
    if op == "g_done":
        return mod.g_done(cmd["name"], state_of(cmd))
    if op == "g_trace":
        return mod.g_trace(cmd["name"], untag(cmd["events"]), complete=cmd.get("complete", False))
    if op == "cf_init":
        return mod.cf_init(cmd["name"])
    if op == "cf_shared":
        return mod.cf_shared(cmd["name"], state_of(cmd), untag(cmd["event"]))
    if op == "cf_step":
        return mod.cf_step(cmd["name"], state_of(cmd), untag(cmd["key"]), untag(cmd["event"]))
    if op == "cf_expected_shared":
        return mod.cf_expected_shared(cmd["name"], state_of(cmd))
    if op == "cf_expected":
        return mod.cf_expected(cmd["name"], state_of(cmd), untag(cmd["key"]))
    if op == "cf_done":
        return mod.cf_done(cmd["name"], state_of(cmd), untag(cmd["key"]))
    if op == "cf_keys":
        return mod.cf_keys(cmd["name"], state_of(cmd))
    if op == "cf_trace":
        return mod.cf_trace(cmd["name"], untag(cmd["events"]), complete=cmd.get("complete", False))
    if op == "f_new":
        return mod.f_new(cmd["name"])
    if op == "f_arrive":
        return mod.f_arrive(cmd["name"], state_of(cmd), untag(cmd["key"]), untag(cmd["kind"]), untag(cmd["index"]))
    if op == "f_resolved":
        return mod.f_resolved(cmd["name"], state_of(cmd), untag(cmd["id"]))
    if op == "f_withdraw":
        return mod.f_withdraw(cmd["name"], state_of(cmd), untag(cmd["id"]))
    if op == "f_waiting_on":
        return mod.f_waiting_on(cmd["name"], state_of(cmd), untag(cmd["id"]))
    if op == "f_snapshot":
        return mod.f_snapshot(cmd["name"], state_of(cmd))
    if op == "f_skip":
        return mod.f_skip(cmd["name"], state_of(cmd), untag(cmd["key"]), untag(cmd["index"]))
    if op == "f_drop_key":
        return mod.f_drop_key(cmd["name"], state_of(cmd), untag(cmd["key"]))
    if op == "f_skip_below":
        return mod.f_skip_below(cmd["name"], state_of(cmd), untag(cmd["index"]))
    if op == "f_trace":
        return mod.f_trace(cmd["name"], untag(cmd["events"]))
    if op == "finish":
        kwargs = {}
        if "step" in cmd:
            kwargs["step"] = untag(cmd["step"])
        if "outcome" in cmd:
            kwargs["outcome"] = cmd["outcome"]
        return mod.finish(cmd["session"], states[cmd["sess"]], states[cmd["fam"]], untag(cmd["id"]), **kwargs)
    if op == "f_finish":
        kwargs = {}
        if "step" in cmd:
            kwargs["step"] = untag(cmd["step"])
        if "outcome" in cmd:
            kwargs["outcome"] = cmd["outcome"]
        return mod.f_finish(cmd["name"], states[cmd["fam"]], untag(cmd["id"]), states[cmd["sess"]], **kwargs)
    raise ValueError("bad op " + op)


reply({"ok": True, "value": {"t": "str", "v": "ready"}})
for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    if line == "quit":
        break
    try:
        cmd = json.loads(line)
        result = call(cmd)
        maybe_save(cmd, result)
        reply({"ok": True, "value": tag(result)})
    except Exception as exc:
        reply({"ok": False, "exc": type(exc).__name__, "msg": str(exc)})
