# Closed equations of examples/repr.muro as pytest tests.
# The implementation defaults to repr.
# MURO_IMPL_REPR selects another module when the tests run.
# The bytes of this file do not read that variable.
import importlib
import inspect
import os

import pytest

MURO_BOOK = "05d6317be44b355b6ecbadc9dadcfe0e34af2951e13e8cacf0315b27205887bf"
_MURO_IMPL_ENV = "MURO_IMPL_REPR"
_MURO_IMPL_DEFAULT = "repr"
_MURO_CALLS = (
    ("toggle", 1),
    ("describe", 1),
)

def _muro_accepts(fn, arity):
    try:
        sig = inspect.signature(fn)
    except (ValueError, TypeError):
        return True
    params = list(sig.parameters.values())
    vararg = any(p.kind == inspect.Parameter.VAR_POSITIONAL for p in params)
    positional = [
        p
        for p in params
        if p.kind
        in (
            inspect.Parameter.POSITIONAL_ONLY,
            inspect.Parameter.POSITIONAL_OR_KEYWORD,
        )
    ]
    required = sum(1 for p in positional if p.default is inspect.Parameter.empty)
    if vararg:
        return arity >= required
    return required <= arity <= len(positional)


@pytest.fixture(scope="module")
def muro_impl():
    name = os.environ.get(_MURO_IMPL_ENV) or _MURO_IMPL_DEFAULT
    try:
        mod = importlib.import_module(name)
    except Exception as exc:
        pytest.fail(f"implementation module {name} could not be imported: {exc}")
    missing = []
    for fun, arity in _MURO_CALLS:
        fn = getattr(mod, fun, None)
        if not callable(fn) or not _muro_accepts(fn, arity):
            missing.append(f"{fun}/{arity}")
    if missing:
        joined = ", ".join(missing)
        pytest.fail(f"implementation module {name} does not export {joined}")
    return mod

@pytest.mark.parametrize("_muro_id", ["examples/repr.muro toggle-on"], ids=["examples/repr.muro toggle-on"])
def test_toggle_on(_muro_id, muro_impl):
    assert muro_impl.toggle(("entry", 3, ("just", "true"))) == ("entry", 3, ("just", "false")), "examples/repr.muro:67 toggle-on"

@pytest.mark.parametrize("_muro_id", ["examples/repr.muro describe-none"], ids=["examples/repr.muro describe-none"])
def test_describe_none(_muro_id, muro_impl):
    assert muro_impl.describe(("entry", 0, "nothing")) == "absent", "examples/repr.muro:70 describe-none"
