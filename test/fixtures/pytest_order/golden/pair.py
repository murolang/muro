# Closed equations of examples/pair.muro as pytest tests.
# The implementation defaults to pair.
# MURO_IMPL_PAIR selects another module when the tests run.
# The bytes of this file do not read that variable.
import importlib
import inspect
import os

import pytest

MURO_BOOK = "a70c7ba89318f3b5d9434ff785b08944e19bd06f5de6231c119e281c482fea11"
_MURO_IMPL_ENV = "MURO_IMPL_PAIR"
_MURO_IMPL_DEFAULT = "pair"
_MURO_CALLS = (
    ("three", 0),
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

@pytest.mark.parametrize("_muro_id", ["examples/pair.muro three-ok"], ids=["examples/pair.muro three-ok"])
def test_three_ok(_muro_id, muro_impl):
    assert muro_impl.three() == 3, "examples/pair.muro:18 three-ok"
