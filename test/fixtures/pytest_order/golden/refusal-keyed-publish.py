# Closed equations of examples/keyed-publish.muro as pytest tests.
# The implementation defaults to keyed_publish.
# MURO_IMPL_KEYED_PUBLISH selects another module when the tests run.
# The bytes of this file do not read that variable.
import importlib
import inspect
import os

import pytest

MURO_BOOK = "4fca714eae60dea04b61bd54b7905d7f47811e823d3ae65bb6532da754ff5241"
_MURO_IMPL_ENV = "MURO_IMPL_KEYED_PUBLISH"
_MURO_IMPL_DEFAULT = "keyed_publish"
_MURO_CALLS = ()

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
