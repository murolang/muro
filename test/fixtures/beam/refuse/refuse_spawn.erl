-module(refuse_spawn).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(S) ->
    {ok, S}.

handle_call(bg, _From, S) ->
    _ = spawn(refuse_spawn, init, [0]),
    {reply, ok, S}.

handle_cast(noop, S) ->
    {noreply, S}.
