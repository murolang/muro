-module(refuse_return_shape).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(S) ->
    {ok, S}.

handle_call(timeout_reply, _From, S) ->
    {reply, ok, S, 5000}.

handle_cast(noop, S) ->
    {noreply, S}.
