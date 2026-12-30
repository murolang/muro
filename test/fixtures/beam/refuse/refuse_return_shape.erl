-module(refuse_return_shape).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(S) ->
    {ok, S}.

handle_call(continue_reply, _From, S) ->
    {continue, S}.

handle_cast(noop, S) ->
    {noreply, S}.
