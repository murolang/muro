-module(ping_ok).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(Other) ->
    {ok, Other}.

handle_call(ping, _From, Other) ->
    {reply, pong, Other}.

handle_cast(noop, S) ->
    {noreply, S}.
