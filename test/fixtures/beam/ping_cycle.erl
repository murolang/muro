-module(ping_cycle).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(Other) ->
    {ok, Other}.

handle_call(ping, _From, Other) ->
    gen_server:call(Other, ping),
    {reply, pong, Other};
handle_call(missing, _From, Other) ->
    gen_server:call(missing, ping),
    {reply, pong, Other}.

handle_cast(noop, S) ->
    {noreply, S}.
