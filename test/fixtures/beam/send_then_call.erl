-module(send_then_call).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

init(S) ->
    {ok, S}.

handle_call(ping, _From, S) ->
    {reply, pong, [ping | S]};
handle_call(go, _From, Other) ->
    erlang:send(Other, hi),
    R = gen_server:call(Other, ping),
    erlang:send(Other, bye),
    {reply, R, Other}.

handle_cast(_Msg, S) ->
    {noreply, S}.

handle_info(Msg, S) ->
    {noreply, [Msg | S]}.
