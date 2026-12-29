-module(two_calls).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(S) ->
    {ok, S}.

handle_call(one, _From, S) ->
    {reply, one, S};
handle_call(two, _From, S) ->
    {reply, two, S};
handle_call(go, _From, Other) ->
    gen_server:call(Other, one),
    R = gen_server:call(Other, two),
    {reply, R, Other}.

handle_cast(_Msg, S) ->
    {noreply, S}.
