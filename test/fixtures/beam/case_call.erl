-module(case_call).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(S) ->
    {ok, S}.

handle_call(ping, _From, S) ->
    {reply, pong, S};
handle_call({go, Flag}, _From, Other) ->
    case Flag of
        true ->
            R = gen_server:call(Other, ping),
            {reply, R, Other};
        false ->
            {reply, skip, Other}
    end.

handle_cast(_Msg, S) ->
    {noreply, S}.
