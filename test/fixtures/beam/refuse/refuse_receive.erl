-module(refuse_receive).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(S) ->
    {ok, S}.

handle_call(wait, _From, S) ->
    receive
        X -> {reply, X, S}
    end.

handle_cast(noop, S) ->
    {noreply, S}.
