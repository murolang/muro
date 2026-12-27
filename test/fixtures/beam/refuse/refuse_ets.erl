-module(refuse_ets).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(S) ->
    {ok, S}.

handle_call({lookup, K}, _From, S) ->
    V = ets:lookup(my_tab, K),
    {reply, V, S}.

handle_cast(noop, S) ->
    {noreply, S}.
