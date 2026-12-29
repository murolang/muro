-module(refuse_send).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(S) ->
    {ok, S}.

handle_call({notify, Pid}, _From, S) ->
    erlang:send(Pid, ping, []),
    {reply, ok, S}.

handle_cast(noop, S) ->
    {noreply, S}.
