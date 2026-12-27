-module(refuse_from).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(S) ->
    {ok, S}.

handle_call(manual, From, S) ->
    gen_server:reply(From, ok),
    {reply, ok, S}.

handle_cast(noop, S) ->
    {noreply, S}.
