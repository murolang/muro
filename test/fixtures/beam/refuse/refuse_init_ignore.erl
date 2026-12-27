-module(refuse_init_ignore).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(skip) ->
    ignore;
init(S) ->
    {ok, S}.

handle_call(get, _From, S) ->
    {reply, S, S}.

handle_cast(noop, S) ->
    {noreply, S}.
