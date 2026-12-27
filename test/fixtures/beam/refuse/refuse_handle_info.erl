-module(refuse_handle_info).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

init(S) ->
    {ok, S}.

handle_call(get, _From, S) ->
    {reply, S, S}.

handle_cast(noop, S) ->
    {noreply, S}.

handle_info(_Msg, S) ->
    {noreply, S}.
