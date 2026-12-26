-module(record_native_query).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

-record #st{stock = 0}.

init(S) -> {ok, S}.

handle_call({isn, X}, _From, S) ->
    {reply, is_record(X, st), S};
handle_call({guard, X}, _From, S) when is_record(X, st) ->
    {reply, yes, S};
handle_call({guard, _}, _From, S) ->
    {reply, no, S}.

handle_cast(noop, S) -> {noreply, S}.
