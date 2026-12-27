-module(record_match).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).
-record(st, {stock = 0}).

init(N) -> {ok, #st{stock = N}}.

handle_call(get, _From, #st{stock = S}) -> {reply, S, #st{stock = S}}.

handle_cast(reset, _S) -> {noreply, #st{stock = 0}}.
