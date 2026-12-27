-module(refuse_native_pat).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

-record #st{stock = 0}.

init(S) -> {ok, S}.

handle_call(get, _From, #st{stock = N} = S) -> {reply, N, S}.

handle_cast(reset, S) -> {noreply, S}.
