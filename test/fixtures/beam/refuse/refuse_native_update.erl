-module(refuse_native_update).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

-record #st{stock = 0}.

init(S) -> {ok, S}.

handle_call(upd, _From, S) -> {reply, ok, S#st{stock = 1}}.

handle_cast(reset, S) -> {noreply, S}.
