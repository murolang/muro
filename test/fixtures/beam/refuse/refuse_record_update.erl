-module(refuse_record_update).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).
-record(st, {stock = 0}).

init(N) -> {ok, #st{stock = N}}.

handle_call(inc, _From, S) -> {reply, ok, #st{stock = S#st.stock + 1}}.

handle_cast(reset, _S) -> {noreply, #st{stock = 0}}.
