-module(refuse_big_int).
-behaviour(gen_server).
-export([init/1, handle_call/3]).

init(S) -> {ok, S}.

handle_call(big, _From, S) -> {reply, 9223372036854775808, S};
handle_call(small, _From, S) -> {reply, -9223372036854775809, S}.
