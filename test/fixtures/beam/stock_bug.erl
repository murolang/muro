-module(stock_bug).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(N) when is_integer(N), N >= 0 ->
    {ok, #{stock => N}}.

handle_call(available, _From, #{stock := S} = State) ->
    {reply, S > 0, State};
handle_call(reserve, _From, #{stock := S} = State) ->
    {reply, ok, State#{stock := S - 1}}.

handle_cast(reset, _State) ->
    {noreply, #{stock => 0}}.
