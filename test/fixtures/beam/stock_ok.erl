-module(stock_ok).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(N) when is_integer(N), N >= 0 ->
    {ok, #{stock => N}}.

handle_call(reserve, _From, #{stock := S} = State) when S > 0 ->
    {reply, ok, State#{stock := S - 1}};
handle_call(reserve, _From, State) ->
    {reply, {error, out_of_stock}, State}.

handle_cast(restock, #{stock := S} = State) ->
    {noreply, State#{stock := S + 1}}.
