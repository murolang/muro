-module(record_stock).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

-record(st, {stock = 0}).

init(N) when is_integer(N), N >= 0 ->
    {ok, #st{stock = N}}.

handle_call(available, _From, #st{stock = S} = State) ->
    {reply, S > 0, State};
handle_call(reserve, _From, #st{stock = S} = State) when S > 0 ->
    {reply, ok, State#st{stock = S - 1}};
handle_call(reserve, _From, State) ->
    {reply, {error, out_of_stock}, State}.

handle_cast(restock, #st{stock = S} = State) ->
    {noreply, State#st{stock = S + 1}}.
