-module(compat_erl).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

-record(st, {stock = 0, items = []}).

init(N) ->
    {ok, #st{stock = N, items = [1, 2, 3]}}.

double(X) -> X * 2.
is_pos(X) -> X > 0.
add(X, Acc) -> X + Acc.

handle_call(read_rec, _From, S) ->
    {reply, S#st.stock, S};
handle_call({set_rec, N}, _From, S) ->
    {reply, ok, S#st{stock = N}};
handle_call({upd_map, M, V}, _From, S) ->
    {reply, M#{a := V}, S};
handle_call({guard_check, X, Y}, _From, S)
  when (is_integer(X) andalso X > 0) orelse (is_integer(Y) andalso 10 div Y > 1) ->
    {reply, yes, S};
handle_call({guard_check, _, _}, _From, S) ->
    {reply, no, S};
handle_call({if_op, X}, _From, S) ->
    R = if
        X > 10 -> big;
        X > 0 -> pos;
        true -> nonpos
    end,
    {reply, R, S};
handle_call({member, X}, _From, S) ->
    {reply, lists:member(X, S#st.items), S};
handle_call(lists_summary, _From, S) ->
    Xs = S#st.items,
    Rev = lists:reverse(Xs),
    Mapped = lists:map(fun double/1, Xs),
    Filtered = lists:filter(fun is_pos/1, Xs),
    Folded = lists:foldl(fun add/2, S#st.stock, Filtered),
    {reply, {Rev, Mapped, Filtered, Folded}, S}.

handle_cast({push, X}, S) ->
    {noreply, S#st{items = [X | S#st.items]}}.
