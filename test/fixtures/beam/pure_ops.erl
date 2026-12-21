-module(pure_ops).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

init(Init) ->
    {ok, #{items => Init, meta => {0, ok}}}.

handle_call(sum, _From, #{items := Xs} = State) ->
    {reply, sum_list(Xs), State};
handle_call({pair_eq, {X, X}}, _From, State) ->
    {reply, same, State};
handle_call({pair_eq, _}, _From, State) ->
    {reply, diff, State};
handle_call(head_len, _From, #{items := Xs} = State) when is_list(Xs), length(Xs) > 0 ->
    H = hd(Xs),
    T = tl(Xs),
    {reply, {H, length(T)}, State};
handle_call(head_len, _From, State) ->
    {reply, empty, State};
handle_call({set_tag, Tag}, _From, #{meta := Meta} = State) when is_atom(Tag) ->
    N = element(1, Meta),
    Meta2 = setelement(2, setelement(1, Meta, N + 1), Tag),
    {reply, Meta2, maps:put(meta, Meta2, State)};
handle_call({has, K}, _From, State) ->
    {reply, maps:is_key(K, State), State};
handle_call({classify, N}, _From, State) ->
    Label =
        case N > 0 andalso (N rem 2 == 0 orelse N == 1) of
            true -> accepted;
            false -> rejected
        end,
    {reply, Label, State}.

handle_cast({push, V}, State) when is_integer(V) ->
    Xs = maps:get(items, State),
    {noreply, maps:put(items, [V | Xs], State)}.

sum_list([]) -> 0;
sum_list([H | T]) -> H + sum_list(T).
