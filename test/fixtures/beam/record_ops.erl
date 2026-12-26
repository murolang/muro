-module(record_ops).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

-record(st, {stock = 0, reserved = 0, name = none}).
-record(outer, {inner = #st{}, tag = ok}).

init(N) -> {ok, #st{stock = N}}.

handle_call(read, _From, S) ->
    {reply, S#st.stock, S};
handle_call(name, _From, S) ->
    {reply, S#st.name, S};
handle_call(fresh, _From, S) ->
    {reply, #st{}, S};
handle_call({build, N}, _From, S) ->
    {reply, #st{stock = N, name = widget}, S};
handle_call({set, V}, _From, S) ->
    S2 = S#st{stock = V},
    {reply, S2#st.stock, S2};
handle_call({set_both, A, B}, _From, S) ->
    S2 = S#st{stock = A, reserved = B},
    {reply, {S2#st.stock, S2#st.reserved, S2#st.name}, S2};
handle_call({match, #st{stock = N, name = Name}}, _From, S) ->
    {reply, {N, Name}, S};
handle_call({match, _}, _From, S) ->
    {reply, missed, S};
handle_call({case_match, X}, _From, S) ->
    case X of
        #st{stock = N} -> {reply, N, S};
        _ -> {reply, missed, S}
    end;
handle_call({bare_case, X}, _From, S) ->
    case X of
        #st{stock = N} -> {reply, N, S}
    end;
handle_call({is2, X}, _From, S) ->
    {reply, is_record(X, st), S};
handle_call({is3, X}, _From, S) ->
    {reply, is_record(X, st, 4), S};
handle_call({is2_var, X, Tag}, _From, S) ->
    {reply, is_record(X, Tag), S};
handle_call({is3_size, X, N}, _From, S) ->
    {reply, erlang:is_record(X, st, N), S};
handle_call({is3_var, X, Tag, N}, _From, S) ->
    {reply, is_record(X, Tag, N), S};
handle_call({guard, X}, _From, S) when is_record(X, st), X#st.stock > 0 ->
    {reply, yes, S};
handle_call({guard, _}, _From, S) ->
    {reply, no, S};
handle_call({orelse_g, X}, _From, S) when is_record(X, st) orelse is_integer(X) ->
    {reply, yes, S};
handle_call({orelse_g, _}, _From, S) ->
    {reply, no, S};
handle_call({sized, X}, _From, S) when is_record(X, st, 4) ->
    {reply, yes, S};
handle_call({sized, _}, _From, S) ->
    {reply, no, S};
handle_call({read_of, X}, _From, S) ->
    {reply, X#st.stock, S};
handle_call({update_of, X, V}, _From, S) ->
    Y = X#st{stock = V},
    {reply, Y, S};
handle_call({head_only, #st{stock = N}}, _From, S) ->
    {reply, N, S};
handle_call({nested, O}, _From, S) ->
    {reply, (O#outer.inner)#st.stock, S};
handle_call({index, X}, _From, S) ->
    {reply, element(#st.stock, X), S}.

handle_cast({rename, Name}, S) ->
    {noreply, S#st{name = Name}}.
