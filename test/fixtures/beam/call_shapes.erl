-module(call_shapes).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

init(S) ->
    {ok, S}.

handle_call({echo, Msg}, _From, S) ->
    {reply, Msg, [{echo, Msg} | S]};
handle_call({add_call, Other}, _From, S) ->
    N = 1 + 1,
    R = gen_server:call(Other, {echo, N}),
    {reply, R, S};
handle_call({keep_n, Other}, _From, S) ->
    N = 1 + 1,
    R = gen_server:call(Other, {echo, ping}),
    {reply, {N, R}, S};
handle_call({echo_call, Other}, _From, S) ->
    R = gen_server:call(Other, {echo, yes}),
    {reply, R, S};
handle_call({case_scrut, Other}, _From, S) ->
    case gen_server:call(Other, {echo, ping}) of
        ping -> {reply, got, S};
        _ -> {reply, miss, S}
    end;
handle_call(self_ping, _From, Name) ->
    gen_server:call(Name, self_ping),
    {reply, ok, Name};
handle_call({nested, A, B, Other}, _From, S) ->
    case A of
        true ->
            case B of
                true ->
                    R = gen_server:call(Other, {echo, ping}),
                    {reply, R, S};
                false ->
                    {reply, inner, S}
            end;
        false ->
            {reply, outer, S}
    end;
handle_call({after_cast, Other}, _From, S) ->
    gen_server:cast(Other, noticed),
    R = gen_server:call(Other, {echo, ping}),
    {reply, R, S};
handle_call({use_result, Other}, _From, S) ->
    R = gen_server:call(Other, {echo, ping}),
    {reply, {got, R}, S};
handle_call({three, Other}, _From, S) ->
    gen_server:call(Other, {echo, one}),
    gen_server:call(Other, {echo, two}),
    R = gen_server:call(Other, {echo, three}),
    {reply, R, S};
handle_call({pair, Other}, _From, S) ->
    A = gen_server:call(Other, {echo, one}),
    B = gen_server:call(Other, {echo, two}),
    {reply, {A, B}, S};
handle_call({arm, Flag, Other}, _From, S) ->
    case Flag of
        true ->
            R = gen_server:call(Other, {echo, ping}),
            {reply, R, S};
        false ->
            erlang:send(Other, side),
            {reply, sent, S}
    end;
handle_call({nest_msg, Other}, _From, S) ->
    R = gen_server:call(Other, gen_server:call(Other, {echo, inner})),
    {reply, R, S};
handle_call(Msg, _From, S) ->
    {reply, Msg, [{call, Msg} | S]}.

handle_cast({ask, Other}, S) ->
    R = gen_server:call(Other, {echo, ping}),
    {noreply, {asked, R}};
handle_cast(noticed, S) ->
    {noreply, [{cast, noticed} | S]};
handle_cast(Msg, S) ->
    {noreply, [{cast, Msg} | S]}.

handle_info({ask, Other}, S) ->
    R = gen_server:call(Other, {echo, ping}),
    {noreply, {asked, R}};
handle_info(Msg, S) ->
    {noreply, [{info, Msg} | S]}.
