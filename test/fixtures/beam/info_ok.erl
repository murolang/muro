-module(info_ok).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

init(N) ->
    {ok, N}.

handle_call(get, _From, N) ->
    {reply, N, N}.

handle_cast(arm, N) ->
    {noreply, N, 0};
handle_cast(sleep, N) ->
    {noreply, N, hibernate};
handle_cast(arm_send, N) ->
    erlang:send(self(), {bump, 1}),
    {noreply, N, 0};
handle_cast(neg, N) ->
    {noreply, N, -1};
handle_cast(halt, N) ->
    {stop, normal, N};
handle_cast(noop, N) ->
    {noreply, N}.

handle_info({bump, K}, N) ->
    {noreply, N + K};
handle_info(timeout, N) ->
    {noreply, N + 1};
handle_info(_Other, N) ->
    {noreply, N}.
