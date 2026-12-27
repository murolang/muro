-module(residual_mail).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

init(S) ->
    {ok, S}.

handle_call(stop_send, _From, S) ->
    erlang:send(self(), bye),
    {stop, normal, stopped, S};
handle_call(ping, _From, S) ->
    {reply, pong, S};
handle_call(Msg, _From, S) ->
    {reply, Msg, S}.

handle_cast(stop_send, S) ->
    erlang:send(self(), bye),
    {stop, normal, S};
handle_cast(stop_cast, S) ->
    gen_server:cast(self(), note),
    {stop, normal, S};
handle_cast(ping, S) ->
    erlang:send(self(), note),
    {noreply, S};
handle_cast(halt, S) ->
    {stop, normal, S};
handle_cast(stop_other, S) ->
    erlang:send(echo, bye),
    {stop, normal, S};
handle_cast(stop_timer, S) ->
    erlang:send_after(0, self(), tick),
    {stop, normal, S};
handle_cast(go, S) ->
    gen_server:cast(stopper, halt),
    gen_server:call(stopper, ping),
    {noreply, S};
handle_cast(note, S) ->
    {noreply, {got, note, S}};
handle_cast(later, S) ->
    {noreply, {got, later, S}};
handle_cast(Msg, S) ->
    {noreply, {got, Msg, S}}.

handle_info(bye, S) ->
    {noreply, {got, bye, S}};
handle_info(note, S) ->
    {noreply, {got, note, S}};
handle_info(tick, S) ->
    {noreply, {got, tick, S}};
handle_info(Msg, S) ->
    {noreply, {got, Msg, S}}.
