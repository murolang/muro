defmodule Muro.Quotient do
  @moduledoc """
  Surface desugaring for `quotient` declarations into walled kernel `Quot`
  types and `evidence` combinators.

  Two surface presentations are supported:

    * Form A (`quotient Q (p1 : P1) ... := Carrier / Rel`):
      set-quotients an existing carrier `Carrier` by a `spec` relation `Rel`,
      generating `Q`, `Q-cls`, `Q-eq`, `Q-pathIsProp`, `Q-isSet`, `Q-rec`,
      `Q-ind`, `Q-indPath`, `Q-map`, and `Q-map2`.

    * Form B (`quotient Q (p1 : P1) ... : Type where ...`):
      presents a set-quotient algebraically by point constructors targeting
      `Q p1 ...` and equation/path constructors targeting
      `{lhs ≡ rhs : Q p1 ...}` or `{lhs ≡ rhs : (_ : I) -> Q p1 ...}`.
      Generates a raw carrier `data Q-raw` (stripped before runtime code
      emission), an impredicative one-step congruence relation `Q-rel`,
      lifted `evidence` point and path constructors, an algebraic set
      recursor `Q-rec` with definitional `refl` beta on point constructors,
      and algebraic path induction `Q-elimPath`.

  All generated entries check directly in `Muro.Check` and `Muro.Agree`
  without extending the kernel `Tm` grammar or requiring `std:path.muro`.
  """

  alias Muro.Ast

  @type binder :: {Ast.qty(), Ast.name(), Ast.named()}
  @type loc :: {pos_integer(), pos_integer()}

  @doc """
  Expand Form A: `quotient Name (params...) := Carrier / Rel`.
  """
  @spec expand_set_quotient(
          Ast.name(),
          [binder()],
          Ast.named(),
          Ast.named(),
          loc(),
          {non_neg_integer(), non_neg_integer()}
        ) :: {:ok, [map()]} | {:error, loc(), String.t()}
  def expand_set_quotient(name, params, carrier, rel, loc, extent) do
    with :ok <- check_unique_params(params, loc) do
      avoid =
        Enum.reduce(params, MapSet.new([name]), fn {_q, x, ty}, acc ->
          acc |> MapSet.put(x) |> union_names(ty)
        end)
        |> union_names(carrier)
        |> union_names(rel)

      decls =
        build_core_quotient(
          name,
          params,
          carrier,
          rel,
          loc,
          extent,
          avoid,
          include_rec: true,
          include_maps: true,
          primary_extra: %{quotient_form: :carrier, quotient_params: params}
        )

      {:ok, decls}
    end
  end

  @doc """
  Expand Form B: `quotient Name (params...) : Type where clauses...`.

  Each clause in `clauses` is
  `%{name: cname, type: ty, loc: cloc, extent: cextent, doc: binary | nil}`.
  """
  @spec expand_algebraic_quotient(
          Ast.name(),
          [binder()],
          [map()],
          loc(),
          {non_neg_integer(), non_neg_integer()}
        ) :: {:ok, [map()]} | {:error, loc(), String.t()}
  def expand_algebraic_quotient(_name, _params, [], loc, _extent) do
    {:error, loc, "a quotient block requires at least one constructor"}
  end

  def expand_algebraic_quotient(name, params, clauses, loc, extent) do
    with :ok <- check_unique_params(params, loc),
         :ok <- check_algebraic_params(name, params, loc),
         :ok <- check_clause_names(name, clauses),
         {:ok, point_ctors, eq_ctors} <- classify_clauses(name, params, clauses),
         :ok <-
           if(point_ctors == [],
             do: {:error, loc, "quotient #{name} requires at least one point constructor"},
             else: :ok
           ) do
      point_map = Map.new(point_ctors, &{&1.name, &1})

      with {:ok, checked_eqs} <- translate_equations(name, params, point_map, eq_ctors),
           :ok <- check_generated_collisions(name, point_ctors, checked_eqs, clauses),
           :ok <-
             check_non_rec_grades(
               name,
               params,
               clauses,
               point_ctors,
               checked_eqs,
               loc,
               extent
             ) do
        {:ok, build_algebraic_decls(name, params, clauses, point_ctors, checked_eqs, loc, extent)}
      end
    end
  end

  defp build_algebraic_decls(name, params, clauses, point_ctors, checked_eqs, loc, extent) do
    raw_name = "#{name}-raw"
    rel_name = "#{name}-rel"
    param_vars = Enum.map(params, fn {_q, x, _a} -> {:var, x} end)
    erased_params = Enum.map(params, fn {_q, x, a} -> {:erased, x, a} end)
    q_app = apps({:def, name}, param_vars)
    raw_app = apps({:def, raw_name}, param_vars)
    rel_app = apps({:def, rel_name}, param_vars)

    avoid =
      build_algebraic_avoid(name, params, clauses, point_ctors, checked_eqs)

    raw_data = build_raw_data(raw_name, params, point_ctors, loc, extent, avoid)

    raw_ev_decls =
      if checked_eqs == [] do
        []
      else
        build_raw_ev_ctors(name, erased_params, raw_app, point_ctors)
      end

    rel_def =
      build_rel_def(
        rel_name,
        params,
        raw_app,
        point_ctors,
        checked_eqs,
        loc,
        extent,
        avoid
      )

    ctor_children =
      Enum.map(clauses, fn c ->
        base = %{name: c.name, type: c.type, loc: c.loc, extent: c.extent}
        if is_binary(Map.get(c, :doc)), do: Map.put(base, :doc, c.doc), else: base
      end)

    core_decls =
      build_core_quotient(
        name,
        params,
        raw_app,
        rel_app,
        loc,
        extent,
        avoid,
        include_rec: false,
        include_maps: false,
        raw_helpers_internal: true,
        raw_rec_name: "#{name}--raw-rec",
        primary_extra: %{
          quotient_form: :algebraic,
          quotient_params: params,
          quotient_ctors: ctor_children
        }
      )

    [primary_q | helper_core_decls] = core_decls

    lifted_point_decls =
      Enum.flat_map(point_ctors, fn pc ->
        build_lifted_point_ctor(
          name,
          erased_params,
          param_vars,
          q_app,
          raw_app,
          rel_app,
          point_ctors,
          checked_eqs,
          pc,
          avoid
        )
      end)

    lifted_eq_decls =
      Enum.flat_map(checked_eqs, fn eq ->
        build_lifted_eq_ctor(
          name,
          erased_params,
          param_vars,
          q_app,
          raw_app,
          point_ctors,
          checked_eqs,
          eq,
          avoid
        )
      end)

    alg_rec_decls =
      build_algebraic_rec(
        name,
        erased_params,
        param_vars,
        q_app,
        raw_app,
        rel_app,
        point_ctors,
        checked_eqs,
        loc,
        extent,
        avoid
      )

    elim_path_decls =
      build_algebraic_elim_path(
        name,
        erased_params,
        param_vars,
        q_app,
        raw_app,
        point_ctors,
        loc,
        extent,
        avoid
      )

    [raw_data, rel_def, primary_q] ++
      helper_core_decls ++
      raw_ev_decls ++
      lifted_point_decls ++
      lifted_eq_decls ++
      alg_rec_decls ++
      elim_path_decls
  end

  # -- Core Form A builders --------------------------------------------------

  defp build_core_quotient(name, params, carrier, rel, loc, extent, avoid, opts) do
    include_rec? = Keyword.get(opts, :include_rec, true)
    include_maps? = Keyword.get(opts, :include_maps, true)
    raw_helpers_internal? = Keyword.get(opts, :raw_helpers_internal, false)
    rec_name = Keyword.get(opts, :raw_rec_name, "#{name}-rec")
    primary_extra = Keyword.get(opts, :primary_extra, %{})

    param_vars = Enum.map(params, fn {_q, x, _a} -> {:var, x} end)
    erased_params = Enum.map(params, fn {_q, x, a} -> {:erased, x, a} end)
    q_app = apps({:def, name}, param_vars)

    # 1. Q : spec Pi (params...) -> Type := lam (params...) -> Quot Carrier Rel
    q_def =
      %{
        name: name,
        mode: :spec,
        type: pis(params, :typ),
        body: lams(params, {:quot, carrier, rel}),
        loc: loc,
        extent: extent
      }
      |> Map.merge(primary_extra)

    # 2. Q-cls : evidence Pi (-params...) -> Carrier -> Q params...
    a_v = fresh("a", avoid)

    cls_name = "#{name}-cls"

    cls_def =
      %{
        name: cls_name,
        mode: :evidence,
        type: pis(erased_params ++ [{:affine, a_v, carrier}], q_app),
        body: lams(erased_params ++ [{:affine, a_v, carrier}], {:qcls, {:var, a_v}}),
        loc: loc,
        extent: extent,
        quotient_generated: true,
        quotient_parent: name
      }
      |> maybe_internal(raw_helpers_internal?)

    cls_of = fn t -> apps({:def, cls_name}, param_vars ++ [t]) end

    # 3. Q-eq : evidence Pi (-params...) -> Pi (a b : Carrier) -> Rel a b -> {Q-cls a === Q-cls b}
    b_v = fresh("b", MapSet.put(avoid, a_v))
    r_v = fresh("rel", MapSet.union(avoid, MapSet.new([a_v, b_v])))
    i_v = fresh("i", MapSet.union(avoid, MapSet.new([a_v, b_v, r_v])))
    rel_ab = apps(rel, [{:var, a_v}, {:var, b_v}])

    eq_name = "#{name}-eq"

    eq_binders =
      erased_params ++
        [
          {:affine, a_v, carrier},
          {:affine, b_v, carrier},
          {:affine, r_v, rel_ab}
        ]

    eq_def =
      %{
        name: eq_name,
        mode: :evidence,
        type: pis(eq_binders, path_ty(q_app, cls_of.({:var, a_v}), cls_of.({:var, b_v}))),
        body:
          lams(
            eq_binders,
            {:plam, i_v, {:qeq, {:var, a_v}, {:var, b_v}, {:var, r_v}, {:var, i_v}}}
          ),
        loc: loc,
        extent: extent,
        quotient_generated: true,
        quotient_parent: name
      }
      |> maybe_internal(raw_helpers_internal?)

    # 4. Q-pathIsProp : evidence Pi (-params...) -> hasPropPaths (Q params...)
    x_v = fresh("x", avoid)
    y_v = fresh("y", MapSet.put(avoid, x_v))
    p_v = fresh("p", MapSet.union(avoid, MapSet.new([x_v, y_v])))
    q_v = fresh("q", MapSet.union(avoid, MapSet.new([x_v, y_v, p_v])))
    j_v = fresh("j", MapSet.union(avoid, MapSet.new([x_v, y_v, p_v, q_v, i_v])))

    xy_path = path_ty(q_app, {:var, x_v}, {:var, y_v})

    path_prop_binders =
      erased_params ++
        [
          {:erased, x_v, q_app},
          {:erased, y_v, q_app},
          {:affine, p_v, xy_path},
          {:affine, q_v, xy_path}
        ]

    path_prop_name = "#{name}-pathIsProp"

    path_prop_def = %{
      name: path_prop_name,
      mode: :evidence,
      type: pis(path_prop_binders, path_ty(xy_path, {:var, p_v}, {:var, q_v})),
      body:
        lams(
          path_prop_binders,
          {:plam, i_v, {:qsquash, {:var, p_v}, {:var, q_v}, {:var, i_v}}}
        ),
      loc: loc,
      extent: extent,
      quotient_generated: true,
      quotient_parent: name
    }

    # 5. Q-isSet : evidence Pi (-params...) -> isSet (Q params...)
    isset_binders =
      erased_params ++
        [
          {:affine, x_v, q_app},
          {:affine, y_v, q_app},
          {:affine, p_v, xy_path},
          {:affine, q_v, xy_path}
        ]

    eta_p = {:plam, j_v, {:papp, {:var, p_v}, {:var, j_v}}}
    eta_q = {:plam, j_v, {:papp, {:var, q_v}, {:var, j_v}}}

    isset_name = "#{name}-isSet"

    isset_def = %{
      name: isset_name,
      mode: :evidence,
      type: pis(isset_binders, path_ty(xy_path, eta_p, eta_q)),
      body:
        lams(
          isset_binders,
          {:plam, i_v, {:qsquash, eta_p, eta_q, {:var, i_v}}}
        ),
      loc: loc,
      extent: extent,
      quotient_generated: true,
      quotient_parent: name
    }

    # 6. Q-rec (or Q--raw-rec in Form B)
    c_v = fresh("C", avoid)
    av_c = MapSet.put(avoid, c_v)
    hc_v = fresh("hC", av_c)
    f_v = fresh("f", MapSet.put(av_c, hc_v))
    resp_v = fresh("resp", MapSet.union(av_c, MapSet.new([hc_v, f_v])))
    z_v = fresh("z", MapSet.union(av_c, MapSet.new([hc_v, f_v, resp_v])))

    rec_resp_ty =
      pis(
        [
          {:affine, a_v, carrier},
          {:affine, b_v, carrier},
          {:affine, r_v, rel_ab}
        ],
        path_ty({:var, c_v}, {:app, {:var, f_v}, {:var, a_v}}, {:app, {:var, f_v}, {:var, b_v}})
      )

    rec_binders =
      erased_params ++
        [
          {:erased, c_v, :typ},
          {:affine, hc_v, is_set_ty({:var, c_v}, av_c)},
          {:affine, f_v, {:pi, :affine, carrier, "_", {:var, c_v}}},
          {:affine, resp_v, rec_resp_ty},
          {:affine, z_v, q_app}
        ]

    rec_def =
      %{
        name: rec_name,
        mode: :evidence,
        type: pis(rec_binders, {:var, c_v}),
        body:
          lams(
            rec_binders,
            {:qind, carrier, rel, {:lam, :affine, q_app, "_", {:var, c_v}},
             {:lam, :affine, q_app, "_", {:var, hc_v}}, {:var, f_v},
             lams(
               [
                 {:affine, a_v, carrier},
                 {:affine, b_v, carrier},
                 {:affine, r_v, rel_ab}
               ],
               {:plam, i_v,
                {:papp, apps({:var, resp_v}, [{:var, a_v}, {:var, b_v}, {:var, r_v}]),
                 {:var, i_v}}}
             ), {:var, z_v}}
          ),
        loc: loc,
        extent: extent,
        quotient_generated: true
      }
      |> maybe_internal(not include_rec?)
      |> then(fn d -> if include_rec?, do: Map.put(d, :quotient_parent, name), else: d end)

    # 7. Q-ind : dependent set induction
    p_fam_v = fresh("P", avoid)
    av_p = MapSet.put(avoid, p_fam_v)
    hp_v = fresh("hP", av_p)
    f_dep_v = fresh("f", MapSet.put(av_p, hp_v))
    resp_dep_v = fresh("resp", MapSet.union(av_p, MapSet.new([hp_v, f_dep_v])))
    z_dep_v = fresh("z", MapSet.union(av_p, MapSet.new([hp_v, f_dep_v, resp_dep_v])))

    ind_resp_ty =
      pis(
        [
          {:affine, a_v, carrier},
          {:affine, b_v, carrier},
          {:affine, r_v, rel_ab}
        ],
        {:pathp, i_v,
         {:app, {:var, p_fam_v}, {:qeq, {:var, a_v}, {:var, b_v}, {:var, r_v}, {:var, i_v}}},
         {:app, {:var, f_dep_v}, {:var, a_v}}, {:app, {:var, f_dep_v}, {:var, b_v}}}
      )

    ind_binders =
      erased_params ++
        [
          {:erased, p_fam_v, {:pi, :affine, q_app, "_", :typ}},
          {:affine, hp_v,
           {:pi, :affine, q_app, z_dep_v,
            is_set_ty({:app, {:var, p_fam_v}, {:var, z_dep_v}}, MapSet.put(av_p, z_dep_v))}},
          {:affine, f_dep_v,
           {:pi, :affine, carrier, a_v, {:app, {:var, p_fam_v}, cls_of.({:var, a_v})}}},
          {:affine, resp_dep_v, ind_resp_ty},
          {:affine, z_dep_v, q_app}
        ]

    ind_def =
      %{
        name: "#{name}-ind",
        mode: :evidence,
        type: pis(ind_binders, {:app, {:var, p_fam_v}, {:var, z_dep_v}}),
        body:
          lams(
            ind_binders,
            {:qind, carrier, rel, {:var, p_fam_v}, {:var, hp_v}, {:var, f_dep_v},
             {:var, resp_dep_v}, {:var, z_dep_v}}
          ),
        loc: loc,
        extent: extent,
        quotient_generated: true,
        quotient_parent: name
      }
      |> maybe_internal(raw_helpers_internal?)

    # 8. Self-contained Q-indPath (plus internal Q--pathSet and Q--respSquare)
    ind_path_decls =
      build_ind_path_decls(
        name,
        erased_params,
        param_vars,
        carrier,
        rel,
        q_app,
        cls_of,
        loc,
        extent,
        avoid,
        raw_helpers_internal?
      )

    map_decls =
      if include_maps? do
        build_map_decls(
          name,
          erased_params,
          param_vars,
          carrier,
          rel,
          q_app,
          rec_name,
          cls_name,
          eq_name,
          isset_name,
          path_prop_name,
          loc,
          extent,
          avoid
        )
      else
        []
      end

    [q_def, cls_def, eq_def, path_prop_def, isset_def, rec_def, ind_def] ++
      ind_path_decls ++ map_decls
  end

  defp build_ind_path_decls(
         name,
         erased_params,
         param_vars,
         carrier,
         rel,
         q_app,
         cls_of,
         loc,
         extent,
         avoid,
         raw_helpers_internal?
       ) do
    # Internal helper 1: Q--pathSet : Pi (-D : Type) -> hasPropPaths D -> Pi (-x -y : D) -> isSet {x === y}
    d_v = fresh("D", avoid)
    av1 = MapSet.put(avoid, d_v)
    hp_v = fresh("hp", av1)
    av2 = MapSet.put(av1, hp_v)
    x_v = fresh("x", av2)
    y_v = fresh("y", MapSet.put(av2, x_v))
    av_xy = MapSet.union(av2, MapSet.new([x_v, y_v]))

    path_xy = path_ty({:var, d_v}, {:var, x_v}, {:var, y_v})
    hp_ty = has_prop_paths_ty({:var, d_v}, av1)

    pa_v = fresh("pa", av_xy)
    pb_v = fresh("pb", MapSet.put(av_xy, pa_v))
    pp_v = fresh("pp", MapSet.union(av_xy, MapSet.new([pa_v, pb_v])))
    pq_v = fresh("pq", MapSet.union(av_xy, MapSet.new([pa_v, pb_v, pp_v])))
    av_p4 = MapSet.union(av_xy, MapSet.new([pa_v, pb_v, pp_v, pq_v]))

    path_set_name = "#{name}--pathSet"

    path_ab = path_ty(path_xy, {:var, pa_v}, {:var, pb_v})
    j_eta = fresh("j", av_p4)
    eta_pp = {:plam, j_eta, {:papp, {:var, pp_v}, {:var, j_eta}}}
    eta_pq = {:plam, j_eta, {:papp, {:var, pq_v}, {:var, j_eta}}}

    path_set_binders = [
      {:erased, d_v, :typ},
      {:affine, hp_v, hp_ty},
      {:erased, x_v, {:var, d_v}},
      {:erased, y_v, {:var, d_v}},
      {:affine, pa_v, path_xy},
      {:affine, pb_v, path_xy},
      {:affine, pp_v, path_ab},
      {:affine, pq_v, path_ab}
    ]

    # Kraus-Hedberg propIsSet specialized to A = path_xy and h = hp x y
    h_call = fn u, v -> apps({:var, hp_v}, [{:var, x_v}, {:var, y_v}, u, v]) end

    path_set_body =
      prop_is_set_term(
        path_xy,
        h_call,
        {:var, pa_v},
        {:var, pb_v},
        {:var, pp_v},
        {:var, pq_v},
        MapSet.put(av_p4, j_eta)
      )

    path_set_def = %{
      name: path_set_name,
      mode: :evidence,
      export: false,
      quotient_generated: true,
      quotient_internal: true,
      type: pis(path_set_binders, path_ty(path_ab, eta_pp, eta_pq)),
      body: lams(path_set_binders, path_set_body),
      loc: loc,
      extent: extent
    }

    # Internal helper 2: Q--respSquare
    g_v = fresh("g", av2)
    k_v = fresh("k", MapSet.put(av2, g_v))
    a_v = fresh("a", MapSet.union(av2, MapSet.new([g_v, k_v])))
    b_v = fresh("b", MapSet.union(av2, MapSet.new([g_v, k_v, a_v])))
    rel_v = fresh("rel", MapSet.union(av2, MapSet.new([g_v, k_v, a_v, b_v])))
    fa_v = fresh("fa", MapSet.union(av2, MapSet.new([g_v, k_v, a_v, b_v, rel_v])))
    fb_v = fresh("fb", MapSet.union(av2, MapSet.new([g_v, k_v, a_v, b_v, rel_v, fa_v])))
    av_sq = MapSet.union(av2, MapSet.new([g_v, k_v, a_v, b_v, rel_v, fa_v, fb_v]))

    i_v = fresh("i", av_sq)
    j_v = fresh("j", MapSet.put(av_sq, i_v))
    r_v = fresh("r", MapSet.union(av_sq, MapSet.new([i_v, j_v])))
    s_v = fresh("s", MapSet.union(av_sq, MapSet.new([i_v, j_v, r_v])))
    m_v = fresh("m", MapSet.union(av_sq, MapSet.new([i_v, j_v, r_v, s_v])))
    t_v = fresh("t", MapSet.union(av_sq, MapSet.new([i_v, j_v, r_v, s_v, m_v])))
    w_v = fresh("w", MapSet.union(av_sq, MapSet.new([i_v, j_v, r_v, s_v, m_v, t_v])))
    u_v = fresh("u", MapSet.union(av_sq, MapSet.new([i_v, j_v, r_v, s_v, m_v, t_v, w_v])))
    z_v = fresh("z", MapSet.union(av_sq, MapSet.new([i_v, j_v, r_v, s_v, m_v, t_v, w_v, u_v])))

    g_ty = {:pi, :affine, q_app, "_", {:var, d_v}}
    rel_ab = apps(rel, [{:var, a_v}, {:var, b_v}])
    ga = {:app, {:var, g_v}, cls_of.({:var, a_v})}
    ka = {:app, {:var, k_v}, cls_of.({:var, a_v})}
    gb = {:app, {:var, g_v}, cls_of.({:var, b_v})}
    kb = {:app, {:var, k_v}, cls_of.({:var, b_v})}

    wrap_hcom = fn x_tm, y_tm, p_tm ->
      {:plam, j_v,
       {:hcom, :i1, :i0, "_", {:var, d_v}, {:var, j_v}, "_", x_tm, "_", y_tm, m_v,
        {:papp, p_tm, {:var, m_v}}}}
    end

    qeq_at = fn iv -> {:qeq, {:var, a_v}, {:var, b_v}, {:var, rel_v}, {:var, iv}} end

    fill1 =
      {:plam, j_v,
       {:hcom, :i0, :i1, "_", {:var, d_v}, {:var, j_v}, s_v, {:app, {:var, g_v}, qeq_at.(s_v)},
        s_v, {:app, {:var, k_v}, qeq_at.(s_v)}, m_v, {:papp, {:var, fa_v}, {:var, m_v}}}}

    resp_sq_name = "#{name}--respSquare"

    resp_sq_binders =
      erased_params ++
        [
          {:erased, d_v, :typ},
          {:affine, hp_v, hp_ty},
          {:affine, g_v, g_ty},
          {:affine, k_v, g_ty},
          {:affine, a_v, carrier},
          {:affine, b_v, carrier},
          {:affine, rel_v, rel_ab},
          {:affine, fa_v, path_ty({:var, d_v}, ga, ka)},
          {:affine, fb_v, path_ty({:var, d_v}, gb, kb)}
        ]

    resp_sq_ret =
      {:pathp, i_v,
       path_ty({:var, d_v}, {:app, {:var, g_v}, qeq_at.(i_v)}, {:app, {:var, k_v}, qeq_at.(i_v)}),
       wrap_hcom.(ga, ka, {:var, fa_v}), wrap_hcom.(gb, kb, {:var, fb_v})}

    resp_sq_body =
      {:plam, i_v,
       {:plam, j_v,
        {:hcom, :i1, :i0, "_", {:var, d_v}, {:var, j_v}, r_v,
         {:hcom, :i0, {:var, r_v}, "_", {:var, d_v}, {:var, i_v}, "_", ga, "_", gb, s_v,
          {:app, {:var, g_v}, qeq_at.(s_v)}}, r_v,
         {:hcom, :i0, {:var, r_v}, "_", {:var, d_v}, {:var, i_v}, "_", ka, "_", kb, s_v,
          {:app, {:var, k_v}, qeq_at.(s_v)}}, m_v,
         {:hcom, :i0, :i1, "_", {:var, d_v}, {:var, i_v}, "_", {:papp, {:var, fa_v}, {:var, m_v}},
          t_v,
          {:papp,
           {:papp,
            apps({:var, hp_v}, [
              gb,
              kb,
              fill1,
              {:plam, z_v, {:papp, {:var, fb_v}, {:var, z_v}}}
            ]), {:var, t_v}}, {:var, m_v}}, s_v,
          {:hcom, :i0, {:var, s_v}, "_", {:var, d_v}, {:var, m_v}, w_v,
           {:app, {:var, g_v}, qeq_at.(w_v)}, w_v, {:app, {:var, k_v}, qeq_at.(w_v)}, u_v,
           {:papp, {:var, fa_v}, {:var, u_v}}}}}}}

    resp_sq_def = %{
      name: resp_sq_name,
      mode: :evidence,
      export: false,
      quotient_generated: true,
      quotient_internal: true,
      type: pis(resp_sq_binders, resp_sq_ret),
      body: lams(resp_sq_binders, resp_sq_body),
      loc: loc,
      extent: extent
    }

    # Public Q-indPath
    f_v = fresh("f", av_sq)
    e_v = fresh("e", MapSet.put(av_sq, f_v))

    ind_path_binders =
      erased_params ++
        [
          {:erased, d_v, :typ},
          {:affine, hp_v, hp_ty},
          {:affine, g_v, g_ty},
          {:affine, k_v, g_ty},
          {:affine, f_v, {:pi, :affine, carrier, a_v, path_ty({:var, d_v}, ga, ka)}},
          {:affine, e_v, q_app}
        ]

    ind_path_def =
      %{
        name: "#{name}-indPath",
        mode: :evidence,
        quotient_generated: true,
        quotient_parent: name,
        type:
          pis(
            ind_path_binders,
            path_ty(
              {:var, d_v},
              {:app, {:var, g_v}, {:var, e_v}},
              {:app, {:var, k_v}, {:var, e_v}}
            )
          ),
        body:
          lams(
            ind_path_binders,
            {:qind, carrier, rel,
             {:lam, :affine, q_app, z_v,
              path_ty(
                {:var, d_v},
                {:app, {:var, g_v}, {:var, z_v}},
                {:app, {:var, k_v}, {:var, z_v}}
              )},
             {:lam, :affine, q_app, z_v,
              apps({:def, path_set_name}, [
                {:var, d_v},
                {:var, hp_v},
                {:app, {:var, g_v}, {:var, z_v}},
                {:app, {:var, k_v}, {:var, z_v}}
              ])},
             {:lam, :affine, carrier, a_v, wrap_hcom.(ga, ka, {:app, {:var, f_v}, {:var, a_v}})},
             lams(
               [
                 {:affine, a_v, carrier},
                 {:affine, b_v, carrier},
                 {:affine, rel_v, rel_ab}
               ],
               apps(
                 {:def, resp_sq_name},
                 param_vars ++
                   [
                     {:var, d_v},
                     {:var, hp_v},
                     {:var, g_v},
                     {:var, k_v},
                     {:var, a_v},
                     {:var, b_v},
                     {:var, rel_v},
                     {:app, {:var, f_v}, {:var, a_v}},
                     {:app, {:var, f_v}, {:var, b_v}}
                   ]
               )
             ), {:var, e_v}}
          ),
        loc: loc,
        extent: extent
      }
      |> maybe_internal(raw_helpers_internal?)

    [path_set_def, resp_sq_def, ind_path_def]
  end

  defp build_map_decls(
         name,
         erased_params,
         param_vars,
         carrier,
         rel,
         q_app,
         rec_name,
         cls_name,
         eq_name,
         isset_name,
         path_prop_name,
         loc,
         extent,
         avoid
       ) do
    # Q-map : unary endomap
    f_v = fresh("f", avoid)
    step_v = fresh("step", MapSet.put(avoid, f_v))
    a_v = fresh("a", MapSet.union(avoid, MapSet.new([f_v, step_v])))
    b_v = fresh("b", MapSet.union(avoid, MapSet.new([f_v, step_v, a_v])))
    r_v = fresh("rel", MapSet.union(avoid, MapSet.new([f_v, step_v, a_v, b_v])))
    e_v = fresh("e", MapSet.union(avoid, MapSet.new([f_v, step_v, a_v, b_v, r_v])))

    rel_ab = apps(rel, [{:var, a_v}, {:var, b_v}])
    fa = {:app, {:var, f_v}, {:var, a_v}}
    fb = {:app, {:var, f_v}, {:var, b_v}}

    step_ty =
      pis(
        [
          {:affine, a_v, carrier},
          {:affine, b_v, carrier},
          {:affine, r_v, rel_ab}
        ],
        apps(rel, [fa, fb])
      )

    map_name = "#{name}-map"

    map_binders =
      erased_params ++
        [
          {:affine, f_v, {:pi, :affine, carrier, "_", carrier}},
          {:affine, step_v, step_ty},
          {:affine, e_v, q_app}
        ]

    map_def = %{
      name: map_name,
      mode: :evidence,
      quotient_generated: true,
      quotient_parent: name,
      type: pis(map_binders, q_app),
      body:
        lams(
          map_binders,
          apps(
            {:def, rec_name},
            param_vars ++
              [
                q_app,
                apps({:def, isset_name}, param_vars),
                {:lam, :affine, carrier, a_v, apps({:def, cls_name}, param_vars ++ [fa])},
                lams(
                  [
                    {:affine, a_v, carrier},
                    {:affine, b_v, carrier},
                    {:affine, r_v, rel_ab}
                  ],
                  apps(
                    {:def, eq_name},
                    param_vars ++
                      [
                        fa,
                        fb,
                        apps({:var, step_v}, [{:var, a_v}, {:var, b_v}, {:var, r_v}])
                      ]
                  )
                ),
                {:var, e_v}
              ]
          )
        ),
      loc: loc,
      extent: extent
    }

    # Q-map2 : binary operation on Q
    av2 = MapSet.union(avoid, MapSet.new([f_v, step_v, a_v, b_v, r_v, e_v]))
    op_v = fresh("op", av2)
    stepl_v = fresh("stepL", MapSet.put(av2, op_v))
    stepr_v = fresh("stepR", MapSet.union(av2, MapSet.new([op_v, stepl_v])))
    a1_v = fresh("a1", MapSet.union(av2, MapSet.new([op_v, stepl_v, stepr_v])))
    a2_v = fresh("a2", MapSet.union(av2, MapSet.new([op_v, stepl_v, stepr_v, a1_v])))
    b1_v = fresh("b1", MapSet.union(av2, MapSet.new([op_v, stepl_v, stepr_v, a1_v, a2_v])))
    b2_v = fresh("b2", MapSet.union(av2, MapSet.new([op_v, stepl_v, stepr_v, a1_v, a2_v, b1_v])))

    ea_v =
      fresh("ea", MapSet.union(av2, MapSet.new([op_v, stepl_v, stepr_v, a1_v, a2_v, b1_v, b2_v])))

    eb_v =
      fresh(
        "eb",
        MapSet.union(av2, MapSet.new([op_v, stepl_v, stepr_v, a1_v, a2_v, b1_v, b2_v, ea_v]))
      )

    zb_v =
      fresh(
        "zb",
        MapSet.union(
          av2,
          MapSet.new([op_v, stepl_v, stepr_v, a1_v, a2_v, b1_v, b2_v, ea_v, eb_v])
        )
      )

    op_ty = {:pi, :affine, carrier, "_", {:pi, :affine, carrier, "_", carrier}}

    stepl_ty =
      pis(
        [
          {:affine, a1_v, carrier},
          {:affine, a2_v, carrier},
          {:affine, b_v, carrier},
          {:affine, r_v, apps(rel, [{:var, a1_v}, {:var, a2_v}])}
        ],
        apps(rel, [
          apps({:var, op_v}, [{:var, a1_v}, {:var, b_v}]),
          apps({:var, op_v}, [{:var, a2_v}, {:var, b_v}])
        ])
      )

    stepr_ty =
      pis(
        [
          {:affine, a_v, carrier},
          {:affine, b1_v, carrier},
          {:affine, b2_v, carrier},
          {:affine, r_v, apps(rel, [{:var, b1_v}, {:var, b2_v}])}
        ],
        apps(rel, [
          apps({:var, op_v}, [{:var, a_v}, {:var, b1_v}]),
          apps({:var, op_v}, [{:var, a_v}, {:var, b2_v}])
        ])
      )

    map2_binders =
      erased_params ++
        [
          {:affine, op_v, op_ty},
          {:affine, stepl_v, stepl_ty},
          {:affine, stepr_v, stepr_ty},
          {:affine, ea_v, q_app},
          {:affine, eb_v, q_app}
        ]

    map_for = fn a_arg, eb_arg ->
      apps(
        {:def, map_name},
        param_vars ++
          [
            {:app, {:var, op_v}, a_arg},
            {:app, {:var, stepr_v}, a_arg},
            eb_arg
          ]
      )
    end

    map2_def = %{
      name: "#{name}-map2",
      mode: :evidence,
      quotient_generated: true,
      quotient_parent: name,
      type: pis(map2_binders, q_app),
      body:
        lams(
          map2_binders,
          apps(
            {:def, rec_name},
            param_vars ++
              [
                q_app,
                apps({:def, isset_name}, param_vars),
                {:lam, :affine, carrier, a_v, map_for.({:var, a_v}, {:var, eb_v})},
                lams(
                  [
                    {:affine, a1_v, carrier},
                    {:affine, a2_v, carrier},
                    {:affine, r_v, apps(rel, [{:var, a1_v}, {:var, a2_v}])}
                  ],
                  apps(
                    {:def, "#{name}-indPath"},
                    param_vars ++
                      [
                        q_app,
                        apps({:def, path_prop_name}, param_vars),
                        {:lam, :affine, q_app, zb_v, map_for.({:var, a1_v}, {:var, zb_v})},
                        {:lam, :affine, q_app, zb_v, map_for.({:var, a2_v}, {:var, zb_v})},
                        {:lam, :affine, carrier, b_v,
                         apps(
                           {:def, eq_name},
                           param_vars ++
                             [
                               apps({:var, op_v}, [{:var, a1_v}, {:var, b_v}]),
                               apps({:var, op_v}, [{:var, a2_v}, {:var, b_v}]),
                               apps({:var, stepl_v}, [
                                 {:var, a1_v},
                                 {:var, a2_v},
                                 {:var, b_v},
                                 {:var, r_v}
                               ])
                             ]
                         )},
                        {:var, eb_v}
                      ]
                  )
                ),
                {:var, ea_v}
              ]
          )
        ),
      loc: loc,
      extent: extent
    }

    [map_def, map2_def]
  end

  # -- Form B classification and validation ----------------------------------

  defp check_unique_params(params, loc) do
    names = Enum.map(params, &elem(&1, 1))

    cond do
      "_" in names ->
        {:error, loc, "quotient parameter cannot be _"}

      dup = Enum.find(names, fn n -> Enum.count(names, &(&1 == n)) > 1 end) ->
        {:error, loc, "duplicate quotient parameter #{dup}"}

      true ->
        :ok
    end
  end

  defp check_algebraic_params(q_name, params, loc) do
    Enum.reduce_while(params, :ok, fn {q, x, ty}, :ok ->
      cond do
        x == q_name ->
          {:halt,
           {:error, loc,
            "quotient parameter #{x} cannot have the same name as quotient #{q_name}"}}

        ty != :typ ->
          {:halt, {:error, loc, "algebraic quotient parameter #{x} must have type Type"}}

        Muro.Grade.kernel_qty(q) == :reuse ->
          {:halt,
           {:error, loc,
            "algebraic quotient parameter #{x}: reusable grade on Type parameter is not supported (Type is not copyable)"}}

        match?({:grade, _, _}, q) and not unbounded_grade?(elem(q, 2)) ->
          {:grade, _c, t} = q

          {:halt,
           {:error, loc,
            "algebraic quotient parameter #{x}: bounded type grade #{Muro.Grade.show(t)} is not supported on algebraic quotient parameters"}}

        true ->
          {:cont, :ok}
      end
    end)
  end

  defp unbounded_grade?(:w), do: true
  defp unbounded_grade?({:iv, 0, :w}), do: true
  defp unbounded_grade?({:iv, :w, :w}), do: true
  defp unbounded_grade?(_), do: false

  defp linear_non_rec_qty?(q), do: Muro.Grade.kernel_qty(q) == :linear

  defp bounded_grade_pair?({:grade, c, t} = q) do
    Muro.Grade.kernel_qty(q) != :linear and not (unbounded_grade?(c) and unbounded_grade?(t))
  end

  defp bounded_grade_pair?(_), do: false

  defp non_rec_qty_desc(:linear, x), do: "linear (%1) binder #{x}"

  defp non_rec_qty_desc({:grade, c, t} = q, x) do
    if Muro.Grade.kernel_qty(q) == :linear do
      "linear grade on binder #{x}"
    else
      "bounded grade (#{Muro.Grade.show(c)}, #{Muro.Grade.show(t)}) on binder #{x}"
    end
  end

  # Reject a bounded grade pair on a non-recursive Form B constructor or equation
  # binder only when at least one generated declaration's use count falls outside it.
  defp check_non_rec_grades(name, params, clauses, point_ctors, checked_eqs, loc, extent) do
    ctor_graded =
      Enum.flat_map(point_ctors, fn pc ->
        pc.fields
        |> Enum.with_index()
        |> Enum.flat_map(fn
          {{q, fx, _ty, false}, f_idx} ->
            if bounded_grade_pair?(q),
              do: [{{pc.order, f_idx}, :ctor, pc.name, pc.loc, fx, q}],
              else: []

          _ ->
            []
        end)
      end)

    eq_graded =
      Enum.flat_map(checked_eqs, fn eq ->
        eq.binders
        |> Enum.with_index()
        |> Enum.flat_map(fn
          {{q, bx, _ty, false}, b_idx} ->
            if bounded_grade_pair?(q),
              do: [{{eq.order, b_idx}, :eq, eq.name, eq.loc, bx, q}],
              else: []

          _ ->
            []
        end)
      end)

    graded_binders = Enum.sort_by(ctor_graded ++ eq_graded, &elem(&1, 0))

    if graded_binders == [] do
      :ok
    else
      tagged_pcs =
        Enum.map(point_ctors, fn pc ->
          fields =
            pc.fields
            |> Enum.with_index()
            |> Enum.map(fn
              {{q, fx, ty, false} = field, f_idx} ->
                if bounded_grade_pair?(q),
                  do: {{:__qgrade__, {pc.order, f_idx}, q}, fx, ty, false},
                  else: field

              {field, _f_idx} ->
                field
            end)

          %{pc | fields: fields}
        end)

      tagged_eqs =
        Enum.map(checked_eqs, fn eq ->
          binders =
            eq.binders
            |> Enum.with_index()
            |> Enum.map(fn
              {{q, bx, ty, false} = binder, b_idx} ->
                if bounded_grade_pair?(q),
                  do: {{:__qgrade__, {eq.order, b_idx}, q}, bx, ty, false},
                  else: binder

              {binder, _b_idx} ->
                binder
            end)

          %{eq | binders: binders}
        end)

      tagged_decls =
        build_algebraic_decls(name, params, clauses, tagged_pcs, tagged_eqs, loc, extent)
        |> relax_other_grades()

      case tagged_decls_to_db(tagged_decls) do
        {:ok, db_decls} ->
          Enum.reduce_while(graded_binders, :ok, fn {tag_id, kind, cname, cloc, bname, q}, :ok ->
            if binder_grade_satisfied?(db_decls, tag_id) do
              {:cont, :ok}
            else
              msg =
                case kind do
                  :ctor ->
                    "quotient constructor #{cname}: #{non_rec_qty_desc(q, bname)} is not supported on quotient constructors (lifted constructors are evidence)"

                  :eq ->
                    "quotient equation #{cname}: #{non_rec_qty_desc(q, bname)} is not supported on quotient equations (lifted equations are evidence)"
                end

              {:halt, {:error, cloc, msg}}
            end
          end)

        :error ->
          :ok
      end
    end
  end

  defp relax_other_grades({:__qgrade__, _, _} = tagged), do: tagged
  defp relax_other_grades({:grade, _, _} = q), do: Muro.Grade.kernel_qty(q)

  defp relax_other_grades(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&relax_other_grades/1) |> List.to_tuple()
  end

  defp relax_other_grades(t) when is_list(t), do: Enum.map(t, &relax_other_grades/1)

  defp relax_other_grades(t) when is_map(t) do
    Map.new(t, fn {k, v} -> {k, relax_other_grades(v)} end)
  end

  defp relax_other_grades(t), do: t

  defp tagged_decls_to_db(decls) do
    scope = {:book, MapSet.new(), MapSet.new(), MapSet.new()}

    Enum.reduce_while(decls, {:ok, []}, fn d, {:ok, acc} ->
      res =
        if Map.get(d, :kind) == :data do
          Ast.data_to_db(d, scope)
        else
          Ast.def_to_db(d, scope)
        end

      case res do
        {:ok, db_d} -> {:cont, {:ok, [db_d | acc]}}
        {:error, _} -> {:halt, :error}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, Enum.reverse(rev)}
      :error -> :error
    end
  end

  defp binder_grade_satisfied?(db_decls, target_id) do
    Enum.all?(db_decls, fn d ->
      if Map.get(d, :kind) == :data do
        Enum.all?(d.ctors, fn c ->
          grade_result_ok?(Muro.Grade.closed(:spec, activate_tagged_grade(c.type, target_id)))
        end)
      else
        grade_result_ok?(
          Muro.Grade.check(
            d.mode,
            activate_tagged_grade(d.type, target_id),
            activate_tagged_grade(d.body, target_id)
          )
        )
      end
    end)
  end

  defp grade_result_ok?(:ok), do: true
  defp grade_result_ok?({:error, "a grade does not cover this term"}), do: true
  defp grade_result_ok?({:error, _}), do: false

  defp activate_tagged_grade({:__qgrade__, id, q}, target_id) do
    if id == target_id, do: q, else: Muro.Grade.kernel_qty(q)
  end

  defp activate_tagged_grade(t, target_id) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&activate_tagged_grade(&1, target_id)) |> List.to_tuple()
  end

  defp activate_tagged_grade(t, target_id) when is_list(t) do
    Enum.map(t, &activate_tagged_grade(&1, target_id))
  end

  defp activate_tagged_grade(t, target_id) when is_map(t) do
    Map.new(t, fn {k, v} -> {k, activate_tagged_grade(v, target_id)} end)
  end

  defp activate_tagged_grade(t, _target_id), do: t

  defp fixed_reserved_names(q_name) do
    MapSet.new([
      q_name,
      "#{q_name}-raw",
      "#{q_name}-rel",
      "#{q_name}-cls",
      "#{q_name}-eq",
      "#{q_name}-pathIsProp",
      "#{q_name}-isSet",
      "#{q_name}-rec",
      "#{q_name}-ind",
      "#{q_name}-indPath",
      "#{q_name}-elimPath",
      "#{q_name}--raw-rec",
      "#{q_name}--pathSet",
      "#{q_name}--respSquare",
      "#{q_name}--eval",
      "#{q_name}--resp",
      "#{q_name}--elimPath-raw"
    ])
  end

  defp check_clause_names(q_name, clauses) do
    reserved = fixed_reserved_names(q_name)
    internal_prefix = "#{q_name}--"

    Enum.reduce_while(clauses, {:ok, MapSet.new()}, fn c, {:ok, seen} ->
      cond do
        MapSet.member?(reserved, c.name) or String.starts_with?(c.name, internal_prefix) ->
          {:halt,
           {:error, c.loc,
            "quotient constructor #{c.name} collides with generated definition #{c.name}"}}

        MapSet.member?(seen, c.name) ->
          {:halt, {:error, c.loc, "duplicate quotient constructor #{c.name}"}}

        true ->
          {:cont, {:ok, MapSet.put(seen, c.name)}}
      end
    end)
    |> case do
      {:ok, _} -> :ok
      err -> err
    end
  end

  defp check_generated_collisions(q_name, point_ctors, checked_eqs, clauses) do
    fixed = fixed_reserved_names(q_name)
    internal_prefix = "#{q_name}--"

    stage_helpers =
      Enum.reduce(point_ctors, MapSet.new(), fn pc, acc ->
        acc =
          if pc.fields == [] or checked_eqs == [] do
            acc
          else
            MapSet.put(acc, "#{q_name}--raw-mk-#{pc.name}")
          end

        m = length(pc.rec_indices)

        if m == 0 do
          acc
        else
          acc =
            Enum.reduce(0..(m - 1), acc, fn s, a ->
              MapSet.put(a, "#{q_name}--lift-#{pc.name}-s#{s}")
            end)

          Enum.reduce(1..m, acc, fn s, a ->
            k_later = s - 1

            Enum.reduce(0..k_later, a, fn t, a2 ->
              MapSet.put(a2, "#{q_name}--liftresp-#{pc.name}-s#{s}-k#{t}")
            end)
          end)
        end
      end)
      |> then(fn acc ->
        Enum.reduce(checked_eqs, acc, fn eq, a ->
          r = Enum.count(eq.binders, fn {_, _, _, rec?} -> rec? end)

          if r == 0 do
            a
          else
            Enum.reduce(0..(r - 1), a, fn s, a2 ->
              MapSet.put(a2, "#{q_name}--eq-#{eq.name}-s#{s}")
            end)
          end
        end)
      end)

    raw_owners = Map.new(point_ctors, fn pc -> {pc.raw_name, pc} end)

    with :ok <-
           Enum.reduce_while(point_ctors, :ok, fn pc, :ok ->
             cond do
               MapSet.member?(fixed, pc.raw_name) or
                 String.starts_with?(pc.raw_name, internal_prefix) or
                   MapSet.member?(stage_helpers, pc.raw_name) ->
                 {:halt,
                  {:error, pc.loc,
                   "quotient constructor #{pc.name} generates raw constructor #{pc.raw_name} which collides with generated definition #{pc.raw_name}"}}

               true ->
                 {:cont, :ok}
             end
           end) do
      Enum.reduce_while(clauses, :ok, fn c, :ok ->
        cond do
          MapSet.member?(stage_helpers, c.name) ->
            {:halt,
             {:error, c.loc,
              "quotient constructor #{c.name} collides with generated definition #{c.name}"}}

          Map.has_key?(raw_owners, c.name) ->
            owner = Map.fetch!(raw_owners, c.name)

            {:halt,
             {:error, c.loc,
              "quotient constructor #{c.name} collides with generated raw constructor #{owner.raw_name} of #{owner.name}"}}

          true ->
            {:cont, :ok}
        end
      end)
    end
  end

  defp build_algebraic_avoid(name, params, clauses, point_ctors, checked_eqs) do
    base =
      Enum.reduce(params, MapSet.new([name]), fn {_q, x, ty}, acc ->
        acc |> MapSet.put(x) |> union_names(ty)
      end)

    base =
      Enum.reduce(clauses, base, fn c, acc ->
        acc |> MapSet.put(c.name) |> union_names(c.type)
      end)

    base =
      Enum.reduce(point_ctors, base, fn pc, acc ->
        Enum.reduce(pc.fields, acc, fn {_q, fx, ty, _rec?}, a ->
          a |> MapSet.put(fx) |> union_names(ty)
        end)
      end)

    Enum.reduce(checked_eqs, base, fn eq, acc ->
      Enum.reduce(eq.binders, acc, fn {_q, bx, ty, _rec?}, a ->
        a |> MapSet.put(bx) |> union_names(ty)
      end)
    end)
  end

  defp classify_clauses(q_name, params, clauses) do
    param_vars = Enum.map(params, fn {_q, x, _a} -> {:var, x} end)
    self_ty = apps({:var, q_name}, param_vars)
    printed_self = format_self(q_name, params)
    outer_protected = MapSet.new([q_name, "#{q_name}-raw" | Enum.map(params, &elem(&1, 1))])
    clause_names = MapSet.new(Enum.map(clauses, & &1.name))
    reserved = fixed_reserved_names(q_name)

    clauses
    |> Enum.with_index()
    |> Enum.reduce_while({:ok, [], []}, fn {clause, idx}, {:ok, pcs, eqs} ->
      {raw_binders, raw_target} = peel_pis(clause.type, [])

      prefix =
        case raw_target do
          {:idt, _, _, _} -> "v"
          {:pathp, _, _, _, _} -> "v"
          _ -> "x"
        end

      fresh_avoid =
        outer_protected
        |> MapSet.union(clause_names)
        |> MapSet.union(reserved)
        |> union_names(clause.type)

      {binders, target} =
        rename_telescope(raw_binders, raw_target, outer_protected, fresh_avoid, prefix)

      case classify_target(
             q_name,
             self_ty,
             printed_self,
             clause,
             binders,
             raw_binders,
             target,
             idx
           ) do
        {:point, pc} -> {:cont, {:ok, pcs ++ [pc], eqs}}
        {:eq, eq} -> {:cont, {:ok, pcs, eqs ++ [eq]}}
        {:error, _, _} = err -> {:halt, err}
      end
    end)
  end

  # Capture-avoiding sequential alpha-renaming of a Pi telescope `{binders, target}`.
  # Renames wildcards `_`, duplicate binders, and binders that shadow `outer_protected`
  # (`q_name`, `q_name-raw`, or quotient parameters), substituting each renamed binder
  # into every subsequent binder type and into `target`.
  defp rename_telescope(raw_binders, raw_target, outer_protected, fresh_avoid, prefix) do
    {rev_binders, _k, _seen, subst, _fa} =
      Enum.reduce(
        raw_binders,
        {[], 0, MapSet.new(), %{}, fresh_avoid},
        fn {q, x, ty}, {acc, k, seen, subst, fa} ->
          ty1 = if map_size(subst) == 0, do: ty, else: Ast.subst_named(ty, subst)

          need_rename? =
            x == "_" or MapSet.member?(seen, x) or MapSet.member?(outer_protected, x)

          {fx, fa1, subst1} =
            if need_rename? do
              base = if x == "_", do: "#{prefix}#{k}", else: x
              fx = fresh(base, fa)
              s1 = if x == "_", do: subst, else: Map.put(subst, x, {:var, fx})
              {fx, MapSet.put(fa, fx), s1}
            else
              {x, MapSet.put(fa, x), Map.delete(subst, x)}
            end

          {[{q, fx, ty1} | acc], k + 1, MapSet.put(seen, fx), subst1, fa1}
        end
      )

    target1 = if map_size(subst) == 0, do: raw_target, else: Ast.subst_named(raw_target, subst)
    {Enum.reverse(rev_binders), target1}
  end

  defp classify_target(
         q_name,
         self_ty,
         printed_self,
         clause,
         binders,
         orig_binders,
         target,
         idx
       ) do
    cond do
      target == self_ty ->
        validate_point_ctor(q_name, self_ty, printed_self, clause, binders, orig_binders, idx)

      match?({:idt, _, _, _}, target) ->
        {:idt, eq_ty, lhs, rhs} = target

        if eq_ty == self_ty do
          {:eq,
           %{
             name: clause.name,
             binders: binders,
             lhs: lhs,
             rhs: rhs,
             loc: clause.loc,
             extent: clause.extent,
             doc: Map.get(clause, :doc),
             order: idx
           }}
        else
          {:error, clause.loc,
           "quotient equation #{clause.name} must equate terms in #{printed_self}"}
        end

      match?({:pathp, _, _, _, _}, target) ->
        {:pathp, iv, eq_ty, lhs, rhs} = target

        cond do
          free_in?(iv, eq_ty) ->
            {:error, clause.loc,
             "quotient equation #{clause.name} target cannot depend on interval variable #{iv}"}

          eq_ty != self_ty ->
            {:error, clause.loc,
             "quotient equation #{clause.name} must equate terms in #{printed_self}"}

          true ->
            {:eq,
             %{
               name: clause.name,
               binders: binders,
               lhs: lhs,
               rhs: rhs,
               loc: clause.loc,
               extent: clause.extent,
               doc: Map.get(clause, :doc),
               order: idx
             }}
        end

      true ->
        {:error, clause.loc,
         "quotient constructor #{clause.name} must target #{printed_self} or an equation in #{printed_self}"}
    end
  end

  defp validate_point_ctor(q_name, self_ty, printed_self, clause, norm_binders, orig_binders, idx) do
    named_fields =
      Enum.map(norm_binders, fn {q, fx, ty} ->
        {q, fx, ty, ty == self_ty}
      end)

    bad_rec_qty =
      Enum.find(named_fields, fn {q, _x, _ty, rec?} ->
        rec? and q != :affine
      end)

    bad_non_rec_field =
      Enum.find(named_fields, fn {q, _x, _ty, rec?} ->
        not rec? and linear_non_rec_qty?(q)
      end)

    bad_field =
      Enum.find(named_fields, fn {_q, _x, ty, rec?} ->
        not rec? and free_in?(q_name, ty)
      end)

    # Ensure later fields do not depend on earlier recursive Q-fields (non-indexed algebraic constructors).
    dep_on_rec =
      Enum.reduce_while(named_fields, MapSet.new(), fn {_q, x, ty, rec?}, seen_rec ->
        if Enum.any?(seen_rec, &free_in?(&1, ty)) do
          {:halt, :dep}
        else
          {:cont, if(rec?, do: MapSet.put(seen_rec, x), else: seen_rec)}
        end
      end) == :dep

    cond do
      bad_rec_qty != nil ->
        {:error, clause.loc,
         "quotient constructor #{clause.name}: recursive #{q_name} fields must use an unmarked affine binder"}

      bad_non_rec_field != nil ->
        {q, fx, _ty, _rec?} = bad_non_rec_field

        {:error, clause.loc,
         "quotient constructor #{clause.name}: #{non_rec_qty_desc(q, fx)} is not supported on quotient constructors (lifted constructors are evidence)"}

      bad_field != nil ->
        {:error, clause.loc,
         "quotient constructor #{clause.name}: recursive occurrences of #{q_name} must be direct fields of type #{printed_self}"}

      dep_on_rec ->
        {:error, clause.loc,
         "quotient constructor #{clause.name}: field types cannot depend on recursive #{q_name} arguments"}

      true ->
        rec_indices =
          named_fields
          |> Enum.with_index()
          |> Enum.filter(fn {{_q, _x, _ty, rec?}, _i} -> rec? end)
          |> Enum.map(&elem(&1, 1))

        {:point,
         %{
           name: clause.name,
           raw_name: "#{clause.name}-raw",
           fields: named_fields,
           rec_indices: rec_indices,
           orig_binders: orig_binders,
           loc: clause.loc,
           extent: clause.extent,
           doc: Map.get(clause, :doc),
           order: idx
         }}
    end
  end

  defp translate_equations(q_name, params, point_map, eq_ctors) do
    param_vars = Enum.map(params, fn {_q, x, _a} -> {:var, x} end)
    self_ty = apps({:var, q_name}, param_vars)
    raw_app = apps({:def, "#{q_name}-raw"}, param_vars)
    printed_self = format_self(q_name, params)

    Enum.reduce_while(eq_ctors, {:ok, []}, fn eq, {:ok, acc} ->
      named_binders =
        Enum.map(eq.binders, fn {q, fx, ty} ->
          {q, fx, ty, ty == self_ty}
        end)

      bad_q_qty =
        Enum.find(named_binders, fn {q, _x, _ty, rec?} ->
          rec? and q != :affine
        end)

      bad_non_rec_binder =
        Enum.find(named_binders, fn {q, _x, _ty, rec?} ->
          not rec? and linear_non_rec_qty?(q)
        end)

      bad_binder =
        Enum.find(named_binders, fn {_q, _x, ty, rec?} ->
          not rec? and free_in?(q_name, ty)
        end)

      q_var_set =
        for {_q, x, _ty, true} <- named_binders, into: MapSet.new(), do: x

      dep_on_q =
        Enum.reduce_while(named_binders, MapSet.new(), fn {_q, x, ty, rec?}, seen_q ->
          if Enum.any?(seen_q, &free_in?(&1, ty)) do
            {:halt, :dep}
          else
            {:cont, if(rec?, do: MapSet.put(seen_q, x), else: seen_q)}
          end
        end) == :dep

      cond do
        bad_q_qty != nil ->
          {_, bx, _, _} = bad_q_qty

          {:halt,
           {:error, eq.loc,
            "quotient equation #{eq.name}: binder #{bx} of type #{printed_self} must use an unmarked affine binder"}}

        bad_non_rec_binder != nil ->
          {q, bx, _, _} = bad_non_rec_binder

          {:halt,
           {:error, eq.loc,
            "quotient equation #{eq.name}: #{non_rec_qty_desc(q, bx)} is not supported on quotient equations (lifted equations are evidence)"}}

        bad_binder != nil ->
          {_, bx, _, _} = bad_binder

          {:halt,
           {:error, eq.loc,
            "quotient equation #{eq.name}: binder #{bx} must have type #{printed_self} or not mention #{q_name}"}}

        dep_on_q ->
          {:halt,
           {:error, eq.loc,
            "quotient equation #{eq.name}: binder types cannot depend on #{q_name} variables"}}

        true ->
          ctx = %{
            q_name: q_name,
            eq_name: eq.name,
            loc: eq.loc,
            param_vars: param_vars,
            raw_app: raw_app,
            point_map: point_map,
            q_vars: q_var_set,
            all_binders: MapSet.new(Enum.map(named_binders, &elem(&1, 1)))
          }

          with {:ok, lhs_tr} <- translate_alg_term(eq.lhs, ctx),
               {:ok, rhs_tr} <- translate_alg_term(eq.rhs, ctx) do
            checked =
              Map.merge(eq, %{
                binders: named_binders,
                q_vars: q_var_set,
                lhs_tr: lhs_tr,
                rhs_tr: rhs_tr
              })

            {:cont, {:ok, acc ++ [checked]}}
          else
            {:error, _, _} = err -> {:halt, err}
          end
      end
    end)
  end

  # Translate an algebraic Q-valued endpoint `t` into:
  #   - `raw`: term of type `Q-raw params...` using raw data constructors (for `Q-rel` types)
  #   - `raw_ev`: term of type `Q-raw params...` using internal `evidence` wrappers (for `stage0` bodies)
  #   - `lifted`: term of type `Q params...` using top-level lifted constructors
  #   - `eval_fn`: `fn f_thunks_map -> term of type C`
  defp translate_alg_term(term, ctx) do
    {head, args} = peel_apps(term, [])

    case head do
      {:var, v} ->
        cond do
          MapSet.member?(ctx.q_vars, v) and args == [] ->
            {:ok,
             %{
               raw: {:var, v},
               raw_ev: {:var, v},
               lifted: {:var, v},
               eval_fn: fn _f_map -> {:var, v} end
             }}

          not MapSet.member?(ctx.all_binders, v) and Map.has_key?(ctx.point_map, v) ->
            pc = Map.fetch!(ctx.point_map, v)
            arity = length(pc.fields)

            # Accept either unparameterized local `cons x xs` inside `where`
            # or explicitly parameterized `cons B x xs` when params != [].
            local_args =
              cond do
                length(args) == arity ->
                  {:ok, args}

                ctx.param_vars != [] and length(args) == length(ctx.param_vars) + arity and
                    Enum.take(args, length(ctx.param_vars)) == ctx.param_vars ->
                  {:ok, Enum.drop(args, length(ctx.param_vars))}

                true ->
                  :error
              end

            case local_args do
              :error ->
                arg_word = if arity == 1, do: "argument", else: "arguments"

                {:error, ctx.loc,
                 "quotient equation #{ctx.eq_name}: constructor #{v} expects #{arity} #{arg_word}"}

              {:ok, c_args} ->
                translate_ctor_args(pc, c_args, ctx)
            end

          true ->
            {:error, ctx.loc,
             "quotient equation #{ctx.eq_name}: endpoints must be built from point constructors of #{ctx.q_name} and equation variables"}
        end

      _ ->
        {:error, ctx.loc,
         "quotient equation #{ctx.eq_name}: endpoints must be built from point constructors of #{ctx.q_name} and equation variables"}
    end
  end

  defp translate_ctor_args(pc, c_args, ctx) do
    Enum.zip(pc.fields, c_args)
    |> Enum.reduce_while({:ok, [], [], [], []}, fn {{_q, _fx, _fty, rec?}, arg},
                                                   {:ok, raws, raw_evs, lifteds, evals} ->
      if rec? do
        case translate_alg_term(arg, ctx) do
          {:ok, tr} ->
            {:cont,
             {:ok, raws ++ [tr.raw], raw_evs ++ [tr.raw_ev], lifteds ++ [tr.lifted],
              evals ++ [tr.eval_fn]}}

          err ->
            {:halt, err}
        end
      else
        if mentions_any_unshadowed?(arg, ctx) do
          {:halt,
           {:error, ctx.loc,
            "quotient equation #{ctx.eq_name}: non-recursive argument of #{pc.name} cannot mention #{ctx.q_name} constructors or variables"}}
        else
          {:cont,
           {:ok, raws ++ [arg], raw_evs ++ [arg], lifteds ++ [arg], evals ++ [fn _ -> arg end]}}
        end
      end
    end)
    |> case do
      {:ok, raws, raw_evs, lifteds, evals} ->
        raw_tm = {:ann, apps({:def, pc.raw_name}, raws), ctx.raw_app}

        raw_ev_tm =
          if pc.fields == [] do
            raw_tm
          else
            apps({:def, "#{ctx.q_name}--raw-mk-#{pc.name}"}, ctx.param_vars ++ raw_evs)
          end

        lifted_tm = apps({:def, pc.name}, ctx.param_vars ++ lifteds)

        eval_fn = fn f_map ->
          f_head = Map.fetch!(f_map, pc.name)
          apps(f_head, Enum.map(evals, & &1.(f_map)))
        end

        {:ok, %{raw: raw_tm, raw_ev: raw_ev_tm, lifted: lifted_tm, eval_fn: eval_fn}}

      err ->
        err
    end
  end

  defp build_raw_ev_ctors(q_name, erased_params, raw_app, point_ctors) do
    point_ctors
    |> Enum.reject(&(&1.fields == []))
    |> Enum.map(fn pc ->
      raw_binders =
        Enum.map(pc.fields, fn {q, fx, ty, rec?} ->
          {q, fx, if(rec?, do: raw_app, else: ty)}
        end)

      field_vars = Enum.map(pc.fields, fn {_, fx, _, _} -> {:var, fx} end)
      binders = erased_params ++ raw_binders

      %{
        name: "#{q_name}--raw-mk-#{pc.name}",
        mode: :evidence,
        export: false,
        quotient_generated: true,
        quotient_internal: true,
        type: pis(binders, raw_app),
        body: lams(binders, {:ann, apps({:def, pc.raw_name}, field_vars), raw_app}),
        loc: pc.loc,
        extent: pc.extent
      }
    end)
  end

  defp mentions_any_unshadowed?(term, ctx) do
    free = free_vars(term)
    point_names = MapSet.new(Map.keys(ctx.point_map))

    Enum.any?(free, fn v ->
      MapSet.member?(ctx.q_vars, v) or
        (not MapSet.member?(ctx.all_binders, v) and MapSet.member?(point_names, v)) or
        v == ctx.q_name
    end)
  end

  # -- Form B Raw Carrier & Impredicative One-Step Relation ------------------

  defp build_raw_data(raw_name, params, point_ctors, loc, extent, avoid) do
    {raw_params, param_subst} =
      Enum.map_reduce(params, %{}, fn {q, x, ty}, subst ->
        if x == raw_name do
          p = fresh("p", MapSet.put(avoid, raw_name))
          {{q, p, ty}, Map.put(subst, x, {:var, p})}
        else
          {{q, x, ty}, subst}
        end
      end)

    raw_param_vars = Enum.map(raw_params, fn {_q, x, _a} -> {:var, x} end)
    raw_app_var = apps({:var, raw_name}, raw_param_vars)

    ctors =
      Enum.map(point_ctors, fn pc ->
        raw_binders =
          Enum.map(pc.fields, fn {q, x, ty, rec?} ->
            ty1 =
              cond do
                rec? -> raw_app_var
                map_size(param_subst) == 0 -> ty
                true -> Ast.subst_named(ty, param_subst)
              end

            {q, x, ty1}
          end)

        %{name: pc.raw_name, type: pis(raw_binders, raw_app_var)}
      end)

    %{
      kind: :data,
      name: raw_name,
      params: raw_params,
      indices: [],
      ctors: ctors,
      loc: loc,
      extent: extent,
      quotient_raw: true,
      quotient_generated: true,
      quotient_internal: true
    }
  end

  # Clauses in Q-rel:
  #   1. One hypothesis `+eq_r` per declared equation (wrapped in `Unit -> ...` when 0 binders).
  #   2. One single-field congruence hypothesis `+cong_{c}_{idx}` per recursive field `idx` of `c`.
  defp rel_clause_specs(raw_app, point_ctors, checked_eqs, r_var, avoid) do
    eq_clauses =
      Enum.map(checked_eqs, fn eq ->
        raw_binders =
          Enum.map(eq.binders, fn {q, x, ty, rec?} ->
            {q, x, if(rec?, do: raw_app, else: ty)}
          end)

        goal = apps({:var, r_var}, [eq.lhs_tr.raw, eq.rhs_tr.raw])

        hyp_ty =
          if raw_binders == [] do
            {:pi, :affine, :unit, "_", goal}
          else
            pis(raw_binders, goal)
          end

        {:eq, eq.name, fresh("h_#{eq.name}", avoid), hyp_ty, raw_binders == []}
      end)

    cong_clauses =
      Enum.flat_map(point_ctors, fn pc ->
        Enum.map(pc.rec_indices, fn rec_idx ->
          av_f =
            Enum.reduce(pc.fields, MapSet.put(avoid, r_var), fn {_, fx, _, _}, acc ->
              MapSet.put(acc, fx)
            end)

          u_v = fresh("u", av_f)
          v_v = fresh("v", MapSet.put(av_f, u_v))
          step_v = fresh("step", MapSet.union(av_f, MapSet.new([u_v, v_v])))

          before_after_binders =
            pc.fields
            |> Enum.with_index()
            |> Enum.flat_map(fn {{q, fx, ty, rec?}, idx} ->
              if idx == rec_idx do
                [{:erased, u_v, raw_app}, {:erased, v_v, raw_app}]
              else
                [{q, fx, if(rec?, do: raw_app, else: ty)}]
              end
            end)

          lhs_args =
            pc.fields
            |> Enum.with_index()
            |> Enum.map(fn {{_q, fx, _ty, _rec?}, idx} ->
              if idx == rec_idx, do: {:var, u_v}, else: {:var, fx}
            end)

          rhs_args =
            pc.fields
            |> Enum.with_index()
            |> Enum.map(fn {{_q, fx, _ty, _rec?}, idx} ->
              if idx == rec_idx, do: {:var, v_v}, else: {:var, fx}
            end)

          lhs_raw = {:ann, apps({:def, pc.raw_name}, lhs_args), raw_app}
          rhs_raw = {:ann, apps({:def, pc.raw_name}, rhs_args), raw_app}

          hyp_ty =
            pis(
              before_after_binders ++
                [{:affine, step_v, apps({:var, r_var}, [{:var, u_v}, {:var, v_v}])}],
              apps({:var, r_var}, [lhs_raw, rhs_raw])
            )

          {:cong, {pc.name, rec_idx}, fresh("cong_#{pc.name}_#{rec_idx}", av_f), hyp_ty,
           {pc, rec_idx, u_v, v_v, step_v}}
        end)
      end)

    eq_clauses ++ cong_clauses
  end

  defp build_rel_def(rel_name, params, raw_app, point_ctors, checked_eqs, loc, extent, avoid) do
    u_top = fresh("lhs", avoid)
    v_top = fresh("rhs", MapSet.put(avoid, u_top))
    r_var = fresh("R", MapSet.union(avoid, MapSet.new([u_top, v_top])))
    av_rel = MapSet.union(avoid, MapSet.new([u_top, v_top, r_var]))

    r_kind = {:pi, :affine, raw_app, "_", {:pi, :affine, raw_app, "_", :typ}}
    clauses = rel_clause_specs(raw_app, point_ctors, checked_eqs, r_var, av_rel)

    hyp_binders =
      [{:erased, r_var, r_kind}] ++
        Enum.map(clauses, fn {_tag, _key, hname, hty, _meta} -> {:reuse, hname, hty} end)

    outer_binders =
      params ++ [{:affine, u_top, raw_app}, {:affine, v_top, raw_app}]

    %{
      name: rel_name,
      mode: :spec,
      quotient_generated: true,
      quotient_internal: true,
      type: pis(outer_binders, :typ),
      body:
        lams(
          outer_binders,
          pis(hyp_binders, apps({:var, r_var}, [{:var, u_top}, {:var, v_top}]))
        ),
      loc: loc,
      extent: extent
    }
  end

  # Build an inhabitant of `Q-rel params... lhs rhs` selecting a single clause `target_key`.
  defp build_rel_witness(raw_app, point_ctors, checked_eqs, target_tag, target_key, args, avoid) do
    r_var = fresh("R", avoid)
    av1 = MapSet.put(avoid, r_var)
    r_kind = {:pi, :affine, raw_app, "_", {:pi, :affine, raw_app, "_", :typ}}
    clauses = rel_clause_specs(raw_app, point_ctors, checked_eqs, r_var, av1)

    # Ensure all hypothesis binder names are mutually distinct.
    {distinct_clauses, _} =
      Enum.map_reduce(clauses, av1, fn {tag, key, hname, hty, meta}, used ->
        fh = fresh(hname, used)
        {{tag, key, fh, hty, meta}, MapSet.put(used, fh)}
      end)

    hyp_binders =
      [{:erased, r_var, r_kind}] ++
        Enum.map(distinct_clauses, fn {_tag, _key, fh, hty, _meta} -> {:reuse, fh, hty} end)

    {_, _, chosen_h, _, _} =
      Enum.find(distinct_clauses, fn {tag, key, _, _, _} ->
        tag == target_tag and key == target_key
      end)

    all_hyp_vars =
      [{:var, r_var} | Enum.map(distinct_clauses, fn {_, _, fh, _, _} -> {:var, fh} end)]

    resolved_args =
      Enum.map(args, fn
        {:inst_rel, rel_tm} -> apps(rel_tm, all_hyp_vars)
        other -> other
      end)

    lams(hyp_binders, apps({:var, chosen_h}, resolved_args))
  end

  # -- Form B Lifted Point Constructors (arbitrary recursive arity m >= 0) ---

  defp build_lifted_point_ctor(
         q_name,
         erased_params,
         param_vars,
         q_app,
         raw_app,
         rel_app,
         point_ctors,
         checked_eqs,
         pc,
         avoid
       ) do
    cls_name = "#{q_name}-cls"
    eq_name = "#{q_name}-eq"
    isset_name = "#{q_name}-isSet"
    path_prop_name = "#{q_name}-pathIsProp"
    raw_rec_name = "#{q_name}--raw-rec"
    ind_path_name = "#{q_name}-indPath"

    m = length(pc.rec_indices)

    cond do
      m == 0 ->
        field_binders = Enum.map(pc.fields, fn {q, x, ty, _} -> {q, x, ty} end)
        field_vars = Enum.map(pc.fields, fn {_, x, _, _} -> {:var, x} end)
        raw_tm = {:ann, apps({:def, pc.raw_name}, field_vars), raw_app}

        [
          %{
            name: pc.name,
            mode: :evidence,
            quotient_generated: true,
            quotient_ctor: true,
            type: pis(erased_params ++ field_binders, q_app),
            body:
              lams(
                erased_params ++ field_binders,
                apps({:def, cls_name}, param_vars ++ [raw_tm])
              ),
            loc: pc.loc,
            extent: pc.extent
          }
          |> maybe_put_doc(pc.doc)
        ]

      true ->
        # Inductive lifting across recursive positions from right to left:
        # stage 0 has all recursive fields at `Q-raw`;
        # stage `s` (1..m) lifts the (m - s)-th recursive field from `Q-raw` to `Q`.
        av_fields =
          Enum.reduce(pc.fields, avoid, fn {_, fx, _, _}, acc -> MapSet.put(acc, fx) end)

        stage_name = fn
          ^m -> pc.name
          s -> "#{q_name}--lift-#{pc.name}-s#{s}"
        end

        fields_for_stage = fn s ->
          # Last `s` recursive indices in `pc.rec_indices` are lifted (`q_app`);
          # earlier recursive indices are still `raw_app`.
          lifted_set =
            pc.rec_indices
            |> Enum.drop(m - s)
            |> MapSet.new()

          Enum.with_index(pc.fields)
          |> Enum.map(fn {{q, fx, ty, rec?}, idx} ->
            cond do
              not rec? -> {q, fx, ty}
              MapSet.member?(lifted_set, idx) -> {q, fx, q_app}
              true -> {q, fx, raw_app}
            end
          end)
        end

        stage0_binders = erased_params ++ fields_for_stage.(0)
        field_vars = Enum.map(pc.fields, fn {_, fx, _, _} -> {:var, fx} end)
        raw_tm0 = {:ann, apps({:def, pc.raw_name}, field_vars), raw_app}

        stage0_def = %{
          name: stage_name.(0),
          mode: :evidence,
          export: false,
          quotient_generated: true,
          quotient_internal: true,
          type: pis(stage0_binders, q_app),
          body: lams(stage0_binders, apps({:def, cls_name}, param_vars ++ [raw_tm0])),
          loc: pc.loc,
          extent: pc.extent
        }

        higher_decls =
          Enum.flat_map(1..m, fn s ->
            pivot_rec_pos = m - s
            pivot_field_idx = Enum.at(pc.rec_indices, pivot_rec_pos)
            later_rec_indices = Enum.drop(pc.rec_indices, pivot_rec_pos + 1)

            cur_fields = fields_for_stage.(s)
            {_, pivot_var, _} = Enum.at(cur_fields, pivot_field_idx)

            u_v = fresh("u", av_fields)
            v_v = fresh("v", MapSet.put(av_fields, u_v))
            r_v = fresh("rel", MapSet.union(av_fields, MapSet.new([u_v, v_v])))

            call_prev = fn repl_map ->
              args =
                Enum.map(pc.fields, fn {_, fx, _, _} ->
                  Map.get(repl_map, fx, {:var, fx})
                end)

              apps({:def, stage_name.(s - 1)}, param_vars ++ args)
            end

            # Build respect helper `resp_decls` proving:
            # `{stage_{s-1} ... u ... === stage_{s-1} ... v ... : (_ : I) -> Q}`
            # across `later_rec_indices` (0 `Q-indPath` steps when s == 1; s - 1 steps in general).
            {resp_name, resp_decls} =
              build_point_ctor_resp_chain(
                q_name,
                pc,
                s,
                pivot_field_idx,
                later_rec_indices,
                erased_params,
                param_vars,
                q_app,
                raw_app,
                rel_app,
                point_ctors,
                checked_eqs,
                cur_fields,
                u_v,
                v_v,
                r_v,
                cls_name,
                eq_name,
                path_prop_name,
                ind_path_name,
                call_prev,
                av_fields
              )

            non_pivot_args =
              cur_fields
              |> Enum.with_index()
              |> Enum.reject(fn {_, idx} -> idx == pivot_field_idx end)
              |> Enum.map(fn {{_, fx, _}, _} -> {:var, fx} end)

            stage_binders = erased_params ++ cur_fields
            is_final? = s == m

            stage_def =
              %{
                name: stage_name.(s),
                mode: :evidence,
                quotient_generated: true,
                type: pis(stage_binders, q_app),
                body:
                  lams(
                    stage_binders,
                    apps(
                      {:def, raw_rec_name},
                      param_vars ++
                        [
                          q_app,
                          apps({:def, isset_name}, param_vars),
                          {:lam, :affine, raw_app, u_v, call_prev.(%{pivot_var => {:var, u_v}})},
                          lams(
                            [
                              {:affine, u_v, raw_app},
                              {:affine, v_v, raw_app},
                              {:affine, r_v, apps(rel_app, [{:var, u_v}, {:var, v_v}])}
                            ],
                            apps(
                              {:def, resp_name},
                              param_vars ++
                                non_pivot_args ++
                                [{:var, u_v}, {:var, v_v}, {:var, r_v}]
                            )
                          ),
                          {:var, pivot_var}
                        ]
                    )
                  ),
                loc: pc.loc,
                extent: pc.extent
              }
              |> maybe_internal(not is_final?)
              |> then(fn d ->
                if is_final?,
                  do: d |> Map.put(:quotient_ctor, true) |> maybe_put_doc(pc.doc),
                  else: d
              end)

            resp_decls ++ [stage_def]
          end)

        [stage0_def | higher_decls]
    end
  end

  defp build_point_ctor_resp_chain(
         q_name,
         pc,
         s,
         pivot_field_idx,
         later_rec_indices,
         erased_params,
         param_vars,
         q_app,
         raw_app,
         rel_app,
         point_ctors,
         checked_eqs,
         cur_fields,
         u_v,
         v_v,
         r_v,
         cls_name,
         eq_name,
         path_prop_name,
         ind_path_name,
         call_prev,
         avoid
       ) do
    {_, pivot_var, _} = Enum.at(cur_fields, pivot_field_idx)
    k_later = length(later_rec_indices)

    resp_step_name = fn step ->
      "#{q_name}--liftresp-#{pc.name}-s#{s}-k#{step}"
    end

    # At step `t` (0..k_later), the last `t` of `later_rec_indices` have type `q_app`,
    # while the first `k_later - t` of `later_rec_indices` have type `raw_app` (wrapped in `Q-cls`).
    non_pivot_fields_at = fn t ->
      q_later_set =
        later_rec_indices
        |> Enum.drop(k_later - t)
        |> MapSet.new()

      later_all_set = MapSet.new(later_rec_indices)

      cur_fields
      |> Enum.with_index()
      |> Enum.reject(fn {_, idx} -> idx == pivot_field_idx end)
      |> Enum.map(fn {{q, fx, ty}, idx} ->
        cond do
          MapSet.member?(q_later_set, idx) -> {q, fx, q_app}
          MapSet.member?(later_all_set, idx) -> {q, fx, raw_app}
          true -> {q, fx, ty}
        end
      end)
    end

    endpoint_at = fn t, uv_term ->
      raw_later_set =
        later_rec_indices
        |> Enum.take(k_later - t)
        |> MapSet.new()

      repl =
        Enum.reduce(raw_later_set, %{pivot_var => uv_term}, fn idx, acc ->
          {_, fx, _} = Enum.at(cur_fields, idx)
          Map.put(acc, fx, apps({:def, cls_name}, param_vars ++ [{:var, fx}]))
        end)

      call_prev.(repl)
    end

    # Step 0: all `later_rec_indices` are `Q-raw`, so both endpoints reduce definitionally
    # to `Q-cls (pc-raw ... u ...)` and `Q-cls (pc-raw ... v ...)`!
    step0_non_pivot = non_pivot_fields_at.(0)

    step0_binders =
      erased_params ++
        step0_non_pivot ++
        [
          {:affine, u_v, raw_app},
          {:affine, v_v, raw_app},
          {:affine, r_v, apps(rel_app, [{:var, u_v}, {:var, v_v}])}
        ]

    lhs_raw_args =
      pc.fields
      |> Enum.with_index()
      |> Enum.map(fn {{_, fx, _, _}, idx} ->
        if idx == pivot_field_idx, do: {:var, u_v}, else: {:var, fx}
      end)

    rhs_raw_args =
      pc.fields
      |> Enum.with_index()
      |> Enum.map(fn {{_, fx, _, _}, idx} ->
        if idx == pivot_field_idx, do: {:var, v_v}, else: {:var, fx}
      end)

    cong_args =
      (pc.fields
       |> Enum.with_index()
       |> Enum.flat_map(fn {{_, fx, _, _}, idx} ->
         if idx == pivot_field_idx, do: [{:var, u_v}, {:var, v_v}], else: [{:var, fx}]
       end)) ++ [{:inst_rel, {:var, r_v}}]

    cong_witness =
      build_rel_witness(
        raw_app,
        point_ctors,
        checked_eqs,
        :cong,
        {pc.name, pivot_field_idx},
        cong_args,
        MapSet.union(avoid, MapSet.new([u_v, v_v, r_v]))
      )

    step0_def = %{
      name: resp_step_name.(0),
      mode: :evidence,
      export: false,
      quotient_generated: true,
      quotient_internal: true,
      type:
        pis(
          step0_binders,
          path_ty(q_app, endpoint_at.(0, {:var, u_v}), endpoint_at.(0, {:var, v_v}))
        ),
      body:
        lams(
          step0_binders,
          apps(
            {:def, eq_name},
            param_vars ++
              [
                {:ann, apps({:def, pc.raw_name}, lhs_raw_args), raw_app},
                {:ann, apps({:def, pc.raw_name}, rhs_raw_args), raw_app},
                cong_witness
              ]
          )
        ),
      loc: pc.loc,
      extent: pc.extent
    }

    higher_steps =
      if k_later == 0 do
        []
      else
        Enum.map(1..k_later, fn t ->
          target_later_idx = Enum.at(later_rec_indices, k_later - t)
          {_, target_var, _} = Enum.at(cur_fields, target_later_idx)

          raw_target_v =
            fresh("#{target_var}_raw", MapSet.union(avoid, MapSet.new([u_v, v_v, r_v])))

          non_pivot_t = non_pivot_fields_at.(t)

          binders_t =
            erased_params ++
              non_pivot_t ++
              [
                {:affine, u_v, raw_app},
                {:affine, v_v, raw_app},
                {:affine, r_v, apps(rel_app, [{:var, u_v}, {:var, v_v}])}
              ]

          prev_args =
            Enum.map(non_pivot_t, fn {_, fx, _} ->
              if fx == target_var, do: {:var, raw_target_v}, else: {:var, fx}
            end)

          %{
            name: resp_step_name.(t),
            mode: :evidence,
            export: false,
            quotient_generated: true,
            quotient_internal: true,
            type:
              pis(
                binders_t,
                path_ty(q_app, endpoint_at.(t, {:var, u_v}), endpoint_at.(t, {:var, v_v}))
              ),
            body:
              lams(
                binders_t,
                apps(
                  {:def, ind_path_name},
                  param_vars ++
                    [
                      q_app,
                      apps({:def, path_prop_name}, param_vars),
                      {:lam, :affine, q_app, target_var, endpoint_at.(t, {:var, u_v})},
                      {:lam, :affine, q_app, target_var, endpoint_at.(t, {:var, v_v})},
                      {:lam, :affine, raw_app, raw_target_v,
                       apps(
                         {:def, resp_step_name.(t - 1)},
                         param_vars ++ prev_args ++ [{:var, u_v}, {:var, v_v}, {:var, r_v}]
                       )},
                      {:var, target_var}
                    ]
                )
              ),
            loc: pc.loc,
            extent: pc.extent
          }
        end)
      end

    {resp_step_name.(k_later), [step0_def | higher_steps]}
  end

  # -- Form B Lifted Equation / Path Constructors ----------------------------

  defp build_lifted_eq_ctor(
         q_name,
         erased_params,
         param_vars,
         q_app,
         raw_app,
         point_ctors,
         checked_eqs,
         eq,
         avoid
       ) do
    cls_name = "#{q_name}-cls"
    eq_helper_name = "#{q_name}-eq"
    path_prop_name = "#{q_name}-pathIsProp"
    ind_path_name = "#{q_name}-indPath"

    q_binder_indices =
      eq.binders
      |> Enum.with_index()
      |> Enum.filter(fn {{_q, _x, _ty, rec?}, _i} -> rec? end)
      |> Enum.map(&elem(&1, 1))

    r = length(q_binder_indices)

    av_eq =
      Enum.reduce(eq.binders, avoid, fn {_, bx, _, _}, acc -> MapSet.put(acc, bx) end)

    eq_args =
      if eq.binders == [] do
        [:one]
      else
        Enum.map(eq.binders, fn {_, bx, _, _} -> {:var, bx} end)
      end

    rel_witness =
      build_rel_witness(
        raw_app,
        point_ctors,
        checked_eqs,
        :eq,
        eq.name,
        eq_args,
        av_eq
      )

    stage_name = fn
      ^r -> eq.name
      s -> "#{q_name}--eq-#{eq.name}-s#{s}"
    end

    binders_at = fn s ->
      lifted_set =
        q_binder_indices
        |> Enum.drop(r - s)
        |> MapSet.new()

      eq.binders
      |> Enum.with_index()
      |> Enum.map(fn {{q, bx, ty, rec?}, idx} ->
        cond do
          not rec? ->
            {q, bx, ty}

          MapSet.member?(lifted_set, idx) ->
            {q, bx, q_app}

          true ->
            {q, bx, raw_app}
        end
      end)
    end

    endpoints_at = fn s ->
      raw_set =
        q_binder_indices
        |> Enum.take(r - s)
        |> MapSet.new()

      subst =
        Enum.reduce(raw_set, %{}, fn idx, acc ->
          {_, bx, _, _} = Enum.at(eq.binders, idx)
          Map.put(acc, bx, apps({:def, cls_name}, param_vars ++ [{:var, bx}]))
        end)

      lhs_s =
        if map_size(subst) == 0,
          do: eq.lhs_tr.lifted,
          else: Ast.subst_named(eq.lhs_tr.lifted, subst)

      rhs_s =
        if map_size(subst) == 0,
          do: eq.rhs_tr.lifted,
          else: Ast.subst_named(eq.rhs_tr.lifted, subst)

      {lhs_s, rhs_s}
    end

    {lhs0, rhs0} = endpoints_at.(0)
    b0 = erased_params ++ binders_at.(0)

    stage0_def =
      %{
        name: stage_name.(0),
        mode: :evidence,
        quotient_generated: true,
        type: pis(b0, path_ty(q_app, lhs0, rhs0)),
        body:
          lams(
            b0,
            apps(
              {:def, eq_helper_name},
              param_vars ++ [eq.lhs_tr.raw_ev, eq.rhs_tr.raw_ev, rel_witness]
            )
          ),
        loc: eq.loc,
        extent: eq.extent
      }
      |> maybe_internal(r > 0)
      |> then(fn d ->
        if r == 0,
          do: d |> Map.put(:quotient_ctor, true) |> maybe_put_doc(eq.doc),
          else: d
      end)

    higher =
      if r == 0 do
        []
      else
        Enum.map(1..r, fn s ->
          target_idx = Enum.at(q_binder_indices, r - s)
          {_, target_var, _, _} = Enum.at(eq.binders, target_idx)
          raw_target_v = fresh("#{target_var}_raw", av_eq)

          bs = erased_params ++ binders_at.(s)
          {lhs_s, rhs_s} = endpoints_at.(s)
          is_final? = s == r

          prev_args =
            Enum.map(eq.binders, fn {_, bx, _, _} ->
              if bx == target_var, do: {:var, raw_target_v}, else: {:var, bx}
            end)

          %{
            name: stage_name.(s),
            mode: :evidence,
            quotient_generated: true,
            type: pis(bs, path_ty(q_app, lhs_s, rhs_s)),
            body:
              lams(
                bs,
                apps(
                  {:def, ind_path_name},
                  param_vars ++
                    [
                      q_app,
                      apps({:def, path_prop_name}, param_vars),
                      {:lam, :affine, q_app, target_var, lhs_s},
                      {:lam, :affine, q_app, target_var, rhs_s},
                      {:lam, :affine, raw_app, raw_target_v,
                       apps({:def, stage_name.(s - 1)}, param_vars ++ prev_args)},
                      {:var, target_var}
                    ]
                )
              ),
            loc: eq.loc,
            extent: eq.extent
          }
          |> maybe_internal(not is_final?)
          |> then(fn d ->
            if is_final?,
              do: d |> Map.put(:quotient_ctor, true) |> maybe_put_doc(eq.doc),
              else: d
          end)
        end)
      end

    [stage0_def | higher]
  end

  # -- Form B Algebraic Recursor (`Q-rec` with definitional `refl` beta) -----

  defp build_algebraic_rec(
         q_name,
         erased_params,
         param_vars,
         q_app,
         raw_app,
         rel_app,
         point_ctors,
         checked_eqs,
         loc,
         extent,
         avoid
       ) do
    c_v = fresh("C", avoid)
    av0 = MapSet.put(avoid, c_v)
    hc_v = fresh("hC", av0)

    # Algebra operation types on C for each point constructor.
    {f_specs, av1} =
      Enum.map_reduce(point_ctors, MapSet.put(av0, hc_v), fn pc, used ->
        f_v = fresh("c_#{pc.name}", used)
        f_th_v = fresh("th_#{pc.name}", MapSet.put(used, f_v))

        f_binders =
          Enum.map(pc.fields, fn {q, fx, ty, rec?} ->
            {q, fx, if(rec?, do: {:var, c_v}, else: ty)}
          end)

        f_ty = pis(f_binders, {:var, c_v})
        f_th_ty = {:pi, :affine, :unit, "_", f_ty}
        {{pc, f_v, f_ty, f_th_v, f_th_ty}, MapSet.union(used, MapSet.new([f_v, f_th_v]))}
      end)

    f_direct_map = Map.new(f_specs, fn {pc, f_v, _, _, _} -> {pc.name, {:var, f_v}} end)

    f_thunk_map =
      Map.new(f_specs, fn {pc, _, _, f_th_v, _} -> {pc.name, {:app, {:var, f_th_v}, :one}} end)

    # Algebra law types on C for each declared equation.
    {p_specs, av2} =
      Enum.map_reduce(checked_eqs, av1, fn eq, used ->
        p_v = fresh("resp_#{eq.name}", used)
        p_th_v = fresh("pth_#{eq.name}", MapSet.put(used, p_v))

        c_binders =
          Enum.map(eq.binders, fn {q, bx, ty, rec?} ->
            {q, bx, if(rec?, do: {:var, c_v}, else: ty)}
          end)

        p_direct_ty =
          pis(
            c_binders,
            path_ty(
              {:var, c_v},
              eq.lhs_tr.eval_fn.(f_direct_map),
              eq.rhs_tr.eval_fn.(f_direct_map)
            )
          )

        p_thunk_inner_ty =
          pis(
            c_binders,
            path_ty({:var, c_v}, eq.lhs_tr.eval_fn.(f_thunk_map), eq.rhs_tr.eval_fn.(f_thunk_map))
          )

        p_th_ty = {:pi, :affine, :unit, "_", p_thunk_inner_ty}
        {{eq, p_v, p_direct_ty, p_th_v, p_th_ty}, MapSet.union(used, MapSet.new([p_v, p_th_v]))}
      end)

    # 1. Internal structural evaluator `Q--eval` on `Q-raw`.
    eval_name = "#{q_name}--eval"
    u_eval_v = fresh("u", av2)

    f_thunk_binders =
      Enum.map(f_specs, fn {_, _, _, f_th_v, f_th_ty} -> {:reuse, f_th_v, f_th_ty} end)

    f_thunk_vars = Enum.map(f_specs, fn {_, _, _, f_th_v, _} -> {:var, f_th_v} end)

    eval_of = fn raw_tm ->
      apps({:def, eval_name}, param_vars ++ [{:var, c_v}] ++ f_thunk_vars ++ [raw_tm])
    end

    eval_branches =
      Enum.map(f_specs, fn {pc, _, _, f_th_v, _} ->
        branch_vars = Enum.map(pc.fields, &elem(&1, 1))

        branch_args =
          Enum.map(pc.fields, fn {_q, fx, _ty, rec?} ->
            if rec?, do: eval_of.({:var, fx}), else: {:var, fx}
          end)

        {pc.raw_name, branch_vars, apps({:app, {:var, f_th_v}, :one}, branch_args)}
      end)

    eval_binders =
      erased_params ++ [{:erased, c_v, :typ}] ++ f_thunk_binders ++ [{:affine, u_eval_v, raw_app}]

    eval_def = %{
      name: eval_name,
      mode: :evidence,
      export: false,
      quotient_generated: true,
      quotient_internal: true,
      type: pis(eval_binders, {:var, c_v}),
      body:
        lams(
          eval_binders,
          {:mdata, {:var, u_eval_v}, "_", {:var, c_v}, eval_branches}
        ),
      loc: loc,
      extent: extent
    }

    # 2. Internal relation respect helper `Q--resp`.
    resp_name = "#{q_name}--resp"
    av3 = MapSet.put(av2, u_eval_v)
    a_v = fresh("a", av3)
    b_v = fresh("b", MapSet.put(av3, a_v))
    rel_v = fresh("rel", MapSet.union(av3, MapSet.new([a_v, b_v])))
    av4 = MapSet.union(av3, MapSet.new([a_v, b_v, rel_v]))

    p_thunk_binders =
      Enum.map(p_specs, fn {_, _, _, p_th_v, p_th_ty} -> {:reuse, p_th_v, p_th_ty} end)

    motive_r =
      {:lam, :affine, raw_app, a_v,
       {:lam, :affine, raw_app, b_v,
        path_ty({:var, c_v}, eval_of.({:var, a_v}), eval_of.({:var, b_v}))}}

    eq_handlers =
      Enum.map(p_specs, fn {eq, _, _, p_th_v, _} ->
        if eq.binders == [] do
          {:lam, :affine, :unit, "_", {:app, {:var, p_th_v}, :one}}
        else
          raw_binders =
            Enum.map(eq.binders, fn {q, bx, ty, rec?} ->
              {q, bx, if(rec?, do: raw_app, else: ty)}
            end)

          c_args =
            Enum.map(eq.binders, fn {_q, bx, _ty, rec?} ->
              if rec?, do: eval_of.({:var, bx}), else: {:var, bx}
            end)

          lams(raw_binders, apps({:app, {:var, p_th_v}, :one}, c_args))
        end
      end)

    cong_handlers =
      Enum.flat_map(f_specs, fn {pc, _, _, f_th_v, _} ->
        Enum.map(pc.rec_indices, fn rec_idx ->
          av_c =
            Enum.reduce(pc.fields, av4, fn {_, fx, _, _}, acc -> MapSet.put(acc, fx) end)

          u_c = fresh("u", av_c)
          v_c = fresh("v", MapSet.put(av_c, u_c))
          ih_v = fresh("ih", MapSet.union(av_c, MapSet.new([u_c, v_c])))
          i_v = fresh("i", MapSet.union(av_c, MapSet.new([u_c, v_c, ih_v])))

          before_after =
            pc.fields
            |> Enum.with_index()
            |> Enum.flat_map(fn {{q, fx, ty, rec?}, idx} ->
              if idx == rec_idx do
                [{:erased, u_c, raw_app}, {:erased, v_c, raw_app}]
              else
                [{q, fx, if(rec?, do: raw_app, else: ty)}]
              end
            end)

          ih_ty = path_ty({:var, c_v}, eval_of.({:var, u_c}), eval_of.({:var, v_c}))

          call_args =
            pc.fields
            |> Enum.with_index()
            |> Enum.map(fn {{_q, fx, _ty, rec?}, idx} ->
              cond do
                idx == rec_idx -> {:papp, {:var, ih_v}, {:var, i_v}}
                rec? -> eval_of.({:var, fx})
                true -> {:var, fx}
              end
            end)

          lams(
            before_after ++ [{:affine, ih_v, ih_ty}],
            {:plam, i_v, apps({:app, {:var, f_th_v}, :one}, call_args)}
          )
        end)
      end)

    resp_binders =
      erased_params ++
        [{:erased, c_v, :typ}] ++
        f_thunk_binders ++
        p_thunk_binders ++
        [
          {:affine, a_v, raw_app},
          {:affine, b_v, raw_app},
          {:affine, rel_v, apps(rel_app, [{:var, a_v}, {:var, b_v}])}
        ]

    resp_def = %{
      name: resp_name,
      mode: :evidence,
      export: false,
      quotient_generated: true,
      quotient_internal: true,
      type: pis(resp_binders, path_ty({:var, c_v}, eval_of.({:var, a_v}), eval_of.({:var, b_v}))),
      body:
        lams(
          resp_binders,
          apps({:var, rel_v}, [motive_r | eq_handlers ++ cong_handlers])
        ),
      loc: loc,
      extent: extent
    }

    # 3. Public algebraic recursor `Q-rec`.
    z_v = fresh("z", av4)
    f_public_binders = Enum.map(f_specs, fn {_, f_v, f_ty, _, _} -> {:affine, f_v, f_ty} end)
    p_public_binders = Enum.map(p_specs, fn {_, p_v, p_ty, _, _} -> {:affine, p_v, p_ty} end)

    f_thunk_args =
      Enum.map(f_specs, fn {_, f_v, _, _, _} -> {:lam, :affine, :unit, "_", {:var, f_v}} end)

    p_thunk_args =
      Enum.map(p_specs, fn {_, p_v, _, _, _} -> {:lam, :affine, :unit, "_", {:var, p_v}} end)

    rec_binders =
      erased_params ++
        [{:erased, c_v, :typ}, {:affine, hc_v, is_set_ty({:var, c_v}, av0)}] ++
        f_public_binders ++
        p_public_binders ++
        [{:affine, z_v, q_app}]

    rec_def = %{
      name: "#{q_name}-rec",
      mode: :evidence,
      quotient_generated: true,
      quotient_parent: q_name,
      type: pis(rec_binders, {:var, c_v}),
      body:
        lams(
          rec_binders,
          apps(
            {:def, "#{q_name}--raw-rec"},
            param_vars ++
              [
                {:var, c_v},
                {:var, hc_v},
                {:lam, :affine, raw_app, u_eval_v,
                 apps(
                   {:def, eval_name},
                   param_vars ++ [{:var, c_v}] ++ f_thunk_args ++ [{:var, u_eval_v}]
                 )},
                lams(
                  [
                    {:affine, a_v, raw_app},
                    {:affine, b_v, raw_app},
                    {:affine, rel_v, apps(rel_app, [{:var, a_v}, {:var, b_v}])}
                  ],
                  apps(
                    {:def, resp_name},
                    param_vars ++
                      [{:var, c_v}] ++
                      f_thunk_args ++
                      p_thunk_args ++
                      [{:var, a_v}, {:var, b_v}, {:var, rel_v}]
                  )
                ),
                {:var, z_v}
              ]
          )
        ),
      loc: loc,
      extent: extent
    }

    [eval_def, resp_def, rec_def]
  end

  # -- Form B Algebraic Path Induction (`Q-elimPath`) ------------------------

  defp build_algebraic_elim_path(
         q_name,
         erased_params,
         param_vars,
         q_app,
         raw_app,
         point_ctors,
         loc,
         extent,
         avoid
       ) do
    cls_name = "#{q_name}-cls"
    ind_path_name = "#{q_name}-indPath"

    d_v = fresh("D", avoid)
    av0 = MapSet.put(avoid, d_v)
    hp_v = fresh("hp", av0)
    g_v = fresh("g", MapSet.put(av0, hp_v))
    k_v = fresh("k", MapSet.union(av0, MapSet.new([hp_v, g_v])))
    av1 = MapSet.union(av0, MapSet.new([hp_v, g_v, k_v]))

    g_ty = {:pi, :affine, q_app, "_", {:var, d_v}}
    hp_ty = has_prop_paths_ty({:var, d_v}, av0)

    goal_at = fn q_tm ->
      path_ty({:var, d_v}, {:app, {:var, g_v}, q_tm}, {:app, {:var, k_v}, q_tm})
    end

    {case_specs, av2} =
      Enum.map_reduce(point_ctors, av1, fn pc, used ->
        case_v = fresh("case_#{pc.name}", used)
        case_th_v = fresh("cth_#{pc.name}", MapSet.put(used, case_v))

        av_pc =
          Enum.reduce(pc.fields, MapSet.union(used, MapSet.new([case_v, case_th_v])), fn {_, fx,
                                                                                          _, _},
                                                                                         acc ->
            MapSet.put(acc, fx)
          end)

        field_binders =
          Enum.map(pc.fields, fn {q, fx, ty, rec?} ->
            {q, fx, if(rec?, do: q_app, else: ty)}
          end)

        {ih_binders, _} =
          Enum.map_reduce(pc.rec_indices, av_pc, fn idx, u_acc ->
            {_, fx, _, _} = Enum.at(pc.fields, idx)
            ih_v = fresh("ih_#{fx}", u_acc)
            {{:affine, ih_v, goal_at.({:var, fx})}, MapSet.put(u_acc, ih_v)}
          end)

        ctor_call =
          apps(
            {:def, pc.name},
            param_vars ++ Enum.map(pc.fields, fn {_, fx, _, _} -> {:var, fx} end)
          )

        case_ty = pis(field_binders ++ ih_binders, goal_at.(ctor_call))
        case_th_ty = {:pi, :affine, :unit, "_", case_ty}

        {{pc, case_v, case_ty, case_th_v, case_th_ty},
         MapSet.union(used, MapSet.new([case_v, case_th_v]))}
      end)

    raw_helper_name = "#{q_name}--elimPath-raw"
    u_v = fresh("u", av2)
    u_mot_v = fresh("u0", MapSet.put(av2, u_v))
    z_v = fresh("z", MapSet.union(av2, MapSet.new([u_v, u_mot_v])))

    case_th_binders =
      Enum.map(case_specs, fn {_, _, _, cth_v, cth_ty} -> {:reuse, cth_v, cth_ty} end)

    case_th_vars =
      Enum.map(case_specs, fn {_, _, _, cth_v, _} -> {:var, cth_v} end)

    raw_call = fn raw_tm ->
      apps(
        {:def, raw_helper_name},
        param_vars ++ [{:var, d_v}, {:var, g_v}, {:var, k_v}] ++ case_th_vars ++ [raw_tm]
      )
    end

    branches =
      Enum.map(case_specs, fn {pc, _, _, cth_v, _} ->
        branch_vars = Enum.map(pc.fields, &elem(&1, 1))

        field_args =
          Enum.map(pc.fields, fn {_q, fx, _ty, rec?} ->
            if rec?, do: apps({:def, cls_name}, param_vars ++ [{:var, fx}]), else: {:var, fx}
          end)

        ih_args =
          Enum.map(pc.rec_indices, fn idx ->
            {_, fx, _, _} = Enum.at(pc.fields, idx)
            raw_call.({:var, fx})
          end)

        {pc.raw_name, branch_vars, apps({:app, {:var, cth_v}, :one}, field_args ++ ih_args)}
      end)

    raw_binders =
      erased_params ++
        [
          {:erased, d_v, :typ},
          {:erased, g_v, g_ty},
          {:erased, k_v, g_ty}
        ] ++ case_th_binders ++ [{:affine, u_v, raw_app}]

    cls_of = fn raw_tm -> apps({:def, cls_name}, param_vars ++ [raw_tm]) end

    raw_def = %{
      name: raw_helper_name,
      mode: :evidence,
      export: false,
      quotient_generated: true,
      quotient_internal: true,
      type: pis(raw_binders, goal_at.(cls_of.({:var, u_v}))),
      body:
        lams(
          raw_binders,
          {:mdata, {:var, u_v}, u_mot_v, goal_at.(cls_of.({:var, u_mot_v})), branches}
        ),
      loc: loc,
      extent: extent
    }

    case_pub_binders =
      Enum.map(case_specs, fn {_, cv, cty, _, _} -> {:affine, cv, cty} end)

    case_th_args =
      Enum.map(case_specs, fn {_, cv, _, _, _} -> {:lam, :affine, :unit, "_", {:var, cv}} end)

    pub_binders =
      erased_params ++
        [
          {:erased, d_v, :typ},
          {:affine, hp_v, hp_ty},
          {:affine, g_v, g_ty},
          {:affine, k_v, g_ty}
        ] ++ case_pub_binders ++ [{:affine, z_v, q_app}]

    pub_def = %{
      name: "#{q_name}-elimPath",
      mode: :evidence,
      quotient_generated: true,
      quotient_parent: q_name,
      type: pis(pub_binders, goal_at.({:var, z_v})),
      body:
        lams(
          pub_binders,
          apps(
            {:def, ind_path_name},
            param_vars ++
              [
                {:var, d_v},
                {:var, hp_v},
                {:var, g_v},
                {:var, k_v},
                {:lam, :affine, raw_app, u_v,
                 apps(
                   {:def, raw_helper_name},
                   param_vars ++
                     [{:var, d_v}, {:var, g_v}, {:var, k_v}] ++
                     case_th_args ++ [{:var, u_v}]
                 )},
                {:var, z_v}
              ]
          )
        ),
      loc: loc,
      extent: extent
    }

    [raw_def, pub_def]
  end

  # -- Self-contained Cubical Type & Proof Builders --------------------------

  defp path_ty(ty, lhs, rhs), do: {:pathp, "_", ty, lhs, rhs}

  # Unfolded `isSet B` identical to `std:path.muro`:
  # `Pi (x y : B) -> Pi (p q : {x === y}) -> {(lam i -> p @ i) === (lam i -> q @ i)}`
  defp is_set_ty(b_ty, avoid) do
    x_v = fresh("x", avoid)
    y_v = fresh("y", MapSet.put(avoid, x_v))
    p_v = fresh("p", MapSet.union(avoid, MapSet.new([x_v, y_v])))
    q_v = fresh("q", MapSet.union(avoid, MapSet.new([x_v, y_v, p_v])))
    i_v = fresh("i", MapSet.union(avoid, MapSet.new([x_v, y_v, p_v, q_v])))

    xy = path_ty(b_ty, {:var, x_v}, {:var, y_v})
    eta_p = {:plam, i_v, {:papp, {:var, p_v}, {:var, i_v}}}
    eta_q = {:plam, i_v, {:papp, {:var, q_v}, {:var, i_v}}}

    pis(
      [
        {:affine, x_v, b_ty},
        {:affine, y_v, b_ty},
        {:affine, p_v, xy},
        {:affine, q_v, xy}
      ],
      path_ty(xy, eta_p, eta_q)
    )
  end

  # Unfolded `hasPropPaths D` identical to `std:path.muro`:
  # `Pi (-x -y : D) -> Pi (p q : {x === y}) -> {p === q}`
  defp has_prop_paths_ty(d_ty, avoid) do
    x_v = fresh("x", avoid)
    y_v = fresh("y", MapSet.put(avoid, x_v))
    p_v = fresh("p", MapSet.union(avoid, MapSet.new([x_v, y_v])))
    q_v = fresh("q", MapSet.union(avoid, MapSet.new([x_v, y_v, p_v])))

    xy = path_ty(d_ty, {:var, x_v}, {:var, y_v})

    pis(
      [
        {:erased, x_v, d_ty},
        {:erased, y_v, d_ty},
        {:affine, p_v, xy},
        {:affine, q_v, xy}
      ],
      path_ty(xy, {:var, p_v}, {:var, q_v})
    )
  end

  # Kraus-Hedberg `propIsSet` body from `std:path.muro`, parameterized by `h_call.(u, v)`.
  defp prop_is_set_term(a_ty, h_call, a_tm, b_tm, p_tm, q_tm, avoid) do
    t_v = fresh("t", avoid)
    s_v = fresh("s", MapSet.put(avoid, t_v))
    m_v = fresh("m", MapSet.union(avoid, MapSet.new([t_v, s_v])))
    k_v = fresh("k", MapSet.union(avoid, MapSet.new([t_v, s_v, m_v])))
    z_v = fresh("z", MapSet.union(avoid, MapSet.new([t_v, s_v, m_v, k_v])))
    x_v = fresh("x", MapSet.union(avoid, MapSet.new([t_v, s_v, m_v, k_v, z_v])))

    path_ab = path_ty(a_ty, a_tm, b_tm)
    p0 = {:papp, p_tm, :i0}
    q0 = {:papp, q_tm, :i0}

    cap_from = fn iv_tm, base_tm, end_tm ->
      {:hcom, :i0, :i1, "_", a_ty, iv_tm, "_", a_tm, z_v,
       {:papp, h_call.(base_tm, end_tm), {:var, z_v}}, z_v,
       {:papp, h_call.(a_tm, base_tm), {:var, z_v}}}
    end

    {:plam, t_v,
     {:hcom, :i0, :i1, "_", path_ab, {:var, t_v}, s_v,
      {:plam, m_v,
       {:hcom, {:var, s_v}, :i1, "_", a_ty, {:var, m_v}, k_v, cap_from.({:var, k_v}, p0, a_tm),
        k_v, cap_from.({:var, k_v}, q0, b_tm), x_v,
        cap_from.({:var, s_v}, q0, {:papp, p_tm, {:var, x_v}})}}, s_v,
      {:plam, m_v,
       {:hcom, {:var, s_v}, :i1, "_", a_ty, {:var, m_v}, k_v, cap_from.({:var, k_v}, q0, a_tm),
        k_v, cap_from.({:var, k_v}, p0, b_tm), x_v,
        cap_from.({:var, s_v}, p0, {:papp, q_tm, {:var, x_v}})}}, "_",
      {:plam, m_v,
       {:hcom, :i0, :i1, "_", a_ty, {:var, m_v}, k_v, cap_from.({:var, k_v}, p0, a_tm), k_v,
        cap_from.({:var, k_v}, q0, b_tm), "_", a_tm}}}}
  end

  # -- AST & Hygiene Utilities -----------------------------------------------

  defp pis(binders, body) do
    List.foldr(binders, body, fn {q, x, a}, acc -> {:pi, q, a, x, acc} end)
  end

  defp lams(binders, body) do
    List.foldr(binders, body, fn {q, x, a}, acc -> {:lam, q, a, x, acc} end)
  end

  defp apps(head, args) do
    Enum.reduce(args, head, fn arg, acc -> {:app, acc, arg} end)
  end

  defp peel_pis({:pi, q, a, x, b}, acc), do: peel_pis(b, [{q, x, a} | acc])
  defp peel_pis(target, acc), do: {Enum.reverse(acc), target}

  defp peel_apps({:app, f, a}, acc), do: peel_apps(f, [a | acc])
  defp peel_apps(head, acc), do: {head, acc}

  defp format_self(name, []), do: name

  defp format_self(name, params) do
    Enum.join([name | Enum.map(params, &elem(&1, 1))], " ")
  end

  defp maybe_internal(decl, true),
    do: decl |> Map.put(:export, false) |> Map.put(:quotient_internal, true)

  defp maybe_internal(decl, false), do: decl

  defp maybe_put_doc(decl, doc) when is_binary(doc), do: Map.put(decl, :doc, doc)
  defp maybe_put_doc(decl, _), do: decl

  defp fresh(base, avoid) do
    if MapSet.member?(avoid, base) do
      fresh_loop(base, 0, avoid)
    else
      base
    end
  end

  defp fresh_loop(base, n, avoid) do
    cand = "#{base}#{n}"
    if MapSet.member?(avoid, cand), do: fresh_loop(base, n + 1, avoid), else: cand
  end

  defp union_names(set, term) do
    MapSet.union(set, all_names(term, MapSet.new()))
  end

  defp all_names({:var, x}, acc), do: MapSet.put(acc, x)
  defp all_names({:def, x}, acc), do: MapSet.put(acc, x)

  defp all_names({tag, _q, a, x, b}, acc) when tag in [:pi, :lam] do
    acc = MapSet.put(acc, x)
    acc = all_names(a, acc)
    all_names(b, acc)
  end

  defp all_names({:pathp, i, a, x, y}, acc) do
    acc = MapSet.put(acc, i)
    acc = all_names(a, acc)
    acc = all_names(x, acc)
    all_names(y, acc)
  end

  defp all_names({:plam, i, t}, acc), do: all_names(t, MapSet.put(acc, i))

  defp all_names({:coe, r, s, i, a, e}, acc) do
    acc = MapSet.put(acc, i)
    acc = all_names(r, acc)
    acc = all_names(s, acc)
    acc = all_names(a, acc)
    all_names(e, acc)
  end

  defp all_names({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, acc) do
    acc = MapSet.union(acc, MapSet.new([j, k0, k1, jc]))
    acc = all_names(r, acc)
    acc = all_names(s, acc)
    acc = all_names(a, acc)
    acc = all_names(x, acc)
    acc = all_names(u0, acc)
    acc = all_names(u1, acc)
    all_names(c, acc)
  end

  defp all_names({:mnat, e, x, p, z, y, s}, acc) do
    acc = MapSet.union(acc, MapSet.new([x, y]))
    acc = all_names(e, acc)
    acc = all_names(p, acc)
    acc = all_names(z, acc)
    all_names(s, acc)
  end

  defp all_names({tag, e, x, p, bs}, acc) when tag in [:mdata, :mwbool, :mopt] do
    acc = MapSet.put(acc, x)
    acc = all_names(e, acc)
    acc = all_names(p, acc)

    Enum.reduce(bs, acc, fn {_cn, vars, body}, a ->
      a = if is_list(vars), do: MapSet.union(a, MapSet.new(vars)), else: a
      all_names(body, a)
    end)
  end

  defp all_names({:matom, e, x, p, bs}, acc) do
    acc = MapSet.put(acc, x)
    acc = all_names(e, acc)
    acc = all_names(p, acc)
    Enum.reduce(bs, acc, fn {_an, body}, a -> all_names(body, a) end)
  end

  defp all_names({:munit, e, x, p, u}, acc) do
    acc = MapSet.put(acc, x)
    acc = all_names(e, acc)
    acc = all_names(p, acc)
    all_names(u, acc)
  end

  defp all_names({:memp, e, x, p}, acc) do
    acc = MapSet.put(acc, x)
    acc = all_names(e, acc)
    all_names(p, acc)
  end

  defp all_names({:letp, e, a, b, body}, acc) do
    acc = MapSet.union(acc, MapSet.new([a, b]))
    acc = all_names(e, acc)
    all_names(body, acc)
  end

  defp all_names({:rwt, eq, x, p, body}, acc) do
    acc = MapSet.put(acc, x)
    acc = all_names(eq, acc)
    acc = all_names(p, acc)
    all_names(body, acc)
  end

  defp all_names({:nu, x, body}, acc), do: all_names(body, MapSet.put(acc, x))

  defp all_names(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &all_names(&1, &2))
  end

  defp all_names(t, acc) when is_list(t) do
    Enum.reduce(t, acc, &all_names(&1, &2))
  end

  defp all_names(_, acc), do: acc

  defp free_in?(target, term), do: MapSet.member?(free_vars(term), target)

  defp free_vars(term), do: free_vars(term, MapSet.new(), MapSet.new())

  defp free_vars({:var, x}, bound, acc) do
    if MapSet.member?(bound, x), do: acc, else: MapSet.put(acc, x)
  end

  defp free_vars({tag, _q, a, x, b}, bound, acc) when tag in [:pi, :lam] do
    acc = free_vars(a, bound, acc)
    free_vars(b, MapSet.put(bound, x), acc)
  end

  defp free_vars({:pathp, i, a, x, y}, bound, acc) do
    acc = free_vars(a, MapSet.put(bound, i), acc)
    acc = free_vars(x, bound, acc)
    free_vars(y, bound, acc)
  end

  defp free_vars({:plam, i, t}, bound, acc), do: free_vars(t, MapSet.put(bound, i), acc)

  defp free_vars({:coe, r, s, i, a, e}, bound, acc) do
    acc = free_vars(r, bound, acc)
    acc = free_vars(s, bound, acc)
    acc = free_vars(a, MapSet.put(bound, i), acc)
    free_vars(e, bound, acc)
  end

  defp free_vars({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, bound, acc) do
    acc = free_vars(r, bound, acc)
    acc = free_vars(s, bound, acc)
    acc = free_vars(a, MapSet.put(bound, j), acc)
    acc = free_vars(x, bound, acc)
    acc = free_vars(u0, MapSet.put(bound, k0), acc)
    acc = free_vars(u1, MapSet.put(bound, k1), acc)
    free_vars(c, MapSet.put(bound, jc), acc)
  end

  defp free_vars({:mnat, e, x, p, z, y, s}, bound, acc) do
    acc = free_vars(e, bound, acc)
    acc = free_vars(p, MapSet.put(bound, x), acc)
    acc = free_vars(z, bound, acc)
    free_vars(s, MapSet.put(bound, y), acc)
  end

  defp free_vars({tag, e, x, p, bs}, bound, acc) when tag in [:mdata, :mwbool, :mopt] do
    acc = free_vars(e, bound, acc)
    acc = free_vars(p, MapSet.put(bound, x), acc)

    Enum.reduce(bs, acc, fn {_cn, vars, body}, a ->
      free_vars(body, MapSet.union(bound, MapSet.new(vars)), a)
    end)
  end

  defp free_vars({:matom, e, x, p, bs}, bound, acc) do
    acc = free_vars(e, bound, acc)
    acc = free_vars(p, MapSet.put(bound, x), acc)
    Enum.reduce(bs, acc, fn {_an, body}, a -> free_vars(body, bound, a) end)
  end

  defp free_vars({:munit, e, x, p, u}, bound, acc) do
    acc = free_vars(e, bound, acc)
    acc = free_vars(p, MapSet.put(bound, x), acc)
    free_vars(u, bound, acc)
  end

  defp free_vars({:memp, e, x, p}, bound, acc) do
    acc = free_vars(e, bound, acc)
    free_vars(p, MapSet.put(bound, x), acc)
  end

  defp free_vars({:letp, e, a, b, body}, bound, acc) do
    acc = free_vars(e, bound, acc)
    free_vars(body, MapSet.union(bound, MapSet.new([a, b])), acc)
  end

  defp free_vars({:rwt, eq, x, p, body}, bound, acc) do
    acc = free_vars(eq, bound, acc)
    acc = free_vars(p, MapSet.put(bound, x), acc)
    free_vars(body, bound, acc)
  end

  defp free_vars({:nu, x, body}, bound, acc), do: free_vars(body, MapSet.put(bound, x), acc)

  defp free_vars(t, bound, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &free_vars(&1, bound, &2))
  end

  defp free_vars(t, bound, acc) when is_list(t) do
    Enum.reduce(t, acc, &free_vars(&1, bound, &2))
  end

  defp free_vars(_, _bound, acc), do: acc
end
