defmodule Muro.Synth.Numeric.Features do
  @moduledoc false

  # Generic numeric Feature Template Language (FTL), following the
  # CSH-RL (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)
  # continuous feature template language (axis comparisons,
  # small-integer linear combinations over state coordinates, and
  # periodic square-wave phase oscillator predicates):
  # https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1
  #
  # Every linear comparison over biased Nat coordinates u_i = v_i + bias:
  #   sum_i w_i * (u_i - bias) < threshold
  # is normalized into an unsigned Nat inequality without subtraction:
  #   sum_i ps_i * u_i + cl < sum_i ns_i * u_i + cr
  # where ps_i = max(w_i, 0), ns_i = max(-w_i, 0), and min(cl, cr) = 0.
  #
  # Every periodic oscillator predicate over controller phase phi in 0..P-1:
  #   ((phi + offset) mod period) < width
  # is a domain-independent square-wave basis feature on Z / P Z.

  @type linear_t :: %{
          weights: [integer()],
          threshold: integer(),
          kind: :axis | :diag | :linear,
          ps: [non_neg_integer()],
          ns: [non_neg_integer()],
          cl: non_neg_integer(),
          cr: non_neg_integer()
        }

  @type osc_t :: %{
          kind: :osc,
          offset: non_neg_integer(),
          width: pos_integer(),
          period: pos_integer()
        }

  @type t :: linear_t() | osc_t()

  @doc """
  Construct a normalized linear feature `sum_i weights_i * (u_i - bias) < threshold`.
  """
  @spec linear([integer()], integer(), non_neg_integer(), :axis | :diag | :linear) :: linear_t()
  def linear(weights, threshold, bias, kind \\ :linear)
      when is_list(weights) and is_integer(threshold) and is_integer(bias) and bias >= 0 do
    ps = Enum.map(weights, &max(&1, 0))
    ns = Enum.map(weights, &max(-&1, 0))

    raw_cl = Enum.sum(ns) * bias + max(-threshold, 0)
    raw_cr = Enum.sum(ps) * bias + max(threshold, 0)
    cancel = min(raw_cl, raw_cr)

    %{
      weights: weights,
      threshold: threshold,
      kind: kind,
      ps: ps,
      ns: ns,
      cl: raw_cl - cancel,
      cr: raw_cr - cancel
    }
  end

  @doc """
  Construct a periodic square-wave oscillator feature `((phi + offset) mod period) < width`.
  """
  @spec osc(non_neg_integer(), pos_integer(), pos_integer()) :: osc_t()
  def osc(offset, width, period)
      when is_integer(period) and period >= 2 and is_integer(offset) and offset >= 0 and
             is_integer(width) and width >= 1 and width < period do
    %{
      kind: :osc,
      offset: rem(offset, period),
      width: width,
      period: period
    }
  end

  @doc """
  Generate generic periodic square-wave oscillator features for a period `P >= 2`.

  Ordered from symmetric half-duty square waves (for all phase offsets `0..P-1`)
  to quarter-duty and three-quarter-duty waves when `P` is divisible by 4.
  """
  @spec generate_osc(pos_integer(), keyword()) :: [osc_t()]
  def generate_osc(period, opts \\ []) when is_integer(period) and period >= 2 do
    include_non_half = Keyword.get(opts, :include_non_half, false)
    half = div(period, 2)

    widths =
      cond do
        not include_non_half ->
          [half]

        period >= 4 and rem(period, 4) == 0 ->
          q = div(period, 4)
          Enum.uniq([half, q, period - q])

        period >= 3 ->
          Enum.uniq([half, 1, period - 1])

        true ->
          [half]
      end

    for w <- widths, off <- 0..(period - 1) do
      osc(off, w, period)
    end
    |> Enum.uniq_by(&canonical_key/1)
  end

  @doc """
  Generate generic FTL features for `num_dims` dimensions with offset `bias`.

  Options:
    * `:max_coeff` - maximum small integer coefficient for diagonal templates (default: 4)
    * `:cex_coords` - concrete counterexample coordinate vectors used to derive
      adaptive non-zero thresholds (default: `[]`)
    * `:include_multi` - include 3+ term small-integer linear combinations when
      `num_dims >= 3` (default: `false`)
  """
  @spec generate(pos_integer(), non_neg_integer(), keyword()) :: [linear_t()]
  def generate(num_dims, bias, opts \\ []) when is_integer(num_dims) and num_dims >= 1 do
    max_coeff = Keyword.get(opts, :max_coeff, 4)
    cex_coords = Keyword.get(opts, :cex_coords, [])
    include_multi = Keyword.get(opts, :include_multi, false)

    axis_zero =
      for d <- 0..(num_dims - 1), sign <- [1, -1] do
        weights = unit_vec(num_dims, d, sign)
        linear(weights, 0, bias, :axis)
      end

    diags =
      if num_dims >= 2 and max_coeff >= 1 do
        for c <- 1..max_coeff,
            i <- 0..(num_dims - 2),
            j <- (i + 1)..(num_dims - 1),
            {wi, wj} <- diag_pairs(c) do
          weights = two_vec(num_dims, i, wi, j, wj)
          linear(weights, 0, bias, :diag)
        end
      else
        []
      end

    adaptive = adaptive_thresholds(num_dims, bias, cex_coords, min(max_coeff, 2))

    multi =
      if include_multi and num_dims >= 3 do
        multi_term_features(num_dims, bias)
      else
        []
      end

    (axis_zero ++ diags ++ adaptive ++ multi)
    |> Enum.uniq_by(&canonical_key/1)
  end

  defp diag_pairs(1) do
    [{1, 1}, {1, -1}, {-1, 1}, {-1, -1}]
  end

  defp diag_pairs(c) when c >= 2 do
    [
      {c, 1},
      {c, -1},
      {-c, 1},
      {-c, -1},
      {1, c},
      {1, -c},
      {-1, c},
      {-1, -c}
    ]
  end

  defp adaptive_thresholds(_num_dims, _bias, [], _max_c), do: []

  defp adaptive_thresholds(num_dims, bias, cex_coords, max_c) do
    axis_feats =
      for d <- 0..(num_dims - 1),
          t <- distinct_signed_vals(cex_coords, d, bias, 4),
          t != 0,
          sign <- [1, -1] do
        linear(unit_vec(num_dims, d, sign), sign * t, bias, :axis)
      end

    diag_feats =
      if num_dims >= 2 and max_c >= 1 do
        for c <- 1..max_c,
            i <- 0..(num_dims - 2),
            j <- (i + 1)..(num_dims - 1),
            {wi, wj} <- diag_pairs(c),
            t <- distinct_lin_vals(cex_coords, i, wi, j, wj, bias, 2),
            t != 0 do
          linear(two_vec(num_dims, i, wi, j, wj), t, bias, :diag)
        end
      else
        []
      end

    axis_feats ++ diag_feats
  end

  defp distinct_signed_vals(coords_list, dim, bias, limit) do
    coords_list
    |> Enum.map(fn coords -> Enum.at(coords, dim) - bias end)
    |> Enum.flat_map(fn v -> [v, -v, div(v, 2), -div(v, 2)] end)
    |> Enum.uniq()
    |> Enum.reject(&(&1 == 0))
    |> Enum.sort_by(&abs/1)
    |> Enum.take(limit)
  end

  defp distinct_lin_vals(coords_list, i, wi, j, wj, bias, limit) do
    coords_list
    |> Enum.map(fn coords ->
      wi * (Enum.at(coords, i) - bias) + wj * (Enum.at(coords, j) - bias)
    end)
    |> Enum.flat_map(fn v -> [v, -v, div(v, 2), -div(v, 2)] end)
    |> Enum.uniq()
    |> Enum.reject(&(&1 == 0))
    |> Enum.sort_by(&abs/1)
    |> Enum.take(limit)
  end

  defp multi_term_features(num_dims, bias) when num_dims <= 6 do
    choices = List.duplicate([-1, 0, 1], num_dims)

    cartesian(choices)
    |> Enum.filter(fn ws -> Enum.count(ws, &(&1 != 0)) >= 3 end)
    |> Enum.map(&linear(&1, 0, bias, :linear))
  end

  defp multi_term_features(_num_dims, _bias), do: []

  defp cartesian([]), do: [[]]

  defp cartesian([head | tail]) do
    rest = cartesian(tail)
    for h <- head, t <- rest, do: [h | t]
  end

  defp unit_vec(num_dims, idx, val) do
    List.replace_at(List.duplicate(0, num_dims), idx, val)
  end

  defp two_vec(num_dims, i, wi, j, wj) do
    List.duplicate(0, num_dims)
    |> List.replace_at(i, wi)
    |> List.replace_at(j, wj)
  end

  @doc false
  def canonical_key(%{kind: :osc, offset: o, width: w, period: p}), do: {:osc, o, w, p}
  def canonical_key(%{ps: ps, ns: ns, cl: cl, cr: cr}), do: {:lin, ps, ns, cl, cr}

  @doc """
  Evaluate a normalized linear feature on biased `Nat` coordinates.
  Matches Muro's `eval-feature` bit-for-bit.
  """
  @spec eval(t(), [non_neg_integer()]) :: boolean()
  def eval(feat, coords), do: eval_at(feat, 0, coords)

  @doc """
  Evaluate a linear or periodic oscillator feature at phase `phi` and biased `Nat` coordinates.
  Matches Muro's `eval-feature` bit-for-bit.
  """
  @spec eval_at(t(), non_neg_integer(), [non_neg_integer()]) :: boolean()
  def eval_at(%{kind: :osc, offset: off, width: wid, period: per}, phi, _coords) do
    rem(phi + off, per) < wid
  end

  def eval_at(%{ps: ps, ns: ns, cl: cl, cr: cr}, _phi, coords) do
    lhs = dot(ps, coords) + cl
    rhs = dot(ns, coords) + cr
    lhs < rhs
  end

  defp dot([], _), do: 0
  defp dot(_, []), do: 0
  defp dot([w | ws], [u | us]), do: w * u + dot(ws, us)

  @doc """
  Human-readable string representation of a numeric or oscillator feature (dimension-generic).
  """
  @spec render(t()) :: String.t()
  def render(%{kind: :osc, offset: 0, width: wid, period: per}) do
    "(phi mod #{per}) < #{wid}"
  end

  def render(%{kind: :osc, offset: off, width: wid, period: per}) do
    "((phi + #{off}) mod #{per}) < #{wid}"
  end

  def render(%{weights: weights, threshold: threshold}) do
    terms =
      weights
      |> Enum.with_index()
      |> Enum.reject(fn {w, _} -> w == 0 end)
      |> Enum.with_index()
      |> Enum.map_join("", fn {{w, d}, pos} -> format_term(w, d, pos) end)

    lhs = if terms == "", do: "0", else: terms
    "#{lhs} < #{threshold}"
  end

  defp format_term(w, d, 0) do
    case w do
      1 -> "x#{d}"
      -1 -> "-x#{d}"
      n -> "#{n}*x#{d}"
    end
  end

  defp format_term(w, d, _pos) do
    cond do
      w == 1 -> " + x#{d}"
      w == -1 -> " - x#{d}"
      w > 0 -> " + #{w}*x#{d}"
      true -> " - #{-w}*x#{d}"
    end
  end

  @doc """
  Render a feature as a Muro `Feature` term (`linFeat ...` or `oscFeat ...`).
  """
  @spec muro_term(t()) :: String.t()
  def muro_term(%{kind: :osc, offset: off, width: wid, period: per}) do
    "(oscFeat #{off} #{wid} #{per})"
  end

  def muro_term(%{ps: ps, ns: ns, cl: cl, cr: cr}) do
    "(linFeat #{muro_nlist(ps)} #{muro_nlist(ns)} #{cl} #{cr})"
  end

  @doc false
  def muro_nlist([]), do: "nnil"
  def muro_nlist([w | rest]), do: "(ncons #{w} #{muro_nlist(rest)})"

  @doc """
  Return the sorted list of state dimension indices read by a feature.
  """
  @spec used_dims(t()) :: [non_neg_integer()]
  def used_dims(%{kind: :osc}), do: []

  def used_dims(%{weights: weights}) do
    weights
    |> Enum.with_index()
    |> Enum.flat_map(fn {w, d} -> if w != 0, do: [d], else: [] end)
  end

  @doc false
  def uses_phase?(%{kind: :osc}), do: true
  def uses_phase?(_), do: false
end
