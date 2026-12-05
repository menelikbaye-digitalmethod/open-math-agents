import Mathlib

/-!
# Are some numbers more equidistributed than others?

Source: https://mathoverflow.net/questions/457623
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

For an irrational `α` and a small `ε > 0`, let `n_1 < n_2 < ⋯` be the indices `n ≥ 1` at which `n α`
is nearly an integer, and consider the spacings `n_{k+1} − n_k` among the indices `n ≤ N`. The source
notes that for `α ≈ 1/N`, chosen depending on `N`, the variance of these spacings is of order `N`, calls
this cheating, and asks about the asymptotics of the variance as `N → ∞` for a FIXED irrational `α`:
"Are some values clumpier than others, or does it all wash out as you let `N → ∞`?"

`main` states two claims.
1. *Asymptotics for fixed `α`.* For every irrational `α` and every closed arc `[c, c + ε]` of the circle
   `ℝ/ℤ` with `0 < ε < 1`, the variance of the spacings between consecutive indices `1 ≤ n ≤ N` with
   `n α ∈ [c, c + ε]` (mod 1) converges to a finite limit as `N → ∞`.
2. *Dependence on `α`.* For every such arc the limit is not bounded as `α` ranges over the irrational
   numbers: for every `M` some irrational `α` has limiting variance larger than `M`. In the source's
   words, some values are clumpier than others.

Which indices count. The source writes the condition as `{n_k α} ≤ ε`, the arc `[0, ε]` (`c = 0`); an
earlier version wrote `|{n_k α}| ≤ ε`, which is the same one-sided condition, since fractional parts are
nonnegative. The phrase "`n α` is nearly an integer", read symmetrically as in one comment ("`n α` lies
within `ε` of an integer"), is the arc `[−ε, ε]` (`c = −ε`, length `2ε`). `main` is stated for every
closed arc of length less than `1`, so it covers both readings. Not stated: the value of the limit, rates of
convergence, and which `α` make the spacings most regular.

Conventions.
* `{x}` is `Int.fract x`, and `n α ∈ [c, c + ε]` (mod 1) is written `Int.fract (n * α - c) ≤ ε`.
* `hits α c ε N` lists the indices `1 ≤ n ≤ N` with `Int.fract (n * α - c) ≤ ε` in increasing order;
  their spacings are the differences of consecutive entries.
* The variance of a list of spacings `g_1, …, g_K` is `mean(g²) − mean(g)²`, dividing by the number `K`
  of spacings (`0` for an empty list). Dividing by `K − 1` instead does not change the limit when the
  number of spacings tends to infinity.
-/

namespace OMA.S_mo_457623

open Filter Topology

/-- The indices `1 ≤ n ≤ N` with `n α ∈ [c, c + ε]` modulo `1`, in increasing order. -/
noncomputable def hits (α c ε : ℝ) (N : ℕ) : List ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n : ℕ => Int.fract ((n : ℝ) * α - c) ≤ ε)).sort (· ≤ ·)

/-- The spacings `n_{k+1} − n_k` between consecutive entries of `hits α c ε N`. -/
noncomputable def spacings (α c ε : ℝ) (N : ℕ) : List ℕ :=
  List.zipWith (fun m n => n - m) (hits α c ε N) (hits α c ε N).tail

/-- The variance `mean(g²) − mean(g)²` of a list of spacings (`0` for the empty list). -/
noncomputable def variance (l : List ℕ) : ℝ :=
  (l.map fun g => (g : ℝ) ^ 2).sum / l.length - ((l.map fun g => (g : ℝ)).sum / l.length) ^ 2

/-- (1) For every irrational `α` and every closed arc `[c, c + ε]` with `0 < ε < 1`, the variance of the
spacings converges as `N → ∞`. (2) For every such arc the limiting variance is unbounded over
irrational `α`. -/
theorem main :
    (∀ α : ℝ, Irrational α → ∀ c ε : ℝ, 0 < ε → ε < 1 →
      ∃ V : ℝ, Tendsto (fun N : ℕ => variance (spacings α c ε N)) atTop (𝓝 V)) ∧
    (∀ c ε : ℝ, 0 < ε → ε < 1 → ∀ M : ℝ, ∃ α : ℝ, Irrational α ∧ ∃ V : ℝ, M < V ∧
      Tendsto (fun N : ℕ => variance (spacings α c ε N)) atTop (𝓝 V)) := by
  sorry

end OMA.S_mo_457623
