import FormalConjectures.ErdosProblems.«142»

/-!
# A quadratic-logarithmic saving implies the logarithmic little-o bound

This is a fresh decomposition of the known logarithmic little-o bound. We isolate
the genuinely deeper input -- a saving of a full second logarithm for every
progression length at least three -- from the elementary bridge that converts it
into the weaker little-o statement. The two-term case is already a constant bound
and is kept as a separate hypothesis.

Unlike other reductions of this problem, the hypotheses here are themselves
little-o statements at the quadratic scale, so the bridge is a single
`IsLittleO.trans_isBigO` once one shows that `N / log^2 N =O N / log N`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- A quadratic logarithmic saving for every progression length at least three. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (fun N : ℕ => (r k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / log (N : ℝ) ^ (2 : ℝ))

/-- The two-term case satisfies the logarithmic little-o bound. -/
def H2 : Prop :=
  (fun N : ℕ => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / log (N : ℝ))

/-- The quadratic-logarithmic scale is big-O of the logarithmic scale. -/
lemma quadratic_isBigO_linear :
    (fun N : ℕ => (N : ℝ) / log (N : ℝ) ^ (2 : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / log (N : ℝ)) := by
  have hLog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound 1
  filter_upwards [hLog.eventually (eventually_ge_atTop (1 : ℝ))] with N hlogN
  have hPos : 0 < log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [Real.rpow_two]
  have hLle : log (N : ℝ) ≤ log (N : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (log (N : ℝ) - 1)]
  have hdiv : (N : ℝ) / (log (N : ℝ)) ^ 2 ≤ (N : ℝ) / log (N : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hPos) hPos]
    nlinarith [show 0 ≤ (N : ℝ) by positivity]
  simpa using hdiv

theorem main : H1 → H2 → type_of% @Erdos142.erdos_142.variants.lower := by
  intro h1 h2 k hk
  by_cases hk2 : k = 2
  · subst k
    exact h2
  · have hk3 : 3 ≤ k := by omega
    exact (h1 k hk3).trans_isBigO quadratic_isBigO_linear

end OMA.R_Erdos142_erdos_142_variants_lower_R7
