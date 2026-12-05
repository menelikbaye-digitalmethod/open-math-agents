import FormalConjectures.ErdosProblems.«142»

-- Reduction Erdos142.erdos_142.variants.lower.R20: split the lower bound by the
-- length parameter.  H1 is the quantitative Roth (Kelley-Meka) bound at length 3,
-- H2 is the monotonicity r_k <= r_3 for k >= 4, H3 is the elementary length-two
-- bound.  main reassembles the three regimes.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R20

open Asymptotics Erdos142 Filter
open scoped Topology

/-- Quantitative Roth: the length-three extremal function is o(N / log N). -/
def H1 : Prop :=
  (fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)

/-- A set with no k-term progression (k >= 4) also has no 3-term progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ N : ℕ, r k N ≤ r 3 N

/-- The elementary extremal bound at length two. -/
def H3 : Prop :=
  ∀ N : ℕ, r 2 N ≤ 1

lemma two_littleO_of (h3 : H3) :
    (fun N : ℕ => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  have hlog :
      Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
      have hp : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact fun h => (div_pos (zero_lt_one.trans hp) (Real.log_pos hp)).ne' h |>.elim
    · simpa only [one_div, inv_div] using hlog
  apply IsBigO.trans_isLittleO _ hc
  apply IsBigO.of_bound 1
  exact Eventually.of_forall fun N => by
    simpa using (show (r 2 N : ℝ) ≤ 1 by exact_mod_cast (h3 N))

theorem main : H1 → H2 → H3 → type_of% @Erdos142.erdos_142.variants.lower := by
  intro h1 h2 h3 k hk
  by_cases hk2 : k = 2
  · subst k
    exact two_littleO_of h3
  · by_cases hk3 : k = 3
    · subst k
      exact h1
    · have hk4 : 4 ≤ k := by omega
      have hbig : (fun N : ℕ => (r k N : ℝ)) =O[atTop] (fun N : ℕ => (r 3 N : ℝ)) := by
        apply IsBigO.of_bound 1
        exact Eventually.of_forall fun N => by
          simpa using (show (r k N : ℝ) ≤ (r 3 N : ℝ) by exact_mod_cast (h2 k hk4 N))
      exact IsBigO.trans_isLittleO hbig h1

end OMA.R_Erdos142_erdos_142_variants_lower_R20
