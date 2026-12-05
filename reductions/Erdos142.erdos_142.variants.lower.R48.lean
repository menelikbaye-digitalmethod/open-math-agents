import FormalConjectures.ErdosProblems.«142»

/-!
# Big-O power saving, analytic log comparison, and the two-term case

A genuinely different split of the logarithmic little-o bound from the eventual-inequality
reductions: the k >= 3 power saving is asked for in Big-O form, the comparison of the two
logarithmic powers is isolated as a pure analytic statement, and the k = 2 case is separated.
The implication uses `IsBigO.trans_isLittleO`, so no epsilon bookkeeping is needed inside the
progression argument.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- Big-O power saving over the logarithm for every progression length at least three. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε : ℝ, 0 < ε ∧
    (fun N : ℕ ↦ (r k N : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + ε))

/-- Purely analytic: a power of the logarithm beats the first power by a little-o. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + ε)) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ) / Real.log (N : ℝ))

/-- The two-term progression-free bound is the elementary base case. -/
def H3 : Prop :=
  (fun N : ℕ ↦ (r 2 N : ℝ)) =o[atTop]
    (fun N : ℕ ↦ (N : ℝ) / Real.log (N : ℝ))

theorem main : H1 → H2 → H3 → type_of% @Erdos142.erdos_142.variants.lower := by
  intro hBig hAnalytic hTwo k hk
  by_cases h2 : k = 2
  · subst k
    exact hTwo
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨ε, hε, hO⟩ := hBig k hk3
    exact hO.trans_isLittleO (hAnalytic ε hε)

end OMA.R_Erdos142_erdos_142_variants_lower_R48
