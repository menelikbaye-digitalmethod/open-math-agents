import FormalConjectures.ErdosProblems.«142»

-- Reduction Erdos142.erdos_142.variants.lower.R22: split the lower bound by
-- packaging the two analytic ingredients as explicit hypotheses. H1 is the
-- quantitative Roth/Kelley-Meka little-o bound for every progression length
-- k >= 3; H2 is the elementary length-two extremal bound; H3 is the pure
-- analytic fact that the constant function 1 is o(N / log N). main handles
-- k = 2 by composing H2 with H3 via IsBigO.of_bound, and k >= 3 directly by
-- H1. This split is distinct from R8/R10 (log power savings), R9/R11 (dyadic
-- block densities), R12 (prime/composite), R20 (monotonicity to r_3), R21
-- (Big-O domination of r_k by r_3) and R30 (mod-3 partition).

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- Quantitative Roth/Kelley-Meka: for every length k >= 3, the extremal
function is o(N / log N). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (fun N : ℕ => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)

/-- The elementary extremal bound at length two. -/
def H2 : Prop :=
  ∀ N : ℕ, r 2 N ≤ 1

/-- The pure analytic fact that a constant is o(N / log N). -/
def H3 : Prop :=
  (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)

theorem main : H1 → H2 → H3 → type_of% @Erdos142.erdos_142.variants.lower := by
  intro h1 h2 h3 k hk
  by_cases hk3 : 3 ≤ k
  · exact h1 k hk3
  · have hk2 : k = 2 := by omega
    subst k
    have hbig : (fun N : ℕ => (r 2 N : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
      apply IsBigO.of_bound 1
      exact Eventually.of_forall fun N => by
        simpa using (show (r 2 N : ℝ) ≤ 1 by exact_mod_cast (h2 N))
    exact IsBigO.trans_isLittleO hbig h3

end OMA.R_Erdos142_erdos_142_variants_lower_R22
