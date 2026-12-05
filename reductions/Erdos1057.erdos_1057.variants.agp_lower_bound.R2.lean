import FormalConjectures.ErdosProblems.«1057»

/-!
# Erdős 1057 (AGP lower bound): an integer core

The target is `C(x) > x^(2/7)` for all large real `x`, where `C(x)` counts Carmichael numbers
`n ≤ x`. `H2` is the integer core: for all large natural `m`, `(m+1)^2 < C(m)^7`, with `C(m)` the
count of Carmichael numbers `n ≤ m`. `H1` is the bridge: for real `x ≥ 0` the count up to `x` equals
the count up to `m = ⌊x⌋`, and `x < m + 1` gives `(x^(2/7))^7 = x^2 < (m+1)^2 < C(m)^7`, so
taking seventh roots gives the claim.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2

/-- Bridge: the integer core gives the real-variable bound `C(x) > x^(2/7)`. -/
def H1 : Prop :=
  (∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (m + 1) ^ 2 < ({n : ℕ | IsCarmichael n ∧ n ≤ m}.ncard) ^ 7) →
    ∀ᶠ x in Filter.atTop, Erdos1057.carmichaelCounting x > x ^ (2 / 7 : ℝ)

/-- Integer core: `(m+1)^2 < C(m)^7` for all large `m`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    (m + 1) ^ 2 < ({n : ℕ | IsCarmichael n ∧ n ≤ m}.ncard) ^ 7

theorem main : H1 → H2 → type_of% @Erdos1057.erdos_1057.variants.agp_lower_bound :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2
