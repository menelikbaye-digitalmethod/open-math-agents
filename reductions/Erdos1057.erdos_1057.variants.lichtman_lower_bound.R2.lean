import FormalConjectures.ErdosProblems.«1057»

/-!
# Erdős 1057 (Lichtman lower bound): an integer core

The target is `C(x) > x^0.3389` for all large real `x`, where `C(x)` counts Carmichael numbers
`n ≤ x`. `H2` is the integer core: for all large natural `m`, `(m+1)^3389 < C(m)^10000`, with `C(m)` the
count of Carmichael numbers `n ≤ m`. `H1` is the bridge: for real `x ≥ 0` the count up to `x` equals
the count up to `m = ⌊x⌋`, and `x < m + 1` gives `(x^0.3389)^7 = x^2 < (m+1)^3389 < C(m)^10000`, so
taking 10000-th roots gives the claim.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2

/-- Bridge: the integer core gives the real-variable bound `C(x) > x^0.3389`. -/
def H1 : Prop :=
  (∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (m + 1) ^ 3389 < ({n : ℕ | IsCarmichael n ∧ n ≤ m}.ncard) ^ 10000) →
    ∀ᶠ x in Filter.atTop, Erdos1057.carmichaelCounting x > x ^ (0.3389 : ℝ)

/-- Integer core: `(m+1)^3389 < C(m)^10000` for all large `m`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    (m + 1) ^ 3389 < ({n : ℕ | IsCarmichael n ∧ n ≤ m}.ncard) ^ 10000

theorem main : H1 → H2 → type_of% @Erdos1057.erdos_1057.variants.lichtman_lower_bound :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2
