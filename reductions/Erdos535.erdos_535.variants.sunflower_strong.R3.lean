import FormalConjectures.ErdosProblems.«535»

/-!
# Erdős 535 (strong sunflower): a natural-base core `|A| ≤ Cᵏ`

The target asks, for `r ≥ 3`, for `c_r > 0` with `|A| ≤ c_rᵏ` for every `A` of `k`-almost-primes without `r` elements
of constant pairwise gcd. `H2` is the natural core (same hypothesis on `r`): a natural `C` with `|A| ≤ Cᵏ`. `H1` is
the bridge: take `c_r = C + 1 > 0`, and `Cᵏ ≤ (C+1)ᵏ`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R3

open Filter Asymptotics

/-- Bridge: a natural base `C` gives `c_r = C + 1`. -/
def H1 : Prop :=
  (∀ {r : ℕ}, 3 ≤ r → ∃ C : ℕ, ∀ k : ℕ, ∀ A : Finset ℕ,
      Erdos535.AllBigOmega k A → Erdos535.NoConstantPairwiseGcdCoprimeSubsets r A → A.card ≤ C ^ k) →
    ∀ {r : ℕ}, 3 ≤ r → ∃ c_r > (0 : ℝ), ∀ k : ℕ, ∀ A : Finset ℕ,
      Erdos535.AllBigOmega k A → Erdos535.NoConstantPairwiseGcdCoprimeSubsets r A → (A.card : ℝ) ≤ c_r ^ k

/-- Natural core: for `r ≥ 3`, a natural `C` with `|A| ≤ Cᵏ` for all such `A`. -/
def H2 : Prop :=
  ∀ {r : ℕ}, 3 ≤ r → ∃ C : ℕ, ∀ k : ℕ, ∀ A : Finset ℕ,
      Erdos535.AllBigOmega k A → Erdos535.NoConstantPairwiseGcdCoprimeSubsets r A → A.card ≤ C ^ k

theorem main : H1 → H2 → type_of% @Erdos535.erdos_535.variants.sunflower_strong := fun h1 h2 => h1 h2

end OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R3
