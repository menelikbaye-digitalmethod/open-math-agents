import FormalConjectures.ErdosProblems.«963»

/-!
# Erdős 963(ii): a dyadic core for `log₂ n ≤ f(n)`

The target asks that `⌊log₂ n⌋ ≤ f(n)` for every `n ≥ 1`. `H2` is the dyadic core: every finite set of at least
`2^k` reals has a dissociated subset of size at least `k`. `H1` is the bridge: with `k = ⌊log₂ n⌋` we have
`2^k ≤ n`, so every `n`-element set has a dissociated subset of size `k`, hence `k ≤ f(n)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos963_erdos_963_parts_ii_R2

open Filter Asymptotics

/-- Bridge: the dyadic dissociated-subset core gives `⌊log₂ n⌋ ≤ f(n)`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∀ A : Finset ℝ, 2 ^ k ≤ A.card → ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)) →
    ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ Erdos963.f n

/-- Dyadic core: every finite set of at least `2^k` reals has a dissociated subset of size `≥ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ A : Finset ℝ, 2 ^ k ≤ A.card → ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)

theorem main : H1 → H2 → type_of% @Erdos963.erdos_963.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos963_erdos_963_parts_ii_R2
