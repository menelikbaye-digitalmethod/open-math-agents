import FormalConjectures.ErdosProblems.«28»

/-!
# Erdős Problem 28: an integer core for `limsup 1_A ∗ 1_A (n) = ∞`

The target is a `limsup` in `ℕ∞`. `H2` is the integer core: for every `A` with `(A + A)ᶜ` finite,
every bound `M` and every threshold `N₀`, some `n ≥ N₀` has at least `M` representations
`sumRep A n ≥ M`. `H1` is the bridge: unbounded values beyond every threshold make every tail
supremum `⊤`, so the `limsup = ⨅ₙ ⨆_{i ≥ n}` is `⊤`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos28_erdos_28_R3

open Filter Set AdditiveCombinatorics
open scoped Pointwise

/-- Bridge: frequently-large representation counts force the `ℕ∞` limsup to be `⊤`. -/
def H1 : Prop :=
  (∀ A : Set ℕ, (A + A)ᶜ.Finite → ∀ M N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ M ≤ sumRep A n) →
    ∀ (A : Set ℕ) (_ : (A + A)ᶜ.Finite),
      limsup (fun (n : ℕ) => (sumRep A n : ℕ∞)) atTop = (⊤ : ℕ∞)

/-- Integer core: beyond every threshold some `n` has at least `M` representations as `a + b`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, (A + A)ᶜ.Finite → ∀ M N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ M ≤ sumRep A n

theorem main : H1 → H2 → type_of% @Erdos28.erdos_28 := fun h1 h2 => h1 h2

end OMA.R_Erdos28_erdos_28_R3
