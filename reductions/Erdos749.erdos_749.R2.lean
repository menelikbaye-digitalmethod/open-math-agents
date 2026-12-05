import FormalConjectures.ErdosProblems.«749»

/-!
# Erdős Problem 749: an integer core for bounded representation counts

The target asks, for every `ε > 0`, for `A ⊆ ℕ` with `d̲(A + A) ≥ 1 - ε` and `1_A ∗ 1_A(n) ≪ 1`. `H2` is
the integer core: the same density condition and a natural `C` with `1_A ∗ 1_A(n) ≤ C` for every `n`. `H1` is
the bridge: that uniform natural bound is an `IsBigO` bound against the constant `1` with constant `C`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos749_erdos_749_R2

open Filter Asymptotics Set Pointwise AdditiveCombinatorics

/-- Bridge: a uniform natural bound `1_A ∗ 1_A(n) ≤ C` gives `1_A ∗ 1_A ≪ 1`. -/
def H1 : Prop :=
  (∀ ε > (0 : ℝ),
    ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧ ∃ C : ℕ, ∀ n : ℕ, sumRep A n ≤ C) →
    ∀ ε > (0 : ℝ),
    ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧
    ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun n => (1: ℝ)))

/-- Integer core: for every `ε > 0`, `A` with `d̲(A + A) ≥ 1 - ε` and a natural `C` bounding `1_A ∗ 1_A`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ),
    ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧ ∃ C : ℕ, ∀ n : ℕ, sumRep A n ≤ C

theorem main : H1 → H2 → type_of% @Erdos749.erdos_749 := fun h1 h2 => h1 h2

end OMA.R_Erdos749_erdos_749_R2
