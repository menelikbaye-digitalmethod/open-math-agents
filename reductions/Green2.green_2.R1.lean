import FormalConjectures.GreensOpenProblems.«2»

/-!
# Green's problem 2: an integer core with binary logarithms

The target bound `(log n)^100 ≤ M(A)` uses the natural logarithm. `H2` is the integer core:
eventually `(7 (log₂ n + 1))^100 ≤ 10^100 M(A)` for every `A ⊆ ℤ` with `|A| = n`, where
`log₂ = Nat.log 2`. `H1` is the bridge: `n < 2^(log₂ n + 1)` and `log 2 < 7/10` give
`10 log n ≤ 7 (log₂ n + 1)`, so `(10 log n)^100 ≤ 10^100 M(A)`, i.e. `(log n)^100 ≤ M(A)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green2_green_2_R1

open Filter
open scoped Topology

/-- Bridge: the binary-logarithm integer bound gives the real `(log n)^100` bound. -/
def H1 : Prop :=
  (∀ᶠ n : ℕ in atTop, ∀ A : Finset ℤ, A.card = n →
      (7 * (Nat.log 2 n + 1)) ^ 100 ≤ 10 ^ 100 * Green2.maxRestrictedSumAvoidingSubsetSize A) →
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℤ, A.card = n →
      (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) ≥ (Real.log n) ^ 100

/-- Integer core: eventually `(7 (log₂ n + 1))^100 ≤ 10^100 M(A)` whenever `|A| = n`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℤ, A.card = n →
    (7 * (Nat.log 2 n + 1)) ^ 100 ≤ 10 ^ 100 * Green2.maxRestrictedSumAvoidingSubsetSize A

theorem main : H1 → H2 → type_of% @Green2.green_2 := fun h1 h2 => h1 h2

end OMA.R_Green2_green_2_R1
