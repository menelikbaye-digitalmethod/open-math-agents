import Mathlib

namespace OMA.S_mo_236152

open Filter

/-- `S ⊆ ℕ` has asymptotic density zero: `#(S ∩ [0, n)) / n → 0`. -/
def DensityZero (S : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((S ∩ Set.Iio n).ncard : ℝ) / n) atTop (nhds 0)

/-- `A` is almost closed under addition: for every `k ∈ A`, the set `(A + k) \ A` has density zero,
where `A + k = {n : n - k ∈ A}` (with `n ≥ k`). -/
def AlmostClosed (A : Set ℕ) : Prop :=
  ∀ k ∈ A, DensityZero ({n | k ≤ n ∧ n - k ∈ A} \ A)

/-- `C` is closed under addition. -/
def AddClosed (C : Set ℕ) : Prop := ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C

/-- MathOverflow 236152, "Sets of natural numbers which are almost closed under addition"
https://mathoverflow.net/questions/236152

The asker hoped that a set `A ⊆ ℕ` is almost closed under addition (for every `k ∈ A`,
`d((A + k) \ A) = 0`, with `d` the asymptotic density) exactly when it agrees, up to a set of
density zero, with a set closed under addition. `main` states the forward direction of that hope:
every almost-closed set differs from some additively closed set `C` by a set of density zero. -/
theorem main : ∀ A : Set ℕ, AlmostClosed A → ∃ C : Set ℕ, AddClosed C ∧ DensityZero (symmDiff A C) := by
  sorry

end OMA.S_mo_236152
