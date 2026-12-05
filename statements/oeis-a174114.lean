import Mathlib

/-! Peter Bala's May 2025 coefficient conjectures in OEIS A174114 and A266883.
For a cutoff N, `partial b N` retains summands numbered 1 through N and
factors numbered at most 2N. Both cutoffs grow without bound. The statement
asserts the eventual value of every coefficient, including the constant term. -/
namespace OMA.S_oeis_a174114
open Polynomial Finset Filter
open scoped BigOperators

def tail {R : Type*} [CommRing R] (q : R) (j M : ℕ) : R :=
  ∏ i ∈ range M, if j ≤ i then 1-q^(i+1) else 1

noncomputable def partialSum (b N : ℕ) : ℤ[X] :=
  ∑ m ∈ range N, X^(m+1) * tail X (2*m+b) (2*N)

noncomputable def indicator (c d : ℕ) : ℤ := by
  classical
  exact if ∃ z : ℤ, (d:ℤ) = 4*z^2 + c*z + 1 then 1 else 0

def Statement : Prop :=
  ∀ d : ℕ, ∀ᶠ N in atTop,
    (partialSum 1 N).coeff d = indicator 3 d ∧
    (partialSum 0 N).coeff d = indicator 1 d

theorem main : Statement := by sorry
end OMA.S_oeis_a174114
