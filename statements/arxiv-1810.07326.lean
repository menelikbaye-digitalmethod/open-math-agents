import Mathlib

/-!
# A note on the asymptotics of the number of O-sequences of given length

Source: https://arxiv.org/abs/1810.07326
Authors: Richard P. Stanley, Fabrizio Zanello
Result: Theorem 1 (the paper's main result): for suitable constants c₁, c₂ > 0 and all n > 2,
`exp (c₁ √n) ≤ L(n) ≤ exp (c₂ √n log n)`, where L(n) is the number of O-sequences of length n.

Conventions: an O-sequence of length n is the f-vector `h = (h₀, h₁, …, h_e)` of a multicomplex with n elements
(the combinatorial definition recalled in the abstract; equivalent by Macaulay's theorem to being the Hilbert function
of a standard graded artinian algebra with `∑ hᵢ = n`). A multicomplex is a finite nonempty set of monomials in
countably many variables (`ℕ →₀ ℕ`) closed under taking divisors, and `hᵢ` is the number of its monomials of degree `i`.
The sequence is recorded as a function `ℕ → ℕ` (zero past the last degree), so distinct O-sequences are distinct functions.
-/

namespace OMA.S_arxiv_1810_07326

/-- A multicomplex: a finite set of monomials closed under taking divisors. -/
def IsMulticomplex (Δ : Finset (ℕ →₀ ℕ)) : Prop :=
  ∀ m ∈ Δ, ∀ m' : ℕ →₀ ℕ, m' ≤ m → m' ∈ Δ

/-- The f-vector entry `fᵢ(Δ)`: the number of monomials of degree `i` in `Δ`. -/
noncomputable def fVector (Δ : Finset (ℕ →₀ ℕ)) (i : ℕ) : ℕ :=
  (Δ.filter fun m => m.degree = i).card

/-- `h` is an O-sequence of length `n`: it is the f-vector of a (nonempty) multicomplex with `n` monomials. -/
def IsOSequence (n : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ Δ : Finset (ℕ →₀ ℕ), Δ.Nonempty ∧ IsMulticomplex Δ ∧ Δ.card = n ∧ ∀ i, h i = fVector Δ i

/-- `L n`: the number of O-sequences of length `n`. -/
noncomputable def L (n : ℕ) : ℕ := {h : ℕ → ℕ | IsOSequence n h}.ncard

/-- Theorem 1 (Stanley–Zanello): `exp (c₁ √n) ≤ L n ≤ exp (c₂ √n log n)` for all `n > 2`. -/
theorem main : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 < n →
    Real.exp (c₁ * Real.sqrt n) ≤ (L n : ℝ) ∧ (L n : ℝ) ≤ Real.exp (c₂ * Real.sqrt n * Real.log n) := by
  sorry

end OMA.S_arxiv_1810_07326
