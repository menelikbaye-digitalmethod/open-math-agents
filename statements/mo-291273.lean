import Mathlib

/-!
# Truncating the pseudo-spectral gap of a finite Markov chain

MathOverflow question 291273.
https://mathoverflow.net/questions/291273

For a finite chain with positive stationary law, the Rayleigh quadratic form of
the multiplicative reversibilization (P*)^k P^k is the stationary squared norm
of P^k f. The spectral gap is one minus its maximum over weighted mean-zero
unit vectors, with the maximum taken as zero if that subspace is trivial.
The first K terms determine the pseudo-spectral gap to additive error 1/(K+1).
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_291273

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def energy (π f : ι → ℝ) : ℝ := ∑ i, π i * f i ^ 2

def rayleighValues (P : Matrix ι ι ℝ) (π : ι → ℝ) (k : ℕ) : Set ℝ :=
  {a | a = 0 ∨ ∃ f : ι → ℝ, (∑ i, π i * f i) = 0 ∧ energy π f = 1 ∧
    a = energy π ((P ^ k) *ᵥ f)}

noncomputable def gapRatio (P : Matrix ι ι ℝ) (π : ι → ℝ) (k : ℕ) : ℝ :=
  (1 - sSup (rayleighValues P π (k + 1))) / ((k : ℝ) + 1)

noncomputable def pseudoGap (P : Matrix ι ι ℝ) (π : ι → ℝ) : ℝ :=
  sSup (Set.range (gapRatio P π))

noncomputable def truncatedGap (P : Matrix ι ι ℝ) (π : ι → ℝ) (K : ℕ) : ℝ :=
  sSup {a | a = 0 ∨ ∃ k < K, a = gapRatio P π k}

theorem main : ∀ (P : Matrix ι ι ℝ) (π : ι → ℝ),
    (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
    (∀ i, 0 < π i) → (∑ i, π i = 1) →
    (∀ j, ∑ i, π i * P i j = π j) →
    ∀ K : ℕ,
    truncatedGap P π K ≤ pseudoGap P π ∧
    pseudoGap P π ≤ truncatedGap P π K + 1 / ((K : ℝ) + 1) := by
  sorry

end OMA.S_mo_291273
