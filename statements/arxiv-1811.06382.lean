import Mathlib

/-!
# The multiaffine finite free convolution bound

Source: Jonathan Leake and Nick Ryder, On the Further Structure of the Finite Free
Convolutions, arXiv:1811.06382, Conjecture 3.8.
-/

namespace OMA.S_arxiv_1811_06382

open scoped BigOperators

/-- Coefficients indexed by the variable set of each square-free monomial. -/
abbrev MultiAffine (n : ℕ) := Finset (Fin n) → ℝ

def evaluate {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (p : MultiAffine n) (x : Fin n → R) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    algebraMap ℝ R (p s) * ∏ i ∈ s, x i

def RealStable {n : ℕ} (p : MultiAffine n) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).im) → evaluate p z ≠ 0

def Above {n : ℕ} (p : MultiAffine n) (a : Fin n → ℝ) : Prop :=
  p = 0 ∨ ∀ y : Fin n → ℝ, (∀ i, 0 < y i) → evaluate p (a + y) ≠ 0

/-- The multiaffine convolution of Definition 3.3, expressed coefficientwise. -/
def convolution {n : ℕ} (p q : MultiAffine n) : MultiAffine n :=
  fun s => ∑ t ∈ (Finset.univ \ s).powerset, p (s ∪ t) * q (Finset.univ \ t)

def negUnit {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then -1 else 0

theorem main :
    ∀ (n : ℕ) (p q : MultiAffine n), RealStable p → RealStable q →
      (∀ i, Above p (negUnit i) ∧ Above q (negUnit i)) →
      ∀ i, Above (convolution p q) (fun j => -1 + negUnit i j) := by sorry

end OMA.S_arxiv_1811_06382
