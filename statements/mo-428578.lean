import Mathlib

/-!
# Atomic monoids of lattice points of polyhedral cones are BF

Source: https://mathoverflow.net/questions/428578
Credit: Sudharsan Rajendiran

Fix n ≥ 2 and let H be the additive monoid of integer points of a polyhedral cone in ℝ^n such
that H \ {0} lies in an open half-space. The asker (MathOverflow question 428578, Q1) asks
whether H is atomic only if it is BF-atomic (every nonzero element is a sum of atoms and the
lengths of such factorizations are bounded for each element). The asker further suggests
(Q2) a dichotomy for all submonoids of ℤ^n: non-atomic or BF-atomic, which would give a
positive answer to Q1; we state the positive answer to Q1.

Formalization: a polyhedral cone is {x ∈ ℝ^n | ∑_j a_ij x_j ≥ 0 for i = 1..m} for a real
matrix a; H is its set of integer points, viewed in Fin n → ℤ. The open half-space condition
is a real linear functional ℓ positive on H \ {0}; then 0 is the only unit of H, so non-units
are the nonzero elements and atoms are nonzero elements of H not a sum of two nonzero
elements of H. Factorizations are lists of atoms.
-/

namespace OMA.S_mo_428578

/-- Integer points of the polyhedral cone defined by the real matrix a. -/
def H {m n : ℕ} (a : Fin m → Fin n → ℝ) : Set (Fin n → ℤ) :=
  {z | ∀ i, 0 ≤ ∑ j, a i j * (z j : ℝ)}

/-- An atom of H: a nonzero element of H that is not a sum of two nonzero elements of H. -/
def IsAtom {m n : ℕ} (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) : Prop :=
  z ∈ H a ∧ z ≠ 0 ∧ ∀ u ∈ H a, ∀ v ∈ H a, z = u + v → u = 0 ∨ v = 0

/-- H is atomic: every nonzero element of H is a finite sum of atoms. -/
def IsAtomicH {m n : ℕ} (a : Fin m → Fin n → ℝ) : Prop :=
  ∀ z ∈ H a, z ≠ 0 → ∃ l : List (Fin n → ℤ), (∀ x ∈ l, IsAtom a x) ∧ l.sum = z

/-- H is BF-atomic: atomic, and each element has bounded factorization lengths. -/
def IsBF {m n : ℕ} (a : Fin m → Fin n → ℝ) : Prop :=
  IsAtomicH a ∧ ∀ z ∈ H a, ∃ N : ℕ, ∀ l : List (Fin n → ℤ),
    (∀ x ∈ l, IsAtom a x) → l.sum = z → l.length ≤ N

theorem main :
    ∀ (m n : ℕ) (a : Fin m → Fin n → ℝ), 2 ≤ n →
      (∃ ℓ : Fin n → ℝ, ∀ z ∈ H a, z ≠ 0 → 0 < ∑ j, ℓ j * (z j : ℝ)) →
        IsAtomicH a → IsBF a := by
  sorry

end OMA.S_mo_428578
