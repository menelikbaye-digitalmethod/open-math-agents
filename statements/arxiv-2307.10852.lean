import Mathlib

namespace OMA.S_arxiv_2307_10852

open scoped Pointwise

/-- Lattice coordinates in a nonnegative orthant. Every lattice polytope can be
translated into this orthant by an integral vector. -/
abbrev Lattice (B F : Type) := (B → ℕ) × (F → ℕ)

/-- The set of sums of exactly n members of V, allowing repetitions. -/
def sums {E : Type} [AddCommMonoid E] (V : Set E) : ℕ → Set E
  | 0 => {0}
  | n + 1 => sums V n + V

/-- Integer points of k times the convex hull of a finite integral configuration.
Clearing denominators in rational barycentric coordinates gives precisely the
condition that m*x is a sum of m*k members of V for some positive m. -/
def points {E : Type} [AddCommMonoid E] (V : Set E) (k : ℕ) : Set E :=
  {x | ∃ m : ℕ, 0 < m ∧ m • x ∈ sums V (m*k)}

/-- Conjecture 5.7 of Ferroni and Higashitani. The integer decomposition
property uses all lattice points of the polytope as allowable summands. -/
theorem main : ∀ (B F : Type) [Fintype B] [Fintype F] (V : Set (Lattice B F)),
    V.Nonempty → V.Finite →
    (∀ k, points V k ⊆ sums (points V 1) k) →
    ∀ k : ℕ, (points V k).ncard * (points V (k+2)).ncard ≤
      (points V (k+1)).ncard ^ 2 := by sorry

end OMA.S_arxiv_2307_10852
