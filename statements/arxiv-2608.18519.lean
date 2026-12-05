import Mathlib

namespace OMA.S_arxiv_2608_18519

open scoped BigOperators

/-- Coefficients of the radial vector of degree k in the flat basis. -/
def radial {L : Type} (rank : L → ℕ) (beta : L → ℝ) (k : ℕ) (x : L) : ℝ :=
  if rank x = k then beta x else 0

/-- Atoms whose join with the flat increases its rank. -/
noncomputable def outsideAtoms {L : Type} [Fintype L] [Lattice L] [OrderBot L] (x : L) :
    Finset L := by
  classical
  exact Finset.univ.filter (fun a => IsAtom a ∧ ¬ a ≤ x)

/-- The coefficient form of the normalized radial derivative S⁻¹ Uᵝ K. -/
noncomputable def radialDerivative {L : Type} [Fintype L] [Lattice L] [OrderBot L]
    (rank : L → ℕ) (beta w : L → ℝ) (x : L) : ℝ :=
  (∑ a ∈ outsideAtoms x, (rank (x ⊔ a) : ℝ) *
      (beta x / beta (x ⊔ a)) * w (x ⊔ a)) / (outsideAtoms x).card

/--
Thomas Sinclair, *The radial derivative on the graded Möbius algebra*,
arXiv:2608.18519v1, Proposition 2.3 (https://arxiv.org/abs/2608.18519).

On the radial vectors the normalized lowering operator acts by ordinary
differentiation. Coefficients are in the flat basis, with the ordered-basis
weights represented by beta. The proof uses only the rank increment for
joining an outside atom, atomicity at each proper flat, and nonzero weights.
-/
theorem main : ∀ (L : Type) [Fintype L] [Lattice L] [BoundedOrder L]
    (rank : L → ℕ) (beta : L → ℝ),
    (∀ x, beta x ≠ 0) →
    (∀ x a, IsAtom a → ¬ a ≤ x → rank (x ⊔ a) = rank x + 1) →
    (∀ x : L, x ≠ ⊤ → ∃ a, IsAtom a ∧ ¬ a ≤ x) →
    radialDerivative rank beta (radial rank beta 0) = 0 ∧
      ∀ k < rank ⊤, radialDerivative rank beta (radial rank beta (k + 1)) =
        fun x => ((k + 1 : ℕ) : ℝ) * radial rank beta k x := by sorry

end OMA.S_arxiv_2608_18519
