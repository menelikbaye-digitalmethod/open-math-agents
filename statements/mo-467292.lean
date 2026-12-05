import Mathlib

/-!
# Orthogonal Cartan decompositions of su(6)

Source: https://mathoverflow.net/questions/467292
-- Credit: @deepqntm (draft: Claude Code, model claude-opus-5-5)

Theo Johnson-Freyd asks about orthogonal decompositions of compact simple Lie algebras and
singles out the existence problem for `su(6)`. This is the compact form of the dimension-six
Winnie-the-Pooh problem. A decomposition of `su(6)` is equivalent to seven mutually unbiased
bases in `ℂ⁶`, or to a decomposition of `sl₆(ℂ)` into Cartan subalgebras each preserved by
conjugate transpose. See McNulty and Weigert, arXiv:2410.23997, Section 5.5.

`main` states the conjectured negative answer for `su(6)`. A disproof gives an orthogonal
decomposition. The ambient algebra consists of the traceless skew-Hermitian complex matrices,
with real scalars and the commutator bracket. The summands are Cartan subalgebras, in the sense
of being nilpotent and self-normalizing. They form an internal direct sum and are pairwise
orthogonal for the real Killing form of `su(6)`. The dimension of a Cartan subalgebra forces
seven summands.
-/

namespace OMA.S_mo_467292

private abbrev Mat := Matrix (Fin 6) (Fin 6) ℂ

local instance : LieRing Mat := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℝ Mat := LieAlgebra.ofAssociativeAlgebra

/-- The compact real Lie algebra of traceless skew-Hermitian matrices. -/
def suSix : LieSubalgebra ℝ Mat where
  carrier := {A | star A = -A ∧ A.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨hA, htA⟩ ⟨hB, htB⟩
    exact ⟨by rw [star_add, hA, hB, neg_add], by rw [Matrix.trace_add, htA, htB, add_zero]⟩
  smul_mem' := by
    rintro r A ⟨hA, htA⟩
    exact ⟨by rw [star_smul, star_trivial, hA, smul_neg], by rw [Matrix.trace_smul, htA, smul_zero]⟩
  lie_mem' := by
    rintro A B ⟨hA, _⟩ ⟨hB, _⟩
    change star (A * B - B * A) = -(A * B - B * A) ∧ (A * B - B * A).trace = 0
    constructor
    · simp [star_sub, star_mul, hA, hB, neg_sub]
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- Pairwise Killing-orthogonal Cartan subalgebras with internal direct sum equal to su(6). -/
def IsOrthogonalDecomposition (H : Fin 7 → LieSubalgebra ℝ suSix) : Prop :=
  (∀ i, (H i).IsCartanSubalgebra) ∧
  (∀ i j, i ≠ j → ∀ x ∈ H i, ∀ y ∈ H j, killingForm ℝ suSix x y = 0) ∧
  DirectSum.IsInternal fun i => (H i).toSubmodule

/-- The compact dimension-six Winnie-the-Pooh problem, in the conjectured negative direction. -/
theorem main : ∀ H : Fin 7 → LieSubalgebra ℝ suSix, ¬ IsOrthogonalDecomposition H := by
  sorry

end OMA.S_mo_467292
