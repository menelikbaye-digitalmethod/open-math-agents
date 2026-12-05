import Mathlib

namespace OMA.S_mo_427442

abbrev Algebra₂ (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev Der (k : Type*) [Field k] := Derivation k (Algebra₂ k) (Algebra₂ k)

def Relations {k : Type*} [Field k] (D : Fin 3 → Der k) : Prop :=
  (∀ j, D j ≠ 0) ∧ ⁅D 0, D 1⁆ = 0 ∧ ⁅D 0, D 2⁆ = D 1 ∧ ⁅D 1, D 2⁆ = 0 ∧
  ∀ (i : Fin 2) (j : Fin 3), ⁅D j, ⁅D j, (MvPolynomial.X i : Algebra₂ k) • D j⁆⁆ = 0

def CoordinateTriple {k : Type*} [Field k] (D : Fin 3 → Der k) : Prop :=
  ∃ e : Algebra₂ k ≃ₐ[k] Algebra₂ k, ∀ a : Algebra₂ k,
    D 0 (e a) = e (MvPolynomial.pderiv 0 a) ∧
    D 1 (e a) = e (MvPolynomial.pderiv 1 a) ∧
    D 2 (e a) = e (MvPolynomial.X 0 * MvPolynomial.pderiv 1 a)

theorem main : ∀ (k : Type*) [Field k] [CharP k 2] (D : Fin 3 → Der k),
    Relations D ↔ CoordinateTriple D := by sorry

end OMA.S_mo_427442
