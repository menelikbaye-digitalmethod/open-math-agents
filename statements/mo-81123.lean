import Mathlib

/-! Source: https://mathoverflow.net/questions/81123 -/

namespace OMA.S_mo_81123

/-- The zero locus of the left regular determinant of a complex group ring
is the union of the pullbacks of the singular loci of its matrix blocks. -/
theorem main : ∀ (G : Type) [Group G] [Fintype G],
    ∃ (n : ℕ) (d : Fin n → ℕ)
      (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ)),
      (∀ i, 0 < d i) ∧ ∀ a : MonoidAlgebra ℂ G,
        (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det = 0 ↔
          ∃ i, (e a i).det = 0 := by sorry

end OMA.S_mo_81123
