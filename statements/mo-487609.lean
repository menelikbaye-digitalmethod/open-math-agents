import Mathlib

/-! Source: FMont, https://mathoverflow.net/questions/487609 (CC BY-SA).
A homogeneous syzygy of degree n has homogeneous coordinates of degree n.
Existence of a nonzero such vector gives an upper bound for the least degree. -/

namespace OMA.S_mo_487609

theorem main : ∀ (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (a b : Fin 4 → MvPolynomial (Fin 4) K) (d e : ℕ),
    (∀ i, (a i).IsHomogeneous d) → (∀ i, (b i).IsHomogeneous e) →
    ∃ n ≤ d + e, ∃ v : Fin 4 → MvPolynomial (Fin 4) K, v ≠ 0 ∧
      (∀ i, (v i).IsHomogeneous n) ∧ dotProduct a v = 0 ∧ dotProduct b v = 0 := by sorry

end OMA.S_mo_487609
