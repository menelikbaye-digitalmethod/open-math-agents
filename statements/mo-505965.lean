import Mathlib

/-!
# MathOverflow 505965

Source: https://mathoverflow.net/questions/505965

The source asks whether the groups of Lie type `C₂(q) ≅ PSp(4, q)` are simple (Wilson's book says
`PSp(2n, q)` is simple for `n ≥ 2` except `PSp(4, 2)`, while Wikipedia lists `Cₙ(q)` as simple only
for `n > 2`; the comments explain the discrepancy by the convention `C₂ = B₂`).

Reading used here:
* `q` is the size of a finite field `F`; `Sp(4, q)` is Mathlib's `Matrix.symplecticGroup (Fin 2) F`
  (the `4 × 4` matrices over `F` preserving the standard symplectic form, indexed by
  `Fin 2 ⊕ Fin 2`), and `PSp(4, q)` is its quotient by its center.
* The statement below is the answer from Wilson's classification: `PSp(4, q)` is simple exactly
  when `q ≠ 2` (`PSp(4, 2) ≅ S₆` is not simple).
-/

namespace OMA.S_mo_505965

/-- `PSp(4, F)`: the symplectic group `Sp(4, F)` modulo its center. -/
abbrev PSp4 (F : Type) [Field F] : Type :=
  Matrix.symplecticGroup (Fin 2) F ⧸ Subgroup.center (Matrix.symplecticGroup (Fin 2) F)

theorem main : ∀ (F : Type) [Field F] [Fintype F],
    IsSimpleGroup (PSp4 F) ↔ Fintype.card F ≠ 2 := by
  sorry

end OMA.S_mo_505965
