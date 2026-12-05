import Mathlib

open Matrix

namespace OMA.S_mo_514771

abbrev Parameters := Fin 2 → ℂ
abbrev Family := Parameters →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ

def HasPattern (A : Family) : Prop :=
  ∃ label : Fin 2 → Fin 2 → Option (Fin 2),
    (∀ p i j, A p i j = (label i j).elim 0 p) ∧
    (∀ i j j' r, label i j = some r → label i j' = some r → j = j') ∧
    (∀ i i' j r, label i j = some r → label i' j = some r → i = i')

-- Source https://mathoverflow.net/questions/514771.
-- The single-matrix generic rank does not determine the generic concatenated rank.
-- The comparisons hold off the zero loci p = 0 and p 0 * q 1 - p 1 * q 0 = 0.
theorem main : ∃ A B : Family,
    HasPattern A ∧ HasPattern B ∧
    (∀ p, p ≠ 0 → (A p).rank = 1 ∧ (B p).rank = 1) ∧
    (∀ p q : Parameters, p 0 * q 1 - p 1 * q 0 ≠ 0 →
      (fromCols (A p) (A q)).rank = 1 ∧ (fromCols (B p) (B q)).rank = 2) := by sorry

end OMA.S_mo_514771
