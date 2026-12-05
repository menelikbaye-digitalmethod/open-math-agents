import Mathlib

/-!
# Embedded disks in R^n: a second disk meeting a given one in a disk

Source: https://mathoverflow.net/questions/454175
-- Credit: @max-otc

An embedded disk in `X = R^n` is an open subset `D ⊆ X` admitting a homeomorphism `D ≅ R^n`.

Claim (the asker's question, read as the positive statement): let `X = R^n` and `p ∈ X`.
For every embedded disk `U` with `p ∈ U` and `U ≠ X`, there is an embedded disk `V ≠ X`
with `p ∉ V`, `V ⊄ U`, such that `U ∩ V` is itself an embedded disk.

Conventions: `R^n` is `EuclideanSpace ℝ (Fin n)`; "homeomorphic to `R^n`" is
`Nonempty (D ≃ₜ EuclideanSpace ℝ (Fin n))` for the subtype `D`.
-/

namespace OMA.S_mo_454175

/-- An embedded disk in `R^n`: an open subset homeomorphic to `R^n`. -/
def IsEmbeddedDisk (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen D ∧ Nonempty (D ≃ₜ EuclideanSpace ℝ (Fin n))

theorem main : ∀ (n : ℕ) (p : EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))),
    IsEmbeddedDisk n U → p ∈ U → U ≠ Set.univ →
    ∃ V : Set (EuclideanSpace ℝ (Fin n)),
      IsEmbeddedDisk n V ∧ V ≠ Set.univ ∧ p ∉ V ∧ ¬ (V ⊆ U) ∧
      IsEmbeddedDisk n (U ∩ V) := by
  sorry

end OMA.S_mo_454175
