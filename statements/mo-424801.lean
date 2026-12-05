import Mathlib
/-! # Variation of Hodge structure and singularity of period map
https://mathoverflow.net/questions/424801

Use the normalized logarithmic cover (upper half-plane, deck generator z ↦ z+1).
A frame downstairs is an invertible matrix of columns on the cover transforming by T.
In flat coordinates horizontal frames are constant. -/
namespace OMA.S_mo_424801
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def Frame {n : ℕ} (T : Mat n) (F : ℂ → Mat n) : Prop :=
  ∀ z : ℂ, 0 < z.im → IsUnit (F z) ∧ F (z+1) = T * F z
theorem main : ∀ (n : ℕ) (T : Mat n), IsNilpotent (T-1) →
    (∃ F : ℂ → Mat n, (∀ i j, Differentiable ℂ (fun z => F z i j)) ∧ Frame T F) ∧
    ((∃ A : Mat n, Frame T (fun _ => A)) ↔ T = 1) := by sorry
end OMA.S_mo_424801
