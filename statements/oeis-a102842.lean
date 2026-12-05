import Mathlib

/-!
# Infinitely many runs of five non-insipid degrees

Source: https://oeis.org/A102842.

A degree is non-insipid if the natural permutation action of some
subgroup other than the alternating and full symmetric groups is primitive.
-/

namespace OMA.S_oeis_a102842

noncomputable def NonInsipid (n : ℕ) : Prop :=
  ∃ G : Subgroup (Equiv.Perm (Fin n)),
    MulAction.IsPreprimitive G (Fin n) ∧
      G ≠ alternatingGroup (Fin n) ∧ G ≠ ⊤

theorem main :
    {n : ℕ | 0 < n ∧ ∀ j : Fin 5, NonInsipid (n + j.val)}.Infinite := by
  sorry

end OMA.S_oeis_a102842
