import OMAStatements.S_mo_490023
import Mathlib
open OMA.S_mo_490023
variable {A : Type*} [CommRing A] [Algebra ℝ A]
private lemma negLeft (c : Connection A) (u v : VF A) : c.nab (-u) v = -c.nab u v := by
  simpa using c.smulLeft (-1 : A) u v
private lemma negRight (c : Connection A) (u v : VF A) : c.nab u (-v) = -c.nab u v := by
  simpa using c.leib u (-1 : A) v
private lemma bracketEval (u v : VF A) (f : A) : ⁅u,v⁆ f = u (v f) - v (u f) := rfl
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_490023.main := by
  intro A _ _ c u v w x g f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [d2, c.addLeft, Derivation.add_apply]; abel
  · simp [d2, c.addRight, Derivation.add_apply, Derivation.map_add]; abel
  · simp [d2, c.smulLeft, Derivation.smul_apply, mul_sub]
  · simp [d2, c.leib, Derivation.smul_apply, Derivation.leibniz, Derivation.add_apply]; ring
  · dsimp only
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [d2, d3, d4, torsion, curvature, sub_eq_add_neg, c.addLeft, c.addRight,
        negLeft, negRight, Derivation.add_apply, Derivation.neg_apply, Derivation.map_add,
        bracketEval] <;> abel
