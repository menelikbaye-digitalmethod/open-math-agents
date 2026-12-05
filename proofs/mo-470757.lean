import OMAStatements.S_mo_470757
import Mathlib
open OMA.S_mo_470757
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_470757.main := by
 refine ⟨-1,1,by omega, ⟨![0,0,1,0], by unfold wt; decide, by decide⟩, ?_⟩
 intro m hm
 obtain ⟨h1,h2⟩ := hm
 generalize hp : (0 ≤ m 0) = p
 generalize hq : (0 ≤ m 1) = q
 generalize hr : (0 ≤ m 2) = r
 generalize hs : (0 ≤ m 3) = s
 by_cases P : p <;> by_cases Q : q <;> by_cases R : r <;> by_cases S : s <;> try (exfalso; revert P Q R S; rw [←hp,←hq,←hr,←hs]; omega)
 all_goals simp only [block, P,Q,R,S, not_true_eq_false, not_false_eq_true, false_implies, true_and, and_true, and_false, forall_const]
 all_goals constructor
 all_goals first
 | (intro A B C D; intros; subst_vars; first | (use 0,A,C,A+D <;> grind) | (use 0,0,0,0 <;> grind) | (use 0,0,C,D <;> grind) | (use -C,-D,0,0 <;> grind) | (use 0,A,0,0 <;> grind) | (use 0,A,0,B <;> grind) | (use -A,0,-B,0 <;> grind) | (use -A,0,0,0 <;> grind) | (use 0,0,C,0 <;> grind) | (use 0,0,0,B <;> grind))
 | (intro F; first | (use F,0,0,0 <;> grind) | (use 0,-F,0,0 <;> grind) | (use 0,0,-F,0 <;> grind) | (use 0,0,0,F <;> grind))
