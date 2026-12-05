import OMAStatements.S_mo_103165
import Mathlib

/-!
Credit: @ECqwq. The weighted inclusion-exclusion theorem is from Mathlib.
-/

namespace TatamiProof

open OMA.S_mo_103165

lemma covered (region s : Finset Cell) :
    (Finset.univ.filter fun m : Placement region =>
      ∀ p ∈ s, ¬ Disjoint m.val (around p)) =
      s.inf (fun p => (missing region p)ᶜ) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext m; simp
  | @insert p s hp ih =>
    rw [Finset.inf_insert, ← ih]
    ext m
    change _ ↔ m ∈ ((missing region p)ᶜ ∩ _)
    simp [missing]

end TatamiProof

open OMA.S_mo_103165

theorem OMA.solution : type_of% @OMA.S_mo_103165.main := by
  classical
  intro region A inst w
  rw [tatami, TatamiProof.covered]
  exact Finset.inclusion_exclusion_sum_inf_compl (squares region)
    (missing region) (weight w)
