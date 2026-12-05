import OMAStatements.S_mo_320771

/-!
# A five-row counterexample to MathOverflow 320771

Credit: @pq321

Use the identity matrix and rows 1,3 in the source's indexing. Every
translate contains a row outside the first two, giving a zero row after
restriction to the first two columns.
-/

namespace CyclicMinorCounterexample
open OMA.S_mo_320771

private def pair (i : Fin 2) : Fin 5 := if i = 0 then 0 else 2

private theorem longest : longestPrefix pair := by
  refine ⟨2, by decide, by decide, ?_, fun _ _ ht _ => ht⟩
  intro _ i _ _ _ hz
  exact False.elim ((Nat.not_le_of_gt i.isLt) hz)

private theorem all_zero (s : Fin 5) :
    (minor (1 : Matrix (Fin 5) (Fin 5) ℚ) pair (k := 2)
      (by decide) (by decide) s).det = 0 := by
  rw [Matrix.det_fin_two]
  first
  | revert s; decide
  | fin_cases s <;> norm_num [minor, pair, shiftRow, Matrix.one_apply, Fin.ext_iff]

theorem refute : ¬ (type_of% @OMA.S_mo_320771.main) := by
  intro claim
  have hper : aperiodic pair := by unfold aperiodic; decide
  have hinj : Function.Injective pair := by
    change ∀ i j : Fin 2, pair i = pair j → i = j
    decide
  have hfirst : ∀ i : Fin 2, i.val = 0 → (pair i).val = 0 := by decide
  obtain ⟨s, hs⟩ := claim ℚ 5 2 (by decide)
    (1 : Matrix (Fin 5) (Fin 5) ℚ) pair (by simp)
    (by intro i j h; simp [Matrix.one_apply, ne_of_gt h])
    (by intro i _; simp) hinj hfirst longest hper 2 (by decide) (by decide)
  exact hs (all_zero s)

end CyclicMinorCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320771.main) :=
  CyclicMinorCounterexample.refute
