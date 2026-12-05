import OMAStatements.S_oeis_a267447
import Mathlib

namespace OMA.S_oeis_a267447

theorem gen_same (a b c : Bool) :
    ruleOut 129 a b c =
      !ruleOut 126 a b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem gen_flip (a b c : Bool) :
    ruleOut 129 (!a) (!b) (!c) =
      !ruleOut 126 a b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem gen_rows (m : ℕ) : ∀ x : ℤ, cell 129 (m + 1) x = !cell 126 (m + 1) x := by
  induction m with
  | zero =>
    intro x
    show ruleOut 129 (cell 129 0 (x - 1)) (cell 129 0 x) (cell 129 0 (x + 1)) =
      !ruleOut 126 (cell 129 0 (x - 1)) (cell 129 0 x) (cell 129 0 (x + 1))
    exact gen_same _ _ _
  | succ m ih =>
    intro x
    show ruleOut 129 (cell 129 (m + 1) (x - 1)) (cell 129 (m + 1) x) (cell 129 (m + 1) (x + 1)) =
      !ruleOut 126 (cell 126 (m + 1) (x - 1)) (cell 126 (m + 1) x) (cell 126 (m + 1) (x + 1))
    rw [ih, ih, ih]
    exact gen_flip _ _ _

theorem gen_on (b : Bool) :
    (if (!b) = true then (1 : ℕ) else 0) = if b = true then 0 else 1 := by
  cases b <;> rfl

theorem gen_off (b : Bool) :
    (if (!b) = true then (0 : ℕ) else 1) = if b = true then 1 else 0 := by
  cases b <;> rfl

end OMA.S_oeis_a267447

open OMA.S_oeis_a267447 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267447.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a A071051 offCount onCount
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [gen_rows m]
  first
  | exact gen_on _
  | exact gen_off _
