import OMAStatements.S_mo_356586
import Mathlib
open OMA.S_mo_356586
theorem OMA.solution : type_of% @OMA.S_mo_356586.main := by
  intro V F d initial generation split sections les
  have reg (a : ℕ) : Regular (V a) ((a:ℤ)+3) := by
    induction a with
    | zero => simpa using initial
    | succ a ih =>
      have h := split a _ (generation a _ ih)
      intro q hq
      cases q with
      | zero => omega
      | succ q =>
        cases q with
        | zero => apply sections; apply h <;> omega
        | succ q =>
          apply les
          · omega
          · convert ih (q+1) (by omega) using 1 <;> push_cast <;> ring
          · apply h <;> omega
  intro a
  have g := generation a _ (reg a)
  exact ⟨reg a, fun q hq => split a _ g q hq _ le_rfl, g⟩
