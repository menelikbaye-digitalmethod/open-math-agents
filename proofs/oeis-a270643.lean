import OMAStatements.S_oeis_a270643
import Mathlib

namespace OMA.A270643Proof

open OMA.S_oeis_a270643

private theorem build_ne_nil (w : List ℕ) (hw : w ≠ []) (k : ℕ) : build w k ≠ [] := by
  induction k with
  | zero => exact hw
  | succ k ih => simp [build, ih]

private theorem build_shift (k : ℕ) :
    build [1, 1, 2, 2] (k + 1) = 1 :: build [1, 2, 2, 1] k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : build [1, 2, 2, 1] k ≠ [] := build_ne_nil _ (by decide) k
    have hlast : (1 :: build [1, 2, 2, 1] k).getLastD 0 = (build [1, 2, 2, 1] k).getLastD 0 := by
      cases h : build [1, 2, 2, 1] k with
      | nil => contradiction
      | cons x xs => simp [List.getLastD]
    change build [1, 1, 2, 2] (k + 1) ++
        List.replicate ((build [1, 1, 2, 2] (k + 1)).getD (k + 1) 0)
          (opp ((build [1, 1, 2, 2] (k + 1)).getLastD 0)) =
      1 :: (build [1, 2, 2, 1] k ++
        List.replicate ((build [1, 2, 2, 1] k).getD k 0)
          (opp ((build [1, 2, 2, 1] k).getLastD 0)))
    rw [ih, List.cons_append, List.getD_cons_succ, hlast]

end OMA.A270643Proof

open OMA.S_oeis_a270643 OMA.A270643Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a270643.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, A270642, Nat.add_sub_cancel, build_shift, List.getD_cons_succ]
