import OMAStatements.S_mo_395984
import Mathlib
open OMA.S_mo_395984
private theorem factor (p : ℕ → ℝ) (q : ℝ) (hq : 0 < q) (h1 : q < 1) (t : Cylinder) (b : Bool) : branching p q b t = (if mark t = b then joint p q t else 0) / mass q b := by
  have nz (a : Bool) : mass q a ≠ 0 := by cases a <;> simp [mass] <;> linarith
  cases t with
  | fringe a =>
    by_cases h : a = b <;> simp [branching, mark, joint, h, nz]
  | node cs =>
    have aux : ((cs.map mark).map (mass q)).prod * (cs.map (fun c => branching p q (mark c) c)).prod = (cs.map (joint p q)).prod := by
      have gen (xs : List Cylinder) (ih : ∀ c ∈ xs, branching p q (mark c) c = joint p q c / mass q (mark c)) : ((xs.map mark).map (mass q)).prod * (xs.map (fun c => branching p q (mark c) c)).prod = (xs.map (joint p q)).prod := by
        induction xs with
        | nil => simp
        | cons a l hl =>
          simp only [List.map_cons, List.prod_cons]
          rw [ih a (by simp), mul_mul_mul_comm, hl (fun c hc => ih c (by simp [hc]))]
          field_simp [nz]
      apply gen
      intro c hc
      simpa using factor p q hq h1 c (mark c)
    by_cases h : (cs.map mark).any id = b
    · simp only [branching, kernel, List.length_map, mark, h, if_true, joint]
      field_simp [nz] <;> linear_combination p cs.length * aux
    · simp only [branching, kernel, mark, h, if_false, zero_mul, zero_div]
termination_by sizeOf t
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp +arith)

theorem OMA.solution : type_of% @OMA.S_mo_395984.main := by
  intro p q _ _ _ _ hq h1 _ t b
  exact factor p q hq h1 t b
