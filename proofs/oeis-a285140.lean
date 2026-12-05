import OMAStatements.S_oeis_a285140
import Mathlib
namespace OMA.S_oeis_a285140

theorem pos_n : (fun i => 1 ≤ i ∧ A285139 i = 0) 2 := by aesop
theorem cnt_n : Nat.count (fun i => 1 ≤ i ∧ A285139 i = 0) 2 = 1 := by rfl
theorem a_n : a 2 = 2 := by
  have h := Nat.nth_count (p := fun i => 1 ≤ i ∧ A285139 i = 0) pos_n
  rw [cnt_n] at h
  simpa [a] using h

end OMA.S_oeis_a285140

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285140.main) := by
  intro h
  have e := (h 2 (by norm_num)).2
  rw [OMA.S_oeis_a285140.a_n] at e
  have q01 : (17320/10000:ℝ) < Real.sqrt 3 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  grind
