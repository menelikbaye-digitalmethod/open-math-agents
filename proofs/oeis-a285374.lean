import OMAStatements.S_oeis_a285374
import Mathlib

namespace OMA.S_oeis_a285374

theorem cnt : Nat.count (fun i => 1 ≤ i ∧ A285373 i = 0) 8 = 1 := by decide +kernel

theorem a2 : a 2 = 8 := by
  have h : (fun i => 1 ≤ i ∧ A285373 i = 0) 8 := by
    show 1 ≤ 8 ∧ A285373 8 = 0
    decide +kernel
  have := Nat.nth_count (p := fun i => 1 ≤ i ∧ A285373 i = 0) h
  rw [cnt] at this
  simpa [a] using this

end OMA.S_oeis_a285374

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285374.main) := by
  intro h
  have := (h 2 (by norm_num)).1
  rw [OMA.S_oeis_a285374.a2] at this
  have h1 : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  push_cast at this
  nlinarith
