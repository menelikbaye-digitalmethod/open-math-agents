import OMAStatements.S_oeis_a065796

open OMA.S_oeis_a065796 in
theorem OMA.solution : type_of% @OMA.S_oeis_a065796.main := by
  have h (l : List ℕ) : (11 : ℤ) ∣ (Nat.ofDigits 10 l : ℕ) - alternatingSum l := by
    induction l with
    | nil => exact dvd_zero 11
    | cons d l ih => rw [Nat.ofDigits_cons, alternatingSum]; push_cast at *; omega
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => 11 * (t : ℤ) + 2)
    (fun s t e => by simpa using e) fun t n _ e => ?_
  have H := h (Nat.digits 10 (n^2))
  rw [Nat.ofDigits_digits, show alternatingSum _ = _ from e] at H
  have hm := Nat.pow_mod n 2 11
  have : n % 11 < 11 := by omega
  interval_cases E : n % 11 <;> norm_num [E] at hm <;> omega
