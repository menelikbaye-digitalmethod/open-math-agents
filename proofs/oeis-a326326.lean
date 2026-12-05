import OMAStatements.S_oeis_a326326

open Polynomial OMA.S_oeis_a326326 in
theorem OMA.solution : type_of% @OMA.S_oeis_a326326.main := fun n k _ => by
  have h j : ∀ k, (ascPochhammer ℕ j).coeff k = Nat.stirlingFirst j k := by
    induction j with
    | zero => rintro (_ | _) <;> simp [coeff_one]
    | succ j ih =>
      rintro (_ | k) <;> simp [ascPochhammer_succ_right, mul_add, coeff_mul_natCast, coeff_mul_X, ih,
        Nat.stirlingFirst_succ_succ]
      · cases j <;> simp [Nat.stirlingFirst_succ_zero]
      · ring
  simp [T, A132393, h]
