import OMAStatements.S_oeis_a281733

/- Sun's Conjecture 4, using the closed form recorded by Sarah Selkirk on OEIS A281733.
Statement #13596, original formal proof #34365, previous shortening #127471.
The neighboring binomial coefficient has residue one by Lucas's theorem. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a281733.main := by
  intro p hp
  by_cases he : p = 2
  · subst p
    decide
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  let A := (3*p-2).choose (2*p-1)
  let B := (3*p-2).choose (2*p)
  have adjacent : B * (2*p) = A * (p-1) := by
    simpa only [show 2*p-1+1 = 2*p by omega, show 3*p-2-(2*p-1) = p-1 by omega]
      using Nat.choose_succ_right_eq (3*p-2) (2*p-1)
  have hd : p ∣ A * (p-1) := adjacent ▸ dvd_mul_of_dvd_right (dvd_mul_left p 2) B
  obtain ⟨q, hq⟩ := (hp.dvd_mul.mp hd).resolve_right
    (fun h => (Nat.le_of_dvd (by omega) h).not_gt (by omega))
  have cancel : 2*B = q*(p-1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [hq] at adjacent
    linear_combination adjacent
  have one : (B : ZMod p) = 1 := by
    change (((3*p-2).choose (2*p) : ℕ) : ZMod p) = 1
    rw [Nat.choose_symm_of_eq_add (show 3*p-2 = 2*p + (p-2) by omega)]
    rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
    have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := 3*p-2) (k := p-2)
    simpa [show 3*p-2 = (p-2)+2*p by omega, Nat.mod_eq_of_lt (show p-2 < p by omega),
      Nat.div_eq_of_lt (show p-2 < p by omega)] using lucas
  have predecessor : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]
    simp
  have residue : (q : ZMod p) = -2 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) cancel
    push_cast only [Nat.cast_mul, Nat.cast_ofNat] at h
    rw [one, predecessor] at h
    linear_combination h
  have unit : (16 : ZMod p) ≠ 0 := by
    have ht : (2 : ZMod p) ≠ 0 := by
      intro h
      exact he (by have := Nat.le_of_dvd (by decide : 0 < 2)
                              ((ZMod.natCast_eq_zero_iff 2 p).mp h)
                   omega)
    convert pow_ne_zero 4 ht using 1 <;> norm_num
  have value : OMA.S_oeis_a281733.T p = 16^(p-1)*q := by
    change 16^(p-1)*A/p = _
    rw [hq, mul_left_comm, Nat.mul_div_cancel_left _ hp.pos]
  rw [← ZMod.intCast_eq_intCast_iff, value]
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one unit, residue, one_mul]
