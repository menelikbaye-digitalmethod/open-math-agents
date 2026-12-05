import OMAStatements.S_mo_464360

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_464360.main := by
  intro n ⟨s, hs⟩
  induction s with
  | zero => simp at hs; omega
  | succ s ih =>
    rw [Function.iterate_succ_apply'] at hs
    generalize ha : (OMA.S_mo_464360.step n)^[s] n = a at hs ih
    unfold OMA.S_mo_464360.step at hs
    split_ifs at hs with h
    swap
    · exact ih hs
    have hd := Nat.ordProj_mul_ordCompl_eq_self a 2
    generalize a.factorization 2 = e at hs hd
    generalize a / 2^e = m at hs hd
    rcases le_or_gt (2^e) m with h1 | h1
    · rw [min_eq_left h1] at hs
      cases e with
      | zero => simp at hs; omega
      | succ e =>
        rw [pow_succ] at hs hd
        have : a = 2 * (2^e * m) := by rw [← hd]; ring
        omega
    · rw [min_eq_right h1.le] at hs
      have hm0 : m ≠ 0 := by
        rintro rfl; simp at hd; omega
      have hm1 : m ≠ 1 := by
        rintro rfl; simp at hd; omega
      have he : 1 < 2^e := by omega
      refine ⟨m, 2^e+1, by omega, by omega, ?_, ?_⟩
      · rw [← hs, ← hd]; ring
      have A : ∀ i, m.testBit i = true → i < e := by
        intro i hi
        by_contra hc
        have : m < 2^i := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_lt_two_pow this] at hi
        exact Bool.false_ne_true hi
      have B : ∀ j, (2^e+1).testBit j = true → j = 0 ∨ j = e := by
        intro j hj
        rcases lt_trichotomy j e with c | c | c
        · rw [Nat.testBit_two_pow_add_gt c] at hj
          cases j with
          | zero => exact Or.inl rfl
          | succ j => simp [Nat.testBit_succ] at hj
        · exact Or.inr c
        · have h2 : 2^(e+1) ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ] at h2
          have : 2^e+1 < 2^j := by omega
          rw [Nat.testBit_lt_two_pow this] at hj
          exact absurd hj Bool.false_ne_true
      intro i j p q hi hj hp hq hsum
      have := A i hi
      have := A p hp
      have := B j hj
      have := B q hq
      omega
