import OMAStatements.S_mo_354324

private theorem order_cert {m n : ℕ} {a : ZMod m} (hn : 0 < n)
    (hp : a^n = 1) (hmin : ∀ k : Fin n, 0 < k.val → a^k.val ≠ 1) :
    orderOf a = n :=
  (orderOf_eq_iff hn).2 ⟨hp, fun k hk hk' => hmin ⟨k,hk⟩ hk'⟩

private theorem pow_multiple {m n k : ℕ} {a : ZMod m}
    (ha : a^n = 1) (h : n ∣ k) : a^k = 1 := by
  obtain ⟨i,rfl⟩ := h
  rw [pow_mul, ha, one_pow]

private theorem cancel_unit {m : ℕ} {a b : ZMod m} (c : ZMod m)
    (hc : c*a = 1) (h : a*b = 0) : b = 0 := by
  calc
    b = (c*a)*b := by rw [hc, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_354324.main := by
  refine ⟨by norm_num, ?_⟩
  intro x y _ hy h
  have reduced (m : ℕ) :
      (343 : ZMod m)*(7^x-1) = 243*(3^y-1) := by
    have h' := congrArg (fun z : ℤ => (z : ZMod m)) h
    push_cast at h'
    exact h'
  have h81 : orderOf (7 : ZMod 243) = 81 :=
    order_cert (by decide) (by decide +kernel) (by decide +kernel)
  have h810 : orderOf (3 : ZMod 811) = 810 :=
    order_cert (by decide) (by decide +kernel) (by decide +kernel)
  have h1944 : orderOf (7 : ZMod 3889) = 1944 :=
    order_cert (by decide) (by decide +kernel) (by decide +kernel)
  have dx81 : 81 ∣ x := by
    have h' := reduced 243
    rw [show (243 : ZMod 243) = 0 by decide, zero_mul] at h'
    have hz := cancel_unit 226 (by decide : (226 : ZMod 243)*343 = 1) h'
    rw [← h81, orderOf_dvd_iff_pow_eq_one]
    exact sub_eq_zero.mp hz
  have dy810 : 810 ∣ y := by
    have he : (7 : ZMod 811)^x = 1 :=
      pow_multiple (by decide +kernel : (7 : ZMod 811)^27 = 1) (dvd_trans (by decide) dx81)
    have h' := reduced 811
    rw [he, sub_self, mul_zero] at h'
    have hz := cancel_unit 267 (by decide : (267 : ZMod 811)*243 = 1) h'.symm
    rw [← h810, orderOf_dvd_iff_pow_eq_one]
    exact sub_eq_zero.mp hz
  have dx1944 : 1944 ∣ x := by
    have he : (3 : ZMod 3889)^y = 1 :=
      pow_multiple (by decide +kernel : (3 : ZMod 3889)^81 = 1) (dvd_trans (by decide) dy810)
    have h' := reduced 3889
    rw [he, sub_self, mul_zero] at h'
    have hz := cancel_unit 771 (by decide : (771 : ZMod 3889)*343 = 1) h'
    rw [← h1944, orderOf_dvd_iff_pow_eq_one]
    exact sub_eq_zero.mp hz
  have he : (7 : ZMod 729)^x = 1 :=
    pow_multiple (by decide +kernel : (7 : ZMod 729)^243 = 1) (dvd_trans (by decide) dx1944)
  have h' := reduced 729
  have h3 : (243 : ZMod 729)*3^y = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
    rw [pow_succ, mul_comm (3^k : ZMod 729), ← mul_assoc,
      show (243 : ZMod 729)*3 = 0 by decide, zero_mul]
  rw [he, sub_self, mul_zero, mul_sub, h3, mul_one] at h'
  exact (by decide : (0 : ZMod 729) ≠ 0-243) h'