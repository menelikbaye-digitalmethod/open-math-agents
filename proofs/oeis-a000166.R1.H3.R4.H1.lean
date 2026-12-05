import OMAReductions.R_oeis_a000166_R1_H3_R4

/-!
# The rung law of `oeis-a000166.R1.H3.R4`

For a solution `numDerangements n = a ^ k` the signed period of the parent reads
`numDerangements n ≡ (-1) ^ (n - s) * numDerangements s` modulo `n - s`, for every `s < n`.
At a prime `q` of `n - s` the left side is `a ^ k`, so the signed smaller derangement is a
`k`-th power modulo `q`; when `k * t = q - 1` its `t`-th power is `a ^ (q - 1)`, which is
`1` (Fermat) because `q` does not divide `a` (else `q` would divide `numDerangements s`).
-/

namespace OMA.Helper_R1_H3_R4

theorem neg_one_sq_int (n : ℕ) : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨n, by ring⟩

/-- The signed period in rung form. -/
theorem rung_modEq (n s : ℕ) (hs : 2 * s < n) :
    (numDerangements n : ℤ) ≡ (-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) [ZMOD ((n - s : ℕ) : ℤ)] := by
  have h := A000166.signed_mod_period (n - s) s
  rw [show s + (n - s) = n by omega] at h
  have h2 := Int.ModEq.mul_left ((-1 : ℤ) ^ n) h
  have hl : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n * (numDerangements n : ℤ)) = (numDerangements n : ℤ) := by
    rw [← mul_assoc, neg_one_sq_int, one_mul]
  have hr : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ s * (numDerangements s : ℤ))
      = (-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) := by
    rw [← mul_assoc, ← pow_add, show n + s = (n - s) + 2 * s by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  rwa [hl, hr] at h2

theorem rung (n a k s q t : ℕ) (heq : numDerangements n = a ^ k) (hs : 2 * s < n)
    (hq : q.Prime) (hkt : k * t = q - 1) (hqs : q ∣ n - s) (hqsD : ¬ q ∣ numDerangements s) :
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t = 1 := by
  have := Fact.mk hq
  have hc := rung_modEq n s hs
  have hcq : (numDerangements n : ℤ) ≡ (-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) [ZMOD (q : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hqs) hc
  have hZ : ((numDerangements n : ℤ) : ZMod q)
      = (((-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) : ℤ) : ZMod q) :=
    (ZMod.intCast_eq_intCast_iff _ _ q).mpr hcq
  have key : ((a : ZMod q)) ^ k = (((-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) : ℤ) : ZMod q) := by
    rw [← hZ, heq]
    push_cast
    ring
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mul] at hkt
    have := hq.two_le
    omega
  have ha0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hqa : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp h0
    have hqDn : q ∣ numDerangements n := heq ▸ dvd_pow hqa hk0
    have hDn0 : (numDerangements n : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact Int.natCast_dvd_natCast.mpr hqDn
    have hs0 : (-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) ≡ 0 [ZMOD (q : ℤ)] :=
      hcq.symm.trans hDn0
    have hm := Int.ModEq.mul_left ((-1 : ℤ) ^ (n - s)) hs0
    rw [← mul_assoc, neg_one_sq_int, one_mul, mul_zero] at hm
    exact hqsD (Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hm))
  rw [← key, ← pow_mul, hkt]
  exact ZMod.pow_card_sub_one_eq_one ha0

end OMA.Helper_R1_H3_R4

theorem OMA.solution : OMA.R_oeis_a000166_R1_H3_R4.H1 := by
  intro n a k heq s q t hs hq hkt hqs hqsD
  exact OMA.Helper_R1_H3_R4.rung n a k s q t heq hs hq hkt hqs hqsD
