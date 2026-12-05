import OMAStatements.S_oeis_a307864

/-! Proof of the conjecture of OEIS A307864 (the argument behind the comments of A033181). Let N = 2n+1 be an
absolute Euler pseudoprime and p its least prime factor, N = p*m with m > 1.
* If p ∣ m, then x = m satisfies x^2 ≡ 0, so (1 + m)^n ≡ 1 + n*m (mod N), and 1 + m is coprime to N. Then
  1 + n*m ≡ 1 gives p ∣ n, impossible as p ∣ 2n+1; and 1 + n*m ≡ -1 gives m ∣ 2, impossible as N is odd.
* If p ∤ m, a base b with b^n ≡ -1 (mod N) gives, by the Chinese remainder theorem, c ≡ b (mod p), c ≡ 1 (mod m),
  coprime to N; c^n ≡ 1 (mod N) forces p ∣ 2 and c^n ≡ -1 (mod N) forces m ∣ 2, both impossible.
So b^n ≡ 1 (mod N) for every b coprime to N; conversely b^n ≡ 1 forces b coprime to N, and the count is phi(N). -/

namespace OMA.P_oeis_a307864

open OMA.S_oeis_a307864

lemma key (n : ℕ) (hodd : Odd (2 * n + 1)) (h1 : 1 < 2 * n + 1) (hnp : ¬ (2 * n + 1).Prime)
    (H : ∀ b : ℕ, Nat.Coprime b (2 * n + 1) →
      ((b : ZMod (2 * n + 1)) ^ n = 1 ∨ (b : ZMod (2 * n + 1)) ^ n = -1)) :
    ∀ b : ℕ, Nat.Coprime b (2 * n + 1) → (b : ZMod (2 * n + 1)) ^ n = 1 := by
  set N := 2 * n + 1 with hNdef
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hN1
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpN
    obtain ⟨k, hk⟩ := hodd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set m := N / p with hmdef
  have hNm : N = p * m := (Nat.mul_div_cancel' hpN).symm
  have hm1 : 1 < m := by
    rcases Nat.lt_or_ge 1 m with h | h
    · exact h
    · exfalso
      interval_cases m
      · omega
      · apply hnp; rw [hNm, mul_one]; exact hp
  have hm2 : m ≠ 2 := by
    intro h2
    obtain ⟨k, hk⟩ := hodd
    rw [h2] at hNm
    omega
  by_cases hpm : p ∣ m
  · -- p^2 ∣ N: no such N
    exfalso
    have hx : (m : ZMod N) * (m : ZMod N) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hNm]
      exact Nat.mul_dvd_mul_right hpm m
    have hpow : ∀ k : ℕ, (1 + (m : ZMod N)) ^ k = 1 + (k : ZMod N) * m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        push_cast
        linear_combination (k : ZMod N) * hx
    have hcop : Nat.Coprime (1 + m) N := by
      rw [hNm]
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.symm
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have : p ∣ 1 := (Nat.dvd_add_left hpm).mp hd
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      · rw [add_comm]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m)
    have hH := H (1 + m) hcop
    push_cast at hH
    rw [hpow n] at hH
    rcases hH with h | h
    · have h0 : ((n * m : ℕ) : ZMod N) = 0 := by push_cast; linear_combination h
      rw [ZMod.natCast_eq_zero_iff, hNm] at h0
      have hpn : p ∣ n := Nat.dvd_of_mul_dvd_mul_right (by omega) h0
      have : p ∣ 1 := by
        have h2n : p ∣ 2 * n := dvd_mul_of_dvd_right hpn 2
        exact (Nat.dvd_add_right h2n).mp hpN
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    · have h0 : ((n * m + 2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hmd : m ∣ n * m + 2 := dvd_trans (by rw [hNm]; exact dvd_mul_left m p) h0
      have h2 : m ∣ 2 := (Nat.dvd_add_right (dvd_mul_left m n)).mp hmd
      have := Nat.le_of_dvd (by norm_num) h2
      omega
  · have hcpm : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
    intro b hb
    rcases H b hb with h | h
    · exact h
    exfalso
    have hbn : N ∣ b ^ n + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h]; ring
    obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcpm b 1
    have hcp : Nat.Coprime c p := by
      have e := Nat.ModEq.gcd_eq hc1
      have hbp : Nat.Coprime b p := Nat.Coprime.coprime_dvd_right hpN hb
      exact e.trans hbp
    have hcm : Nat.Coprime c m := by
      have e := Nat.ModEq.gcd_eq hc2
      rw [Nat.Coprime, e]
      exact Nat.gcd_one_left m
    have hcN : Nat.Coprime c N := by rw [hNm]; exact Nat.Coprime.mul_right hcp hcm
    have hcbp : c ^ n ≡ b ^ n [MOD p] := Nat.ModEq.pow n hc1
    have hc1m : c ^ n ≡ 1 [MOD m] := by simpa using Nat.ModEq.pow n hc2
    rcases H c hcN with h' | h'
    · have hc1N : c ^ n ≡ 1 [MOD N] := by
        rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact h'
      rw [hNm] at hc1N
      have hc1p : c ^ n ≡ 1 [MOD p] := Nat.ModEq.of_mul_right m hc1N
      have hb1 : b ^ n ≡ 1 [MOD p] := hcbp.symm.trans hc1p
      have e2 : b ^ n + 1 ≡ 1 + 1 [MOD p] := Nat.ModEq.add_right 1 hb1
      have e0 : b ^ n + 1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_trans hpN hbn)
      have h2 : p ∣ 2 := Nat.modEq_zero_iff_dvd.mp (e2.symm.trans e0)
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    · have hcN1 : N ∣ c ^ n + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h']; ring
      have e2 : c ^ n + 1 ≡ 1 + 1 [MOD m] := Nat.ModEq.add_right 1 hc1m
      have e0 : c ^ n + 1 ≡ 0 [MOD m] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_trans (by rw [hNm]; exact dvd_mul_left m p) hcN1)
      have h2 : m ∣ 2 := Nat.modEq_zero_iff_dvd.mp (e2.symm.trans e0)
      have := Nat.le_of_dvd (by norm_num) h2
      omega

theorem main_proof : ∀ n : ℕ, IsAbsEulerPsp (2 * n + 1) → a n = Nat.totient (2 * n + 1) := by
  intro n ⟨hodd, h1, hnp, H⟩
  have hn : (2 * n + 1 - 1) / 2 = n := by omega
  rw [hn] at H
  have hk := key n hodd h1 hnp H
  have hn0 : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    norm_num at h1
  unfold a
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨⟨hb1, hbN⟩, hmod⟩
    refine ⟨hbN, ?_⟩
    have e := Nat.ModEq.gcd_eq hmod
    rw [Nat.gcd_one_left] at e
    exact ((Nat.coprime_pow_left_iff hn0 b (2 * n + 1)).mp e).symm
  · rintro ⟨hbN, hcop⟩
    refine ⟨⟨?_, hbN⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0
        rw [Nat.coprime_zero_right] at hcop
        omega
      · exact h0
    · have := hk b hcop.symm
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact this

end OMA.P_oeis_a307864

theorem OMA.solution : type_of% @OMA.S_oeis_a307864.main :=
  OMA.P_oeis_a307864.main_proof
