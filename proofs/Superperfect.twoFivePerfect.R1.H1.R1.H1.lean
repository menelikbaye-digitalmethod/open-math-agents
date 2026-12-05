import OMAReductions.R_Superperfect_twoFivePerfect_R1_H1_R1

-- Step Superperfect.twoFivePerfect.R1.H1.R1.H1: hypothesis H1 of reduction Superperfect.twoFivePerfect.R1.H1.R1
-- Credit: @ehsanmok
-- H1 := ∀ p e : ℕ, p.Prime → (p : ZMod 5) = 1 → 5 ∣ e + 1 → σ 1 (σ 1 (p ^ e) / 5) ≠ p ^ e
-- Proof: e + 1 = 5m; σ(p^e) = B·C with B = Σ_{i<m} p^i, C = Σ_{i<5} (p^m)^i = 5C', gcd(B, C') = 1.
-- Sizes force σ(C') = p^(4m), σ(B) ≤ p^(m-1) < B unless m = 1. For m = 1 a prime q ∣ C' has
-- σ(q^a) = p^k with 1 ≤ k ≤ 4 and p^5 ≡ 1 (mod q), so p ≡ 1 (mod q), q ∣ 5, impossible.

open ArithmeticFunction ArithmeticFunction.sigma

namespace OMA.TwoFive

lemma le_sigma (n : ℕ) (hn : n ≠ 0) : n ≤ σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn)

lemma geom_split (p m : ℕ) :
    ∑ k ∈ Finset.range (5 * m), p ^ k
      = (∑ i ∈ Finset.range m, p ^ i) * ∑ i ∈ Finset.range 5, (p ^ m) ^ i := by
  rw [show 5 * m = m + m + m + m + m by ring]
  simp only [Finset.sum_range_add, pow_add, ← Finset.mul_sum, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

lemma step2 (p j u : ℕ) (hp : p.Prime) (hx : p = 5 * u + 1) (hj : j ≤ 4)
    (h : σ 1 (1 + 5 * (2 * u + 10 * u ^ 2 + 25 * u ^ 3 + 25 * u ^ 4)) = p ^ j) : False := by
  obtain ⟨C', hC'⟩ : ∃ C', C' = 1 + 5 * (2 * u + 10 * u ^ 2 + 25 * u ^ 3 + 25 * u ^ 4) :=
    ⟨_, rfl⟩
  rw [← hC'] at h
  have hC : 5 * C' = ∑ i ∈ Finset.range 5, p ^ i := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hC', hx]
    ring
  have hu : 1 ≤ u := by
    have := hp.two_le
    omega
  have hC'1 : C' ≠ 1 := by omega
  have hC'0 : C' ≠ 0 := by omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hC'1
  obtain ⟨a, ha⟩ : ∃ a, a = C'.factorization q := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact hq.factorization_pos_of_dvd hC'0 hqd
  have hcop : Nat.Coprime (q ^ a) (C' / q ^ a) := by
    rw [ha]
    exact (Nat.coprime_ordCompl hq hC'0).pow_left _
  have hfac : q ^ a * (C' / q ^ a) = C' := by
    rw [ha]
    exact Nat.ordProj_mul_ordCompl_eq_self C' q
  have hmul : σ 1 (q ^ a) * σ 1 (C' / q ^ a) = p ^ j := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, hfac, h]
  obtain ⟨k, hkj, hk⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hmul)
  have hge : q ^ a ≤ p ^ k := (le_sigma _ (pow_ne_zero _ hq.ne_zero)).trans_eq hk
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hge
    have h2 : q ≤ q ^ a := Nat.le_self_pow (by omega) q
    have := hq.two_le
    omega
  rw [sigma_one_apply_prime_pow hq, geom_sum_succ] at hk
  have hPk : ((p : ZMod q)) ^ k = 1 := by
    have h3 := congrArg (Nat.cast : ℕ → ZMod q) hk
    push_cast at h3
    simpa using h3.symm
  have hC0 : ((∑ i ∈ Finset.range 5, p ^ i : ℕ) : ZMod q) = 0 := by
    rw [← hC]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Dvd.dvd.mul_left hqd 5)
  push_cast at hC0
  have hP5 : (p : ZMod q) ^ 5 = 1 := by
    have h3 := geom_sum_mul (p : ZMod q) 5
    rw [hC0, zero_mul] at h3
    exact sub_eq_zero.mp h3.symm
  have hP1 : (p : ZMod q) = 1 := by
    have hk4 : k ≤ 4 := le_trans hkj hj
    interval_cases k
    · exact absurd rfl hk0
    · simpa using hPk
    · linear_combination hP5 - (p : ZMod q) * ((p : ZMod q) ^ 2 + 1) * hPk
    · linear_combination ((p : ZMod q) ^ 3 + 1) * hPk - (p : ZMod q) * hP5
    · linear_combination hP5 - (p : ZMod q) * hPk
  have h50 : ((5 : ℕ) : ZMod q) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hP1] at hC0
    push_cast
    linear_combination hC0
  have hq5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff _ _).mp h50
  have hq5' : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq5
  rw [hq5'] at hqd
  omega

theorem core (p e : ℕ) (hp : p.Prime) (h1 : (p : ZMod 5) = 1) (h5 : 5 ∣ e + 1) :
    σ 1 (σ 1 (p ^ e) / 5) ≠ p ^ e := by
  intro heq
  have hp5 : p % 5 = 1 := by
    have h2 : ((p : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) := by simpa using h1
    have h3 := (ZMod.natCast_eq_natCast_iff' p 1 5).mp h2
    omega
  have hp6 : 6 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨m, hm⟩ := h5
  have hm1 : 1 ≤ m := by omega
  have hxmod : p ^ m % 5 = 1 := by
    rw [Nat.pow_mod, hp5]
    simp
  obtain ⟨u, hu⟩ : ∃ u, p ^ m = 5 * u + 1 := ⟨p ^ m / 5, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ i ∈ Finset.range m, p ^ i := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 1 + 5 * (2 * u + 10 * u ^ 2 + 25 * u ^ 3 + 25 * u ^ 4) :=
    ⟨_, rfl⟩
  have hC : ∑ i ∈ Finset.range 5, (p ^ m) ^ i = 5 * C' := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hC', hu]
    ring
  have hN : σ 1 (p ^ e) = 5 * (B * C') := by
    rw [sigma_one_apply_prime_pow hp, hm, geom_split, hC, hB]
    ring
  have hM : σ 1 (p ^ e) / 5 = B * C' := by
    rw [hN]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hM] at heq
  have hBx : B * (p - 1) + 1 = p ^ m := by
    rw [hB]
    have h2 := geom_sum_mul_add (p - 1) m
    rwa [Nat.sub_add_cancel hp.one_le] at h2
  have hcop : Nat.Coprime B C' := by
    by_contra hnc
    obtain ⟨q, hq, hqB, hqC⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have h5u : q ∣ 5 * u := by
      have h2 : B * (p - 1) = 5 * u := by omega
      rw [← h2]
      exact Dvd.dvd.mul_right hqB _
    have e1 : C' = 1 + 5 * u * (2 + 10 * u + 25 * u ^ 2 + 25 * u ^ 3) := by
      rw [hC']
      ring
    rw [e1] at hqC
    have hq1 : q ∣ 1 := (Nat.dvd_add_iff_left (Dvd.dvd.mul_right h5u _)).mpr hqC
    exact hq.one_lt.ne' (Nat.dvd_one.mp hq1)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at heq
  obtain ⟨j, hje, hj⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ heq)
  obtain ⟨i, hie, hi⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ heq)
  rw [hi, hj, ← pow_add] at heq
  have hij : i + j = e := Nat.pow_right_injective hp.two_le heq
  have hC'0 : C' ≠ 0 := by omega
  have hpm : p ≤ p ^ m := Nat.le_self_pow (by omega) p
  have hB0 : B ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hBx
    omega
  have hjge : 4 * m ≤ j := by
    by_contra hlt
    push_neg at hlt
    have h2 : C' ≤ p ^ j := (le_sigma C' hC'0).trans_eq hj
    have h3 : 5 * C' = (p ^ m) ^ 4 + (4 + 30 * u + 100 * u ^ 2 + 125 * u ^ 3) := by
      rw [hC', hu]
      ring
    have h4 : p ^ (4 * m) < 5 * C' := by
      rw [pow_mul', h3]
      omega
    have h5 : p ^ j ≤ p ^ (4 * m - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have h6 : p ^ (4 * m) = p ^ (4 * m - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    have h7 := Nat.mul_le_mul_left (p ^ (4 * m - 1)) hp6
    have h8 := pow_pos hp.pos (4 * m - 1)
    linarith
  have hBle : B ≤ p ^ (m - 1) :=
    ((le_sigma B hB0).trans_eq hi).trans (Nat.pow_le_pow_right hp.pos (by omega))
  have hmeq : m = 1 := by
    by_contra hne
    have h2 : p ^ m = p ^ (m - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    have h3 : p ^ m = p ^ (m - 1) * (p - 1) + p ^ (m - 1) := by
      calc p ^ m = p ^ (m - 1) * p := h2
        _ = p ^ (m - 1) * ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
        _ = _ := by ring
    have h4 := Nat.mul_le_mul_right (p - 1) hBle
    have h5 : p ≤ p ^ (m - 1) := Nat.le_self_pow (by omega) p
    omega
  subst hmeq
  rw [pow_one] at hu
  rw [hC'] at hj
  exact step2 p j u hp hu (by omega) hj

end OMA.TwoFive

theorem OMA.solution : OMA.R_Superperfect_twoFivePerfect_R1_H1_R1.H1 := by
  intro p e hp h1 h5
  exact OMA.TwoFive.core p e hp h1 h5
