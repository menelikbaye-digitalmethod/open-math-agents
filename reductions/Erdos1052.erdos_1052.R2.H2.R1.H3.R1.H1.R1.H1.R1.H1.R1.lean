import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @jannces
-- Proved in main: a Mersenne prime 2^m-1 with m at least 3 never divides 2^a+1, hence every
-- counted prime other than 3 divides 1+r for some non-Mersenne r in T (a supplier).
-- H1: each supplier r carries a bounded number of counted primes. H2: boundedly many suppliers.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

lemma mers_not_dvd (m a : ℕ) (hm : 3 ≤ m) : ¬ (2 ^ m - 1 ∣ 2 ^ a + 1) := by
  intro h
  have h1 : 2 ^ m ≡ 1 [MOD 2 ^ m - 1] := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' this]
  have h2 : 2 ^ a + 1 ≡ 2 ^ (a % m) + 1 [MOD 2 ^ m - 1] := by
    have : 2 ^ a = (2 ^ m) ^ (a / m) * 2 ^ (a % m) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [this]
    have := (h1.pow (a / m)).mul_right (2 ^ (a % m))
    rw [one_pow, one_mul] at this
    exact this.add_right 1
  have h3 : 2 ^ m - 1 ∣ 2 ^ (a % m) + 1 :=
    (Nat.modEq_zero_iff_dvd.mp ((h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))))
  have hr : a % m ≤ m - 1 := by
    have := Nat.mod_lt a (by omega : m > 0); omega
  have h4 : 2 ^ (a % m) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) hr
  have h5 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h6 : 4 ≤ 2 ^ (m - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 := Nat.le_of_dvd (by positivity) h3
  omega

lemma ordCompl_one {n : ℕ} (h : ordCompl[2] n = 1) : n = 2 ^ (n.factorization 2) := by
  have := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [h, mul_one] at this
  exact this.symm

lemma odd_prime_not_dvd_mers {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : ordCompl[2] (1 + r) = 1) : ¬ p ∣ 1 + r := by
  intro h
  rw [ordCompl_one hr] at h
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
  exact hp2 this

lemma mers_prime_not_dvd {p a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : ordCompl[2] (1 + p) = 1) : ¬ p ∣ 2 ^ a + 1 := by
  have e := ordCompl_one hr
  set m := (1 + p).factorization 2
  have hm : 3 ≤ m := by
    by_contra hc
    have := hp.two_le
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with h | h | h <;> rw [h] at e <;> norm_num at e <;> omega
  have : p = 2 ^ m - 1 := by omega
  rw [this]
  exact mers_not_dvd m a hm

lemma supplier {a : ℕ} {T : Finset ℕ} {p : ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hp : p ∈ T) (hp3 : p ≠ 3) (hpm : ordCompl[2] (1 + p) = 1)
    (hd : p ∣ (2 ^ a + 1) * ∏ r ∈ T, (1 + r)) :
    ∃ r ∈ T, ordCompl[2] (1 + r) ≠ 1 ∧ p ∣ 1 + r := by
  have hpp := (hT p hp).1
  rcases (Nat.Prime.dvd_mul hpp).mp hd with h | h
  · exact absurd h (mers_prime_not_dvd hpp hp3 hpm)
  · obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h
    refine ⟨r, hr, ?_, hdr⟩
    intro hrm
    exact odd_prime_not_dvd_mers hpp (hT p hp).2 hrm hdr

def H1 : Prop := ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      ∀ r ∈ T, (T.filter (fun p => ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r)).card ≤ M

def H2 : Prop := ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun r => ordCompl[2] (1 + r) ≠ 1 ∧
        ∃ p ∈ T, ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q j k hq hq2 hj hk1 hk2 hne
  obtain ⟨M1, hM1⟩ := h1 q j k hq hq2 hj hk1 hk2 hne
  obtain ⟨M2, hM2⟩ := h2 q j k hq hq2 hj hk1 hk2 hne
  refine ⟨1 + M2 * M1, ?_⟩
  intro a T ha hT he
  set Sup := T.filter (fun r => ordCompl[2] (1 + r) ≠ 1 ∧
        ∃ p ∈ T, ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r) with hSup
  have hsub : T.filter (fun p => ordCompl[2] (1 + p) = 1) ⊆
      insert 3 (Sup.biUnion (fun r => T.filter (fun p => ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r))) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    by_cases h3 : p = 3
    · rw [h3]; exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    have hd : p ∣ (2 ^ a + 1) * ∏ r ∈ T, (1 + r) := by
      rw [he]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp.1) _
    obtain ⟨r, hr, hrm, hdr⟩ := supplier (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) hp.1 h3 hp.2 hd
    rw [Finset.mem_biUnion]
    refine ⟨r, ?_, ?_⟩
    · rw [hSup, Finset.mem_filter]
      exact ⟨hr, hrm, p, hp.1, hp.2, hdr⟩
    · rw [Finset.mem_filter]
      exact ⟨hp.1, hp.2, hdr⟩
  calc (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card
      ≤ (insert 3 (Sup.biUnion (fun r => T.filter
          (fun p => ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r)))).card := Finset.card_le_card hsub
    _ ≤ (Sup.biUnion (fun r => T.filter
          (fun p => ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r))).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ r ∈ Sup, (T.filter (fun p => ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r)).card) + 1 := by
          gcongr; exact Finset.card_biUnion_le
    _ ≤ Sup.card * M1 + 1 := by
          gcongr
          have := Finset.sum_le_card_nsmul Sup
            (fun r => (T.filter (fun p => ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r)).card) M1
            (fun r hr => hM1 a T ha hT he r (Finset.mem_filter.mp hr).1)
          simpa using this
    _ ≤ M2 * M1 + 1 := by
          gcongr; exact hM2 a T ha hT he
    _ = 1 + M2 * M1 := by ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
