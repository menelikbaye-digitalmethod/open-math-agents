import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1
-- Credit: @jack-uf
--
-- Proves padicValNat 2 n <= 19 for all 11 primes z in
-- {131, 137, 173, 199, 211, 229, 271, 307, 331, 337, 367} when padicValNat 2 n = 2 mod 4.
-- Method:
--   1. Pull 8191 out of mersenne_bound (tail <= 32768/32767 for Mersenne primes >= 2^17-1).
--   2. Split case3_iv (7, 13, 103 in P) on 823 in P vs 823 not in P, raising the uniform
--      leaf-mass budget across all four cases (ii, iii, ivb, iva) to 25108/25000 = 1.00432.
--   3. Eight primes (131, 137, 173, 271, 307, 331, 337, 367) fit directly inside 25108/25000
--      via zmass_two (X = 10^6, J = 2).
--   4. The remaining three primes (199, 211, 229) fit well below 25108/25000 once their
--      leading leaf q0 = 2*z - 1 (397, 421, 457) is separated out of zleaf_mass so it uses
--      its tightened Graham path weight beta(q0) instead of (q0+1)/(q0-1).

namespace Erdos1052H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound zleaf_form filter_mem_singleton B_nonneg master_gen
  three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 hiding H1 H2 H3 main

private theorem mersenne_small5 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  by_cases h8 : q < 8191
  · rcases mersenne_small hq hk h8 with rfl | rfl | rfl | rfl <;> omega
  · have hk13 : 13 ≤ k := by
      by_contra h
      have : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hk17 : k < 17 := by
      by_contra h
      have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k
    · omega
    · have hq14 : q = 16383 := by omega
      subst hq14; norm_num at hq
    · have hq15 : q = 32767 := by omega
      subst hq15; norm_num at hq
    · have hq16 : q = 65535 := by omega
      subst hq16; norm_num at hq

private theorem mersenne_bound5 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤ β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small5 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d, e⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity

private theorem child_cases_z {N c z : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N ∨ 2 * c * z ≤ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo
      rw [h] at h'
      exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    by_cases hqz : (k / 2 ^ k.factorization 2).minFac = z
    · right
      have hzo : z ≤ k / 2 ^ k.factorization 2 := hqz ▸ Nat.minFac_le hopos
      calc 2 * c * z = c * (2 * z) := by ring
        _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hzo)
        _ ≤ c * k := Nat.mul_le_mul_left _ h2o
    · left
      have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
        hmin _ hq hq2 hqz ((hqo.trans hok).mul_left c)
      have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
      calc 2 * c * c = c * (2 * c) := by ring
        _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
        _ ≤ c * k := Nat.mul_le_mul_left _ h2o

private theorem R103_no823 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 103 ≤ c') (hne : p ≠ 823) : 13183 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 103 * 2 ^ 7 ≤ 103 * 2 ^ i := Nat.mul_le_mul_left 103 h1
      omega
    have hp_eq : p = 103 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne; first | (norm_num at hne; done) | (norm_num at hp))
  · clear h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R823_ge131 {p z : ℕ} (hz : 131 ≤ z) (hp : p.Prime) (hd : 823 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 823 ≤ c') : 215625 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 823 * 2 ^ 9 ≤ 823 * 2 ^ i := Nat.mul_le_mul_left 823 h1
      omega
    have hp_eq : p = 823 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2 hz
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

theorem R397_199 {p : ℕ} (hp : p.Prime) (hd : 397 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 199 → c' ∣ p + 1 → 397 ≤ c') : 12703 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 397 * 2 ^ 5 ≤ 397 * 2 ^ i := Nat.mul_le_mul_left 397 h1
      omega
    have hp_eq : p = 397 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

theorem R421_211 {p : ℕ} (hp : p.Prime) (hd : 421 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 211 → c' ∣ p + 1 → 421 ≤ c') : 53887 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 421 * 2 ^ 7 ≤ 421 * 2 ^ i := Nat.mul_le_mul_left 421 h1
      omega
    have hp_eq : p = 421 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

set_option maxHeartbeats 800000 in
theorem R457_229 {p : ℕ} (hp : p.Prime) (hd : 457 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 229 → c' ∣ p + 1 → 457 ≤ c') : 209305 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 457 * 2 ^ 9 ≤ 457 * 2 ^ i := Nat.mul_le_mul_left 457 h1
      omega
    have hp_eq : p = 457 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

private theorem master_leaf_q0 {m K K' q0 : ℕ} {N P : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → q0 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ R)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191 ∧ 1 ≤ β q0)
    (hfin : 1048577 / 1048576 * (R * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  set Z := (P.filter (fun q => g q ∉ P)).filter
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1)
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℚ, Λ = ∏ q ∈ Z.erase q0, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := ⟨_, rfl⟩
  have hΛ0 : (0 : ℚ) ≤ Λ := by
    rw [hΛdef]
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)).le.trans
        (hB q (hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)).2
  have hβq0 : (0 : ℚ) ≤ β q0 := by linarith [h1.2.2.2.2.2]
  have hzleaves : ∏ q ∈ Z, β q ≤ β q0 * Λ := by
    by_cases hq0 : q0 ∈ Z
    · rw [← Finset.mul_prod_erase Z β hq0, hΛdef]
      refine mul_le_mul_of_nonneg_left ?_ hβq0
      exact Finset.prod_le_prod
        (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)).le)
        (fun q hq => (hB q (hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)).2)
    · have hΛeq : Λ = ∏ q ∈ Z, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
        rw [hΛdef, Finset.erase_eq_of_notMem hq0]
      have hle : ∏ q ∈ Z, β q ≤ Λ := by
        rw [hΛeq]
        exact Finset.prod_le_prod
          (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
          (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)
      calc ∏ q ∈ Z, β q ≤ 1 * Λ := by linarith
        _ ≤ β q0 * Λ := mul_le_mul_of_nonneg_right h1.2.2.2.2.2 hΛ0
  have hΛK : (K' : ℚ) / K * Λ ≤ R := by
    rw [hΛdef]
    refine hKK.2 (Z.erase q0)
      (fun q hq => hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)
      (fun h => (Finset.mem_erase.mp h).1 rfl)
      (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)
    refine ⟨hleaf q hqL, ?_⟩
    rintro ⟨k, hk⟩
    apply hne
    have h2 : (2 ^ k).factorization 2 = k := by
      rw [Nat.Prime.factorization_pow Nat.prime_two]
      simp
    rw [hk, h2, Nat.div_self (Nat.two_pow_pos k)]
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
    refine mersenne_bound5 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩)
      ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
    obtain ⟨a, b, c, d, e, _⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (β q0 * Λ) * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ (mul_nonneg hβq0 hΛ0)
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * ((K' : ℚ) / K) :=
    mul_le_mul_of_nonneg_right hT hKr0
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
  have hD : (K' : ℚ) / K * Λ * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767))) ≤
      R * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767))) :=
    mul_le_mul_of_nonneg_right hΛK (mul_nonneg hβq0 hM0)
  have hfinal : (2 : ℚ) ≤
      1048577 / 1048576 * (R * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 1048577 / 1048576 * ((K' : ℚ) / K) *
          ((β q0 * Λ) * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767))) := hC
      _ = 1048577 / 1048576 * ((K' : ℚ) / K * Λ *
          (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)))) := by ring
      _ ≤ 1048577 / 1048576 * (R * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  linarith

private theorem not_mem_31 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) : 31 ∉ P := by
  intro h31
  have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h13
    · exact h31
  have h := S_abund hP (K_pos hN hK) hKK E hsub
  revert h
  decide

private theorem not_mem_127 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) : 127 ∉ P := by
  intro h127
  have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h13
    · exact h103
    · exact h127
  have h := S_abund hP (K_pos hN hK) hKK E hsub
  revert h
  decide

-- Unified 4-case dispatcher for any single repeated prime z >= 131 with budget 25108/25000.
-- Supports both direct primes (q0 = 2, bq0 = 1) and q0-tightened primes (q0 = 2*z - 1).
private theorem big_H1 {m K K' z q0 : ℕ} {P : Finset ℕ} {R bq0 : ℚ}
    (hz131 : 131 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ y ∈ ({z} : Finset ℕ), y.Prime ∧ 128 ≤ y ∧ ({z} : Finset ℕ).card + 3 ≤ y)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({z} : Finset ℕ))
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → q0 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ R)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2)
    (hq0_ne : q0 ≠ 3 ∧ q0 ≠ 5 ∧ q0 ≠ 7 ∧ q0 ≠ 13 ∧ q0 ≠ 31 ∧ q0 ≠ 103 ∧ q0 ≠ 127 ∧ q0 ≠ 823 ∧ q0 ≠ 8191)
    (hbq0_1 : 1 ≤ bq0)
    (hbq0_B : q0 ∈ P → 1 + 1 / (q0 : ℚ) ≤ bq0 ∧ bq0 ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1))
    (hbq0_step : ∀ p ∈ P, q0 ∈ P → q0 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → q0 ≤ c') →
      (1 + 1 / (q0 : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ bq0)
    (hBR : R * bq0 ≤ 25108 / 25000) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 13 h13 (by norm_num)
    have h31 : 31 ∉ P := not_mem_31 hP hN hK hKK.1 E h3 h5 h7 h13
    by_cases h103 : 103 ∈ P
    · have h127 : 127 ∉ P := not_mem_127 hP hN hK hKK.1 E h3 h5 h7 h13 h103
      by_cases h823 : 823 ∈ P
      · -- case3_iva: 7, 13, 103, 823 in P
        obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
            if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (215626 / 215624)))) else
            if p = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (215626 / 215624))) else
            if p = 103 then 104 / 103 * (824 / 823 * (215626 / 215624)) else
            if p = 823 then 824 / 823 * (215626 / 215624) else
            if p = 31 then 1 else if p = 127 then 1 else
            if p = q0 then bq0 else
            ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
        have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
        have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
        have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (215626 / 215624)))) := by rw [hβ]; norm_num
        have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (215626 / 215624))) := by rw [hβ]; norm_num
        have b103 : β 103 = 104 / 103 * (824 / 823 * (215626 / 215624)) := by rw [hβ]; norm_num
        have b823 : β 823 = 824 / 823 * (215626 / 215624) := by rw [hβ]; norm_num
        have b31 : β 31 = 1 := by rw [hβ]; norm_num
        have b127 : β 127 = 1 := by rw [hβ]; norm_num
        have b8191 : β 8191 = 8192 / 8190 := by
          rw [hβ, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg hq0_ne.2.2.2.2.2.2.2.2.symm]; norm_num
        have bq0e : β q0 = bq0 := by
          rw [hβ, if_neg hq0_ne.1, if_neg hq0_ne.2.1, if_neg hq0_ne.2.2.1, if_neg hq0_ne.2.2.2.1,
            if_neg hq0_ne.2.2.2.2.2.1, if_neg hq0_ne.2.2.2.2.2.2.2.1, if_neg hq0_ne.2.2.2.2.1,
            if_neg hq0_ne.2.2.2.2.2.2.1, if_pos rfl]
        have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 →
            c ≠ q0 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
          fun c e3 e5 e7 e13 e103 e823 e31 e127 eq0 => by
            rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823,
              if_neg e31, if_neg e127, if_neg eq0]
        have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3
          · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5
          · subst e5; rw [b5]; norm_num
          by_cases e7 : p = 7
          · subst e7; rw [b7]; norm_num
          by_cases e13 : p = 13
          · subst e13; rw [b13]; norm_num
          by_cases e103 : p = 103
          · subst e103; rw [b103]; norm_num
          by_cases e823 : p = 823
          · subst e823; rw [b823]; norm_num
          by_cases e31 : p = 31
          · subst e31; exact absurd hp h31
          by_cases e127 : p = 127
          · subst e127; exact absurd hp h127
          by_cases eq0 : p = q0
          · subst p; rw [bq0e]; exact hbq0_B hp
          rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 eq0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
        refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
        · intro p hp c hc hd hmin hne
          by_cases e3 : c = 3
          · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
          by_cases e5 : c = 5
          · subst e5; exact absurd hd (T5 p hp)
          by_cases e7 : c = 7
          · subst e7
            obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
            rw [b7, b13]; norm_num
          by_cases e13 : c = 13
          · subst e13
            obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 103 h103 hd (by norm_num)
            rw [b13, b103]; norm_num
          by_cases e103 : c = 103
          · subst e103
            obtain rfl : p = 823 := S2 103 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 823 h823 hd (by norm_num)
            rw [b103, b823]; norm_num
          by_cases e823 : c = 823
          · subst e823
            have hge : 215625 ≤ p := R823_ge131 hz131 (hP p hp).1 hd
              (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
            rw [b823]; exact step_ge (t := 215625) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e31 : c = 31
          · subst e31; exact absurd hc h31
          by_cases e127 : c = 127
          · subst e127; exact absurd hc h127
          by_cases eq0 : c = q0
          · subst c; rw [bq0e]
            exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans (hbq0_step p hp hc hd hmin)
          exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 eq0) hne
        · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31],
            by rw [b127], by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
        · rw [b3, b7, b31, b127, b8191, bq0e]
          calc 1048577 / 1048576 * (R * (bq0 * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (215626 / 215624))))) * 1 * 1 * (8192 / 8190)) * (32768 / 32767))))
              = (R * bq0) * (1048577 / 1048576 * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (215626 / 215624))))) * 1 * 1 * (8192 / 8190)) * (32768 / 32767))) := by ring
            _ ≤ (25108 / 25000) * (1048577 / 1048576 * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (215626 / 215624))))) * 1 * 1 * (8192 / 8190)) * (32768 / 32767))) :=
                mul_le_mul_of_nonneg_right hBR (by norm_num)
            _ < 2 := by norm_num
      · -- case3_ivb: 7, 13, 103 in P, 823 not in P
        obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
            if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) else
            if p = 13 then 14 / 13 * (104 / 103 * (13184 / 13182)) else
            if p = 103 then 104 / 103 * (13184 / 13182) else
            if p = 31 then 1 else if p = 127 then 1 else
            if p = q0 then bq0 else
            ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
        have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
        have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
        have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) := by rw [hβ]; norm_num
        have b13 : β 13 = 14 / 13 * (104 / 103 * (13184 / 13182)) := by rw [hβ]; norm_num
        have b103 : β 103 = 104 / 103 * (13184 / 13182) := by rw [hβ]; norm_num
        have b31 : β 31 = 1 := by rw [hβ]; norm_num
        have b127 : β 127 = 1 := by rw [hβ]; norm_num
        have b8191 : β 8191 = 8192 / 8190 := by
          rw [hβ, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg hq0_ne.2.2.2.2.2.2.2.2.symm]; norm_num
        have bq0e : β q0 = bq0 := by
          rw [hβ, if_neg hq0_ne.1, if_neg hq0_ne.2.1, if_neg hq0_ne.2.2.1, if_neg hq0_ne.2.2.2.1,
            if_neg hq0_ne.2.2.2.2.2.1, if_neg hq0_ne.2.2.2.2.1, if_neg hq0_ne.2.2.2.2.2.2.1, if_pos rfl]
        have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 →
            c ≠ q0 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
          fun c e3 e5 e7 e13 e103 e31 e127 eq0 => by
            rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127, if_neg eq0]
        have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3
          · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5
          · subst e5; rw [b5]; norm_num
          by_cases e7 : p = 7
          · subst e7; rw [b7]; norm_num
          by_cases e13 : p = 13
          · subst e13; rw [b13]; norm_num
          by_cases e103 : p = 103
          · subst e103; rw [b103]; norm_num
          by_cases e31 : p = 31
          · subst e31; exact absurd hp h31
          by_cases e127 : p = 127
          · subst e127; exact absurd hp h127
          by_cases eq0 : p = q0
          · subst p; rw [bq0e]; exact hbq0_B hp
          rw [bd p e3 e5 e7 e13 e103 e31 e127 eq0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
        refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
        · intro p hp c hc hd hmin hne
          by_cases e3 : c = 3
          · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
          by_cases e5 : c = 5
          · subst e5; exact absurd hd (T5 p hp)
          by_cases e7 : c = 7
          · subst e7
            obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
            rw [b7, b13]; norm_num
          by_cases e13 : c = 13
          · subst e13
            obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 103 h103 hd (by norm_num)
            rw [b13, b103]; norm_num
          by_cases e103 : c = 103
          · subst e103
            have hge : 13183 ≤ p := R103_no823 (hP p hp).1 hd
              (fun c' h1 h2 h3 => if hcN : c' ∈ ({z} : Finset ℕ) then by have := (hN c' hcN).2.1; omega
                else hmin c' h1 h2 hcN h3)
              (fun h => h823 (h ▸ hp))
            rw [b103]; exact step_ge (t := 13183) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e31 : c = 31
          · subst e31; exact absurd hc h31
          by_cases e127 : c = 127
          · subst e127; exact absurd hc h127
          by_cases eq0 : c = q0
          · subst c; rw [bq0e]
            exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans (hbq0_step p hp hc hd hmin)
          exact absurd (bd c e3 e5 e7 e13 e103 e31 e127 eq0) hne
        · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31],
            by rw [b127], by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
        · rw [b3, b7, b31, b127, b8191, bq0e]
          calc 1048577 / 1048576 * (R * (bq0 * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182)))) * 1 * 1 * (8192 / 8190)) * (32768 / 32767))))
              = (R * bq0) * (1048577 / 1048576 * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182)))) * 1 * 1 * (8192 / 8190)) * (32768 / 32767))) := by ring
            _ ≤ (25108 / 25000) * (1048577 / 1048576 * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182)))) * 1 * 1 * (8192 / 8190)) * (32768 / 32767))) :=
                mul_le_mul_of_nonneg_right hBR (by norm_num)
            _ < 2 := by norm_num
    · -- case3_iii: 7, 13 in P, 103 not in P
      have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
      have h17 : 17 ∉ P := fun h => by have := T3 17 h (by norm_num); omega
      have h43 : 43 ∉ P := fun h => h11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 43 h (by norm_num))
      obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
          if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else
          if p = 13 then 14 / 13 * (1664 / 1662) else if p = 31 then 1 else
          if p = 127 then 128 / 127 * (32258 / 32256) else
          if p = q0 then bq0 else
          ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
      have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
      have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
      have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
      have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
      have b31 : β 31 = 1 := by rw [hβ]; norm_num
      have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
      have b8191 : β 8191 = 8192 / 8190 := by
        rw [hβ, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_neg hq0_ne.2.2.2.2.2.2.2.2.symm]; norm_num
      have bq0e : β q0 = bq0 := by
        rw [hβ, if_neg hq0_ne.1, if_neg hq0_ne.2.1, if_neg hq0_ne.2.2.1, if_neg hq0_ne.2.2.2.1,
          if_neg hq0_ne.2.2.2.2.1, if_neg hq0_ne.2.2.2.2.2.2.1, if_pos rfl]
      have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → c ≠ q0 →
          β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
        fun c e3 e5 e7 e13 e31 e127 eq0 => by
          rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127, if_neg eq0]
      have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3
        · subst e3; rw [b3]; norm_num
        by_cases e5 : p = 5
        · subst e5; rw [b5]; norm_num
        by_cases e7 : p = 7
        · subst e7; rw [b7]; norm_num
        by_cases e13 : p = 13
        · subst e13; rw [b13]; norm_num
        by_cases e31 : p = 31
        · subst e31; exact absurd hp h31
        by_cases e127 : p = 127
        · subst e127; rw [b127]; norm_num
        by_cases eq0 : p = q0
        · subst p; rw [bq0e]; exact hbq0_B hp
        rw [bd p e3 e5 e7 e13 e31 e127 eq0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
      refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
      · intro p hp c hc hd hmin hne
        by_cases e3 : c = 3
        · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
        by_cases e5 : c = 5
        · subst e5; exact absurd hd (T5 p hp)
        by_cases e7 : c = 7
        · subst e7
          obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
          rw [b7, b13]; norm_num
        by_cases e13 : c = 13
        · subst e13
          have hge : 1663 ≤ p := R13 (hP p hp).1 hd
            (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
            (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
            (fun h => by have := hmin 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
            (fun h => by have := hmin 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
            (fun h => h17 (S1 17 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
            (fun h => h43 (S1 43 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
            (S4b 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
            (fun h => h103 (h ▸ hp))
          rw [b13]; exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
        by_cases e31 : c = 31
        · subst e31; exact absurd hc h31
        by_cases e127 : c = 127
        · subst e127
          have hge : 32257 ≤ p := R127 (hP p hp).1 hd
            (fun c' h1 h2 h3 => if hcN : c' ∈ ({z} : Finset ℕ) then by have := (hN c' hcN).2.1; omega
              else hmin c' h1 h2 hcN h3)
          rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
        by_cases eq0 : c = q0
        · subst c; rw [bq0e]
          exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans (hbq0_step p hp hc hd hmin)
        exact absurd (bd c e3 e5 e7 e13 e31 e127 eq0) hne
      · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31],
          by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
      · rw [b3, b7, b31, b127, b8191, bq0e]
        calc 1048577 / 1048576 * (R * (bq0 * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (32258 / 32256)) * (8192 / 8190)) * (32768 / 32767))))
            = (R * bq0) * (1048577 / 1048576 * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (32258 / 32256)) * (8192 / 8190)) * (32768 / 32767))) := by ring
          _ ≤ (25108 / 25000) * (1048577 / 1048576 * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (32258 / 32256)) * (8192 / 8190)) * (32768 / 32767))) :=
              mul_le_mul_of_nonneg_right hBR (by norm_num)
          _ < 2 := by norm_num
  · -- case3_ii: 13 not in P
    obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
        if p = 7 then 8 / 7 * (224 / 222) else if p = 127 then 128 / 127 * (32258 / 32256) else
        if p = q0 then bq0 else
        ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
    have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
    have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
    have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
    have b31 : β 31 = 16 / 15 := by
      rw [hβ, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg hq0_ne.2.2.2.2.1.symm]; norm_num
    have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
    have b8191 : β 8191 = 8192 / 8190 := by
      rw [hβ, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg hq0_ne.2.2.2.2.2.2.2.2.symm]; norm_num
    have bq0e : β q0 = bq0 := by
      rw [hβ, if_neg hq0_ne.1, if_neg hq0_ne.2.1, if_neg hq0_ne.2.2.1, if_neg hq0_ne.2.2.2.2.2.2.1, if_pos rfl]
    have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 → c ≠ q0 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
      fun c e3 e5 e7 e127 eq0 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e127, if_neg eq0]
    have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3
      · subst e3; rw [b3]; norm_num
      by_cases e5 : p = 5
      · subst e5; rw [b5]; norm_num
      by_cases e7 : p = 7
      · subst e7; rw [b7]; norm_num
      by_cases e127 : p = 127
      · subst e127; rw [b127]; norm_num
      by_cases eq0 : p = q0
      · subst p; rw [bq0e]; exact hbq0_B hp
      rw [bd p e3 e5 e7 e127 eq0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
    · intro p hp c hc hd hmin hne
      by_cases e3 : c = 3
      · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
      by_cases e5 : c = 5
      · subst e5; exact absurd hd (T5 p hp)
      by_cases e7 : c = 7
      · subst e7
        have hge : 223 ≤ p := R7 (hP p hp).1 hd
          (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
          (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
          (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
          (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
          (fun h => h13 (h ▸ hp))
        rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e127 : c = 127
      · subst e127
        have hge : 32257 ≤ p := R127 (hP p hp).1 hd
          (fun c' h1 h2 h3 => if hcN : c' ∈ ({z} : Finset ℕ) then by have := (hN c' hcN).2.1; omega
            else hmin c' h1 h2 hcN h3)
        rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases eq0 : c = q0
      · subst c; rw [bq0e]
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans (hbq0_step p hp hc hd hmin)
      exact absurd (bd c e3 e5 e7 e127 eq0) hne
    · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num,
        by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
    · rw [b3, b7, b31, b127, b8191, bq0e]
      calc 1048577 / 1048576 * (R * (bq0 * (((8 / 5 : ℚ) * (8 / 7 * (224 / 222)) * (16 / 15) * (128 / 127 * (32258 / 32256)) * (8192 / 8190)) * (32768 / 32767))))
          = (R * bq0) * (1048577 / 1048576 * (((8 / 5 : ℚ) * (8 / 7 * (224 / 222)) * (16 / 15) * (128 / 127 * (32258 / 32256)) * (8192 / 8190)) * (32768 / 32767))) := by ring
        _ ≤ (25108 / 25000) * (1048577 / 1048576 * (((8 / 5 : ℚ) * (8 / 7 * (224 / 222)) * (16 / 15) * (128 / 127 * (32258 / 32256)) * (8192 / 8190)) * (32768 / 32767))) :=
            mul_le_mul_of_nonneg_right hBR (by norm_num)
        _ < 2 := by norm_num

-- Direct wrapper (q0 = 2, bq0 = 1) for primes whose raw leaf mass is <= 25108/25000.
theorem le_nineteen_direct {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzlo : 131 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 25108 / 25000)
    (h4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  by_contra hcon
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hcon h4
  have hm : 20 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hzq : (128 : ℚ) ≤ z := by exact_mod_cast (by omega : 128 ≤ z)
  have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ (by linarith) hze
  have hpow0 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
  have hratio : ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) ≤
      1 + 1 / (z : ℚ) ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / (z : ℚ) ^ 2 * (z : ℚ) ^ n.factorization z ≥ 1 := by
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
      linarith
    nlinarith
  have hN : ∀ y ∈ ({z} : Finset ℕ), y.Prime ∧ 128 ≤ y ∧ ({z} : Finset ℕ).card + 3 ≤ y := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    refine ⟨hz, by omega, ?_⟩
    rw [Finset.card_singleton]
    omega
  refine big_H1 (z := z) (q0 := 2) (R := 25108 / 25000) (bq0 := 1) hzlo hP hN hK
    ⟨Nat.le_add_left _ _, fun L hLP _ hL => ?_⟩ E hm h4 (by decide) (le_refl 1)
    (fun h2P => absurd rfl (hP 2 h2P).2)
    (fun _ _ h2P _ _ => absurd rfl (hP 2 h2P).2)
    (by norm_num)
  have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
  have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
    zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
  have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
  exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
    (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩))

-- Tightened wrapper for primes with leading leaf q0 = 2*z - 1 separated out of L.
theorem le_nineteen_q0 {n z q0 t0 : ℕ} {R : ℚ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hzlo : 131 ≤ z) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hq0_ne : q0 ≠ 3 ∧ q0 ≠ 5 ∧ q0 ≠ 7 ∧ q0 ≠ 13 ∧ q0 ≠ 31 ∧ q0 ≠ 103 ∧ q0 ≠ 127 ∧ q0 ≠ 823 ∧ q0 ≠ 8191)
    (hq0_lo : 2 ≤ q0) (ht0_lo : 2 * q0 ≤ t0 + 1)
    (hRq0 : ∀ p : ℕ, p.Prime → q0 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → q0 ≤ c') → t0 ≤ p)
    (hmass : ∀ L : Finset ℕ, q0 ∉ L →
      (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ R)
    (hBR : R * ((((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1))) ≤ 25108 / 25000)
    (h4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  by_contra hcon
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hcon h4
  have hm : 20 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hzq : (128 : ℚ) ≤ z := by exact_mod_cast (by omega : 128 ≤ z)
  have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ (by linarith) hze
  have hpow0 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
  have hratio : ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) ≤
      1 + 1 / (z : ℚ) ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / (z : ℚ) ^ 2 * (z : ℚ) ^ n.factorization z ≥ 1 := by
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
      linarith
    nlinarith
  have hN : ∀ y ∈ ({z} : Finset ℕ), y.Prime ∧ 128 ≤ y ∧ ({z} : Finset ℕ).card + 3 ≤ y := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    refine ⟨hz, by omega, ?_⟩
    rw [Finset.card_singleton]
    omega
  have hq0q : (2 : ℚ) ≤ q0 := by exact_mod_cast hq0_lo
  have ht0q : (3 : ℚ) ≤ t0 := by exact_mod_cast (by omega : 3 ≤ t0)
  have he1 : 1 + 1 / (q0 : ℚ) = ((q0 : ℚ) + 1) / q0 := by field_simp
  have ht1 : (1 : ℚ) ≤ ((t0 : ℚ) + 1) / ((t0 : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hq0B : 1 + 1 / (q0 : ℚ) ≤ (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)) ∧
      (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)) ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
    constructor
    · rw [he1]; exact le_mul_of_one_le_right (div_nonneg (by linarith) (by linarith)) ht1
    · rw [← he1]; exact B_step hq0_lo ht0_lo
  have hq0_1 : (1 : ℚ) ≤ (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)) := by
    have h0 : (0 : ℚ) ≤ 1 / (q0 : ℚ) := by positivity
    linarith [hq0B.1]
  refine big_H1 (z := z) (q0 := q0) (R := R)
    (bq0 := (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)))
    hzlo hP hN hK ⟨Nat.le_add_left _ _, fun L hLP hq0L hL => ?_⟩ E hm h4 hq0_ne
    hq0_1
    (fun _ => hq0B)
    (fun p hp _ hd hmin => by
      have hge : t0 ≤ p := hRq0 p (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      refine step_ge (t := t0) (by omega) hge (le_refl _) ?_
      rw [he1])
    hBR
  have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
  have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
    zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
  have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
  exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
    (hmass L hq0L (fun q hq => ⟨hLp q hq, hform q hq⟩))

-- J = 2 version of zmass_erase for the 3 tightened primes (199, 211, 229).
private theorem zmass_erase2 {z q0 X K : ℕ} {R : ℚ} (hz : 4 ≤ z) (hX : 4 ≤ X) (hK : X < 2 ^ K * z)
    (hq0p : q0.Prime) (hq0eq : q0 + 1 = 2 * z) (T' : Finset ℕ) (hq0T : q0 ∉ T')
    (hT : ∀ k : ℕ, 1 ≤ k → k < K → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 < X →
      2 ^ k * z - 1 ∈ insert q0 T')
    (hT2 : ∀ q ∈ insert q0 T', 2 ≤ q)
    (hfin : (1 + 1 / ((z : ℚ)) ^ 2) * ((∏ q ∈ T', (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
      ((((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ 2 * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)))) ≤ R)
    (L : Finset ℕ) (hq0L : q0 ∉ L)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ R := by
  have hL' : ∀ q ∈ insert q0 L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hq0p, 1, 1, le_refl 1, le_refl 1, by simpa using hq0eq⟩
    · exact hL q hq
  have hm := zleaf_mass (z := z) (X := X) (J := 2) hz hX (by norm_num) (insert q0 T')
    (by
      intro q k j hq hk hj hj2 hqX he
      have hj1 : j = 1 := by omega
      subst hj1
      rw [pow_one] at he
      have hq' : q = 2 ^ k * z - 1 := by omega
      subst hq'
      refine hT k hk ?_ hq hqX
      by_contra hcon
      have h1 : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ K * z ≤ 2 ^ k * z := Nat.mul_le_mul_right z h1
      omega)
    hT2 (insert q0 L) hL'
  rw [Finset.prod_insert hq0L, Finset.prod_insert hq0T, mul_assoc] at hm
  have hq0pos : (0 : ℚ) < ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
    have : (2 : ℚ) ≤ q0 := by exact_mod_cast hq0p.two_le
    exact div_pos (by linarith) (by linarith)
  have hle : ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (∏ q ∈ T', (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
      ((((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ 2 * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3))) :=
    le_of_mul_le_mul_left hm hq0pos
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hfin

-- Leaf tables for the 8 direct primes (<= 25108/25000).
theorem umass_131 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 131 ^ j) :
    (1 + 1 / (((131 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 25108 / 25000 :=
  zmass_two (X := 1000000) (K := 13) (by norm_num) (by norm_num) (by norm_num) ({523} : Finset ℕ)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL

theorem umass_137 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 137 ^ j) :
    (1 + 1 / (((137 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 25108 / 25000 :=
  zmass_two (X := 1000000) (K := 13) (by norm_num) (by norm_num) (by norm_num) ({547} : Finset ℕ)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL

theorem umass_173 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 173 ^ j) :
    (1 + 1 / (((173 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 25108 / 25000 :=
  zmass_two (X := 1000000) (K := 13) (by norm_num) (by norm_num) (by norm_num)
    ({691, 2767, 11071} : Finset ℕ)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL

theorem umass_271 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 271 ^ j) :
    (1 + 1 / (((271 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 25108 / 25000 :=
  zmass_two (X := 1000000) (K := 12) (by norm_num) (by norm_num) (by norm_num)
    ({541, 34687} : Finset ℕ)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL

theorem umass_307 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 307 ^ j) :
    (1 + 1 / (((307 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 25108 / 25000 :=
  zmass_two (X := 1000000) (K := 12) (by norm_num) (by norm_num) (by norm_num) ({613} : Finset ℕ)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL

theorem umass_331 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 331 ^ j) :
    (1 + 1 / (((331 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 25108 / 25000 :=
  zmass_two (X := 1000000) (K := 12) (by norm_num) (by norm_num) (by norm_num)
    ({661, 2647, 169471} : Finset ℕ)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL

theorem umass_337 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 337 ^ j) :
    (1 + 1 / (((337 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 25108 / 25000 :=
  zmass_two (X := 1000000) (K := 12) (by norm_num) (by norm_num) (by norm_num) ({673} : Finset ℕ)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL

theorem umass_367 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 367 ^ j) :
    (1 + 1 / (((367 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 25108 / 25000 :=
  zmass_two (X := 1000000) (K := 12) (by norm_num) (by norm_num) (by norm_num)
    ({733, 11743} : Finset ℕ)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL

-- Erased leaf tables for the 3 tightened primes (199, 211, 229).
theorem rest_mass_199 (L : Finset ℕ) (h397 : 397 ∉ L)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 199 ^ j) :
    (1 + 1 / (((199 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100051 / 100000 :=
  zmass_erase2 (z := 199) (q0 := 397) (X := 1000000) (K := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ({6367, 25471} : Finset ℕ) (by decide)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L h397 hL

theorem rest_mass_211 (L : Finset ℕ) (h421 : 421 ∉ L)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 211 ^ j) :
    (1 + 1 / (((211 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100010 / 100000 :=
  zmass_erase2 (z := 211) (q0 := 421) (X := 1000000) (K := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (∅ : Finset ℕ) (by decide)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L h421 hL

theorem rest_mass_229 (L : Finset ℕ) (h457 : 457 ∉ L)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 229 ^ j) :
    (1 + 1 / (((229 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100125 / 100000 :=
  zmass_erase2 (z := 229) (q0 := 457) (X := 1000000) (K := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ({1831, 29311} : Finset ℕ) (by decide)
    (by
      intro k hk hk' hq hqX
      interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L h457 hL

end Erdos1052H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1.H1 := by
  refine ⟨19, fun n h z hz hS h4 _ _ _ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos1052H1.le_nineteen_direct h (by norm_num) (by norm_num) hS Erdos1052H1.umass_131 h4
  · exact Erdos1052H1.le_nineteen_direct h (by norm_num) (by norm_num) hS Erdos1052H1.umass_137 h4
  · exact Erdos1052H1.le_nineteen_direct h (by norm_num) (by norm_num) hS Erdos1052H1.umass_173 h4
  · exact Erdos1052H1.le_nineteen_q0 (q0 := 397) (t0 := 12703) (R := 100051 / 100000)
      h (by norm_num) (by norm_num) hS (by decide) (by norm_num) (by norm_num)
      (fun _ hp hd hmin => Erdos1052H1.R397_199 hp hd hmin) Erdos1052H1.rest_mass_199 (by norm_num) h4
  · exact Erdos1052H1.le_nineteen_q0 (q0 := 421) (t0 := 53887) (R := 100010 / 100000)
      h (by norm_num) (by norm_num) hS (by decide) (by norm_num) (by norm_num)
      (fun _ hp hd hmin => Erdos1052H1.R421_211 hp hd hmin) Erdos1052H1.rest_mass_211 (by norm_num) h4
  · exact Erdos1052H1.le_nineteen_q0 (q0 := 457) (t0 := 209305) (R := 100125 / 100000)
      h (by norm_num) (by norm_num) hS (by decide) (by norm_num) (by norm_num)
      (fun _ hp hd hmin => Erdos1052H1.R457_229 hp hd hmin) Erdos1052H1.rest_mass_229 (by norm_num) h4
  · exact Erdos1052H1.le_nineteen_direct h (by norm_num) (by norm_num) hS Erdos1052H1.umass_271 h4
  · exact Erdos1052H1.le_nineteen_direct h (by norm_num) (by norm_num) hS Erdos1052H1.umass_307 h4
  · exact Erdos1052H1.le_nineteen_direct h (by norm_num) (by norm_num) hS Erdos1052H1.umass_331 h4
  · exact Erdos1052H1.le_nineteen_direct h (by norm_num) (by norm_num) hS Erdos1052H1.umass_337 h4
  · exact Erdos1052H1.le_nineteen_direct h (by norm_num) (by norm_num) hS Erdos1052H1.umass_367 h4
