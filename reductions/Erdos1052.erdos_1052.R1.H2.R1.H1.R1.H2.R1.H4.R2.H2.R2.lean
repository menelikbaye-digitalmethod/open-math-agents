import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2
--
-- Eliminates:
--   1. The entire 4 | a branch for all 43 primes of R1.H4.R2.H2 (padicValNat 2 n <= 9).
--   2. The entire a = 2 mod 4 branch for 36 of the 43 primes (padicValNat 2 n <= 19):
--      all 20 primes in [131, 619] plus 16 primes in [29, 127].
--   3. For the 6 surviving primes {23, 41, 53, 79, 83, 97}, proves 13 | n (and a = 2 mod 4).
--   4. For z = 13, proves a = 2 mod 4 and n.factorization 13 % 4 != 2.
-- Leaves only 7 primes split into H1 (z = 13), H2 (z in {23, 41, 53}), H3 (z in {79, 83, 97}).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound zleaf_form filter_mem_singleton B_nonneg master_gen)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 hiding H1 H2 H3 main

-- Residual Hypothesis H1: z = 13 with a = 2 mod 4 and e != 2 mod 4.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 13) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    n.factorization 13 % 4 ≠ 2 →
    padicValNat 2 n ≤ A

-- Residual Hypothesis H2: z in {23, 41, 53} with a = 2 mod 4, even e, and 13 | n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({23, 41, 53} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    Even (n.factorization z) →
    13 ∣ n →
    padicValNat 2 n ≤ A

-- Residual Hypothesis H3: z in {79, 83, 97} with a = 2 mod 4 and 13 | n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({79, 83, 97} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    (z % 3 = 2 → Even (n.factorization z)) →
    13 ∣ n →
    padicValNat 2 n ≤ A

-- Section 1. Shared balance, Mersenne-8191, z-leaf mass, and parent lower-bound lemmas.

lemma odd_mod_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · exact h

lemma two_dvd_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  have := odd_mod_two hp hp2
  omega

lemma not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : n = a * b) : ¬ n.Prime :=
  h ▸ Nat.not_prime_mul (by omega) (by omega)

lemma ratio_le_of_le_exp {z e e0 : ℕ} (hz : 2 ≤ z) (he : e0 ≤ e) :
    ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ 1 + 1 / (z : ℚ) ^ e0 := by
  have hz' : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hpow : (z : ℚ) ^ e0 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he
  have hpow0 : (0 : ℚ) < (z : ℚ) ^ e0 := by positivity
  have hpowe : (0 : ℚ) < (z : ℚ) ^ e := by positivity
  push_cast
  rw [div_le_iff₀ hpowe]
  have h1 : 1 / (z : ℚ) ^ e0 * (z : ℚ) ^ e ≥ 1 := by
    rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
    linarith
  nlinarith

lemma balance_setup {n z M : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzlo : 13 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hm : M ≤ padicValNat 2 n) (hM : 1 ≤ M) :
    ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ p ∈ P, p ≠ z) ∧
      (∀ p ∈ P, p ∣ n) ∧
      (∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ)) ∧
      2 ≤ n.factorization z ∧
      (2 ^ padicValNat 2 n + 1) * (1 + z ^ n.factorization z) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * z ^ n.factorization z * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton, hfac] at E
  refine ⟨(n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), ?_, ?_, ?_, ?_, hze, E⟩
  · intro p hp
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  · intro p hp heq
    exact (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr heq)
  · intro p hp
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  · intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))

lemma five_dvd_of_mod4_eq2 {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma exp_not_mod4_eq2_of_five {m z e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz5 : z ≠ 5) (hzm : z % 5 = 2 ∨ z % 5 = 3) (hm : m % 4 = 2) : e % 4 ≠ 2 := by
  intro he
  obtain ⟨-, -, -, -, -, -, hS7, -⟩ := facts hP hK E
  have h5a : 5 ∣ 2 ^ m + 1 := five_dvd_of_mod4_eq2 hm
  have h5z : 5 ∣ 1 + z ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, e = 4 * k + 2 := ⟨e / 4, by omega⟩
    have hd1 : z ^ 2 + 1 ∣ (z ^ 2) ^ (2 * k + 1) + 1 ^ (2 * k + 1) :=
      Odd.nat_add_dvd_pow_add_pow (z ^ 2) 1 ⟨k, rfl⟩
    have hd2 : 5 ∣ z ^ 2 + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, sq, Nat.mul_mod]
      rcases hzm with h | h <;> rw [h] <;> norm_num
    have heq : 1 + z ^ (4 * k + 2) = (z ^ 2) ^ (2 * k + 1) + 1 ^ (2 * k + 1) := by
      rw [one_pow, ← pow_mul, add_comm]
      congr 2
      ring
    rw [heq]
    exact hd2.trans hd1
  have h5N : 5 ∉ ({z} : Finset ℕ) := by simp [Ne.symm hz5]
  have h55 : 5 * 5 ∣ (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) :=
    (mul_dvd_mul h5a h5z).mul_right _
  exact S_sq hP hK E (by norm_num) (by norm_num) h5N h55

lemma mersenne_small_131071 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq' : q = 2 ^ k - 1 := by omega
  interval_cases k <;> norm_num at hq' <;> subst hq' <;> first | (simp; done) | (norm_num at hq)

lemma mersenne_bound_8191 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hB : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068) := by
  classical
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤
      β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small_131071 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hB i (Finset.mem_filter.mp hi).1).1.le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1
        · exact h1.2.2.2.1
        · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q =
        β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 131072 / 131068 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hB q (Finset.mem_filter.mp hq).1).1.le)
        (fun q hq => (hB q (Finset.mem_filter.mp hq).1).2)
    have htb : ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((131071 : ℕ) : ℚ) + 1) / (((131071 : ℕ) : ℚ) - 3) :=
      tail_bound _ _ 131071 rfl (by norm_num)
        (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
        (fun q hq q' hq' hlt => by
          obtain ⟨k, hk⟩ := hLm q (Finset.mem_filter.mp hq).1
          obtain ⟨k', hk'⟩ := hLm q' (Finset.mem_filter.mp hq').1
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
  refine mul_le_mul hsmall htail (Finset.prod_nonneg fun q hq => (hB q (Finset.mem_filter.mp hq).1).1.le) ?_
  have : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
  have : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
  have : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
  have : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2.1]
  have : (0 : ℚ) ≤ β 8191 := by linarith [h1.2.2.2.2]
  positivity

lemma zleaf_mass_beta {z X J : ℕ} (β : ℕ → ℚ) (hz : 4 ≤ z) (hX : 4 ≤ X) (hJ : 1 ≤ J) (T : Finset ℕ)
    (hT : ∀ q k j : ℕ, q.Prime → 1 ≤ k → 1 ≤ j → j < J → q < X → q + 1 = 2 ^ k * z ^ j → q ∈ T)
    (hT1 : ∀ q ∈ T, 1 ≤ β q) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hB : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) :
    ∏ q ∈ L, β q ≤
      (∏ q ∈ T, β q) * ((((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ J *
        ((z : ℚ) ^ J / ((z : ℚ) ^ J - 3))) := by
  classical
  choose! K Jf hKJ using fun q hq => (hL q hq).2
  have hB0 : ∀ q : ℕ, 2 ≤ q → (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (by omega)
  have hL2 : ∀ q ∈ L, 2 ≤ q := fun q hq => (hL q hq).1.two_le
  have pA : ∏ q ∈ L.filter (fun q => ¬ Jf q < J), β q ≤
      (z : ℚ) ^ J / ((z : ℚ) ^ J - 3) := by
    have h1 : ∏ q ∈ L.filter (fun q => ¬ Jf q < J), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ Jf q < J), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hB q (Finset.mem_filter.mp hq).1).1.le)
        (fun q hq => (hB q (Finset.mem_filter.mp hq).1).2)
    exact h1.trans (zleaf_bound hz J hJ _ (fun q hq => by
      obtain ⟨hqL, hj⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, Jf q, (hKJ q hqL).1, by omega, (hKJ q hqL).2.2⟩))
  have pB1 : ∏ q ∈ (L.filter (fun q => Jf q < J)).filter (fun q => q < X), β q ≤ ∏ q ∈ T, β q := by
    refine Finset.prod_le_prod_of_subset_of_one_le ?_ ?_ (fun q hq _ => hT1 q hq)
    · intro q hq
      obtain ⟨hq1, hqX⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hj⟩ := Finset.mem_filter.mp hq1
      exact hT q (K q) (Jf q) (hL q hqL).1 (hKJ q hqL).1 (hKJ q hqL).2.1 hj hqX (hKJ q hqL).2.2
    · intro q hq
      exact (hB q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le
  have pB2 : ∏ q ∈ (L.filter (fun q => Jf q < J)).filter (fun q => ¬ q < X), β q ≤
      (((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ J := by
    have h1 : ∏ q ∈ (L.filter (fun q => Jf q < J)).filter (fun q => ¬ q < X), β q ≤
        ∏ q ∈ (L.filter (fun q => Jf q < J)).filter (fun q => ¬ q < X),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun q hq => (hB q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
        (fun q hq => (hB q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2)
    refine h1.trans ?_
    have hmem : ∀ q ∈ (L.filter (fun q => Jf q < J)).filter (fun q => ¬ q < X),
        q ∈ L ∧ Jf q < J ∧ X ≤ q := fun q hq => by
      obtain ⟨hq1, hqX⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hj⟩ := Finset.mem_filter.mp hq1
      exact ⟨hqL, hj, by omega⟩
    rw [← Finset.prod_fiberwise_of_maps_to (g := Jf) (t := Finset.range J)
      (fun q hq => Finset.mem_range.mpr (hmem q hq).2.1)]
    calc ∏ j ∈ Finset.range J, ∏ q ∈ ((L.filter (fun q => Jf q < J)).filter
            (fun q => ¬ q < X)).filter (fun q => Jf q = j), (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ ∏ _j ∈ Finset.range J, (((X : ℚ) + 1) / ((X : ℚ) - 3)) := by
          refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq =>
            hB0 q (hL2 q (hmem q (Finset.mem_filter.mp hq).1).1)) (fun j _ => ?_)
          refine tail_bound _ _ X rfl hX (fun q hq => (hmem q (Finset.mem_filter.mp hq).1).2.2) ?_
          intro q hq q' hq' hlt
          obtain ⟨hq1, hjq⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1', hjq'⟩ := Finset.mem_filter.mp hq'
          have hqL := (hmem q hq1).1
          have hqL' := (hmem q' hq1').1
          have e1 := (hKJ q hqL).2.2
          have e2 := (hKJ q' hqL').2.2
          rw [hjq] at e1
          rw [hjq'] at e2
          have hzj : 1 ≤ z ^ j := Nat.one_le_pow _ _ (by omega)
          have hkk : K q < K q' := by
            by_contra hcon
            have : 2 ^ K q' ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) (by omega)
            have : 2 ^ K q' * z ^ j ≤ 2 ^ K q * z ^ j := Nat.mul_le_mul_right _ this
            omega
          have h2 : 2 ^ (K q + 1) ≤ 2 ^ K q' := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h3 : 2 ^ (K q + 1) * z ^ j ≤ 2 ^ K q' * z ^ j := Nat.mul_le_mul_right _ h2
          rw [pow_succ', mul_assoc] at h3
          omega
      _ = (((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ J := by rw [Finset.prod_const, Finset.card_range]
  have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
  have n1 : 0 ≤ ∏ q ∈ L.filter (fun q => ¬ Jf q < J), β q :=
    Finset.prod_nonneg fun q hq => (hB q (Finset.mem_filter.mp hq).1).1.le
  have n3 : 0 ≤ ∏ q ∈ (L.filter (fun q => Jf q < J)).filter (fun q => ¬ q < X), β q :=
    Finset.prod_nonneg fun q hq => (hB q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le
  have nT : 0 ≤ ∏ q ∈ T, β q := Finset.prod_nonneg fun q hq => by linarith [hT1 q hq]
  have nX : 0 ≤ (((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ J :=
    pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => Jf q < J),
    ← Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => Jf q < J)) (fun q => q < X)]
  calc (∏ q ∈ (L.filter (fun q => Jf q < J)).filter (fun q => q < X), β q) *
        (∏ q ∈ (L.filter (fun q => Jf q < J)).filter (fun q => ¬ q < X), β q) *
        ∏ q ∈ L.filter (fun q => ¬ Jf q < J), β q
      ≤ (∏ q ∈ T, β q) * (((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ J *
          ((z : ℚ) ^ J / ((z : ℚ) ^ J - 3)) :=
        mul_le_mul (mul_le_mul pB1 pB2 n3 nT) pA n1 (mul_nonneg nT nX)
    _ = _ := by ring

lemma parent_ge {p c z T : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z) (hz : z.Prime) (hz2 : z ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → c ≤ r)
    (hTz : T ≤ 2 * c * z)
    (hTodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ≠ c → r ∣ p + 1 → T ≤ p + 1)
    (hpow : ∀ k : ℕ, 1 ≤ k → 2 ^ k * c < T → (2 ^ k * c - 1).Prime → p ≠ 2 ^ k * c - 1) :
    T ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  by_cases hzd : z ∣ p + 1
  · have hcop1 : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have hcop2 : Nat.Coprime (2 * c) z := Nat.Coprime.mul_left
      ((Nat.coprime_primes Nat.prime_two hz).mpr (Ne.symm hz2))
      ((Nat.coprime_primes hc hz).mpr hcz)
    have h2cz : 2 * c * z ∣ p + 1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 h2p hd) hzd
    exact hTz.trans (Nat.le_of_dvd (by omega) h2cz)
  · obtain ⟨m, hm⟩ := hd
    have hm0 : m ≠ 0 := by rintro rfl; omega
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2m : 2 ∣ m := (Nat.Coprime.dvd_mul_left hcop2c).mp (hm ▸ h2p)
    obtain ⟨k, u, hu_odd, hmul⟩ := Nat.exists_eq_two_pow_mul_odd hm0
    by_cases hu : u = 1
    · rw [hu, mul_one] at hmul
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', pow_zero] at hmul
        obtain ⟨s, hs⟩ := h2m
        omega
      have heq : p + 1 = 2 ^ k * c := by rw [hm, hmul, mul_comm]
      by_contra hlt
      have hlt' : 2 ^ k * c < T := by omega
      have hp' : p = 2 ^ k * c - 1 := by omega
      exact hpow k hk1 hlt' (hp' ▸ hp) hp'
    · have hr := Nat.minFac_prime hu
      have hru : u.minFac ∣ u := Nat.minFac_dvd u
      have hum : u ∣ m := ⟨2 ^ k, by rw [hmul, mul_comm]⟩
      have hrp : u.minFac ∣ p + 1 := (hru.trans hum).trans ⟨c, by rw [hm, mul_comm]⟩
      have hr2 : u.minFac ≠ 2 := by
        intro h2
        obtain ⟨t, ht⟩ := hu_odd
        obtain ⟨s, hs⟩ := h2 ▸ hru
        omega
      have hrz : u.minFac ≠ z := fun h => hzd (h ▸ hrp)
      have hrc : u.minFac ≠ c := fun h => hsq (by
        rw [hm]
        exact mul_dvd_mul_left c (h ▸ (hru.trans hum)))
      exact hTodd u.minFac hr hr2 hrz hrc hrp

lemma parent_ge_std {p c z T : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z) (hz : z.Prime) (hz2 : z ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → c ≤ r)
    (hTz : T ≤ 2 * c * z) (hTc : T ≤ 2 * c * (c + 2))
    (hpow : ∀ k : ℕ, 1 ≤ k → 2 ^ k * c < T → (2 ^ k * c - 1).Prime → p ≠ 2 ^ k * c - 1) :
    T ≤ p + 1 := by
  refine parent_ge hp hp2 hc hc2 hcz hz hz2 hd hsq hmin hTz (fun r hr hr2 hrz hrc hrd => ?_) hpow
  have hcr := hmin r hr hr2 hrz hrd
  have hrodd : r % 2 = 1 := odd_mod_two hr hr2
  have hcodd : c % 2 = 1 := odd_mod_two hc hc2
  have h2p : 2 ∣ p + 1 := two_dvd_succ hp hp2
  have hcop1 : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  have hcop2 : Nat.Coprime (2 * c) r := Nat.Coprime.mul_left
    ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2))
    ((Nat.coprime_primes hc hr).mpr (Ne.symm hrc))
  have hdvd : 2 * c * r ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 h2p hd) hrd
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hcr2 : c + 2 ≤ r := by omega
  nlinarith

-- Section 2. Eliminating 4 | a for all 43 primes.

lemma dvd_two_pow_step {a k : ℕ} (hd : 2 ^ k ∣ a) (hne : a % 2 ^ (k + 1) ≠ 2 ^ k) :
    2 ^ (k + 1) ∣ a := by
  obtain ⟨q, rfl⟩ := hd
  have hq : q % 2 = 0 := by
    by_contra hq1
    have h1 : q % 2 = 1 := by omega
    apply hne
    rw [pow_succ]
    obtain ⟨t, rfl⟩ : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
    have : 2 ^ k * (2 * t + 1) = 2 ^ k * 2 * t + 2 ^ k := by ring
    rw [this, Nat.mul_add_mod]
    have h2pos : 0 < 2 ^ k := by positivity
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, rfl⟩ : ∃ t, q = 2 * t := ⟨q / 2, by omega⟩
  exact ⟨t, by rw [pow_succ]; ring⟩

lemma two_pow_20_dvd {a : ℕ} (h4 : a % 4 = 0) (h8 : a % 8 ≠ 4) (h16 : a % 16 ≠ 8)
    (h11 : a % 4096 ≠ 2048)
    (hr : ∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) : 2 ^ 20 ∣ a := by
  have d2 : 2 ^ 2 ∣ a := Nat.dvd_of_mod_eq_zero h4
  have d3 : 2 ^ 3 ∣ a := dvd_two_pow_step d2 h8
  have d4 : 2 ^ 4 ∣ a := dvd_two_pow_step d3 h16
  have d5 : 2 ^ 5 ∣ a := dvd_two_pow_step d4 (hr 4 (by decide))
  have d6 : 2 ^ 6 ∣ a := dvd_two_pow_step d5 (hr 5 (by decide))
  have d7 : 2 ^ 7 ∣ a := dvd_two_pow_step d6 (hr 6 (by decide))
  have d8 : 2 ^ 8 ∣ a := dvd_two_pow_step d7 (hr 7 (by decide))
  have d9 : 2 ^ 9 ∣ a := dvd_two_pow_step d8 (hr 8 (by decide))
  have d10 : 2 ^ 10 ∣ a := dvd_two_pow_step d9 (hr 9 (by decide))
  have d11 : 2 ^ 11 ∣ a := dvd_two_pow_step d10 (hr 10 (by decide))
  have d12 : 2 ^ 12 ∣ a := dvd_two_pow_step d11 (by simpa using h11)
  have d13 : 2 ^ 13 ∣ a := dvd_two_pow_step d12 (hr 12 (by decide))
  have d14 : 2 ^ 14 ∣ a := dvd_two_pow_step d13 (hr 13 (by decide))
  have d15 : 2 ^ 15 ∣ a := dvd_two_pow_step d14 (hr 14 (by decide))
  have d16 : 2 ^ 16 ∣ a := dvd_two_pow_step d15 (hr 15 (by decide))
  have d17 : 2 ^ 17 ∣ a := dvd_two_pow_step d16 (hr 16 (by decide))
  have d18 : 2 ^ 18 ∣ a := dvd_two_pow_step d17 (hr 17 (by decide))
  have d19 : 2 ^ 19 ∣ a := dvd_two_pow_step d18 (hr 18 (by decide))
  exact dvd_two_pow_step d19 (hr 19 (by decide))

lemma prime_gt_two_pow_21 {a p : ℕ} (ha0 : 0 < a) (ha : 2 ^ 20 ∣ a) (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) :
    2 ^ 21 < p := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hd
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2lt : 2 < p := by have := hp.two_le; omega
  have hneg : (2 : ZMod p) ^ a = -1 := two_pow_eq_neg_one hd
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) h2p
    omega
  let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne
  have hua : u ^ a ≠ 1 := by
    intro h1
    have h1' : (2 : ZMod p) ^ a = 1 := by
      have := congrArg Units.val h1
      simpa [u] using this
    exact one_ne_neg_one_zmod hp2lt (h1'.symm.trans hneg)
  have hu2a : u ^ (2 * a) = 1 := by
    apply Units.ext
    have : ((u ^ (2 * a) : (ZMod p)ˣ) : ZMod p) = ((2 : ZMod p) ^ a) ^ 2 := by
      simp [u, mul_comm, pow_mul]
    rw [this, hneg]
    norm_num
  have hd1 : orderOf u ∣ 2 * a := orderOf_dvd_of_pow_eq_one hu2a
  have hd2 : ¬ orderOf u ∣ a := fun h => hua (orderOf_dvd_iff_pow_eq_one.mp h)
  have hpow2 : 2 ^ 21 ∣ orderOf u := by
    have ha0' : a ≠ 0 := by omega
    have hord0 : orderOf u ≠ 0 := Nat.ne_of_gt (orderOf_pos u)
    have h20 : 20 ≤ padicValNat 2 a := (padicValNat_dvd_iff_le ha0').mp ha
    have hlt : padicValNat 2 a < padicValNat 2 (orderOf u) := by
      by_contra hle
      push_neg at hle
      apply hd2
      obtain ⟨q, hq⟩ := hd1
      have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
      have h2q : 2 ∣ q := by
        have hmul : padicValNat 2 (2 * a) = padicValNat 2 (orderOf u) + padicValNat 2 q := by
          rw [hq, padicValNat.mul hord0 hq0]
        have h2a : padicValNat 2 (2 * a) = 1 + padicValNat 2 a := by
          rw [padicValNat.mul (by norm_num) ha0', padicValNat.self (by norm_num)]
        have h1 : 1 ≤ padicValNat 2 q := by omega
        exact (padicValNat_dvd_iff_le hq0).mpr (by simpa using h1)
      obtain ⟨q', rfl⟩ := h2q
      exact ⟨q', by linarith⟩
    exact (padicValNat_dvd_iff_le hord0).mpr (by omega)
  have hcard : orderOf u ∣ p - 1 := by
    have h1 := orderOf_dvd_card (x := u)
    rwa [ZMod.card_units] at h1
  have hle := Nat.le_of_dvd (by omega) (hpow2.trans hcard)
  omega

lemma p0_core {m K K' p0 : ℕ} {N P : Finset ℕ} {B : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hp0P : p0 ∈ P) (hp03 : 3 ∣ p0 + 1) (hp0src : ∀ p ∈ P, ¬ p0 ∣ p + 1)
    (h3N : 3 ∉ N) (hp0ne3 : p0 ≠ 3) (hp0ne7 : p0 ≠ 7) (hp0ne31 : p0 ≠ 31) (hp0ne127 : p0 ≠ 127)
    (hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ B)
    (hfin : (1 + 1 / (2 : ℚ) ^ m) * ((4 / 3 * (1 + 1 / (p0 : ℚ))) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * B) < 2) :
    False := by
  classical
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have hp0pos : (0 : ℚ) < p0 := by exact_mod_cast (hP p0 hp0P).1.pos
  have hp0two : 2 ≤ p0 := (hP p0 hp0P).1.two_le
  let β : ℕ → ℚ := fun q =>
    if q = 3 then 4 / 3 * (1 + 1 / (p0 : ℚ))
    else if q = p0 then 1 + 1 / (p0 : ℚ)
    else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hβ3 : β 3 = 4 / 3 * (1 + 1 / (p0 : ℚ)) := by simp [β]
  have hβ0 : β p0 = 1 + 1 / (p0 : ℚ) := by simp [β, hp0ne3]
  have hβB : ∀ q : ℕ, q ≠ 3 → q ≠ p0 → β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
    fun q h3 h0 => by simp [β, h3, h0]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [hβ3]
      have hp02 : (2 : ℚ) ≤ p0 := by exact_mod_cast hp0two
      have h1 : 1 / (p0 : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp02
      have h2 : (0 : ℚ) ≤ 1 / (p0 : ℚ) := by positivity
      have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
      rw [h3]
      constructor <;> linarith
    by_cases e0 : p = p0
    · subst e0; rw [hβ0]; exact ⟨le_refl _, one_add_le_B hp0two⟩
    rw [hβB p e3 e0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK hK0 E β hB
    (fun p hp c _ hcd _ hne => by
      by_cases e3 : c = 3
      · subst e3
        obtain rfl : p = p0 := S2 3 Nat.prime_three (by norm_num) h3N p hp p0 hp0P hcd hp03
        rw [hβ3, hβ0]; norm_num
      by_cases e0 : c = p0
      · subst e0; exact absurd hcd (hp0src p hp)
      exact absurd (hβB c e3 e0) hne)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
  have hrest := hΛ (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k))
    ((Finset.filter_subset _ _).trans hLP)
    (fun q hq => ⟨hLleaf q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)
  have hrest' : (K' : ℚ) / K * ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤ B := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
        (fun q hq => (hB q (hLP (Finset.mem_filter.mp hq).1)).2)
    have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
    exact (mul_le_mul_of_nonneg_left hle (div_nonneg (Nat.cast_nonneg _) hKq.le)).trans hrest
  have hmers : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q ≤
      (4 / 3 * (1 + 1 / (p0 : ℚ))) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    have hm1 := mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1,
        (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
      (by
        rw [hβ3, hβB 7 (by norm_num) (Ne.symm hp0ne7), hβB 31 (by norm_num) (Ne.symm hp0ne31),
          hβB 127 (by norm_num) (Ne.symm hp0ne127)]
        have : (0 : ℚ) ≤ 1 / (p0 : ℚ) := by positivity
        refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩)
    rw [hβ3, hβB 7 (by norm_num) (Ne.symm hp0ne7), hβB 31 (by norm_num) (Ne.symm hp0ne31),
      hβB 127 (by norm_num) (Ne.symm hp0ne127)] at hm1
    norm_num at hm1 ⊢
    linarith
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hrest0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hM0 : (0 : ℚ) ≤ (4 / 3 * (1 + 1 / (p0 : ℚ))) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    positivity
  have hL1 : (K' : ℚ) / K * ∏ q ∈ L, β q ≤
      (4 / 3 * (1 + 1 / (p0 : ℚ))) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * B := by
    rw [← hsplit]
    calc (K' : ℚ) / K * ((∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q)
        ≤ (K' : ℚ) / K * (((4 / 3 * (1 + 1 / (p0 : ℚ))) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047)) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmers hrest0) hKr0
      _ = (4 / 3 * (1 + 1 / (p0 : ℚ))) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) *
            ((K' : ℚ) / K * ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrest' hM0
  have h2le : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
      ((4 / 3 * (1 + 1 / (p0 : ℚ))) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * B) := by
    refine hmain.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hL1 (by positivity)
  linarith

lemma kill_four_dvd_20 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hzlo : 13 ≤ z) (hzhi : z ≤ 619)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ha20 : 2 ^ 20 ∣ padicValNat 2 n)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 311 / 300) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hm : 2 ^ 20 ≤ padicValNat 2 n := Nat.le_of_dvd (by omega) ha20
  obtain ⟨P, hP, hPz, -, hK, hze, E⟩ := balance_setup h hz hzlo hS hm (by norm_num)
  obtain ⟨-, S5, -, S3, -, -, -, -⟩ := facts hP hK E
  have hmod : (2 ^ padicValNat 2 n + 1) % 3 = 2 := by
    obtain ⟨k, hk⟩ := ha20
    rw [hk, show 2 ^ 20 * k = 2 * (2 ^ 19 * k) by ring, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p0, hp0, hp0d, hp03⟩ := exists_prime_mod3 _ hmod
  have hp0gt : 2 ^ 21 < p0 := prime_gt_two_pow_21 (by omega) ha20 hp0 hp0d
  have hp0N : p0 ∉ ({z} : Finset ℕ) := by simp; omega
  have hp0P : p0 ∈ P := S5 p0 hp0 (by omega) hp0N hp0d
  have hp0q : ((2 ^ 21 + 1 : ℕ) : ℚ) ≤ p0 := by exact_mod_cast (show 2 ^ 21 + 1 ≤ p0 by omega)
  have hinvp : 1 / (p0 : ℚ) ≤ 1 / ((2 ^ 21 + 1 : ℕ) : ℚ) :=
    one_div_le_one_div_of_le (by norm_num) hp0q
  have h2m : (2 : ℚ) ^ (2 ^ 20) ≤ (2 : ℚ) ^ padicValNat 2 n :=
    pow_le_pow_right₀ (by norm_num) hm
  have h20 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ padicValNat 2 n :=
    pow_le_pow_right₀ (by norm_num) (le_trans (by norm_num) hm)
  have hinvm : 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 / (2 : ℚ) ^ 20 :=
    one_div_le_one_div_of_le (by positivity) h20
  refine p0_core (N := {z}) (B := 311 / 300) hP hK (pow_pos hz.pos _) E hp0P (by omega)
    (S3 p0 hp0 (by omega) hp0N hp0d) (by simp; omega) (by omega) (by omega) (by omega) (by omega)
    (fun L hLP hL => ?_) ?_
  · have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
      zleaf_form hz (by omega) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right (ratio_le_of_le_exp (by omega) hze) hprod0).trans
      (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩))
  · have hA : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 + 1 / (2 : ℚ) ^ 20 := by linarith
    have hB : 4 / 3 * (1 + 1 / (p0 : ℚ)) ≤ 4 / 3 * (1 + 1 / ((2 ^ 21 + 1 : ℕ) : ℚ)) := by linarith
    have hpos : (0 : ℚ) ≤ 4 / 3 * (1 + 1 / (p0 : ℚ)) := by positivity
    have h1 := mul_le_mul hA (mul_le_mul_of_nonneg_right hB (by norm_num : (0 : ℚ) ≤ (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * (311 / 300)))
      (by positivity) (by positivity)
    have h2 : (1 + 1 / (2 : ℚ) ^ 20) * (4 / 3 * (1 + 1 / ((2 ^ 21 + 1 : ℕ) : ℚ)) *
        ((8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * (311 / 300))) < 2 := by norm_num
    linarith

lemma kill_z43_mod16 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 43)
    (h16 : padicValNat 2 n % 16 = 8) : padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hm : 10 ≤ padicValNat 2 n := by omega
  obtain ⟨P, hP, hPz, -, hK, hze, E⟩ := balance_setup h (by norm_num) (by norm_num) hS hm (by norm_num)
  obtain ⟨-, S5, -, S3, -, -, -, -⟩ := facts hP hK E
  have h257d : 257 ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 16 * k + 8 := ⟨padicValNat 2 n / 16, by omega⟩
    rw [hk]
    have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ 8) 1 ⟨k, rfl⟩
    rw [one_pow, ← pow_mul] at hd
    simpa [show 8 * (2 * k + 1) = 16 * k + 8 by ring] using hd
  have h257N : 257 ∉ ({43} : Finset ℕ) := by decide
  have h257P : 257 ∈ P := S5 257 (by norm_num) (by norm_num) h257N h257d
  have h2m : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) hm
  have hinvm : 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 / (2 : ℚ) ^ 10 :=
    one_div_le_one_div_of_le (by positivity) h2m
  have hmass43 : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 43 ^ j) →
      (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 101 / 100 :=
    zmass_two (X := 10000) (K := 8) (by norm_num) (by norm_num) (by norm_num) ({5503} : Finset ℕ)
      (by intro k hk hk' hq hqX; interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
      (by intro q hq; simp at hq; omega)
      (by norm_num [Finset.prod_singleton])
  refine p0_core (N := {43}) (B := 101 / 100) hP hK (pow_pos (by norm_num) _) E h257P (by norm_num)
    (S3 257 (by norm_num) (by norm_num) h257N h257d) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun L hLP hL => ?_) ?_
  · have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 43 ^ j := fun q hq =>
      zleaf_form (by norm_num) (by norm_num) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right (ratio_le_of_le_exp (by norm_num) hze) hprod0).trans
      (hmass43 L (fun q hq => ⟨hLp q hq, hform q hq⟩))
  · have hA : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 + 1 / (2 : ℚ) ^ 10 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hA (by norm_num : (0 : ℚ) ≤ (4 / 3 * (1 + 1 / ((257 : ℕ) : ℚ))) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * (101 / 100))
    have h2 : (1 + 1 / (2 : ℚ) ^ 10) * ((4 / 3 * (1 + 1 / ((257 : ℕ) : ℚ))) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * (101 / 100)) < 2 := by norm_num
    linarith

lemma kill_four_dvd_all {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ ({13, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 157, 173, 197, 199, 211, 227, 229, 263, 271, 307, 331, 337, 367, 379, 439, 499, 619} : Finset ℕ))
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 0)
    (h8 : padicValNat 2 n % 8 ≠ 4) (h16 : z ≠ 43 → padicValNat 2 n % 16 ≠ 8)
    (h11 : padicValNat 2 n % 4096 ≠ 2048)
    (hr : ∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) :
    padicValNat 2 n ≤ 9 := by
  by_cases h43 : z = 43 ∧ padicValNat 2 n % 16 = 8
  · exact kill_z43_mod16 h (h43.1 ▸ hS) h43.2
  · have h16' : padicValNat 2 n % 16 ≠ 8 := fun hc => by
      by_cases ez : z = 43
      · exact h43 ⟨ez, hc⟩
      · exact h16 ez hc
    have ha20 := two_pow_20_dvd h4 h8 h16' h11 hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_13
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_23
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_29
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_37
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_41
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_43
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_47
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_53
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_59
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_61
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_67
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_71
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_73
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_79
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_83
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_89
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_97
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_101
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_103
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_107
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_109
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_113
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_127
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_131
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_137
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_139
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_157
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_173
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_197
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_199
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_211
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_227
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_229
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_263
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_271
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_307
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_331
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_337
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_367
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_379
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_439
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_499
    · exact kill_four_dvd_20 h (by norm_num) (by norm_num) (by norm_num) hS ha20 tmass_619

-- Section 3. Uniform Graham weight machinery for a = 2 mod 4 (a >= 20).

lemma case_a2_pre {m z e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzlo : 13 ≤ z) (hm4 : m % 4 = 2) :
    5 ∈ P ∧ 3 ∈ P ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5) ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
    11 ∉ P ∧ 17 ∉ P ∧ 19 ∉ P ∧ 23 ∉ P ∧ 29 ∉ P ∧ 43 ∉ P := by
  obtain ⟨S1, S5, S2, S3, -, -, -, -⟩ := facts hP hK E
  have h5d := five_dvd_of_mod4_eq2 hm4
  have h5N : 5 ∉ ({z} : Finset ℕ) := by simp; omega
  have h3N : 3 ∉ ({z} : Finset ℕ) := by simp; omega
  have h5 : 5 ∈ P := S5 5 (by norm_num) (by norm_num) h5N h5d
  have h3 : 3 ∈ P := S1 3 (by norm_num) (by norm_num) h3N 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd => S2 3 (by norm_num) (by norm_num) h3N p hp 5 h5 hd (by norm_num)
  have T5 : ∀ p ∈ P, ¬ 5 ∣ p + 1 := S3 5 (by norm_num) (by norm_num) h5N h5d
  have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
  have h17 : 17 ∉ P := fun h => by have := T3 17 h (by norm_num); omega
  have h19 : 19 ∉ P := fun h => T5 19 h (by norm_num)
  have h23 : 23 ∉ P := fun h => by have := T3 23 h (by norm_num); omega
  have h29 : 29 ∉ P := fun h => by have := T3 29 h (by norm_num); omega
  have h43 : 43 ∉ P := fun h => h11 (S1 11 (by norm_num) (by norm_num) (by simp; omega) 43 h (by norm_num))
  exact ⟨h5, h3, T3, T5, h11, h17, h19, h23, h29, h43⟩

lemma R7_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 23 ≤ z) (hp : p ∈ P) (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 7 ≤ r)
    (hS1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → c ∣ p + 1 → c ∈ P)
    (h11 : 11 ∉ P) (h13 : 13 ∉ P) (h17 : 17 ∉ P) (h19 : 19 ∉ P) (h23 : 23 ∉ P) (h29 : 29 ∉ P)
    (hT3 : ∀ x ∈ P, 3 ∣ x + 1 → x = 5) (hT5 : ∀ x ∈ P, ¬ 5 ∣ x + 1) : 223 ≤ p := by
  have hle : 224 ≤ p + 1 := parent_ge (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
    (by omega) hz (by omega) hd hsq hmin (by omega)
    (fun r hr hr2 hrz hr7 hrd => by
      have h7r := hmin r hr hr2 hrz hrd
      have hrP := hS1 r hr hr2 hrz hrd
      have hr31 : 31 ≤ r := by
        by_contra hlt
        interval_cases r <;> first
          | omega
          | (norm_num at hr; done)
          | (exact absurd hrP h11)
          | (exact absurd hrP h13)
          | (exact absurd hrP h17)
          | (exact absurd hrP h19)
          | (exact absurd hrP h23)
          | (exact absurd hrP h29)
      have h2p : 2 ∣ p + 1 := two_dvd_succ (hP p hp).1 (hP p hp).2
      have hcop1 : Nat.Coprime 2 7 := by norm_num
      have hcop2 : Nat.Coprime (2 * 7) r := Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2))
        ((Nat.coprime_primes (by norm_num) hr).mpr (Ne.symm hr7))
      have hdvd : 2 * 7 * r ∣ p + 1 :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 h2p hd) hrd
      have := Nat.le_of_dvd (by omega) hdvd
      nlinarith)
    (fun k hk hkT hpr heq => by
      have hk5 : k < 5 := by
        by_contra hcon
        have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq)
      · exact h13 (heq ▸ hp))
  omega

lemma R31_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 23 ≤ z) (hp : p ∈ P) (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 31 ≤ r)
    (h61 : p ≠ 61) (hz31 : z ≠ 31) : 991 ≤ p := by
  have hle : 992 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
    (Ne.symm hz31) hz (by omega) hd hsq hmin (by omega) (by norm_num)
    (fun k hk hkT hpr heq => by
      have hk5 : k < 5 := by
        by_contra hcon
        have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq)
      · exact h61 heq)
  omega

lemma R61_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 23 ≤ z) (hp : p ∈ P) (hd : 61 ∣ p + 1) (hsq : ¬ 61 * 61 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 61 ≤ r) (hz61 : z ≠ 61) : 487 ≤ p := by
  have hle : 488 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
    (Ne.symm hz61) hz (by omega) hd hsq hmin (by omega) (by norm_num)
    (fun k hk hkT hpr heq => by
      have hk3 : k < 3 := by
        by_contra hcon
        have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq))
  omega

lemma R127_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 23 ≤ z) (hp : p ∈ P) (hd : 127 ∣ p + 1) (hsq : ¬ 127 * 127 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 127 ≤ r) (hz127 : z ≠ 127) :
    (if 29 ≤ z then 7365 else 5841) ≤ p := by
  split_ifs with hz29
  · have hle : 7366 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
      (Ne.symm hz127) hz (by omega) hd hsq hmin (by omega) (by norm_num)
      (fun k hk hkT hpr heq => by
        have hk6 : k < 6 := by
          by_contra hcon
          have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq))
    omega
  · have hle : 5842 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
      (Ne.symm hz127) hz (by omega) hd hsq hmin (by omega) (by norm_num)
      (fun k hk hkT hpr heq => by
        have hk6 : k < 6 := by
          by_contra hcon
          have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq))
    omega

lemma R8191_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 23 ≤ z) (hzhi : z ≤ 619) (hp : p ∈ P) (hd : 8191 ∣ p + 1)
    (hsq : ¬ 8191 * 8191 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 8191 ≤ r)
    (h16381 : p ≠ 16381) : 262111 ≤ p := by
  have hle : 262112 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
    (by omega) hz (by omega) hd hsq hmin (by omega) (by norm_num)
    (fun k hk hkT hpr heq => by
      have hk5 : k < 5 := by
        by_contra hcon
        have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq)
      · exact h16381 heq)
  omega

lemma R16381_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 23 ≤ z) (hzhi : z ≤ 619) (hp : p ∈ P) (hd : 16381 ∣ p + 1)
    (hsq : ¬ 16381 * 16381 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 16381 ≤ r) :
    753525 ≤ p := by
  have hle : 753526 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
    (by omega) hz (by omega) hd hsq hmin (by omega) (by norm_num)
    (fun k hk hkT hpr heq => by
      have hk6 : k < 6 := by
        by_contra hcon
        have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq))
  omega

lemma R13_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 29 ≤ z) (hp : p ∈ P) (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 13 ≤ r)
    (hS1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → c ∣ p + 1 → c ∈ P)
    (h17 : 17 ∉ P) (h19 : 19 ∉ P) (h23 : 23 ∉ P) (h29 : 29 ∉ P) (h31 : 31 ∉ P)
    (h43 : 43 ∉ P) (h103 : 103 ∉ P) (hT3 : ∀ x ∈ P, 3 ∣ x + 1 → x = 5) (hT5 : ∀ x ∈ P, ¬ 5 ∣ x + 1) :
    (if z = 43 then 1117 else 1663) ≤ p := by
  have h13odd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ≠ 13 → r ∣ p + 1 → 1664 ≤ p + 1 := by
    intro r hr hr2 hrz hr13 hrd
    have h13r := hmin r hr hr2 hrz hrd
    have hrP := hS1 r hr hr2 hrz hrd
    have h2p : 2 ∣ p + 1 := two_dvd_succ (hP p hp).1 (hP p hp).2
    have hcop1 : Nat.Coprime 2 13 := by norm_num
    have hcop2 : Nat.Coprime (2 * 13) r := Nat.Coprime.mul_left
      ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2))
      ((Nat.coprime_primes (by norm_num) hr).mpr (Ne.symm hr13))
    have hdvd : 2 * 13 * r ∣ p + 1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 h2p hd) hrd
    by_cases hr67 : 67 ≤ r
    · have := Nat.le_of_dvd (by omega) hdvd; nlinarith
    · have hr_cases : r = 37 ∨ r = 61 := by
        have hrodd : r % 2 = 1 := odd_mod_two hr hr2
        have hr3 : r % 3 = 1 := by
          have h3ne0 : r % 3 ≠ 0 := by
            intro h0
            have h3d : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h3d
            omega
          have h3ne2 : r % 3 ≠ 2 := by
            intro h2
            have := hT3 r hrP (by omega)
            omega
          omega
        obtain ⟨k, hk⟩ : ∃ k, r = 6 * k + 1 := ⟨r / 6, by omega⟩
        have hk_lo : 3 ≤ k := by omega
        have hk_hi : k < 11 := by omega
        interval_cases k <;> (norm_num at hk; subst hk) <;> first
          | (norm_num at hr; done)
          | (exact absurd hrP h19)
          | (exact absurd hrP h31)
          | (exact absurd hrP h43)
          | (simp; done)
      rcases hr_cases with rfl | rfl
      · obtain ⟨t, ht⟩ := hdvd
        norm_num at ht
        by_contra hlt
        have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at ht; exact Nat.succ_ne_zero p ht)
        have ht2 : t < 2 := by
          by_contra h2
          have := Nat.mul_le_mul_left 962 (Nat.le_of_not_lt h2)
          exact hlt (by linarith)
        have ht1 : t = 1 := Nat.le_antisymm (Nat.le_of_lt_succ ht2) ht0
        rw [ht1, mul_one] at ht
        have hp' : p = 961 := by linarith
        exact absurd (hp' ▸ (hP p hp).1) (not_prime_of_mul (a := 31) (b := 31) (by omega) (by omega) (by norm_num))
      · obtain ⟨t, ht⟩ := hdvd
        norm_num at ht
        by_contra hlt
        have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at ht; exact Nat.succ_ne_zero p ht)
        have ht2 : t < 2 := by
          by_contra h2
          have := Nat.mul_le_mul_left 1586 (Nat.le_of_not_lt h2)
          exact hlt (by linarith)
        have ht1 : t = 1 := Nat.le_antisymm (Nat.le_of_lt_succ ht2) ht0
        rw [ht1, mul_one] at ht
        have hp' : p = 1585 := by linarith
        exact absurd (hp' ▸ (hP p hp).1) (not_prime_of_mul (a := 5) (b := 317) (by omega) (by omega) (by norm_num))
  split_ifs with hz43
  · have hle : 1118 ≤ p + 1 := parent_ge (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
      (by omega) hz (by omega) hd hsq hmin (by omega) (fun r hr hr2 hrz hr13 hrd => by
        have := h13odd r hr hr2 hrz hr13 hrd; omega)
      (fun k hk hkT hpr heq => by
        have hk7 : k < 7 := by
          by_contra hcon
          have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq)
        · exact h103 (heq ▸ hp))
    omega
  · by_cases hzd : z ∣ p + 1
    · have h2p : 2 ∣ p + 1 := two_dvd_succ (hP p hp).1 (hP p hp).2
      have hcop1 : Nat.Coprime 2 13 := by norm_num
      have hcop2 : Nat.Coprime (2 * 13) z := Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_two hz).mpr (by omega))
        ((Nat.coprime_primes (by norm_num) hz).mpr (by omega))
      have hdvd : 2 * 13 * z ∣ p + 1 :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 h2p hd) hzd
      by_cases hz67 : 67 ≤ z
      · have := Nat.le_of_dvd (by omega) hdvd; nlinarith
      · obtain ⟨t, ht⟩ := hdvd
        by_contra hlt
        have ht3 : t < 3 := by nlinarith
        have ht0 : 0 < t := by nlinarith
        have hz_lt : z < 67 := by omega
        have hp_pr := (hP p hp).1
        have hp' : p = 2 * 13 * z * t - 1 := by omega
        have hzodd : z % 2 = 1 := odd_mod_two hz (by omega)
        obtain ⟨m, hm'⟩ : ∃ m, z = 2 * m + 1 := ⟨z / 2, by omega⟩
        have hm_lo : 14 ≤ m := by omega
        have hm_hi : m < 33 := by omega
        interval_cases m <;> (norm_num at hm'; subst hm') <;> first
          | omega
          | (norm_num at hz; done)
          | (interval_cases t <;> norm_num at hp' <;> subst hp' <;> first | omega | (norm_num at hp_pr))
    · have hle : 1664 ≤ p + 1 := by
        by_contra hlt
        obtain ⟨m, hm⟩ := hd
        have hm0 : m ≠ 0 := by rintro rfl; omega
        have h2p : 2 ∣ p + 1 := two_dvd_succ (hP p hp).1 (hP p hp).2
        have h2m : 2 ∣ m := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 2 13)).mp (hm ▸ h2p)
        obtain ⟨k, u, hu_odd, hmul⟩ := Nat.exists_eq_two_pow_mul_odd hm0
        by_cases hu : u = 1
        · rw [hu, mul_one] at hmul
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            rw [hk0', pow_zero] at hmul
            obtain ⟨s, hs⟩ := h2m
            omega
          have heq : p + 1 = 2 ^ k * 13 := by rw [hm, hmul, mul_comm]
          have hk7 : k < 7 := by
            by_contra hcon
            have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have hp_pr := (hP p hp).1
          have hp' : p = 2 ^ k * 13 - 1 := by omega
          interval_cases k <;> norm_num at hp' <;> subst hp' <;>
            first | omega | (exact h103 hp) | (norm_num at hp_pr)
        · have hr := Nat.minFac_prime hu
          have hru : u.minFac ∣ u := Nat.minFac_dvd u
          have hum : u ∣ m := ⟨2 ^ k, by rw [hmul, mul_comm]⟩
          have hrp : u.minFac ∣ p + 1 := (hru.trans hum).trans ⟨13, by rw [hm, mul_comm]⟩
          have hr2 : u.minFac ≠ 2 := by
            intro h2
            obtain ⟨t, ht⟩ := hu_odd
            obtain ⟨s, hs⟩ := h2 ▸ hru
            omega
          have hrz : u.minFac ≠ z := fun h => hzd (h ▸ hrp)
          have hr13 : u.minFac ≠ 13 := fun h => hsq (by rw [hm]; exact mul_dvd_mul_left 13 (h ▸ (hru.trans hum)))
          exact hlt (h13odd u.minFac hr hr2 hrz hr13 hrp)
      omega

lemma R1663_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 29 ≤ z) (hzhi : z ≤ 619) (hp : p ∈ P) (hd : 1663 ∣ p + 1)
    (hsq : ¬ 1663 * 1663 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 1663 ≤ r) : 13303 ≤ p := by
  have hle : 13304 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
    (by omega) hz (by omega) hd hsq hmin (by omega) (by norm_num)
    (fun k hk hkT hpr heq => by
      have hk3 : k < 3 := by
        by_contra hcon
        have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq))
  omega

lemma R103_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 29 ≤ z) (hp : p ∈ P) (hd : 103 ∣ p + 1) (hsq : ¬ 103 * 103 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 103 ≤ r)
    (h823 : p ≠ 823) (hz103 : z ≠ 103) : 5973 ≤ p := by
  have hle : 5974 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
    (Ne.symm hz103) hz (by omega) hd hsq hmin (by omega) (by norm_num)
    (fun k hk hkT hpr heq => by
      have hk6 : k < 6 := by
        by_contra hcon
        have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq)
      · exact h823 heq)
  omega

lemma R823_a2 {p z : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hzlo : 29 ≤ z) (hzhi : z ≤ 619) (hp : p ∈ P) (hd : 823 ∣ p + 1)
    (hsq : ¬ 823 * 823 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → 823 ≤ r) :
    (if 139 ≤ z then 228793 else 47733) ≤ p := by
  split_ifs with hz139
  · have hle : 228794 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
      (by omega) hz (by omega) hd hsq hmin (by omega) (by norm_num)
      (fun k hk hkT hpr heq => by
        have hk9 : k < 9 := by
          by_contra hcon
          have h1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 := Nat.mul_le_mul_right 823 h1
          norm_num at h2; omega
        interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq))
    omega
  · have hle : 47734 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
      (by omega) hz (by omega) hd hsq hmin (by omega) (by norm_num)
      (fun k hk hkT hpr heq => by
        have hk6 : k < 6 := by
          by_contra hcon
          have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 := Nat.mul_le_mul_right 823 h1
          norm_num at h2; omega
        interval_cases k <;> (try norm_num at hkT) <;> (try norm_num at hpr) <;> (try norm_num at heq))
    omega

-- Core master wrapper for a = 2 mod 4 with custom extra weights βz on non-core primes.
-- βz agrees with B on {3, 5, 7, 13, 31, 61, 103, 127, 823, 1663, 8191, 16381} (not needed there),
-- and satisfies 1 + 1/p <= βz p <= B p and the parent step condition on any tuned z-leaves.
lemma kill_a2_no13 {m z e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPz : ∀ p ∈ P, p ≠ z)
    (hz : z.Prime) (hzlo : 23 ≤ z) (hzhi : z ≤ 619)
    (hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (hm4 : m % 4 = 2) (h13 : 13 ∉ P)
    (βz : ℕ → ℚ)
    (hBz : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ βz p ∧ βz p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4z : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      βz c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ βz c ∨
        (1 + 1 / (c : ℚ)) * βz p ≤ βz c)
    (hZdisj : ∀ c ∈ ({3, 5, 7, 31, 61, 127, 8191, 16381} : Finset ℕ),
      βz c = ((c : ℚ) + 1) / ((c : ℚ) - 1))
    (hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) * ∏ q ∈ L, βz q ≤ 10200 / 10000) :
    False := by
  classical
  obtain ⟨S1, -, S2, -, -, S6, -, -⟩ := facts hP hK E
  obtain ⟨h5, h3, T3, T5, h11, h17, h19, h23, h29, h43⟩ := case_a2_pre hP hK E (by omega) hm4
  let β : ℕ → ℚ := fun q =>
    if q = 3 then 8 / 5
    else if q = 5 then 6 / 5
    else if q = 7 then 8 / 7 * (224 / 222)
    else if q = 31 then 32 / 31 * (62 / 61 * (488 / 486))
    else if q = 61 then 62 / 61 * (488 / 486)
    else if q = 127 then 128 / 127 * (5842 / 5840)
    else if q = 8191 then 8192 / 8191 * (16382 / 16381 * (753526 / 753524))
    else if q = 16381 then 16382 / 16381 * (753526 / 753524)
    else βz q
  have hβ3 : β 3 = 8 / 5 := by simp [β]
  have hβ5 : β 5 = 6 / 5 := by simp [β]
  have hβ7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
  have hβ31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by simp [β]
  have hβ61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
  have hβ127 : β 127 = 128 / 127 * (5842 / 5840) := by simp [β]
  have hβ8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (753526 / 753524)) := by simp [β]
  have hβ16381 : β 16381 = 16382 / 16381 * (753526 / 753524) := by simp [β]
  have hβ_eq : ∀ q, q ∉ ({3, 5, 7, 31, 61, 127, 8191, 16381} : Finset ℕ) → β q = βz q := fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [β, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hmem : p ∈ ({3, 5, 7, 31, 61, 127, 8191, 16381} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hβ3]; norm_num
      · rw [hβ5]; norm_num
      · rw [hβ7]; norm_num
      · rw [hβ31]; norm_num
      · rw [hβ61]; norm_num
      · rw [hβ127]; norm_num
      · rw [hβ8191]; norm_num
      · rw [hβ16381]; norm_num
    · rw [hβ_eq p hmem]; exact hBz p hp
  have hβ_le_βz : ∀ p ∈ P, β p ≤ βz p := by
    intro p hp
    by_cases hmem : p ∈ ({3, 5, 7, 31, 61, 127, 8191, 16381} : Finset ℕ)
    · rw [hZdisj p hmem]; exact (hB p hp).2
    · rw [hβ_eq p hmem]
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos hz.pos _) E β hB
    (fun p hp c hc hcd hmin hne => by
      have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → c ≤ r :=
        fun r hr hr2 hrz hrd => hmin r hr hr2 (by simp [hrz]) hrd
      by_cases e3 : c = 3
      · subst e3; obtain rfl : p = 5 := T3 p hp hcd; rw [hβ3, hβ5]; norm_num
      by_cases e5 : c = 5
      · subst e5; exact absurd hcd (T5 p hp)
      by_cases e7 : c = 7
      · subst e7
        have hge : 223 ≤ p := R7_a2 hP hz hzlo hp hcd (S6 7 (by norm_num) (by norm_num) (by simp; omega) p hp)
          hmin' (fun r hr hr2 hrz hrd => S1 r hr hr2 (by simp [hrz]) p hp hrd)
          h11 h13 h17 h19 h23 h29 T3 T5
        rw [hβ7]
        exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e31 : c = 31
      · subst e31
        by_cases hp61 : p = 61
        · subst hp61; rw [hβ31, hβ61]; norm_num
        · have hge : 991 ≤ p := R31_a2 hP hz hzlo hp hcd
            (S6 31 (by norm_num) (by norm_num) (by simp [hPz 31 hc]) p hp)
            hmin' hp61 (Ne.symm (hPz 31 hc))
          rw [hβ31]
          exact step_ge (t := 991) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e61 : c = 61
      · subst e61
        have hge : 487 ≤ p := R61_a2 hP hz hzlo hp hcd
          (S6 61 (by norm_num) (by norm_num) (by simp [hPz 61 hc]) p hp)
          hmin' (Ne.symm (hPz 61 hc))
        rw [hβ61]
        exact step_ge (t := 487) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e127 : c = 127
      · subst e127
        have hge' := R127_a2 hP hz hzlo hp hcd
          (S6 127 (by norm_num) (by norm_num) (by simp [hPz 127 hc]) p hp)
          hmin' (Ne.symm (hPz 127 hc))
        have hge : 5841 ≤ p := by split_ifs at hge' <;> omega
        rw [hβ127]
        exact step_ge (t := 5841) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e8191 : c = 8191
      · subst e8191
        by_cases hp16 : p = 16381
        · subst hp16; rw [hβ8191, hβ16381]; norm_num
        · have hge : 262111 ≤ p := R8191_a2 hP hz hzlo hzhi hp hcd
            (S6 8191 (by norm_num) (by norm_num) (by simp; omega) p hp) hmin' hp16
          rw [hβ8191]
          exact step_ge (t := 262111) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e16381 : c = 16381
      · subst e16381
        have hge : 753525 ≤ p := R16381_a2 hP hz hzlo hzhi hp hcd
          (S6 16381 (by norm_num) (by norm_num) (by simp; omega) p hp) hmin'
        rw [hβ16381]
        exact step_ge (t := 753525) (by norm_num) hge (hB p hp).2 (by norm_num)
      have hcnot : c ∉ ({3, 5, 7, 31, 61, 127, 8191, 16381} : Finset ℕ) := by
        simp [e3, e5, e7, e31, e61, e127, e8191, e16381]
      rw [hβ_eq c hcnot] at hne ⊢
      rcases h4z p hp c hc hcd hmin hne with hBstep | hβstep
      · exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans hBstep
      · exact (mul_le_mul_of_nonneg_left (hβ_le_βz p hp) (by positivity)).trans hβstep)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
  have hmers := mersenne_bound_8191 β (L.filter (fun q => ∃ k, q + 1 = 2 ^ k))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1, (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
    (by rw [hβ3, hβ7, hβ31, hβ127, hβ8191]; norm_num)
  have hrest_le : ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤
      ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), βz q :=
    Finset.prod_le_prod (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq => hβ_le_βz q (hLP (Finset.mem_filter.mp hq).1))
  have hKq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hKr0 : (0 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hrest := (mul_le_mul_of_nonneg_left hrest_le hKr0).trans
    (hΛ (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k)) ((Finset.filter_subset _ _).trans hLP)
      (fun q hq => ⟨hLleaf q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩))
  have h2m : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have := one_div_le_one_div_of_le (by positivity) h2m; linarith
  have hMval : (β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068) =
      (8 / 5) * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) *
        (128 / 127 * (5842 / 5840)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068) := by
    rw [hβ3, hβ7, hβ31, hβ127, hβ8191]
  rw [hMval] at hmers
  have hrest0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hL1 : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) * ∏ q ∈ L, β q ≤
      ((8 / 5) * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) *
        (128 / 127 * (5842 / 5840)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) *
        (10200 / 10000) := by
    rw [← hsplit]
    calc ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) *
          ((∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q)
        ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) *
          (((8 / 5) * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) *
            (128 / 127 * (5842 / 5840)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmers hrest0) hKr0
      _ = ((8 / 5) * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) *
            (128 / 127 * (5842 / 5840)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) *
            (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) * ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrest (by norm_num)
  have hfin : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (((8 / 5) * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) *
        (128 / 127 * (5842 / 5840)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) *
        (10200 / 10000)) := by
    refine hmain.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hT hL1 (mul_nonneg hKr0 (Finset.prod_nonneg fun q hq => (hβpos q hq).le)) (by norm_num)
  norm_num at hfin


lemma kill_a2_with13_no103 {m z e : ℕ} {P : Finset ℕ} {B : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPz : ∀ p ∈ P, p ≠ z)
    (hz : z.Prime) (hzlo : 29 ≤ z) (hzhi : z ≤ 619)
    (hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (hm4 : m % 4 = 2) (h13 : 13 ∈ P) (h103 : 103 ∉ P)
    (βz : ℕ → ℚ)
    (hBz : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ βz p ∧ βz p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4z : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      βz c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ βz c ∨
        (1 + 1 / (c : ℚ)) * βz p ≤ βz c)
    (hZdisj : ∀ c ∈ ({3, 5, 7, 13, 31, 127, 1663, 8191, 16381} : Finset ℕ),
      βz c = ((c : ℚ) + 1) / ((c : ℚ) - 1))
    (hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) * ∏ q ∈ L, βz q ≤ B)
    (hB_ok : (if z = 43 then (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (1118 / 1116))) *
      (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B
      else (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (1664 / 1662))) *
      (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B) < 2) :
    False := by
  classical
  obtain ⟨S1, -, S2, -, -, S6, -, -⟩ := facts hP hK E
  obtain ⟨h5, h3, T3, T5, h11, h17, h19, h23, h29, h43⟩ := case_a2_pre hP hK E (by omega) hm4
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by simp; omega) 13 h13 (by norm_num)
  have h31 : 31 ∉ P := by
    intro h31P
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund hP (pow_pos hz.pos _) (Nat.le_add_left _ _) E hsub
    revert h; decide
  let w13 : ℚ := if z = 43 then 14 / 13 * (1118 / 1116) else 14 / 13 * (1664 / 1662)
  let β : ℕ → ℚ := fun q =>
    if q = 3 then 8 / 5
    else if q = 5 then 6 / 5
    else if q = 7 then 8 / 7 * w13
    else if q = 13 then w13
    else if q = 31 then 1
    else if q = 127 then 128 / 127 * (7366 / 7364)
    else if q = 1663 then 1664 / 1663 * (13304 / 13302)
    else if q = 8191 then 8192 / 8191 * (16382 / 16381 * (753526 / 753524))
    else if q = 16381 then 16382 / 16381 * (753526 / 753524)
    else βz q
  have hβ3 : β 3 = 8 / 5 := by simp [β]
  have hβ5 : β 5 = 6 / 5 := by simp [β]
  have hβ7 : β 7 = 8 / 7 * w13 := by simp [β]
  have hβ13 : β 13 = w13 := by simp [β]
  have hβ31 : β 31 = 1 := by simp [β]
  have hβ127 : β 127 = 128 / 127 * (7366 / 7364) := by simp [β]
  have hβ1663 : β 1663 = 1664 / 1663 * (13304 / 13302) := by simp [β]
  have hβ8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (753526 / 753524)) := by simp [β]
  have hβ16381 : β 16381 = 16382 / 16381 * (753526 / 753524) := by simp [β]
  have hβ_eq : ∀ q, q ∉ ({3, 5, 7, 13, 31, 127, 1663, 8191, 16381} : Finset ℕ) → β q = βz q := fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [β, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hmem : p ∈ ({3, 5, 7, 13, 31, 127, 1663, 8191, 16381} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hβ3]; norm_num
      · rw [hβ5]; norm_num
      · rw [hβ7]; dsimp only [w13]; split_ifs <;> norm_num
      · rw [hβ13]; dsimp only [w13]; split_ifs <;> norm_num
      · exact absurd hp h31
      · rw [hβ127]; norm_num
      · rw [hβ1663]; norm_num
      · rw [hβ8191]; norm_num
      · rw [hβ16381]; norm_num
    · rw [hβ_eq p hmem]; exact hBz p hp
  have hβ_le_βz : ∀ p ∈ P, β p ≤ βz p := by
    intro p hp
    by_cases hmem : p ∈ ({3, 5, 7, 13, 31, 127, 1663, 8191, 16381} : Finset ℕ)
    · rw [hZdisj p hmem]; exact (hB p hp).2
    · rw [hβ_eq p hmem]
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos hz.pos _) E β hB
    (fun p hp c hc hcd hmin hne => by
      have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → c ≤ r :=
        fun r hr hr2 hrz hrd => hmin r hr hr2 (by simp [hrz]) hrd
      by_cases e3 : c = 3
      · subst e3; obtain rfl : p = 5 := T3 p hp hcd; rw [hβ3, hβ5]; norm_num
      by_cases e5 : c = 5
      · subst e5; exact absurd hcd (T5 p hp)
      by_cases e7 : c = 7
      · subst e7
        obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (by simp; omega) p hp 13 h13 hcd (by norm_num)
        rw [hβ7, hβ13]; dsimp only [w13]; split_ifs <;> norm_num
      by_cases e13 : c = 13
      · subst e13
        have hge := R13_a2 hP hz hzlo hp hcd
          (S6 13 (by norm_num) (by norm_num) (by simp; omega) p hp) hmin'
          (fun r hr hr2 hrz hrd => S1 r hr hr2 (by simp [hrz]) p hp hrd)
          h17 h19 h23 h29 h31 h43 h103 T3 T5
        by_cases ez43 : z = 43
        · simp [ez43] at hge
          rw [hβ13]; dsimp only [w13]; rw [if_pos ez43]
          exact step_ge (t := 1117) (by norm_num) hge (hB p hp).2 (by norm_num)
        · simp [ez43] at hge
          rw [hβ13]; dsimp only [w13]; rw [if_neg ez43]
          exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e31 : c = 31
      · subst e31; exact absurd hc h31
      by_cases e127 : c = 127
      · subst e127
        have hge := R127_a2 hP hz (by omega) hp hcd
          (S6 127 (by norm_num) (by norm_num) (by simp [hPz 127 hc]) p hp)
          hmin' (Ne.symm (hPz 127 hc))
        simp [hzlo] at hge
        rw [hβ127]
        exact step_ge (t := 7365) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e1663 : c = 1663
      · subst e1663
        have hge : 13303 ≤ p := R1663_a2 hP hz hzlo hzhi hp hcd
          (S6 1663 (by norm_num) (by norm_num) (by simp; omega) p hp) hmin'
        rw [hβ1663]
        exact step_ge (t := 13303) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e8191 : c = 8191
      · subst e8191
        by_cases hp16 : p = 16381
        · subst hp16; rw [hβ8191, hβ16381]; norm_num
        · have hge : 262111 ≤ p := R8191_a2 hP hz (by omega) hzhi hp hcd
            (S6 8191 (by norm_num) (by norm_num) (by simp; omega) p hp) hmin' hp16
          rw [hβ8191]
          exact step_ge (t := 262111) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e16381 : c = 16381
      · subst e16381
        have hge : 753525 ≤ p := R16381_a2 hP hz (by omega) hzhi hp hcd
          (S6 16381 (by norm_num) (by norm_num) (by simp; omega) p hp) hmin'
        rw [hβ16381]
        exact step_ge (t := 753525) (by norm_num) hge (hB p hp).2 (by norm_num)
      have hcnot : c ∉ ({3, 5, 7, 13, 31, 127, 1663, 8191, 16381} : Finset ℕ) := by
        simp [e3, e5, e7, e13, e31, e127, e1663, e8191, e16381]
      rw [hβ_eq c hcnot] at hne ⊢
      rcases h4z p hp c hc hcd hmin hne with hBstep | hβstep
      · exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans hBstep
      · exact (mul_le_mul_of_nonneg_left (hβ_le_βz p hp) (by positivity)).trans hβstep)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
  have hmers := mersenne_bound_8191 β (L.filter (fun q => ∃ k, q + 1 = 2 ^ k))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1, (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
    (by rw [hβ3, hβ7, hβ31, hβ127, hβ8191]; dsimp only [w13]; split_ifs <;> norm_num)
  have hrest_le : ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤
      ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), βz q :=
    Finset.prod_le_prod (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq => hβ_le_βz q (hLP (Finset.mem_filter.mp hq).1))
  have hKq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hKr0 : (0 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hrest := (mul_le_mul_of_nonneg_left hrest_le hKr0).trans
    (hΛ (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k)) ((Finset.filter_subset _ _).trans hLP)
      (fun q hq => ⟨hLleaf q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩))
  have h2m : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have := one_div_le_one_div_of_le (by positivity) h2m; linarith
  have hrest0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068) := by
    rw [hβ3, hβ7, hβ31, hβ127, hβ8191]; dsimp only [w13]; split_ifs <;> norm_num
  have hL1 : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) * ∏ q ∈ L, β q ≤
      ((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) * B := by
    rw [← hsplit]
    calc ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) *
          ((∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q)
        ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) *
          (((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmers hrest0) hKr0
      _ = ((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) *
            (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) * ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrest hM0
  have hfin : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) * B) := by
    refine hmain.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hT hL1 (mul_nonneg hKr0 (Finset.prod_nonneg fun q hq => (hβpos q hq).le)) (by norm_num)
  rw [hβ3, hβ7, hβ31, hβ127, hβ8191] at hfin
  dsimp only [w13] at hfin
  split_ifs at hfin hB_ok <;> norm_num at hfin hB_ok <;> linarith

lemma kill_a2_with13_103 {m z e : ℕ} {P : Finset ℕ} {B : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPz : ∀ p ∈ P, p ≠ z)
    (hz : z.Prime) (hzlo : 29 ≤ z) (hzhi : z ≤ 619)
    (hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (hm4 : m % 4 = 2) (h13 : 13 ∈ P) (h103 : 103 ∈ P)
    (βz : ℕ → ℚ)
    (hBz : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ βz p ∧ βz p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4z : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      βz c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ βz c ∨
        (1 + 1 / (c : ℚ)) * βz p ≤ βz c)
    (hZdisj : ∀ c ∈ ({3, 5, 7, 13, 31, 103, 127, 823, 8191, 16381} : Finset ℕ),
      βz c = ((c : ℚ) + 1) / ((c : ℚ) - 1))
    (hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) * ∏ q ∈ L, βz q ≤ B)
    (hB_ok : (if 139 ≤ z then (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))))) *
      (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B
      else (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) *
      (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B) < 2) :
    False := by
  classical
  obtain ⟨S1, -, S2, -, -, S6, -, -⟩ := facts hP hK E
  obtain ⟨h5, h3, T3, T5, -, -, -, -, -, -⟩ := case_a2_pre hP hK E (by omega) hm4
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by simp; omega) 13 h13 (by norm_num)
  have h31 : 31 ∉ P := by
    intro h31P
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund hP (pow_pos hz.pos _) (Nat.le_add_left _ _) E hsub; revert h; decide
  have h127 : 127 ∉ P := by
    intro h127P
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund hP (pow_pos hz.pos _) (Nat.le_add_left _ _) E hsub; revert h; decide
  let w823 : ℚ := if 139 ≤ z then 824 / 823 * (228794 / 228792) else 824 / 823 * (47734 / 47732)
  let β : ℕ → ℚ := fun q =>
    if q = 3 then 8 / 5
    else if q = 5 then 6 / 5
    else if q = 7 then 8 / 7 * (14 / 13 * (104 / 103 * w823))
    else if q = 13 then 14 / 13 * (104 / 103 * w823)
    else if q = 31 then 1
    else if q = 103 then 104 / 103 * w823
    else if q = 127 then 1
    else if q = 823 then w823
    else if q = 8191 then 8192 / 8191 * (16382 / 16381 * (753526 / 753524))
    else if q = 16381 then 16382 / 16381 * (753526 / 753524)
    else βz q
  have hβ3 : β 3 = 8 / 5 := by simp [β]
  have hβ5 : β 5 = 6 / 5 := by simp [β]
  have hβ7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * w823)) := by simp [β]
  have hβ13 : β 13 = 14 / 13 * (104 / 103 * w823) := by simp [β]
  have hβ31 : β 31 = 1 := by simp [β]
  have hβ103 : β 103 = 104 / 103 * w823 := by simp [β]
  have hβ127 : β 127 = 1 := by simp [β]
  have hβ823 : β 823 = w823 := by simp [β]
  have hβ8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (753526 / 753524)) := by simp [β]
  have hβ16381 : β 16381 = 16382 / 16381 * (753526 / 753524) := by simp [β]
  have hβ_eq : ∀ q, q ∉ ({3, 5, 7, 13, 31, 103, 127, 823, 8191, 16381} : Finset ℕ) → β q = βz q := fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [β, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hmem : p ∈ ({3, 5, 7, 13, 31, 103, 127, 823, 8191, 16381} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hβ3]; norm_num
      · rw [hβ5]; norm_num
      · rw [hβ7]; dsimp only [w823]; split_ifs <;> norm_num
      · rw [hβ13]; dsimp only [w823]; split_ifs <;> norm_num
      · exact absurd hp h31
      · rw [hβ103]; dsimp only [w823]; split_ifs <;> norm_num
      · exact absurd hp h127
      · rw [hβ823]; dsimp only [w823]; split_ifs <;> norm_num
      · rw [hβ8191]; norm_num
      · rw [hβ16381]; norm_num
    · rw [hβ_eq p hmem]; exact hBz p hp
  have hβ_le_βz : ∀ p ∈ P, β p ≤ βz p := by
    intro p hp
    by_cases hmem : p ∈ ({3, 5, 7, 13, 31, 103, 127, 823, 8191, 16381} : Finset ℕ)
    · rw [hZdisj p hmem]; exact (hB p hp).2
    · rw [hβ_eq p hmem]
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos hz.pos _) E β hB
    (fun p hp c hc hcd hmin hne => by
      have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → c ≤ r :=
        fun r hr hr2 hrz hrd => hmin r hr hr2 (by simp [hrz]) hrd
      by_cases e3 : c = 3
      · subst e3; obtain rfl : p = 5 := T3 p hp hcd; rw [hβ3, hβ5]; norm_num
      by_cases e5 : c = 5
      · subst e5; exact absurd hcd (T5 p hp)
      by_cases e7 : c = 7
      · subst e7
        obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (by simp; omega) p hp 13 h13 hcd (by norm_num)
        rw [hβ7, hβ13]; dsimp only [w823]; split_ifs <;> norm_num
      by_cases e13 : c = 13
      · subst e13
        obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (by simp; omega) p hp 103 h103 hcd (by norm_num)
        rw [hβ13, hβ103]; dsimp only [w823]; split_ifs <;> norm_num
      by_cases e31 : c = 31
      · subst e31; exact absurd hc h31
      by_cases e103 : c = 103
      · subst e103
        by_cases hp823 : p = 823
        · subst hp823; rw [hβ103, hβ823]; dsimp only [w823]; split_ifs <;> norm_num
        · have hge : 5973 ≤ p := R103_a2 hP hz hzlo hp hcd
            (S6 103 (by norm_num) (by norm_num) (by simp [hPz 103 hc]) p hp)
            hmin' hp823 (Ne.symm (hPz 103 hc))
          rw [hβ103]; dsimp only [w823]; split_ifs
          · exact step_ge (t := 5973) (by norm_num) hge (hB p hp).2 (by norm_num)
          · exact step_ge (t := 5973) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e127 : c = 127
      · subst e127; exact absurd hc h127
      by_cases e823 : c = 823
      · subst e823
        have hge := R823_a2 hP hz hzlo hzhi hp hcd
          (S6 823 (by norm_num) (by norm_num) (by simp; omega) p hp) hmin'
        rw [hβ823]; dsimp only [w823]
        split_ifs at hge ⊢
        · exact step_ge (t := 228793) (by norm_num) hge (hB p hp).2 (by norm_num)
        · exact step_ge (t := 47733) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e8191 : c = 8191
      · subst e8191
        by_cases hp16 : p = 16381
        · subst hp16; rw [hβ8191, hβ16381]; norm_num
        · have hge : 262111 ≤ p := R8191_a2 hP hz (by omega) hzhi hp hcd
            (S6 8191 (by norm_num) (by norm_num) (by simp; omega) p hp) hmin' hp16
          rw [hβ8191]
          exact step_ge (t := 262111) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e16381 : c = 16381
      · subst e16381
        have hge : 753525 ≤ p := R16381_a2 hP hz (by omega) hzhi hp hcd
          (S6 16381 (by norm_num) (by norm_num) (by simp; omega) p hp) hmin'
        rw [hβ16381]
        exact step_ge (t := 753525) (by norm_num) hge (hB p hp).2 (by norm_num)
      have hcnot : c ∉ ({3, 5, 7, 13, 31, 103, 127, 823, 8191, 16381} : Finset ℕ) := by
        simp [e3, e5, e7, e13, e31, e103, e127, e823, e8191, e16381]
      rw [hβ_eq c hcnot] at hne ⊢
      rcases h4z p hp c hc hcd hmin hne with hBstep | hβstep
      · exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans hBstep
      · exact (mul_le_mul_of_nonneg_left (hβ_le_βz p hp) (by positivity)).trans hβstep)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
  have hmers := mersenne_bound_8191 β (L.filter (fun q => ∃ k, q + 1 = 2 ^ k))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1, (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
    (by rw [hβ3, hβ7, hβ31, hβ127, hβ8191]; dsimp only [w823]; split_ifs <;> norm_num)
  have hrest_le : ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤
      ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), βz q :=
    Finset.prod_le_prod (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq => hβ_le_βz q (hLP (Finset.mem_filter.mp hq).1))
  have hKq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hKr0 : (0 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hrest := (mul_le_mul_of_nonneg_left hrest_le hKr0).trans
    (hΛ (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k)) ((Finset.filter_subset _ _).trans hLP)
      (fun q hq => ⟨hLleaf q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩))
  have h2m : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have := one_div_le_one_div_of_le (by positivity) h2m; linarith
  have hrest0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068) := by
    rw [hβ3, hβ7, hβ31, hβ127, hβ8191]; dsimp only [w823]; split_ifs <;> norm_num
  have hL1 : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) * ∏ q ∈ L, β q ≤
      ((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) * B := by
    rw [← hsplit]
    calc ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) *
          ((∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q)
        ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) *
          (((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmers hrest0) hKr0
      _ = ((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) *
            (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) * ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrest hM0
  have hfin : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) * B) := by
    refine hmain.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hT hL1 (mul_nonneg hKr0 (Finset.prod_nonneg fun q hq => (hβpos q hq).le)) (by norm_num)
  rw [hβ3, hβ7, hβ31, hβ127, hβ8191] at hfin
  dsimp only [w823] at hfin
  split_ifs at hfin hB_ok <;> norm_num at hfin hB_ok <;> linarith

-- Unified wrapper for plain z-mass <= B (works for all 27 plain primes!).
lemma kill_a2_plain {n z e0 : ℕ} {B : ℚ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hzlo : 29 ≤ z) (hzhi : z ≤ 619)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hm4 : padicValNat 2 n % 4 = 2)
    (he0 : e0 = 2 ∨ (e0 = 3 ∧ (z % 5 = 2 ∨ z % 5 = 3)))
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ e0) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ B)
    (hB_le : B ≤ 10200 / 10000)
    (hB_no103 : (if z = 43 then (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (1118 / 1116))) *
      (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B
      else (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (1664 / 1662))) *
      (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B) < 2)
    (hB_103 : (if 139 ≤ z then (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))))) *
      (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B
      else (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) *
      (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B) < 2) :
    padicValNat 2 n ≤ 19 := by
  by_contra hcon
  have hm : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨P, hP, hPz, -, hK, hze, E⟩ := balance_setup h hz (by omega) hS hm (by norm_num)
  have he_ge : e0 ≤ n.factorization z := by
    rcases he0 with rfl | ⟨rfl, hzm⟩
    · exact hze
    · have hne2 := exp_not_mod4_eq2_of_five hP hK E (by omega) hzm hm4
      omega
  have hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) *
        ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ B := fun L hLP hL => by
    have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
      zleaf_form hz (by omega) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right (ratio_le_of_le_exp (by omega) he_ge) hprod0).trans
      (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩))
  let β0 : ℕ → ℚ := fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hB0 : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β0 p ∧ β0 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h40 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β0 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ β0 c ∨
        (1 + 1 / (c : ℚ)) * β0 p ≤ β0 c := fun _ _ _ _ _ _ hne => absurd rfl hne
  by_cases h13 : 13 ∈ P
  · by_cases h103 : 103 ∈ P
    · exact kill_a2_with13_103 hP hPz hz hzlo hzhi hK E hm hm4 h13 h103 β0 hB0 h40 (fun _ _ => rfl) hΛ hB_103
    · exact kill_a2_with13_no103 hP hPz hz hzlo hzhi hK E hm hm4 h13 h103 β0 hB0 h40 (fun _ _ => rfl) hΛ hB_no103
  · exact kill_a2_no13 hP hPz hz (by omega) hzhi hK E hm hm4 h13 β0 hB0 h40 (fun _ _ => rfl)
      (fun L hLP hL => (hΛ L hLP hL).trans hB_le)

-- Section 4. The 27 plain uniform kills for a = 2 mod 4.

lemma kill_a2_43 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 43)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 43) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 43) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({5503} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 43 ≤ 43 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 43 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 17) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 57) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 49) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 229) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 275) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 917) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_47 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 47)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 47) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 47) (X := 10000) (J := 3) (by norm_num) (by norm_num) (by norm_num) ({751} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 47 ≤ 47 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 47 ^ j - 1 := by omega
    interval_cases j
    · have hkj : k < 8 := by
        by_contra hcon
        have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (47 ^ 1) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 31) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 17) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 125) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 501) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 31) (b := 97) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2005) (by omega) (by omega) (by omega))
    · have hkj : k < 3 := by
        by_contra hcon
        have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (47 ^ 2) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 631) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2945) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_59 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 59)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 59) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 59) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) (∅ : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 59 ≤ 59 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 59 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 39) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 47) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 157) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 23) (b := 41) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 629) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 755) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2517) (by omega) (by omega) (by omega)))
    (by intro q hq; simp at hq) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_67 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 67)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 67) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 67) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({2143} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 67 ≤ 67 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 67 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 19) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 89) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 107) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 357) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1429) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 1715) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_73 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 73)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 73) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 73) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({9343} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 73 ≤ 73 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 73 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 29) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 97) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 53) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 389) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 467) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1557) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_89 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 89)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 89) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 89) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({1423} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 89 ≤ 89 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 89 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 59) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 71) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 237) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 949) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 1139) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_101 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 101)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 101) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 101) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) (∅ : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 101 ≤ 101 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 101 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 67) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 13) (b := 31) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 269) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 323) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1077) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 23) (b := 281) (by omega) (by omega) (by omega)))
    (by intro q hq; simp at hq) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_103 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 103)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 103) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 103) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({823} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 103 ≤ 103 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 103 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 41) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 137) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 549) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 659) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2197) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_107 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 107)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 107) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 107) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) (∅ : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 107 ≤ 107 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 107 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 71) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 61) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 285) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 29) (b := 59) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1141) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 41) (b := 167) (by omega) (by omega) (by omega)))
    (by intro q hq; simp at hq) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_109 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 109)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 109) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 109) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) (∅ : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 109 ≤ 109 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 109 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 31) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 145) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 13) (b := 67) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 581) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 317) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2325) (by omega) (by omega) (by omega)))
    (by intro q hq; simp at hq) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_113 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 113)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 113) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 113) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) (∅ : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 113 ≤ 113 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 113 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 75) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 41) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 301) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 13) (b := 139) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1205) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 1033) (by omega) (by omega) (by omega)))
    (by intro q hq; simp at hq) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_127 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 127)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 127) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 127) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) (∅ : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 127 ≤ 127 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 127 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 23) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 169) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 203) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 677) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 17) (b := 239) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2709) (by omega) (by omega) (by omega)))
    (by intro q hq; simp at hq) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_131 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 131)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 131) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 131) (X := 50000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({523} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 131 ≤ 131 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 131 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 87) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 349) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 419) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1397) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 83) (b := 101) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 5589) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 6707) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_137 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 137)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 137) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 137) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({547} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 137 ≤ 137 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 137 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 91) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 365) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 313) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1461) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 797) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 5845) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_173 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 173)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 173) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 173) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({691, 2767, 11071} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 173 ≤ 173 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 173 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 115) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 461) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1845) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_197 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 197)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 197) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 197) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({787} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 197 ≤ 197 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 197 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 131) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 525) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 23) (b := 137) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2101) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_227 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 227)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 227) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 227) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({907, 3631} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 227 ≤ 227 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 227 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 151) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 605) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2421) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_263 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 263)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 263) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 263) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({1051} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 263 ≤ 263 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 263 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 175) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 701) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 601) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2805) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_271 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 271)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 271) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 271) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({541} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 271 ≤ 271 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 271 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 361) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 197) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1445) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 13) (b := 667) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 5781) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_307 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 307)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 307) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 307) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({613} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 307 ≤ 307 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 307 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 409) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 491) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1637) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 893) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_331 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 331)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 331) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 331) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({661, 2647} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 331 ≤ 331 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 331 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 441) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1765) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 1513) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_337 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 337)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 337) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 337) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({673} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 337 ≤ 337 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 337 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 449) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 539) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1797) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_367 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 367)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 367) (e0 := 3) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inr ⟨rfl, by norm_num⟩) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 367) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({733} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 367 ≤ 367 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 367 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 489) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 587) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1957) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_379 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 379)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 379) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 379) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({757} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 379 ≤ 379 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 379 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 505) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 433) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2021) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_439 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 439)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 439) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 439) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({877, 3511} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 439 ≤ 439 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 439 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 585) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2341) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_499 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 499)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 499) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 499) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({997} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 499 ≤ 499 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 499 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 665) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 13) (b := 307) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2661) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma kill_a2_619 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 619)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_plain (z := 619) (e0 := 2) (B := 100437 / 100000) h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro L hL
  have hzm := zleaf_mass (z := 619) (X := 10000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({1237, 4951} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 619 ≤ 619 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 619 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 825) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 3301) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]


-- Section 5. Tuned-leaf kills for z in {29, 37, 61, 71, 139, 157, 199, 211, 229}.

lemma kill_a2_tuned1 {n z e0 q1 p1 X J : ℕ} {B : ℚ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hzlo : 29 ≤ z) (hzhi : z ≤ 619)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hm4 : padicValNat 2 n % 4 = 2)
    (he0 : e0 = 2 ∨ (e0 = 3 ∧ (z % 5 = 2 ∨ z % 5 = 3)))
    (hq1 : q1.Prime) (hq1_2 : 3 ≤ q1) (hq1_disj : q1 ∉ ({3, 5, 7, 13, 31, 61, 103, 127, 823, 1663, 8191, 16381} : Finset ℕ))
    (hp1_ge : 2 * q1 ≤ p1 + 1)
    (hp1_step : ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ p ∈ P, p ≠ z) →
      (∀ p ∈ P, 3 ∣ p + 1 → p = 5) → (∀ p ∈ P, ¬ 5 ∣ p + 1) →
      ∀ p ∈ P, q1 ∣ p + 1 → ¬ q1 * q1 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ p + 1 → q1 ≤ r) → p1 ≤ p)
    (hX : 4 ≤ X) (hJ : 1 ≤ J) (T : Finset ℕ)
    (hT : ∀ q k j : ℕ, q.Prime → 1 ≤ k → 1 ≤ j → j < J → q < X → q + 1 = 2 ^ k * z ^ j → q ∈ T)
    (hT2 : ∀ q ∈ T, 2 ≤ q)
    (hfin_T : (1 + 1 / ((z : ℚ)) ^ e0) *
      ((∏ q ∈ T, (if q = q1 then ((q1 : ℚ) + 1) / (q1 : ℚ) * (((p1 : ℚ) + 1) / ((p1 : ℚ) - 1)) else ((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ((((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ J * ((z : ℚ) ^ J / ((z : ℚ) ^ J - 3)))) ≤ B)
    (hB_le : B ≤ 10200 / 10000)
    (hB_no103 : (if z = 43 then (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (1118 / 1116))) *
      (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B
      else (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (1664 / 1662))) *
      (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B) < 2)
    (hB_103 : (if 139 ≤ z then (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))))) *
      (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B
      else (1 + 1 / (2 : ℚ) ^ 20) * ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) *
      (8192 / 8191 * (16382 / 16381 * (753526 / 753524))) * (131072 / 131068)) * B) < 2) :
    padicValNat 2 n ≤ 19 := by
  by_contra hcon
  have hm : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨P, hP, hPz, -, hK, hze, E⟩ := balance_setup h hz (by omega) hS hm (by norm_num)
  obtain ⟨-, -, -, -, -, S6, -, -⟩ := facts hP hK E
  obtain ⟨-, -, T3, T5, -, -, -, -, -, -⟩ := case_a2_pre hP hK E (by omega) hm4
  have he_ge : e0 ≤ n.factorization z := by
    rcases he0 with rfl | ⟨rfl, hzm⟩
    · exact hze
    · have hne2 := exp_not_mod4_eq2_of_five hP hK E (by omega) hzm hm4; omega
  let βz : ℕ → ℚ := fun q =>
    if q = q1 then ((q1 : ℚ) + 1) / (q1 : ℚ) * (((p1 : ℚ) + 1) / ((p1 : ℚ) - 1))
    else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hq1_w : 1 + 1 / (q1 : ℚ) ≤ βz q1 ∧ βz q1 ≤ ((q1 : ℚ) + 1) / ((q1 : ℚ) - 1) := by
    simp only [βz, if_pos rfl]
    have hq1q : (3 : ℚ) ≤ q1 := by exact_mod_cast hq1_2
    have hp1q : (2 : ℚ) ≤ p1 := by exact_mod_cast (show 2 ≤ p1 by omega)
    have h1 : (1 : ℚ) ≤ ((p1 : ℚ) + 1) / ((p1 : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have he1 : 1 + 1 / (q1 : ℚ) = ((q1 : ℚ) + 1) / (q1 : ℚ) := by field_simp
    constructor
    · rw [he1]; exact le_mul_of_one_le_right (by positivity) h1
    · rw [← he1]; exact B_step (by omega) hp1_ge
  have hBz : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ βz p ∧ βz p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e1 : p = q1
    · subst e1; exact hq1_w
    · simp only [βz, if_neg e1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4z : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      βz c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ βz c ∨
        (1 + 1 / (c : ℚ)) * βz p ≤ βz c := by
    intro p hp c hc hcd hmin hne
    by_cases e1 : c = q1
    · subst c
      have hge := hp1_step P hP hPz T3 T5 p hp hcd
        (S6 q1 hq1 (by omega) (by rw [Finset.mem_singleton]; exact hPz q1 hc) p hp)
        (fun r hr hr2 hrz hrd => hmin r hr hr2 (by simp [hrz]) hrd)
      left
      simp only [βz, if_pos rfl]
      have hq1q : (3 : ℚ) ≤ q1 := by exact_mod_cast hq1_2
      have he1 : 1 + 1 / (q1 : ℚ) = ((q1 : ℚ) + 1) / (q1 : ℚ) := by field_simp
      rw [he1]
      exact mul_le_mul_of_nonneg_left (B_anti (by omega) hge) (div_nonneg (by linarith) (by linarith))
    · exact absurd (by simp [βz, e1]) hne
  have hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) *
        ∏ q ∈ L, βz q ≤ B := fun L hLP hL => by
    have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
      zleaf_form hz (by omega) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hβpos : ∀ q ∈ L, 0 < βz q := fun q hq => by
      have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg q)
      linarith [(hBz q (hLP hq)).1]
    have hT1 : ∀ q ∈ T, 1 ≤ βz q := fun q hq => by
      by_cases e1 : q = q1
      · subst q
        have hpos1 : (0 : ℚ) ≤ 1 / (q1 : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg q1)
        linarith [hq1_w.1]
      · simp only [βz, if_neg e1]
        have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hT2 q hq
        rw [le_div_iff₀ (by linarith)]; linarith
    have hzm := zleaf_mass_beta βz (by omega) hX hJ T hT hT1 L
      (fun q hq => ⟨hLp q hq, hform q hq⟩)
      (fun q hq => ⟨hβpos q hq, (hBz q (hLP hq)).2⟩)
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, βz q := Finset.prod_nonneg fun q hq => (hβpos q hq).le
    exact ((mul_le_mul_of_nonneg_right (ratio_le_of_le_exp (by omega) he_ge) hprod0).trans
      (mul_le_mul_of_nonneg_left hzm (by positivity))).trans hfin_T
  have hZdisj1 : ∀ c ∈ ({3, 5, 7, 31, 61, 127, 8191, 16381} : Finset ℕ), βz c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
    intro c hc
    have hne : c ≠ q1 := by
      intro he; subst he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hq1_disj (by decide)
    simp only [βz, if_neg hne]
  have hZdisj2 : ∀ c ∈ ({3, 5, 7, 13, 31, 127, 1663, 8191, 16381} : Finset ℕ), βz c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
    intro c hc
    have hne : c ≠ q1 := by
      intro he; subst he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hq1_disj (by decide)
    simp only [βz, if_neg hne]
  have hZdisj3 : ∀ c ∈ ({3, 5, 7, 13, 31, 103, 127, 823, 8191, 16381} : Finset ℕ), βz c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
    intro c hc
    have hne : c ≠ q1 := by
      intro he; subst he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hq1_disj (by decide)
    simp only [βz, if_neg hne]
  by_cases h13 : 13 ∈ P
  · by_cases h103 : 103 ∈ P
    · exact kill_a2_with13_103 hP hPz hz hzlo hzhi hK E hm hm4 h13 h103 βz hBz h4z hZdisj3 hΛ hB_103
    · exact kill_a2_with13_no103 hP hPz hz hzlo hzhi hK E hm hm4 h13 h103 βz hBz h4z hZdisj2 hΛ hB_no103
  · exact kill_a2_no13 hP hPz hz (by omega) hzhi hK E hm hm4 h13 βz hBz h4z hZdisj1
      (fun L hLP hL => (hΛ L hLP hL).trans hB_le)

lemma kill_a2_29 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 29)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_tuned1 (z := 29) (e0 := 2) (q1 := 463) (p1 := 26853) (X := 50000) (J := 3) (B := 100437 / 100000)
    h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by
      intro P hP hPz hT3 hT5 p hp hd hsq hmin
      have hle : 26854 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hd hsq hmin (by norm_num) (by norm_num)
        (fun k hk hkT hpr heq => by
          have hkK : k < 6 := by
            by_contra hcon
            have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 := Nat.mul_le_mul_right 463 h1
            norm_num at h2; omega
          interval_cases k
          · exact absurd hpr (not_prime_of_mul (a := 5) (b := 185) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 617) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 7) (b := 529) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 2469) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 5) (b := 2963) (by omega) (by omega) (by norm_num)))
      omega)
    (by norm_num) (by norm_num) ({463} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 29 ≤ 29 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 11 := by
      by_contra hcon
      have h1 : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 29 ^ j - 1 := by omega
    interval_cases j
    · have hkj : k < 11 := by
        by_contra hcon
        have h1 : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (29 ^ 1) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 19) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 23) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 77) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 309) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 371) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1237) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 13) (b := 571) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 4949) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 5939) (by omega) (by omega) (by omega))
    · have hkj : k < 6 := by
        by_contra hcon
        have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (29 ^ 2) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 41) (b := 41) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1121) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 961) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 4485) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 17) (b := 1583) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty])
    (by norm_num) (by norm_num) (by norm_num)

lemma kill_a2_61 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 61)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_tuned1 (z := 61) (e0 := 2) (q1 := 487) (p1 := 15583) (X := 50000) (J := 3) (B := 100437 / 100000)
    h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by
      intro P hP hPz hT3 hT5 p hp hd hsq hmin
      have hle : 15584 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hd hsq hmin (by norm_num) (by norm_num)
        (fun k hk hkT hpr heq => by
          have hkK : k < 5 := by
            by_contra hcon
            have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 := Nat.mul_le_mul_right 487 h1
            norm_num at h2; omega
          interval_cases k
          · exact absurd hpr (not_prime_of_mul (a := 7) (b := 139) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 649) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 5) (b := 779) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 2597) (by omega) (by omega) (by norm_num)))
      omega)
    (by norm_num) (by norm_num) ({487, 1951, 31231} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 61 ≤ 61 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 61 ^ j - 1 := by omega
    interval_cases j
    · have hkj : k < 10 := by
        by_contra hcon
        have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (61 ^ 1) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 11) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 81) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 325) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1301) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 37) (b := 211) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 5205) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
    · have hkj : k < 4 := by
        by_contra hcon
        have h1 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (61 ^ 2) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 1063) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 4961) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 17) (b := 1751) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty])
    (by norm_num) (by norm_num) (by norm_num)

lemma kill_a2_71 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 71)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_tuned1 (z := 71) (e0 := 2) (q1 := 283) (p1 := 40185) (X := 50000) (J := 3) (B := 100437 / 100000)
    h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by
      intro P hP hPz hT3 hT5 p hp hd hsq hmin
      have hle : 40186 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hd hsq hmin (by norm_num) (by norm_num)
        (fun k hk hkT hpr heq => by
          have hkK : k < 8 := by
            by_contra hcon
            have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 := Nat.mul_le_mul_right 283 h1
            norm_num at h2; omega
          interval_cases k
          · exact absurd hpr (not_prime_of_mul (a := 5) (b := 113) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 377) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 31) (b := 73) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 1509) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 5) (b := 1811) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 6037) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 11) (b := 3293) (by omega) (by omega) (by norm_num)))
      omega)
    (by norm_num) (by norm_num) ({283} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 71 ≤ 71 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 71 ^ j - 1 := by omega
    interval_cases j
    · have hkj : k < 10 := by
        by_contra hcon
        have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (71 ^ 1) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 47) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 189) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 227) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 757) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 649) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 3029) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 3635) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 12117) (by omega) (by omega) (by omega))
    · have hkj : k < 4 := by
        by_contra hcon
        have h1 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (71 ^ 2) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 17) (b := 593) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 6721) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 5761) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty])
    (by norm_num) (by norm_num) (by norm_num)

lemma kill_a2_199 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 199)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_tuned1 (z := 199) (e0 := 2) (q1 := 397) (p1 := 12703) (X := 50000) (J := 2) (B := 100441 / 100000)
    h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by
      intro P hP hPz hT3 hT5 p hp hd hsq hmin
      have hle : 12704 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hd hsq hmin (by norm_num) (by norm_num)
        (fun k hk hkT hpr heq => by
          have hkK : k < 5 := by
            by_contra hcon
            have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 := Nat.mul_le_mul_right 397 h1
            norm_num at h2; omega
          interval_cases k
          · exact absurd hpr (not_prime_of_mul (a := 13) (b := 61) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 529) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 5) (b := 635) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 2117) (by omega) (by omega) (by norm_num)))
      omega)
    (by norm_num) (by norm_num) ({397, 6367, 25471} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 199 ≤ 199 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 199 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 265) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 37) (b := 43) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1061) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 4245) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty])
    (by norm_num) (by norm_num) (by norm_num)

lemma kill_a2_211 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 211)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_tuned1 (z := 211) (e0 := 2) (q1 := 421) (p1 := 53887) (X := 50000) (J := 2) (B := 100441 / 100000)
    h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by
      intro P hP hPz hT3 hT5 p hp hd hsq hmin
      have hle : 53888 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hd hsq hmin (by norm_num) (by norm_num)
        (fun k hk hkT hpr heq => by
          have hkK : k < 7 := by
            by_contra hcon
            have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 := Nat.mul_le_mul_right 421 h1
            norm_num at h2; omega
          interval_cases k
          · exact absurd hpr (not_prime_of_mul (a := 29) (b := 29) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 561) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 7) (b := 481) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 2245) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 19) (b := 709) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 8981) (by omega) (by omega) (by norm_num)))
      omega)
    (by norm_num) (by norm_num) ({421} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 211 ≤ 211 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 211 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 281) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 241) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1125) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 43) (b := 157) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 4501) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 113) (b := 239) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty])
    (by norm_num) (by norm_num) (by norm_num)

lemma kill_a2_229 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 229)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  refine kill_a2_tuned1 (z := 229) (e0 := 2) (q1 := 457) (p1 := 209305) (X := 50000) (J := 2) (B := 100441 / 100000)
    h (by norm_num) (by norm_num) (by norm_num) hS hm4 (Or.inl rfl) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by
      intro P hP hPz hT3 hT5 p hp hd hsq hmin
      have hle : 209306 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hd hsq hmin (by norm_num) (by norm_num)
        (fun k hk hkT hpr heq => by
          have hkK : k < 9 := by
            by_contra hcon
            have h1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 := Nat.mul_le_mul_right 457 h1
            norm_num at h2; omega
          interval_cases k
          · exact absurd hpr (not_prime_of_mul (a := 11) (b := 83) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 609) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 5) (b := 731) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 2437) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 7) (b := 2089) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 9749) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 5) (b := 11699) (by omega) (by omega) (by norm_num))
          · exact absurd hpr (not_prime_of_mul (a := 3) (b := 38997) (by omega) (by omega) (by norm_num)))
      omega)
    (by norm_num) (by norm_num) ({457, 1831, 29311} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 229 ≤ 229 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 229 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 305) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1221) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 17) (b := 431) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 4885) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty])
    (by norm_num) (by norm_num) (by norm_num)


lemma kill_a2_157 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 157)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  by_contra hcon
  have hm : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨P, hP, hPz, -, hK, hze, E⟩ := balance_setup h (by norm_num) (by norm_num) hS hm (by norm_num)
  obtain ⟨-, -, -, -, -, S6, -, -⟩ := facts hP hK E
  obtain ⟨-, -, T3, T5, -, -, -, -, -, -⟩ := case_a2_pre hP hK E (by norm_num) hm4
  have hne2 := exp_not_mod4_eq2_of_five hP hK E (by norm_num) (by norm_num) hm4
  have he_ge : 3 ≤ n.factorization 157 := by omega
  let βz : ℕ → ℚ := fun q =>
    if q = 313 then (314 / 313 : ℚ) * (2504 / 2502)
    else if q = 5023 then (5024 / 5023 : ℚ) * (1577222 / 1577220)
    else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hBz : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ βz p ∧ βz p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e1 : p = 313
    · subst e1; simp [βz]; norm_num
    by_cases e2 : p = 5023
    · subst e2; simp [βz]; norm_num
    simp only [βz, if_neg e1, if_neg e2]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4z : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({157} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      βz c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ βz c ∨
        (1 + 1 / (c : ℚ)) * βz p ≤ βz c := by
    intro p hp c hc hcd hmin hne
    have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 157 → r ∣ p + 1 → c ≤ r :=
      fun r hr hr2 hrz hrd => hmin r hr hr2 (by simp [hrz]) hrd
    by_cases e1 : c = 313
    · subst e1
      have hge : 2503 ≤ p := by
        have hle : 2504 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcd (S6 313 (by norm_num) (by norm_num) (by decide) p hp)
          hmin' (by norm_num) (by norm_num)
          (fun k hk hkT hpr heq => by
            have hkK : k < 3 := by
              by_contra hcon
              have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
              have h2 := Nat.mul_le_mul_right 313 h1
              norm_num at h2; omega
            interval_cases k
            · exact absurd hpr (not_prime_of_mul (a := 5) (b := 125) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 417) (by omega) (by omega) (by norm_num)))
        omega
      left; simp only [βz, if_pos rfl]
      have h1 : (1 : ℚ) + 1 / ((313 : ℕ) : ℚ) = 314 / 313 := by norm_num
      rw [h1]; exact mul_le_mul_of_nonneg_left ((B_anti (by norm_num) hge).trans (by norm_num)) (by norm_num)
    by_cases e2 : c = 5023
    · subst e2
      have hge : 1577221 ≤ p := by
        have hle : 1577222 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcd (S6 5023 (by norm_num) (by norm_num) (by decide) p hp)
          hmin' (by norm_num) (by norm_num)
          (fun k hk hkT hpr heq => by
            have hkK : k < 9 := by
              by_contra hcon
              have h1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
              have h2 := Nat.mul_le_mul_right 5023 h1
              norm_num at h2; omega
            interval_cases k
            · exact absurd hpr (not_prime_of_mul (a := 5) (b := 2009) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 6697) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 11) (b := 3653) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 26789) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 5) (b := 32147) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 107157) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 7) (b := 91849) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 428629) (by omega) (by omega) (by norm_num)))
        omega
      left; simp only [βz, if_neg (by norm_num : (5023 : ℕ) ≠ 313), if_pos rfl]
      have h1 : (1 : ℚ) + 1 / ((5023 : ℕ) : ℚ) = 5024 / 5023 := by norm_num
      rw [h1]; exact mul_le_mul_of_nonneg_left ((B_anti (by norm_num) hge).trans (by norm_num)) (by norm_num)
    exact absurd (by simp only [βz, if_neg e1, if_neg e2]) hne
  have hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({157} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      ((1 + 157 ^ n.factorization 157 : ℕ) : ℚ) / ((157 ^ n.factorization 157 : ℕ) : ℚ) *
        ∏ q ∈ L, βz q ≤ 100441 / 100000 := fun L hLP hL => by
    have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 157 ^ j := fun q hq =>
      zleaf_form (by norm_num) (by norm_num) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hβpos : ∀ q ∈ L, 0 < βz q := fun q hq => by
      have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg q)
      linarith [(hBz q (hLP hq)).1]
    have hzm := zleaf_mass_beta βz (z := 157) (X := 100000) (J := 3) (by norm_num) (by norm_num) (by norm_num) ({313, 5023, 49297} : Finset ℕ)
      (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 157 ≤ 157 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 157 ^ j - 1 := by omega
    interval_cases j
    · have hkj : k < 10 := by
        by_contra hcon
        have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (157 ^ 1) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 209) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 251) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 837) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 3349) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 4019) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 13397) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 31) (b := 2593) (by omega) (by omega) (by omega))
    · have hkj : k < 3 := by
        by_contra hcon
        have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (157 ^ 2) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 32865) (by omega) (by omega) (by omega)))
      (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> (dsimp only [βz]; norm_num))
      L (fun q hq => ⟨hLp q hq, hform q hq⟩) (fun q hq => ⟨hβpos q hq, (hBz q (hLP hq)).2⟩)
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, βz q := Finset.prod_nonneg fun q hq => (hβpos q hq).le
    refine ((mul_le_mul_of_nonneg_right (ratio_le_of_le_exp (by norm_num) he_ge) hprod0).trans
      (mul_le_mul_of_nonneg_left hzm (by positivity))).trans ?_
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [βz]
    norm_num
  by_cases h13 : 13 ∈ P
  · by_cases h103 : 103 ∈ P
    · exact kill_a2_with13_103 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 h103 βz hBz h4z
        (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [βz]; norm_num))
        hΛ (by norm_num)
    · exact kill_a2_with13_no103 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 h103 βz hBz h4z
        (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [βz]; norm_num))
        hΛ (by norm_num)
  · exact kill_a2_no13 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 βz hBz h4z
      (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [βz]; norm_num))
      (fun L hLP hL => (hΛ L hLP hL).trans (by norm_num))

lemma kill_a2_139 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 139)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  by_contra hcon
  have hm : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨P, hP, hPz, -, hK, hze, E⟩ := balance_setup h (by norm_num) (by norm_num) hS hm (by norm_num)
  obtain ⟨-, -, -, -, -, S6, -, -⟩ := facts hP hK E
  obtain ⟨-, -, T3, T5, -, -, -, -, -, -⟩ := case_a2_pre hP hK E (by norm_num) hm4
  let βz : ℕ → ℚ := fun q =>
    if q = 277 then (278 / 277 : ℚ) * ((8864 / 8863 : ℚ) * (2463914 / 2463912))
    else if q = 8863 then (8864 / 8863 : ℚ) * (2463914 / 2463912)
    else if q = 4447 then (4448 / 4447 : ℚ) * ((8894 / 8893 : ℚ) * (71144 / 71142))
    else if q = 8893 then (8894 / 8893 : ℚ) * (71144 / 71142)
    else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hBz : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ βz p ∧ βz p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e1 : p = 277
    · subst e1; simp [βz]; norm_num
    by_cases e2 : p = 8863
    · subst e2; simp [βz]; norm_num
    by_cases e3 : p = 4447
    · subst e3; simp [βz]; norm_num
    by_cases e4 : p = 8893
    · subst e4; simp [βz]; norm_num
    simp only [βz, if_neg e1, if_neg e2, if_neg e3, if_neg e4]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4z : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({139} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      βz c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ βz c ∨
        (1 + 1 / (c : ℚ)) * βz p ≤ βz c := by
    intro p hp c hc hcd hmin hne
    have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 139 → r ∣ p + 1 → c ≤ r :=
      fun r hr hr2 hrz hrd => hmin r hr hr2 (by simp [hrz]) hrd
    by_cases e1 : c = 277
    · subst e1
      by_cases hp8 : p = 8863
      · subst hp8; right; simp [βz]; norm_num
      · have hge : 77005 ≤ p := by
          have hle : 77006 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) hcd (S6 277 (by norm_num) (by norm_num) (by decide) p hp)
            hmin' (by norm_num) (by norm_num)
            (fun k hk hkT hpr heq => by
              have hkK : k < 9 := by
                by_contra hcon
                have h1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
                have h2 := Nat.mul_le_mul_right 277 h1
                norm_num at h2; omega
              interval_cases k
              · exact absurd hpr (not_prime_of_mul (a := 7) (b := 79) (by omega) (by omega) (by norm_num))
              · exact absurd hpr (not_prime_of_mul (a := 3) (b := 369) (by omega) (by omega) (by norm_num))
              · exact absurd hpr (not_prime_of_mul (a := 5) (b := 443) (by omega) (by omega) (by norm_num))
              · exact absurd hpr (not_prime_of_mul (a := 3) (b := 1477) (by omega) (by omega) (by norm_num))
              · norm_num at heq; exact hp8 heq
              · exact absurd hpr (not_prime_of_mul (a := 3) (b := 5909) (by omega) (by omega) (by norm_num))
              · exact absurd hpr (not_prime_of_mul (a := 5) (b := 7091) (by omega) (by omega) (by norm_num))
              · exact absurd hpr (not_prime_of_mul (a := 3) (b := 23637) (by omega) (by omega) (by norm_num)))
          omega
        left; simp only [βz, if_pos rfl]
        have h1 : (1 : ℚ) + 1 / ((277 : ℕ) : ℚ) = 278 / 277 := by norm_num
        rw [h1]; exact mul_le_mul_of_nonneg_left ((B_anti (by norm_num) hge).trans (by norm_num)) (by norm_num)
    by_cases e2 : c = 8863
    · subst e2
      have hge : 2463913 ≤ p := by
        have hle : 2463914 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcd (S6 8863 (by norm_num) (by norm_num) (by decide) p hp)
          hmin' (by norm_num) (by norm_num)
          (fun k hk hkT hpr heq => by
            have hkK : k < 9 := by
              by_contra hcon
              have h1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
              have h2 := Nat.mul_le_mul_right 8863 h1
              norm_num at h2; omega
            interval_cases k
            · exact absurd hpr (not_prime_of_mul (a := 5) (b := 3545) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 11817) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 7) (b := 10129) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 47269) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 5) (b := 56723) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 189077) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 11) (b := 103133) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 756309) (by omega) (by omega) (by norm_num)))
        omega
      left; simp only [βz, if_neg (by norm_num : (8863 : ℕ) ≠ 277), if_pos rfl]
      have h1 : (1 : ℚ) + 1 / ((8863 : ℕ) : ℚ) = 8864 / 8863 := by norm_num
      rw [h1]; exact mul_le_mul_of_nonneg_left ((B_anti (by norm_num) hge).trans (by norm_num)) (by norm_num)
    by_cases e3 : c = 4447
    · subst e3
      by_cases hp8 : p = 8893
      · subst hp8; right; dsimp only [βz]; norm_num
      · have hge : 142303 ≤ p := by
          have hle : 142304 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) hcd (S6 4447 (by norm_num) (by norm_num) (by decide) p hp)
            hmin' (by norm_num) (by norm_num)
            (fun k hk hkT hpr heq => by
              have hkK : k < 5 := by
                by_contra hcon
                have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
                have h2 := Nat.mul_le_mul_right 4447 h1
                norm_num at h2; omega
              interval_cases k
              · norm_num at heq; exact hp8 heq
              · exact absurd hpr (not_prime_of_mul (a := 3) (b := 5929) (by omega) (by omega) (by norm_num))
              · exact absurd hpr (not_prime_of_mul (a := 5) (b := 7115) (by omega) (by omega) (by norm_num))
              · exact absurd hpr (not_prime_of_mul (a := 3) (b := 23717) (by omega) (by omega) (by norm_num)))
          omega
        left; simp only [βz, if_neg (by norm_num : (4447 : ℕ) ≠ 277), if_neg (by norm_num : (4447 : ℕ) ≠ 8863), if_pos rfl]
        have h1 : (1 : ℚ) + 1 / ((4447 : ℕ) : ℚ) = 4448 / 4447 := by norm_num
        rw [h1]; exact mul_le_mul_of_nonneg_left ((B_anti (by norm_num) hge).trans (by norm_num)) (by norm_num)
    by_cases e4 : c = 8893
    · subst e4
      have hge : 71143 ≤ p := by
        have hle : 71144 ≤ p + 1 := parent_ge_std (hP p hp).1 (hP p hp).2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcd (S6 8893 (by norm_num) (by norm_num) (by decide) p hp)
          hmin' (by norm_num) (by norm_num)
          (fun k hk hkT hpr heq => by
            have hkK : k < 3 := by
              by_contra hcon
              have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
              have h2 := Nat.mul_le_mul_right 8893 h1
              norm_num at h2; omega
            interval_cases k
            · exact absurd hpr (not_prime_of_mul (a := 5) (b := 3557) (by omega) (by omega) (by norm_num))
            · exact absurd hpr (not_prime_of_mul (a := 3) (b := 11857) (by omega) (by omega) (by norm_num)))
        omega
      left; simp only [βz, if_neg (by norm_num : (8893 : ℕ) ≠ 277), if_neg (by norm_num : (8893 : ℕ) ≠ 8863), if_neg (by norm_num : (8893 : ℕ) ≠ 4447), if_pos rfl]
      have h1 : (1 : ℚ) + 1 / ((8893 : ℕ) : ℚ) = 8894 / 8893 := by norm_num
      rw [h1]; exact mul_le_mul_of_nonneg_left ((B_anti (by norm_num) hge).trans (by norm_num)) (by norm_num)
    exact absurd (by simp only [βz, if_neg e1, if_neg e2, if_neg e3, if_neg e4]) hne
  have hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({139} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      ((1 + 139 ^ n.factorization 139 : ℕ) : ℚ) / ((139 ^ n.factorization 139 : ℕ) : ℚ) *
        ∏ q ∈ L, βz q ≤ 100441 / 100000 := fun L hLP hL => by
    have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 139 ^ j := fun q hq =>
      zleaf_form (by norm_num) (by norm_num) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hβpos : ∀ q ∈ L, 0 < βz q := fun q hq => by
      have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg q)
      linarith [(hBz q (hLP hq)).1]
    have hzm := zleaf_mass_beta βz (z := 139) (X := 100000) (J := 3) (by norm_num) (by norm_num) (by norm_num) ({277, 4447, 17791, 71167} : Finset ℕ)
      (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 139 ≤ 139 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 139 ^ j - 1 := by omega
    interval_cases j
    · have hkj : k < 10 := by
        by_contra hcon
        have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (139 ^ 1) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 185) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 11) (b := 101) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 741) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2965) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 11861) (by omega) (by omega) (by omega))
      · norm_num at hq'; subst hq'; decide
    · have hkj : k < 3 := by
        by_contra hcon
        have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (139 ^ 2) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 17) (b := 2273) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 25761) (by omega) (by omega) (by omega)))
      (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl <;> (dsimp only [βz]; norm_num))
      L (fun q hq => ⟨hLp q hq, hform q hq⟩) (fun q hq => ⟨hβpos q hq, (hBz q (hLP hq)).2⟩)
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, βz q := Finset.prod_nonneg fun q hq => (hβpos q hq).le
    refine ((mul_le_mul_of_nonneg_right (ratio_le_of_le_exp (by norm_num) hze) hprod0).trans
      (mul_le_mul_of_nonneg_left hzm (by positivity))).trans ?_
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [βz]
    norm_num
  by_cases h13 : 13 ∈ P
  · by_cases h103 : 103 ∈ P
    · exact kill_a2_with13_103 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 h103 βz hBz h4z
        (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [βz]; norm_num))
        hΛ (by norm_num)
    · exact kill_a2_with13_no103 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 h103 βz hBz h4z
        (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [βz]; norm_num))
        hΛ (by norm_num)
  · exact kill_a2_no13 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 βz hBz h4z
      (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [βz]; norm_num))
      (fun L hLP hL => (hΛ L hLP hL).trans (by norm_num))

lemma kill_a2_37 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 37)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  classical
  by_contra hcon
  have hm : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨P, hP, hPz, -, hK, hze, E⟩ := balance_setup h (by norm_num) (by norm_num) hS hm (by norm_num)
  obtain ⟨S1, -, S2, -, -, S6, -, -⟩ := facts hP hK E
  obtain ⟨h5, h3, T3, T5, h11, h17, h19, h23, h29, h43⟩ := case_a2_pre hP hK E (by norm_num) hm4
  have hne2 := exp_not_mod4_eq2_of_five hP hK E (by norm_num) (by norm_num) hm4
  have he_ge : 3 ≤ n.factorization 37 := by omega
  by_cases h73 : 73 ∈ P
  · -- When 73 in P: 13 in P implies 103, 127 notin P by S_abund!
    let βz : ℕ → ℚ := fun q =>
      if q = 73 then (74 / 73 : ℚ) * (9344 / 9342) else ((q : ℚ) + 1) / ((q : ℚ) - 1)
    have hBz : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ βz p ∧ βz p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp; by_cases e1 : p = 73
      · subst e1; dsimp only [βz]; norm_num
      · simp only [βz, if_neg e1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h4z : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({37} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        βz c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ βz c ∨
          (1 + 1 / (c : ℚ)) * βz p ≤ βz c := by
      intro p hp c hc hcd hmin hne
      by_cases e1 : c = 73
      · subst e1
        have hge : 9343 ≤ p := by
          have h2p : 2 ∣ p + 1 := two_dvd_succ (hP p hp).1 (hP p hp).2
          have hsq := S6 73 (by norm_num) (by norm_num) (by decide) p hp
          by_cases h37 : 37 ∣ p + 1
          · have hcop1 : Nat.Coprime 2 73 := by norm_num
            have hcop2 : Nat.Coprime (2 * 73) 37 := by norm_num
            have hdvd : 2 * 73 * 37 ∣ p + 1 :=
              Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 h2p hcd) h37
            obtain ⟨t, ht⟩ := hdvd
            norm_num at ht
            by_contra hlt
            have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at ht; exact Nat.succ_ne_zero p ht)
            have ht2 : t < 2 := by
              by_contra h2
              have := Nat.mul_le_mul_left 5402 (Nat.le_of_not_lt h2)
              exact hlt (by linarith)
            have ht1 : t = 1 := Nat.le_antisymm (Nat.le_of_lt_succ ht2) ht0
            rw [ht1, mul_one] at ht
            have hp' : p = 5401 := by linarith
            exact absurd (hp' ▸ (hP p hp).1) (not_prime_of_mul (a := 11) (b := 491) (by omega) (by omega) (by norm_num))
          · have ⟨m, hm⟩ := hcd
            have hm0 : m ≠ 0 := by rintro rfl; omega
            have h2m : 2 ∣ m := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 2 73)).mp (hm ▸ h2p)
            obtain ⟨k, u, hu_odd, hmul⟩ := Nat.exists_eq_two_pow_mul_odd hm0
            by_cases hu : u = 1
            · rw [hu, mul_one] at hmul
              have hk1 : 1 ≤ k := by
                by_contra hk0
                have hk0' : k = 0 := by omega
                rw [hk0', pow_zero] at hmul
                obtain ⟨s, hs⟩ := h2m
                omega
              have heq : p + 1 = 2 ^ k * 73 := by rw [hm, hmul, mul_comm]
              by_contra hlt
              have hk7 : k < 7 := by
                by_contra hcon
                have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
                have h2 := Nat.mul_le_mul_right 73 h1
                norm_num at h2; omega
              have hp_pr := (hP p hp).1
              have hp' : p = 2 ^ k * 73 - 1 := by omega
              interval_cases k <;> norm_num at hp' <;> subst hp' <;> norm_num at hp_pr
            · have hr := Nat.minFac_prime hu
              have hru : u.minFac ∣ u := Nat.minFac_dvd u
              have hum : u ∣ m := ⟨2 ^ k, by rw [hmul, mul_comm]⟩
              have hrp : u.minFac ∣ p + 1 := (hru.trans hum).trans ⟨73, by rw [hm, mul_comm]⟩
              have hr2 : u.minFac ≠ 2 := by
                intro h2; obtain ⟨t, ht⟩ := hu_odd; obtain ⟨s, hs⟩ := h2 ▸ hru; omega
              have hr37 : u.minFac ≠ 37 := fun h => h37 (h ▸ hrp)
              have hr73 : u.minFac ≠ 73 := fun h => hsq (by rw [hm]; exact mul_dvd_mul_left 73 (h ▸ (hru.trans hum)))
              have h73r := hmin u.minFac hr hr2 (by simp [hr37]) hrp
              have hrodd := odd_mod_two hr hr2
              have hcop1 : Nat.Coprime 2 73 := by norm_num
              have hcop2 : Nat.Coprime (2 * 73) u.minFac := Nat.Coprime.mul_left
                ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2))
                ((Nat.coprime_primes (by norm_num) hr).mpr (Ne.symm hr73))
              have hdvd : 2 * 73 * u.minFac ∣ p + 1 :=
                Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 h2p hcd) hrp
              have hle := Nat.le_of_dvd (by omega) hdvd
              have h75 : 75 ≤ u.minFac := by omega
              nlinarith
        left; simp only [βz, if_pos rfl]
        have h1 : (1 : ℚ) + 1 / ((73 : ℕ) : ℚ) = 74 / 73 := by norm_num
        rw [h1]; exact mul_le_mul_of_nonneg_left ((B_anti (by norm_num) hge).trans (by norm_num)) (by norm_num)
      · exact absurd (by simp only [βz, if_neg e1]) hne
    have hΛ : ∀ L : Finset ℕ, L ⊆ P →
        (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({37} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
        ((1 + 37 ^ n.factorization 37 : ℕ) : ℚ) / ((37 ^ n.factorization 37 : ℕ) : ℚ) *
          ∏ q ∈ L, βz q ≤ 101412 / 100000 := fun L hLP hL => by
      have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
      have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 37 ^ j := fun q hq =>
        zleaf_form (by norm_num) (by norm_num) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
      have hβpos : ∀ q ∈ L, 0 < βz q := fun q hq => by
        have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg q)
        linarith [(hBz q (hLP hq)).1]
      have hzm := zleaf_mass_beta βz (z := 37) (X := 100000) (J := 3) (by norm_num) (by norm_num) (by norm_num) ({73} : Finset ℕ)
        (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 37 ≤ 37 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 12 := by
      by_contra hcon
      have h1 : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 37 ^ j - 1 := by omega
    interval_cases j
    · have hkj : k < 12 := by
        by_contra hcon
        have h1 : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (37 ^ 1) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 49) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 59) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 197) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 169) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 789) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 947) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 3157) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 19) (b := 997) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 12629) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 15155) (by omega) (by omega) (by omega))
    · have hkj : k < 7 := by
        by_contra hcon
        have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (37 ^ 2) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 391) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1825) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 47) (b := 233) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 7301) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 71) (b := 617) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 29205) (by omega) (by omega) (by omega)))
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl <;> (dsimp only [βz]; norm_num))
        L (fun q hq => ⟨hLp q hq, hform q hq⟩) (fun q hq => ⟨hβpos q hq, (hBz q (hLP hq)).2⟩)
      have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, βz q := Finset.prod_nonneg fun q hq => (hβpos q hq).le
      refine ((mul_le_mul_of_nonneg_right (ratio_le_of_le_exp (by norm_num) he_ge) hprod0).trans
        (mul_le_mul_of_nonneg_left hzm (by positivity))).trans ?_
      rw [Finset.prod_singleton]
      dsimp only [βz]
      norm_num
    by_cases h13 : 13 ∈ P
    · have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
      have h31 : 31 ∉ P := by
        intro h31P
        have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
        have h := S_abund hP (pow_pos (by norm_num : 0 < 37) _) (Nat.le_add_left _ _) E hsub; revert h; decide
      have h103 : 103 ∉ P := by
        intro h103P
        have hsub : ({3, 5, 7, 13, 73, 103} : Finset ℕ) ⊆ P := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h := S_abund hP (pow_pos (by norm_num : 0 < 37) _) (Nat.le_add_left _ _) E hsub; revert h; decide
      have h127 : 127 ∉ P := by
        intro h127P
        have hsub : ({3, 5, 7, 13, 73, 127} : Finset ℕ) ⊆ P := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h := S_abund hP (pow_pos (by norm_num : 0 < 37) _) (Nat.le_add_left _ _) E hsub; revert h; decide
      -- With 31, 103, 127 notin P, directly call master_gen with β 31 = 1, β 127 = 1!
      let β : ℕ → ℚ := fun q =>
        if q = 3 then 8 / 5
        else if q = 5 then 6 / 5
        else if q = 7 then 8 / 7 * (14 / 13 * (1664 / 1662))
        else if q = 13 then 14 / 13 * (1664 / 1662)
        else if q = 31 then 1
        else if q = 127 then 1
        else if q = 8191 then 8192 / 8191 * (16382 / 16381 * (753526 / 753524))
        else if q = 16381 then 16382 / 16381 * (753526 / 753524)
        else βz q
      have hβ3 : β 3 = 8 / 5 := by simp [β]
      have hβ5 : β 5 = 6 / 5 := by simp [β]
      have hβ7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by simp [β]
      have hβ13 : β 13 = 14 / 13 * (1664 / 1662) := by simp [β]
      have hβ31 : β 31 = 1 := by simp [β]
      have hβ127 : β 127 = 1 := by simp [β]
      have hβ8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (753526 / 753524)) := by simp [β]
      have hβ16381 : β 16381 = 16382 / 16381 * (753526 / 753524) := by simp [β]
      have hβ_eq : ∀ q, q ∉ ({3, 5, 7, 13, 31, 127, 8191, 16381} : Finset ℕ) → β q = βz q := fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        simp [β, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2]
      have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases hmem : p ∈ ({3, 5, 7, 13, 31, 127, 8191, 16381} : Finset ℕ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hβ3]; norm_num
          · rw [hβ5]; norm_num
          · rw [hβ7]; norm_num
          · rw [hβ13]; norm_num
          · exact absurd hp h31
          · exact absurd hp h127
          · rw [hβ8191]; norm_num
          · rw [hβ16381]; norm_num
        · rw [hβ_eq p hmem]; exact hBz p hp
      have hβ_le_βz : ∀ p ∈ P, β p ≤ βz p := by
        intro p hp
        by_cases hmem : p ∈ ({3, 5, 7, 13, 31, 127, 8191, 16381} : Finset ℕ)
        · have : βz p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [βz]; norm_num)
          rw [this]; exact (hB p hp).2
        · rw [hβ_eq p hmem]
      obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos (by norm_num) _) E β hB
        (fun p hp c hc hcd hmin hne => by
          have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 37 → r ∣ p + 1 → c ≤ r :=
            fun r hr hr2 hrz hrd => hmin r hr hr2 (by simp [hrz]) hrd
          by_cases e3 : c = 3
          · subst e3; obtain rfl : p = 5 := T3 p hp hcd; rw [hβ3, hβ5]; norm_num
          by_cases e5 : c = 5
          · subst e5; exact absurd hcd (T5 p hp)
          by_cases e7 : c = 7
          · subst e7; obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hcd (by norm_num); rw [hβ7, hβ13]; norm_num
          by_cases e13 : c = 13
          · subst e13
            have hge := R13_a2 hP (by norm_num) (by norm_num) hp hcd (S6 13 (by norm_num) (by norm_num) (by decide) p hp) hmin'
              (fun r hr hr2 hrz hrd => S1 r hr hr2 (by simp [hrz]) p hp hrd) h17 h19 h23 h29 h31 h43 h103 T3 T5
            simp at hge
            rw [hβ13]; exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e31 : c = 31
          · subst e31; exact absurd hc h31
          by_cases e127 : c = 127
          · subst e127; exact absurd hc h127
          by_cases e8191 : c = 8191
          · subst e8191
            by_cases hp16 : p = 16381
            · subst hp16; rw [hβ8191, hβ16381]; norm_num
            · have hge : 262111 ≤ p := R8191_a2 hP (by norm_num) (by norm_num) (by norm_num) hp hcd
                (S6 8191 (by norm_num) (by norm_num) (by decide) p hp) hmin' hp16
              rw [hβ8191]; exact step_ge (t := 262111) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e16381 : c = 16381
          · subst e16381
            have hge : 753525 ≤ p := R16381_a2 hP (by norm_num) (by norm_num) (by norm_num) hp hcd
              (S6 16381 (by norm_num) (by norm_num) (by decide) p hp) hmin'
            rw [hβ16381]; exact step_ge (t := 753525) (by norm_num) hge (hB p hp).2 (by norm_num)
          have hcnot : c ∉ ({3, 5, 7, 13, 31, 127, 8191, 16381} : Finset ℕ) := by
            simp [e3, e5, e7, e13, e31, e127, e8191, e16381]
          rw [hβ_eq c hcnot] at hne ⊢
          rcases h4z p hp c hc hcd hmin hne with hBstep | hβstep
          · exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans hBstep
          · exact (mul_le_mul_of_nonneg_left (hβ_le_βz p hp) (by positivity)).trans hβstep)
      have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
        have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        linarith [(hB q (hLP hq)).1]
      have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
      have hmers := mersenne_bound_8191 β (L.filter (fun q => ∃ k, q + 1 = 2 ^ k))
        (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
        (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1, (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
        (by rw [hβ3, hβ7, hβ31, hβ127, hβ8191]; norm_num)
      have hrest_le : ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤
          ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), βz q :=
        Finset.prod_le_prod (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
          (fun q hq => hβ_le_βz q (hLP (Finset.mem_filter.mp hq).1))
      have hKq : (0 : ℚ) < ((37 ^ n.factorization 37 : ℕ) : ℚ) := by exact_mod_cast pow_pos (by norm_num : 0 < 37) _
      have hKr0 : (0 : ℚ) ≤ ((1 + 37 ^ n.factorization 37 : ℕ) : ℚ) / ((37 ^ n.factorization 37 : ℕ) : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) hKq.le
      have hrest := (mul_le_mul_of_nonneg_left hrest_le hKr0).trans
        (hΛ (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k)) ((Finset.filter_subset _ _).trans hLP)
          (fun q hq => ⟨hLleaf q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩))
      have h2m : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) hm
      have hT : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
        have := one_div_le_one_div_of_le (by positivity) h2m; linarith
      have hrest0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q :=
        Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
      have hL1 : ((1 + 37 ^ n.factorization 37 : ℕ) : ℚ) / ((37 ^ n.factorization 37 : ℕ) : ℚ) * ∏ q ∈ L, β q ≤
          ((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) * (101412 / 100000) := by
        rw [← hsplit]
        calc ((1 + 37 ^ n.factorization 37 : ℕ) : ℚ) / ((37 ^ n.factorization 37 : ℕ) : ℚ) *
              ((∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q) *
                ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q)
            ≤ ((1 + 37 ^ n.factorization 37 : ℕ) : ℚ) / ((37 ^ n.factorization 37 : ℕ) : ℚ) *
              (((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) *
                ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmers hrest0) hKr0
          _ = ((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) *
                (((1 + 37 ^ n.factorization 37 : ℕ) : ℚ) / ((37 ^ n.factorization 37 : ℕ) : ℚ) *
                  ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hrest (by rw [hβ3, hβ7, hβ31, hβ127, hβ8191]; norm_num)
      have hfin : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
          (((β 3 * β 7 * β 31 * β 127 * β 8191) * (131072 / 131068)) * (101412 / 100000)) := by
        refine hmain.trans ?_
        rw [mul_assoc]
        exact mul_le_mul hT hL1 (mul_nonneg hKr0 (Finset.prod_nonneg fun q hq => (hβpos q hq).le)) (by norm_num)
      rw [hβ3, hβ7, hβ31, hβ127, hβ8191] at hfin; norm_num at hfin
    · exact kill_a2_no13 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 βz hBz h4z
        (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [βz]; norm_num))
        (fun L hLP hL => (hΛ L hLP hL).trans (by norm_num))
  · -- When 73 notin P: set βz 73 = 1, so T = {73} has product 1!
    let β0 : ℕ → ℚ := fun q => if q = 73 then 1 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
    have hB0 : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β0 p ∧ β0 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      have hp73 : p ≠ 73 := fun he => h73 (he ▸ hp)
      simp only [β0, if_neg hp73]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h40 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({37} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β0 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ β0 c ∨
          (1 + 1 / (c : ℚ)) * β0 p ≤ β0 c := by
      intro p hp c hc _ _ hne
      have hc73 : c ≠ 73 := fun he => h73 (he ▸ hc)
      exact absurd (by simp [β0, hc73]) hne
    have hΛ : ∀ L : Finset ℕ, L ⊆ P →
        (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({37} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
        ((1 + 37 ^ n.factorization 37 : ℕ) : ℚ) / ((37 ^ n.factorization 37 : ℕ) : ℚ) *
          ∏ q ∈ L, β0 q ≤ 100400 / 100000 := fun L hLP hL => by
      have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
      have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 37 ^ j := fun q hq =>
        zleaf_form (by norm_num) (by norm_num) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
      have hβpos : ∀ q ∈ L, 0 < β0 q := fun q hq => by
        have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg q)
        linarith [(hB0 q (hLP hq)).1]
      have hzm := zleaf_mass_beta β0 (z := 37) (X := 50000) (J := 3) (by norm_num) (by norm_num) (by norm_num) ({73} : Finset ℕ)
        (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 37 ≤ 37 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 11 := by
      by_contra hcon
      have h1 : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 37 ^ j - 1 := by omega
    interval_cases j
    · have hkj : k < 11 := by
        by_contra hcon
        have h1 : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (37 ^ 1) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; subst hq'; decide
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 49) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 59) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 197) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 169) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 789) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 947) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 3157) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 19) (b := 997) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 12629) (by omega) (by omega) (by omega))
    · have hkj : k < 6 := by
        by_contra hcon
        have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul_right (37 ^ 2) h1
        norm_num at h2
        omega
      interval_cases k
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 391) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1825) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 47) (b := 233) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 7301) (by omega) (by omega) (by omega))
      · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 71) (b := 617) (by omega) (by omega) (by omega)))
        (by intro q hq; simp only [Finset.mem_singleton] at hq; subst hq; dsimp only [β0]; norm_num)
        L (fun q hq => ⟨hLp q hq, hform q hq⟩) (fun q hq => ⟨hβpos q hq, (hB0 q (hLP hq)).2⟩)
      have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, β0 q := Finset.prod_nonneg fun q hq => (hβpos q hq).le
      refine ((mul_le_mul_of_nonneg_right (ratio_le_of_le_exp (by norm_num) he_ge) hprod0).trans
        (mul_le_mul_of_nonneg_left hzm (by positivity))).trans ?_
      rw [Finset.prod_singleton]
      dsimp only [β0]
      norm_num
    by_cases h13 : 13 ∈ P
    · by_cases h103 : 103 ∈ P
      · exact kill_a2_with13_103 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 h103 β0 hB0 h40
          (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [β0]; norm_num))
          hΛ (by norm_num)
      · exact kill_a2_with13_no103 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 h103 β0 hB0 h40
          (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [β0]; norm_num))
          hΛ (by norm_num)
    · exact kill_a2_no13 hP hPz (by norm_num) (by norm_num) (by norm_num) hK E hm hm4 h13 β0 hB0 h40
        (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [β0]; norm_num))
        (fun L hLP hL => (hΛ L hLP hL).trans (by norm_num))

-- Section 6. Forcing 13 | n for {23, 41, 53, 79, 83, 97} (when a >= 20) and e % 4 != 2 for z = 13.

lemma force_13_of_mass {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hzlo : 23 ≤ z) (hzhi : z ≤ 619)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hm : 20 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 10200 / 10000) :
    13 ∣ n := by
  obtain ⟨P, hP, hPz, hPdvd, hK, hze, E⟩ := balance_setup h hz (by omega) hS hm (by norm_num)
  by_cases h13 : 13 ∈ P
  · exact hPdvd 13 h13
  · exfalso
    let β0 : ℕ → ℚ := fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)
    exact kill_a2_no13 hP hPz hz hzlo hzhi hK E hm hm4 h13 β0
      (fun p hp => ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩)
      (fun _ _ _ _ _ _ hne => absurd rfl hne)
      (fun _ _ => rfl)
      (fun L hLP hL => by
        have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
        have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
          zleaf_form hz (by omega) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
        have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
        exact (mul_le_mul_of_nonneg_right (ratio_le_of_le_exp (by omega) hze) hprod0).trans
          (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩)))

lemma force_13_23 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (hm : 20 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2) : 13 ∣ n := by
  refine force_13_of_mass (z := 23) h (by norm_num) (by norm_num) (by norm_num) hS hm hm4 ?_
  intro L hL
  have hzm := zleaf_mass (z := 23) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({367, 1471} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 23 ≤ 23 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 23 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 15) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 13) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 61) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 245) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 981) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 841) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 3925) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma force_13_41 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (hm : 20 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2) : 13 ∣ n := by
  refine force_13_of_mass (z := 41) h (by norm_num) (by norm_num) (by norm_num) hS hm hm4 ?_
  intro L hL
  have hzm := zleaf_mass (z := 41) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({163} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 41 ≤ 41 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 41 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 27) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 109) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 131) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 437) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 43) (b := 61) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1749) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 2099) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma force_13_53 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hm : 20 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2) : 13 ∣ n := by
  refine force_13_of_mass (z := 53) h (by norm_num) (by norm_num) (by norm_num) hS hm hm4 ?_
  intro L hL
  have hzm := zleaf_mass (z := 53) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({211, 3391, 13567} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 53 ≤ 53 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 53 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 35) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 141) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 121) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 565) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2261) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma force_13_79 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 79)
    (hm : 20 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2) : 13 ∣ n := by
  refine force_13_of_mass (z := 79) h (by norm_num) (by norm_num) (by norm_num) hS hm hm4 ?_
  intro L hL
  have hzm := zleaf_mass (z := 79) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({157, 631, 10111} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 79 ≤ 79 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 79 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 105) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 421) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 7) (b := 361) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 1685) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma force_13_83 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 83)
    (hm : 20 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2) : 13 ∣ n := by
  refine force_13_of_mass (z := 83) h (by norm_num) (by norm_num) (by norm_num) hS hm hm4 ?_
  intro L hL
  have hzm := zleaf_mass (z := 83) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({331, 1327} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 83 ≤ 83 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 83 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 55) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 221) (by omega) (by omega) (by omega))
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 885) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 47) (b := 113) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 3541) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

lemma force_13_97 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 97)
    (hm : 20 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2) : 13 ∣ n := by
  refine force_13_of_mass (z := 97) h (by norm_num) (by norm_num) (by norm_num) hS hm hm4 ?_
  intro L hL
  have hzm := zleaf_mass (z := 97) (X := 20000) (J := 2) (by norm_num) (by norm_num) (by norm_num) ({193} : Finset ℕ)
    (by
    intro q k j hq hk hj hjJ hqX he
    have hzj : 97 ≤ 97 ^ j := Nat.le_self_pow (by omega) _
    have hk' : k < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.mul_le_mul h1 hzj
      norm_num at h2
      omega
    have hq' : q = 2 ^ k * 97 ^ j - 1 := by omega
    have hj1 : j = 1 := by omega
    subst hj1
    interval_cases k
    · norm_num at hq'; subst hq'; decide
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 129) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 155) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 517) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 29) (b := 107) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 3) (b := 2069) (by omega) (by omega) (by omega))
    · norm_num at hq'; exact absurd hq (not_prime_of_mul (a := 5) (b := 2483) (by omega) (by omega) (by omega)))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hzm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]


lemma z13_exp_not_mod4_eq2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 13)
    (hm : 20 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2) :
    n.factorization 13 % 4 ≠ 2 := by
  obtain ⟨P, hP, -, -, hK, -, E⟩ := balance_setup h (by norm_num) (by norm_num) hS hm (by norm_num)
  exact exp_not_mod4_eq2_of_five hP hK E (by norm_num) (by norm_num) hm4

-- Section 7. Main reduction theorem.

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max 19 (max A1 (max A2 A3)), fun n h z hz hS h2m hev h20 h28 h8 h16 h11 hr => ?_⟩
  have h19 : 19 ≤ max 19 (max A1 (max A2 A3)) := le_max_left _ _
  have hA1 : A1 ≤ max 19 (max A1 (max A2 A3)) := (le_max_left _ _).trans (le_max_right _ _)
  have hA2 : A2 ≤ max 19 (max A1 (max A2 A3)) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA3 : A3 ≤ max 19 (max A1 (max A2 A3)) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  by_cases h4 : padicValNat 2 n % 4 = 0
  · exact (kill_four_dvd_all h hz hS h4 h8 h16 h11 hr).trans (by omega)
  · have hm4 : padicValNat 2 n % 4 = 2 := by omega
    by_cases hlt20 : padicValNat 2 n ≤ 19
    · exact hlt20.trans h19
    · have hm20 : 20 ≤ padicValNat 2 n := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

      · exact (h1 n h hS hm4 h20 (h28 (by norm_num)) (z13_exp_not_mod4_eq2 h hS hm20 hm4)).trans hA1
      · exact (h2 n h 23 (by decide) hS hm4 h20 (h28 (by norm_num)) (hev (by norm_num)) (force_13_23 h hS hm20 hm4)).trans hA2
      · exact (kill_a2_29 h hS hm4).trans h19
      · exact (kill_a2_37 h hS hm4).trans h19
      · exact (h2 n h 41 (by decide) hS hm4 h20 (h28 (by norm_num)) (hev (by norm_num)) (force_13_41 h hS hm20 hm4)).trans hA2
      · exact (kill_a2_43 h hS hm4).trans h19
      · exact (kill_a2_47 h hS hm4).trans h19
      · exact (h2 n h 53 (by decide) hS hm4 h20 (h28 (by norm_num)) (hev (by norm_num)) (force_13_53 h hS hm20 hm4)).trans hA2
      · exact (kill_a2_59 h hS hm4).trans h19
      · exact (kill_a2_61 h hS hm4).trans h19
      · exact (kill_a2_67 h hS hm4).trans h19
      · exact (kill_a2_71 h hS hm4).trans h19
      · exact (kill_a2_73 h hS hm4).trans h19
      · exact (h3 n h 79 (by decide) hS hm4 h20 (h28 (by norm_num)) hev (force_13_79 h hS hm20 hm4)).trans hA3
      · exact (h3 n h 83 (by decide) hS hm4 h20 (h28 (by norm_num)) hev (force_13_83 h hS hm20 hm4)).trans hA3
      · exact (kill_a2_89 h hS hm4).trans h19
      · exact (h3 n h 97 (by decide) hS hm4 h20 (h28 (by norm_num)) hev (force_13_97 h hS hm20 hm4)).trans hA3
      · exact (kill_a2_101 h hS hm4).trans h19
      · exact (kill_a2_103 h hS hm4).trans h19
      · exact (kill_a2_107 h hS hm4).trans h19
      · exact (kill_a2_109 h hS hm4).trans h19
      · exact (kill_a2_113 h hS hm4).trans h19
      · exact (kill_a2_127 h hS hm4).trans h19
      · exact (kill_a2_131 h hS hm4).trans h19
      · exact (kill_a2_137 h hS hm4).trans h19
      · exact (kill_a2_139 h hS hm4).trans h19
      · exact (kill_a2_157 h hS hm4).trans h19
      · exact (kill_a2_173 h hS hm4).trans h19
      · exact (kill_a2_197 h hS hm4).trans h19
      · exact (kill_a2_199 h hS hm4).trans h19
      · exact (kill_a2_211 h hS hm4).trans h19
      · exact (kill_a2_227 h hS hm4).trans h19
      · exact (kill_a2_229 h hS hm4).trans h19
      · exact (kill_a2_263 h hS hm4).trans h19
      · exact (kill_a2_271 h hS hm4).trans h19
      · exact (kill_a2_307 h hS hm4).trans h19
      · exact (kill_a2_331 h hS hm4).trans h19
      · exact (kill_a2_337 h hS hm4).trans h19
      · exact (kill_a2_367 h hS hm4).trans h19
      · exact (kill_a2_379 h hS hm4).trans h19
      · exact (kill_a2_439 h hS hm4).trans h19
      · exact (kill_a2_499 h hS hm4).trans h19
      · exact (kill_a2_619 h hS hm4).trans h19

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2
