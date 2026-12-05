import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R3.H2.R2
-- Credit: @muhuuh
-- Seed descent: if q = (2^a+1)/3 is prime (a = v2(n) >= 7), then q >= 43 divides n once, m = n/(4q) has
-- the same unitary divisor balance because 3(q+1) = 4(2^(a-2)+1), and every hypothesis transfers to m.

namespace OMA.Helpers

open OMA.R_Erdos1052_erdos_1052_R1

theorem e1052_isUP_of_prod {m : ℕ} (hm : m ≠ 0)
    (h : ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) = 2 * m) :
    Erdos1052.IsUnitaryPerfect m := by
  refine ⟨?_, Nat.pos_of_ne_zero hm⟩
  have := sum_udiv_eq_sum_proper_add hm
  rw [sum_udiv_eq_prod hm, h] at this
  omega

theorem e1052_three_dvd {a : ℕ} (hodd : a % 2 = 1) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  have h4 : (4 : ℕ) ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have e : (2 : ℕ) ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [e]
  omega

theorem e1052_descent : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 → 5 ∣ n → 11 ∣ n → 19 ∣ n → (23 ∣ n ∨ 31 ∣ n) →
    7 ≤ padicValNat 2 n → ((2 ^ padicValNat 2 n + 1) / 3).Prime →
    ∃ m : ℕ, Erdos1052.IsUnitaryPerfect m ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ m ↔ p = 3) ∧ m.factorization 3 = 11 ∧
      padicValNat 2 m + 2 = padicValNat 2 n ∧ 5 ∣ m ∧ 11 ∣ m ∧ 19 ∣ m ∧ (23 ∣ m ∨ 31 ∣ m) := by
  intro n hn hu he hodd h5 h11 h19 h2331 ha7 hq
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  generalize padicValNat 2 n = a at *
  have h3 := e1052_three_dvd hodd
  generalize hqdef : (2 ^ a + 1) / 3 = q at hq
  have hq3 : 3 * q = 2 ^ a + 1 := by omega
  have h128 : 2 ^ 7 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha7
  rw [show (2 : ℕ) ^ 7 = 128 by norm_num] at h128
  have hq43 : 43 ≤ q := by omega
  -- q divides n
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hbal := prod_eq_two_mul hn
  have hqn : q ∣ n := by
    have h1 : 1 + 2 ^ n.factorization 2 ∣ 2 * n := hbal ▸ Finset.dvd_prod_of_mem _ h2mem
    rw [hfa] at h1
    have h2 : q ∣ 2 * n := (Dvd.intro_left 3 (by omega)).trans h1
    have hcop : Nat.Coprime q 2 :=
      (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
    exact hcop.dvd_of_dvd_mul_left h2
  -- q occurs exactly once
  have hqv : n.factorization q = 1 := by
    have pos := hq.factorization_pos_of_dvd hn0 hqn
    have small : ¬ 2 ≤ n.factorization q := fun h2 => by
      have := (hu q).mp ⟨hq, by omega, (hq.pow_dvd_iff_le_factorization hn0).mpr h2⟩
      omega
    omega
  -- 4 q divides n
  have h4n : 4 ∣ n := by
    have : 2 ^ 2 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr (by omega)
    simpa using this
  have hcop4 : Nat.Coprime 4 q := by
    have : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
    simpa using Nat.Coprime.pow_left 2 this
  have h4q : 4 * q ∣ n := hcop4.mul_dvd_of_dvd_of_dvd h4n hqn
  obtain ⟨m, hm⟩ := h4q
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn0 hm
  have hq0 : q ≠ 0 := hq.ne_zero
  -- factorization of m
  have hfac : n.factorization = (4 * q).factorization + m.factorization := by
    rw [hm, Nat.factorization_mul (by omega) hm0]
  have h4qf : (4 * q).factorization = Finsupp.single 2 2 + Finsupp.single q 1 := by
    rw [Nat.factorization_mul (by norm_num) hq0, hq.factorization,
      show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
  have hmf : ∀ p, m.factorization p = n.factorization p -
      ((if p = 2 then 2 else 0) + (if p = q then 1 else 0)) := by
    intro p
    rw [hfac, h4qf, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs <;> omega
  have hm2 : m.factorization 2 = a - 2 := by
    rw [hmf 2, if_pos rfl, if_neg (show ¬ (2 : ℕ) = q by omega)]
    omega
  have hmq : m.factorization q = 0 := by
    rw [hmf q, if_neg (show ¬ q = 2 by omega), if_pos rfl, hqv]
  have hmo : ∀ p, p ≠ 2 → p ≠ q → m.factorization p = n.factorization p := by
    intro p h2 hqp
    rw [hmf p, if_neg h2, if_neg hqp]
    rfl
  -- prime factors of m
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
  have hpf : m.primeFactors = n.primeFactors.erase q := by
    ext p
    rw [Finset.mem_erase, ← Nat.support_factorization, ← Nat.support_factorization,
      Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_cases h2 : p = 2
    · subst h2
      rw [hm2, hfa]
      constructor
      · intro _
        exact ⟨by omega, by omega⟩
      · intro _
        omega
    · by_cases hqp : p = q
      · subst hqp
        rw [hmq]
        simp
      · rw [hmo p h2 hqp]
        tauto
  -- the balance for n, split at q and 2
  have h2mem' : 2 ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨by omega, h2mem⟩
  have hsplit_n : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + q ^ n.factorization q) * ((1 + 2 ^ n.factorization 2) *
        ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p)) := by
    rw [Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2mem',
      Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) hqmem]
  have hsplit_m : ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) =
      (1 + 2 ^ m.factorization 2) *
        ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ m.factorization p) := by
    rw [hpf, Finset.mul_prod_erase _ (fun p => 1 + p ^ m.factorization p) h2mem']
  have hS : ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ m.factorization p) =
      ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    obtain ⟨h2, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hqp, _⟩ := Finset.mem_erase.mp hp'
    rw [hmo p h2 hqp]
  rw [hsplit_n, hqv, hfa, pow_one] at hbal
  rw [hS, hm2] at hsplit_m
  generalize ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p) = X at hbal hsplit_m
  have hpow : 2 ^ a = 4 * 2 ^ (a - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  rw [hpow] at hbal hq3
  generalize 2 ^ (a - 2) = t at hbal hq3 hsplit_m
  have h13 : 1 + 4 * t = 3 * q := by omega
  rw [h13, hm] at hbal
  have E2 : q * (3 * ((1 + q) * X)) = q * (8 * m) := by
    calc q * (3 * ((1 + q) * X)) = (1 + q) * (3 * q * X) := by ring
      _ = 2 * (4 * q * m) := by rw [← hbal]
      _ = q * (8 * m) := by ring
  have E3 := Nat.eq_of_mul_eq_mul_left hq.pos E2
  have E4 : 3 * ((1 + q) * X) = 4 * ((1 + t) * X) := by
    calc 3 * ((1 + q) * X) = (3 + 3 * q) * X := by ring
      _ = (3 + (4 * t + 1)) * X := by rw [hq3]
      _ = 4 * ((1 + t) * X) := by ring
  have hbalm : ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) = 2 * m := by
    rw [hsplit_m]
    omega
  -- transfer of the hypotheses
  have hmn : m ∣ n := Dvd.intro_left (4 * q) hm.symm
  have transfer : ∀ r, r.Prime → r ≠ 2 → r ≠ q → r ∣ n → r ∣ m := fun r hr h2 hqr hd => by
    have := hr.factorization_pos_of_dvd hn0 hd
    exact Nat.dvd_of_factorization_pos (by rw [hmo r h2 hqr]; omega)
  have hm3 : m.factorization 3 = 11 := by
    rw [hmo 3 (by norm_num) (by omega), he]
  refine ⟨m, e1052_isUP_of_prod hm0 hbalm, ?_, hm3, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨hp, hp2, hdvd⟩
      exact (hu p).mp ⟨hp, hp2, hdvd.trans hmn⟩
    · rintro rfl
      exact ⟨Nat.prime_three, by norm_num,
        (Nat.prime_three.pow_dvd_iff_le_factorization hm0).mpr (by omega)⟩
  · rw [← Nat.factorization_def m Nat.prime_two, hm2]
    omega
  · exact transfer 5 (by norm_num) (by norm_num) (by omega) h5
  · exact transfer 11 (by norm_num) (by norm_num) (by omega) h11
  · exact transfer 19 (by norm_num) (by norm_num) (by omega) h19
  · rcases h2331 with h | h
    · exact Or.inl (transfer 23 (by norm_num) (by norm_num) (by omega) h)
    · exact Or.inr (transfer 31 (by norm_num) (by norm_num) (by omega) h)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2.H1 :=
  OMA.Helpers.e1052_descent
