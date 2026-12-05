import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# The chain 3, 5, 19 with a parent of 19 other than 37 (`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1`)

Notation: n unitary perfect, a = padicValNat 2 n, S the set of repeated odd primes of n; the step
assumes that 3, 5, 7 and 19 divide n, that 13 does not, that the product over S is at most
2101/2097, and that every simple odd prime other than 3 and 5 is 1 mod 3.

Graham's weights through `master` of the ancestor `R1.H2.R1`. The simple primes 3, 5, 19 form a
chain: the parent of 3 is 5, the parent of 5 is 19 (5 has a single simple parent), and a simple
parent of 19 is odd and 1 mod 3, hence 37 mod 114. A simple parent of 7 is 13 mod 42, and 13 does
not divide n, so it is at least 97. If 37 does not divide n the parent of 19 is at least 151, and
the weights (20/19)(152/150) = 16/15 at 19, (6/5)(16/15) = 32/25 at 5, (4/3)(32/25) = 128/75 at 3
and (8/7)(98/96) = 7/6 at 7 are admissible. If moreover 31 and 127 do not divide n, the Mersenne
leaves 31 and 127 are absent, and
  1025/1024 * (128/75)(7/6) * 2048/2047 * 2101/2097 < 2
contradicts the balance. PROVED BELOW, no hypothesis needed: `chain_core`.

`H1` is the step when 37 divides n, `H2` when 37 does not and 31 does, `H3` when neither 37 nor
31 does and 127 does.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @zimmmo

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

open scoped Classical

theorem np55 : ¬ Nat.Prime 55 := by norm_num

/-- A simple parent of 7 that is odd, 1 mod 3 and not 13 is at least 97. -/
theorem par7 {p : ℕ} (hd : 7 ∣ p + 1) (ho : p % 2 = 1) (h3 : p % 3 = 1) (ha : p ≠ 13)
    (hb : p ≠ 55) : 97 ≤ p := by omega

/-- A simple parent of 19 that is odd, 1 mod 3 and not 37 is at least 151. -/
theorem par19 {p : ℕ} (hd : 19 ∣ p + 1) (ho : p % 2 = 1) (h3 : p % 3 = 1) (ha : p ≠ 37) :
    151 ≤ p := by
  obtain ⟨k, hk⟩ := hd
  by_contra hlt
  have hk7 : k ≤ 7 := by omega
  interval_cases k <;> omega

set_option maxHeartbeats 2000000 in
/-- The balance is impossible when 19 divides n, the primes 13, 31, 37, 127 do not, the
repeated primes are admissible with product at most 2101/2097, the exponent of 2 is at least 10
and every simple odd prime other than 3 and 5 is 1 mod 3. -/
theorem chain_core {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1)
    (ha : 10 ≤ padicValNat 2 n)
    (h19 : 19 ∣ n) (h13 : ¬ 13 ∣ n) (h37 : ¬ 37 ∣ n)
    (h31 : ¬ 31 ∣ n) (h127 : ¬ 127 ∣ n)
    (hmod : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ N → p % 3 = 1) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance h h2 hs
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  have hmemP : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N),
      q.Prime ∧ q ∣ n ∧ q ∉ N := fun q hq => by
    obtain ⟨h1, hqN⟩ := Finset.mem_filter.mp hq
    have hq' := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hq', Nat.dvd_of_mem_primeFactors hq', hqN⟩
  obtain ⟨P, hPd⟩ : ∃ P : Finset ℕ,
      P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N) := ⟨_, rfl⟩
  rw [← hPd] at E hP hmemP
  have h19P : 19 ∈ P := by
    rw [hPd]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hn0⟩⟩, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.small_notMem hN (by norm_num)⟩
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  -- facts about a prime of P
  have hodd : ∀ p ∈ P, p % 2 = 1 := fun p hp => by
    rcases (hP p hp).1.eq_two_or_odd with he | ho
    · exact absurd he (hP p hp).2
    · exact ho
  have hm3 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp e3 e5 =>
    hmod p (Nat.mem_primeFactors.mpr ⟨(hmemP p hp).1, (hmemP p hp).2.1, hn0⟩) (hP p hp).2 e3 e5
      (hmemP p hp).2.2
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 128 / 75 else
      if p = 5 then 32 / 25 else if p = 19 then 16 / 15 else if p = 7 then 7 / 6 else
      if p = 31 then 1 else if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 128 / 75 := by rw [hβ]; norm_num
  have b5 : β 5 = 32 / 25 := by rw [hβ]; norm_num
  have b19 : β 19 = 16 / 15 := by rw [hβ]; norm_num
  have b7 : β 7 = 7 / 6 := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · rw [e3, b3]; norm_num
    by_cases e5 : p = 5
    · rw [e5, b5]; norm_num
    by_cases e19 : p = 19
    · rw [e19, b19]; norm_num
    by_cases e7 : p = 7
    · rw [e7, b7]; norm_num
    by_cases e31 : p = 31
    · exact absurd (e31 ▸ (hmemP p hp).2.1) h31
    by_cases e127 : p = 127
    · exact absurd (e127 ▸ (hmemP p hp).2.1) h127
    rw [bd p e3 e5 e19 e7 e31 e127]
    exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.master hP hN hK ⟨hK1, hK2⟩ E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd _ hne
    have hpo := hodd p hp
    by_cases e3 : c = 3
    · rw [e3] at hd
      rw [e3, b3]
      have hp5 : p = 5 := by
        by_contra hne5
        have hp3 : p ≠ 3 := by
          intro h3
          rw [h3] at hd
          omega
        have := hm3 p hp hp3 hne5
        omega
      rw [hp5, b5]
      norm_num
    by_cases e5 : c = 5
    · rw [e5] at hd
      rw [e5, b5]
      have hp19 : p = 19 := S2 5 (by norm_num) (by norm_num) (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.small_notMem hN (by norm_num))
        p hp 19 h19P hd (by norm_num)
      rw [hp19, b19]
      norm_num
    by_cases e19 : c = 19
    · rw [e19] at hd
      rw [e19, b19]
      have hp3 : p ≠ 3 := by
        intro h3
        rw [h3] at hd
        omega
      have hp5 : p ≠ 5 := by
        intro h5'
        rw [h5'] at hd
        omega
      have hp37 : p ≠ 37 := fun h37' => h37 (h37' ▸ (hmemP p hp).2.1)
      have hge : 151 ≤ p := par19 hd hpo (hm3 p hp hp3 hp5) hp37
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.step_ge (t := 151) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · rw [e7] at hd
      rw [e7, b7]
      have hp3 : p ≠ 3 := by
        intro h3
        rw [h3] at hd
        omega
      have hp5 : p ≠ 5 := by
        intro h5'
        rw [h5'] at hd
        omega
      have hp13 : p ≠ 13 := fun h13' => h13 (h13' ▸ (hmemP p hp).2.1)
      have hp55 : p ≠ 55 := fun h55 => np55 (h55 ▸ (hP p hp).1)
      have hge : 97 ≤ p := par7 hd hpo (hm3 p hp hp3 hp5) hp13 hp55
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.step_ge (t := 97) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · exact absurd (e31 ▸ (hmemP c hc).2.1) h31
    by_cases e127 : c = 127
    · exact absurd (e127 ▸ (hmemP c hc).2.1) h127
    exact absurd (bd c e3 e5 e19 e7 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

/-- The step when 37 divides n (37 is then the parent of 19). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    32 ≤ padicValNat 2 n → 32 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    37 ∣ n →
    padicValNat 2 n ≤ A

/-- The step when 37 does not divide n and 31 does. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    32 ≤ padicValNat 2 n → 32 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    ¬ 37 ∣ n → 31 ∣ n →
    padicValNat 2 n ≤ A

/-- The step when neither 37 nor 31 divides n and 127 does. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    32 ≤ padicValNat 2 n → 32 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    ¬ 37 ∣ n → ¬ 31 ∣ n → 127 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max (max A1 A2) A3, ?_⟩
  intro n hn hpos hdvd hsq S hS hadm hΛ h32 h32d h3 h5 h7 h19 h13 hmod hq hp
  by_cases h37 : 37 ∣ n
  · exact (hA1 n hn hpos hdvd hsq S hS hadm hΛ h32 h32d h3 h5 h7 h19 h13 hmod hq hp h37).trans (le_max_of_le_left (le_max_left A1 A2))
  by_cases h31 : 31 ∣ n
  · exact (hA2 n hn hpos hdvd hsq S hS hadm hΛ h32 h32d h3 h5 h7 h19 h13 hmod hq hp h37 h31).trans (le_max_of_le_left (le_max_right A1 A2))
  by_cases h127 : 127 ∣ n
  · exact (hA3 n hn hpos hdvd hsq S hS hadm hΛ h32 h32d h3 h5 h7 h19 h13 hmod hq hp h37 h31 h127).trans (le_max_right _ _)
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos' := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm z hz⟩
  exact (chain_core hn hNS hΛ hs (by omega) h19 h13 h37 h31 h127 hmod).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
