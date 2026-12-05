import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R1
import Mathlib

/-!
Structural reduction of Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R1.H2:

1. Largest-prime bound: in any solution (k, S) of
     (z + 1) * (prod_{p | c} (p + 1)^v_p(c)) * (prod_{p in S} (p + 1)) =
       (2^j * c) * z * prod_{p in S} p
   (z = 2^(2^k - 1)), the maximum prime p_max in S cannot divide q + 1 for any q in S,
   so p_max <= max (z + 1) (c + 1). This unconditionally bounds S.card <= max 32769 (c + 1)
   for all k <= 4, eliminating k <= 4 completely.
2. For all k >= 5:
   - every prime factor of z + 1 = 2^(2^k - 1) + 1 lies in S;
   - for every odd prime r,
       (z + 1).factorization r + (S.filter (r | . + 1)).card <= 1 + c.factorization r;
   - exact 2-adic valuation balance:
       sum_{p | c} v_p(c) * v_2(p + 1) + sum_{p in S} v_2(p + 1) = j + (2^k - 1).
3. Splitting by parity of k >= 5:
   - H1 (Even k, k >= 6): 9 | z + 1 (since 3 | 2^k - 1), which forces 2 <= v_3(z + 1)
     <= 1 + c.factorization 3, unconditionally eliminating all c with not (3 | c) and
     giving (S.filter (. % 3 = 2)).card <= c.factorization 3 - 1;
   - H2 (Odd k, k >= 5): 3 | z + 1 and not (9 | z + 1), with all structural invariants above.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R1_H2_R1

/-- Even-index case (k >= 6 even): 9 | 2^(2^k - 1) + 1 unconditionally forces 3 | c,
together with inclusion (z + 1).primeFactors subset S, largest-prime bound, exact
2-adic valuation balance, and odd-prime shifted-divisor budgets. -/
def H1 : Prop :=
  ∀ c j : ℕ, Odd c → 3 ∣ c → ∃ L : ℕ, ∀ (k : ℕ) (S : Finset ℕ),
    6 ≤ k → Even k → Nat.Prime (2 ^ (2 ^ k : ℕ) + 1) → c.primeFactors ⊆ S →
    (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) →
    let z := 2 ^ (2 ^ k - 1 : ℕ)
    (z + 1) * (∏ p ∈ c.primeFactors, (p + 1) ^ c.factorization p) * (∏ p ∈ S, (p + 1)) =
      (2 ^ j * c) * z * ∏ p ∈ S, p →
    9 ∣ z + 1 → (z + 1).primeFactors ⊆ S →
    (∀ p ∈ S, p ≤ max (z + 1) (c + 1)) →
    (∑ p ∈ c.primeFactors, c.factorization p * (p + 1).factorization 2) +
      (∑ p ∈ S, (p + 1).factorization 2) = j + (2 ^ k - 1) →
    (∀ r, Nat.Prime r → r ≠ 2 →
      (z + 1).factorization r + (S.filter fun p => r ∣ p + 1).card ≤ 1 + c.factorization r) →
    S.card ≤ L

/-- Odd-index case (k >= 5 odd): 3 | 2^(2^k - 1) + 1 with 9 not dividing z + 1,
together with inclusion (z + 1).primeFactors subset S, largest-prime bound, exact
2-adic valuation balance, and odd-prime shifted-divisor budgets. -/
def H2 : Prop :=
  ∀ c j : ℕ, Odd c → ∃ L : ℕ, ∀ (k : ℕ) (S : Finset ℕ),
    5 ≤ k → Odd k → Nat.Prime (2 ^ (2 ^ k : ℕ) + 1) → c.primeFactors ⊆ S →
    (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) →
    let z := 2 ^ (2 ^ k - 1 : ℕ)
    (z + 1) * (∏ p ∈ c.primeFactors, (p + 1) ^ c.factorization p) * (∏ p ∈ S, (p + 1)) =
      (2 ^ j * c) * z * ∏ p ∈ S, p →
    3 ∣ z + 1 → ¬ 9 ∣ z + 1 → (z + 1).primeFactors ⊆ S →
    (∀ p ∈ S, p ≤ max (z + 1) (c + 1)) →
    (∑ p ∈ c.primeFactors, c.factorization p * (p + 1).factorization 2) +
      (∑ p ∈ S, (p + 1).factorization 2) = j + (2 ^ k - 1) →
    (∀ r, Nat.Prime r → r ≠ 2 →
      (z + 1).factorization r + (S.filter fun p => r ∣ p + 1).card ≤ 1 + c.factorization r) →
    S.card ≤ L

theorem odd_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : Odd (2 ^ k - 1) := by
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  obtain ⟨t, ht⟩ := h2
  have ht1 : 1 ≤ t := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  exact ⟨t - 1, by omega⟩

theorem three_dvd_succ_z {k : ℕ} (hk : 1 ≤ k) : 3 ∣ 2 ^ (2 ^ k - 1 : ℕ) + 1 := by
  simpa only [one_pow] using (odd_pow_sub_one hk).nat_add_dvd_pow_add_pow 2 1

theorem nine_dvd_succ_z_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    9 ∣ 2 ^ (2 ^ k - 1 : ℕ) + 1 := by
  obtain ⟨m, hm⟩ := heven
  have hpow3 : 3 ∣ 2 ^ k - 1 := by
    have h4 : ∀ n : ℕ, 2 ^ (2 * n) % 3 = 1 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    have hmod : 2 ^ k % 3 = 1 := by rw [hm, ← two_mul]; exact h4 m
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  obtain ⟨t, ht⟩ := hpow3
  have ht_odd : Odd t := by
    have hodd := odd_pow_sub_one (by omega : 1 ≤ k)
    rw [ht] at hodd
    exact (Nat.odd_mul.mp hodd).2
  rw [ht, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide]
  simpa only [one_pow] using ht_odd.nat_add_dvd_pow_add_pow 8 1

theorem not_nine_dvd_succ_z_of_odd {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) :
    ¬ 9 ∣ 2 ^ (2 ^ k - 1 : ℕ) + 1 := by
  obtain ⟨m, rfl⟩ := hodd
  have h2m : 2 ^ (2 * m + 1) % 6 = 2 ∨ 2 ^ (2 * m + 1) % 6 = 4 := by
    have hstep : ∀ n : ℕ, 2 ^ (2 * n + 1) % 6 = 2 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    exact Or.inl (hstep m)
  have hmod6 : (2 ^ (2 * m + 1) - 1) % 6 = 1 := by
    have hge : 2 ≤ 2 ^ (2 * m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hstep : ∀ n : ℕ, 2 ^ (2 * n + 1) % 6 = 2 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    have h2eq := hstep m
    omega
  have hpow9 : ∀ n : ℕ, 2 ^ (6 * n + 1) % 9 = 2 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 6 * (n + 1) + 1 = (6 * n + 1) + 6 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have hq : 2 ^ (2 * m + 1) - 1 = 6 * ((2 ^ (2 * m + 1) - 1) / 6) + 1 := by omega
  have hmod9 : (2 ^ (2 ^ (2 * m + 1) - 1 : ℕ) + 1) % 9 = 3 := by
    rw [hq, Nat.add_mod, hpow9]
  omega

theorem max_prime_bound {c j k : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hS : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p)
    (heq : (2 ^ (2 ^ k - 1 : ℕ) + 1) *
      (∏ p ∈ c.primeFactors, (p + 1) ^ c.factorization p) * (∏ p ∈ S, (p + 1)) =
      (2 ^ j * c) * 2 ^ (2 ^ k - 1 : ℕ) * ∏ p ∈ S, p) :
    ∀ p ∈ S, p ≤ max (2 ^ (2 ^ k - 1 : ℕ) + 1) (c + 1) := by
  by_cases hne : S.Nonempty
  · set M := S.max' hne
    have hM_mem : M ∈ S := Finset.max'_mem S hne
    have hMp : M.Prime := (hS M hM_mem).1
    have hM3 : 3 ≤ M := (hS M hM_mem).2
    have hM_dvd_rhs : M ∣ (2 ^ j * c) * 2 ^ (2 ^ k - 1 : ℕ) * ∏ p ∈ S, p :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p => p) hM_mem) _
    have hM_dvd_lhs : M ∣ (2 ^ (2 ^ k - 1 : ℕ) + 1) *
        (∏ p ∈ c.primeFactors, (p + 1) ^ c.factorization p) * (∏ p ∈ S, (p + 1)) :=
      heq.symm ▸ hM_dvd_rhs
    have hM_not_dvd_S : ¬ M ∣ ∏ p ∈ S, (p + 1) := by
      intro hd
      obtain ⟨q, hq_mem, hMq⟩ := (hMp.prime.dvd_finsetProd_iff _).mp hd
      have hqp := (hS q hq_mem).1
      have hq3 := (hS q hq_mem).2
      have hq_le : q ≤ M := Finset.le_max' S q hq_mem
      have h2_dvd : 2 ∣ q + 1 := by
        obtain ⟨t, ht⟩ := hqp.odd_of_ne_two (by omega)
        exact ⟨t + 1, by omega⟩
      have hcop : Nat.Coprime 2 M :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (hMp.odd_of_ne_two (by omega)).not_two_dvd_nat
      have h2M_dvd : 2 * M ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hMq
      have hle : 2 * M ≤ q + 1 := Nat.le_of_dvd (by omega) h2M_dvd
      omega
    have hM_dvd_left : M ∣ (2 ^ (2 ^ k - 1 : ℕ) + 1) *
        ∏ p ∈ c.primeFactors, (p + 1) ^ c.factorization p :=
      (hMp.dvd_mul.mp hM_dvd_lhs).resolve_right hM_not_dvd_S
    have hM_le : M ≤ max (2 ^ (2 ^ k - 1 : ℕ) + 1) (c + 1) := by
      rcases hMp.dvd_mul.mp hM_dvd_left with hMz | hMc
      · exact le_trans (Nat.le_of_dvd (by positivity) hMz) (le_max_left _ _)
      · obtain ⟨q, hq_mem, hMq_pow⟩ := (hMp.prime.dvd_finsetProd_iff _).mp hMc
        have hMq : M ∣ q + 1 := hMp.dvd_of_dvd_pow hMq_pow
        have hqc : q ≤ c := Nat.le_of_dvd (by obtain ⟨t, rfl⟩ := hc_odd; omega)
          (Nat.dvd_of_mem_primeFactors hq_mem)
        have hle : M ≤ q + 1 := Nat.le_of_dvd (by omega) hMq
        exact le_trans (by omega : M ≤ c + 1) (le_max_right _ _)
    intro p hp
    exact le_trans (Finset.le_max' S p hp) hM_le
  · intro p hp
    exact absurd ⟨p, hp⟩ hne

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 c j hc_odd
  obtain ⟨L2, hL2⟩ := hH2 c j hc_odd
  have hL1_exists : ∃ L1 : ℕ, ∀ (k : ℕ) (S : Finset ℕ),
      6 ≤ k → Even k → Nat.Prime (2 ^ (2 ^ k : ℕ) + 1) → c.primeFactors ⊆ S →
      (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) →
      let z := 2 ^ (2 ^ k - 1 : ℕ)
      (z + 1) * (∏ p ∈ c.primeFactors, (p + 1) ^ c.factorization p) * (∏ p ∈ S, (p + 1)) =
        (2 ^ j * c) * z * ∏ p ∈ S, p →
      S.card ≤ L1 := by
    by_cases h3c : 3 ∣ c
    · obtain ⟨L1, hL1⟩ := hH1 c j hc_odd h3c
      refine ⟨L1, fun k S hk6 heven hFp hcS hS heq => ?_⟩
      set z := 2 ^ (2 ^ k - 1 : ℕ)
      have hz_odd : Odd (z + 1) := by
        have hpos : 1 ≤ 2 ^ k - 1 := by
          have : 2 ≤ 2 ^ k := calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        refine ⟨2 ^ (2 ^ k - 1 - 1), ?_⟩
        have hpow : z = 2 * 2 ^ (2 ^ k - 1 - 1) := by
          dsimp only [z]
          conv_lhs => rw [show 2 ^ k - 1 = (2 ^ k - 1 - 1) + 1 by omega, pow_succ']
        omega
      have hc0 : c ≠ 0 := by obtain ⟨t, rfl⟩ := hc_odd; omega
      have h9 : 9 ∣ z + 1 := nine_dvd_succ_z_of_even (by omega) heven
      have hz_sub : (z + 1).primeFactors ⊆ S := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqz := Nat.dvd_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := fun h => hz_odd.not_two_dvd_nat (h ▸ hqz)
        have hq_rhs : q ∣ (2 ^ j * c) * z * ∏ p ∈ S, p :=
          heq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqz _) _
        rcases hqp.dvd_mul.mp hq_rhs with hleft | hprod
        · rcases hqp.dvd_mul.mp hleft with h2c | hqz'
          · rcases hqp.dvd_mul.mp h2c with h2j | hqc
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2j)) hq2
            · exact hcS (Nat.mem_primeFactors.mpr ⟨hqp, hqc, hc0⟩)
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hqz')) hq2
        · obtain ⟨p, hp_mem, hqp_dvd⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hprod
          have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp (hS p hp_mem).1).mp hqp_dvd
          exact hqp_eq ▸ hp_mem
      have hmax := max_prime_bound hc_odd hS heq
      have hpc_nz : ∏ p ∈ c.primeFactors, (p + 1) ^ c.factorization p ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (by omega)
      have hpS_nz : ∏ p ∈ S, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
      have hprodS_nz : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
      have hv2 : (∑ p ∈ c.primeFactors, c.factorization p * (p + 1).factorization 2) +
          (∑ p ∈ S, (p + 1).factorization 2) = j + (2 ^ k - 1) := by
        have hfac := congrArg (fun n : ℕ => n.factorization 2) heq
        rw [Nat.factorization_mul (mul_ne_zero (by positivity) hpc_nz) hpS_nz, Finsupp.add_apply,
          Nat.factorization_mul (by positivity) hpc_nz, Finsupp.add_apply,
          Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by positivity) hc0) (by positivity)) hprodS_nz,
          Finsupp.add_apply,
          Nat.factorization_mul (mul_ne_zero (by positivity) hc0) (by positivity), Finsupp.add_apply,
          Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply] at hfac
        have hz1_v2 : (z + 1).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hz_odd.not_two_dvd_nat
        have hc_v2 : c.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hc_odd.not_two_dvd_nat
        have hS_v2 : (∏ p ∈ S, p).factorization 2 = 0 := by
          rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun p hp => ?_
          exact Nat.factorization_eq_zero_of_not_dvd
            ((hS p hp).1.odd_of_ne_two (by have := (hS p hp).2; omega)).not_two_dvd_nat
        rw [hz1_v2, zero_add, hc_v2, add_zero, hS_v2, add_zero,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two, mul_one,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two, mul_one,
          Nat.factorization_prod (fun p _ => pow_ne_zero _ (by omega)), Finsupp.finsetSum_apply,
          Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hfac
        have hsum_c : (∑ p ∈ c.primeFactors, ((p + 1) ^ c.factorization p).factorization 2) =
            ∑ p ∈ c.primeFactors, c.factorization p * (p + 1).factorization 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        rw [hsum_c] at hfac
        exact hfac
      have hvr : ∀ r, Nat.Prime r → r ≠ 2 →
          (z + 1).factorization r + (S.filter fun p => r ∣ p + 1).card ≤ 1 + c.factorization r := by
        intro r hrp hr2
        have hfac := congrArg (fun n : ℕ => n.factorization r) heq
        rw [Nat.factorization_mul (mul_ne_zero (by positivity) hpc_nz) hpS_nz, Finsupp.add_apply,
          Nat.factorization_mul (by positivity) hpc_nz, Finsupp.add_apply,
          Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by positivity) hc0) (by positivity)) hprodS_nz,
          Finsupp.add_apply,
          Nat.factorization_mul (mul_ne_zero (by positivity) hc0) (by positivity), Finsupp.add_apply,
          Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply] at hfac
        have h2r : (2 : ℕ).factorization r = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd)
        have h2jr : (2 ^ j).factorization r = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h2r, mul_zero]
        have hzr : z.factorization r = 0 := by
          dsimp only [z]
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h2r, mul_zero]
        have hSr_le : (∏ p ∈ S, p).factorization r ≤ 1 := by
          rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
          have hterm : ∀ p ∈ S, p.factorization r = if p = r then 1 else 0 := by
            intro p hp
            by_cases hpr : p = r
            · subst hpr; simp [Nat.Prime.factorization_self hrp]
            · rw [if_neg hpr]
              exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
                hpr ((Nat.prime_dvd_prime_iff_eq hrp (hS p hp).1).mp hd).symm
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          split_ifs <;> omega
        have hcard_le : (S.filter fun p => r ∣ p + 1).card ≤ (∏ p ∈ S, (p + 1)).factorization r := by
          rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
          calc
            (S.filter fun p => r ∣ p + 1).card = ∑ _p ∈ S.filter (fun p => r ∣ p + 1), 1 := by simp
            _ ≤ ∑ p ∈ S.filter (fun p => r ∣ p + 1), (p + 1).factorization r := by
                refine Finset.sum_le_sum fun p hp => ?_
                exact Nat.Prime.factorization_pos_of_dvd hrp (by omega) (Finset.mem_filter.mp hp).2
            _ ≤ ∑ p ∈ S, (p + 1).factorization r :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ => Nat.zero_le _)
        rw [h2jr, zero_add, hzr, add_zero] at hfac
        omega
      exact hL1 k S hk6 heven hFp hcS hS heq h9 hz_sub hmax hv2 hvr
    · refine ⟨0, fun k S hk6 heven _ _ hS heq => ?_⟩
      exfalso
      set z := 2 ^ (2 ^ k - 1 : ℕ)
      have hc0 : c ≠ 0 := by obtain ⟨t, rfl⟩ := hc_odd; omega
      have h9 : 9 ∣ z + 1 := nine_dvd_succ_z_of_even (by omega) heven
      have hpc_nz : ∏ p ∈ c.primeFactors, (p + 1) ^ c.factorization p ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (by omega)
      have hpS_nz : ∏ p ∈ S, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
      have hprodS_nz : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
      have hfac := congrArg (fun n : ℕ => n.factorization 3) heq
      rw [Nat.factorization_mul (mul_ne_zero (by positivity) hpc_nz) hpS_nz, Finsupp.add_apply,
        Nat.factorization_mul (by positivity) hpc_nz, Finsupp.add_apply,
        Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by positivity) hc0) (by positivity)) hprodS_nz,
        Finsupp.add_apply,
        Nat.factorization_mul (mul_ne_zero (by positivity) hc0) (by positivity), Finsupp.add_apply,
        Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply] at hfac
      have h23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      have h2j3 : (2 ^ j).factorization 3 = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h23, mul_zero]
      have hz3 : z.factorization 3 = 0 := by
        dsimp only [z]
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h23, mul_zero]
      have hc3 : c.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3c
      have hS3_le : (∏ p ∈ S, p).factorization 3 ≤ 1 := by
        rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
        have hterm : ∀ p ∈ S, p.factorization 3 = if p = 3 then 1 else 0 := by
          intro p hp
          by_cases hp3 : p = 3
          · subst hp3; simp [Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
          · rw [if_neg hp3]
            exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hS p hp).1).mp hd).symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs <;> omega
      have h9_v3 : 2 ≤ (z + 1).factorization 3 := by
        have h9eq : (9 : ℕ) = 3 ^ 2 := by decide
        rw [h9eq] at h9
        exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) (by positivity)).mp h9
      rw [h2j3, hc3, hz3] at hfac
      omega
  obtain ⟨L1, hL1⟩ := hL1_exists
  refine ⟨max (max L1 L2) (max 32769 (c + 1)), fun k S hFp hcS hS heq => ?_⟩
  by_cases hk5 : k < 5
  · have hmax := max_prime_bound hc_odd hS heq
    have hz_le : 2 ^ (2 ^ k - 1 : ℕ) + 1 ≤ 32769 := by
      have hk4 : k ≤ 4 := by omega
      have hpow1 : 2 ^ k ≤ 16 :=
        (by decide : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by decide) hk4
      have hpow2 : 2 ^ (2 ^ k - 1 : ℕ) ≤ 2 ^ 15 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hpow2
      omega
    have hsub : S ⊆ Finset.Icc 1 (max 32769 (c + 1)) := by
      intro p hp
      have hpm := hmax p hp
      have hp3 := (hS p hp).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard : S.card ≤ max 32769 (c + 1) := by
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      omega
    exact le_trans hcard (le_max_right _ _)
  · rcases Nat.even_or_odd k with heven | hodd
    · have hk6 : 6 ≤ k := by obtain ⟨m, hm⟩ := heven; omega
      exact le_trans (hL1 k S hk6 heven hFp hcS hS heq) (le_trans (le_max_left L1 L2) (le_max_left _ _))
    · set z := 2 ^ (2 ^ k - 1 : ℕ)
      have hc0 : c ≠ 0 := by obtain ⟨t, rfl⟩ := hc_odd; omega
      have hz_odd : Odd (z + 1) := by
        have hpos : 1 ≤ 2 ^ k - 1 := by
          have : 2 ≤ 2 ^ k := calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        refine ⟨2 ^ (2 ^ k - 1 - 1), ?_⟩
        have hpow : z = 2 * 2 ^ (2 ^ k - 1 - 1) := by
          dsimp only [z]
          conv_lhs => rw [show 2 ^ k - 1 = (2 ^ k - 1 - 1) + 1 by omega, pow_succ']
        omega
      have h3 : 3 ∣ z + 1 := three_dvd_succ_z (by omega)
      have hnot9 : ¬ 9 ∣ z + 1 := not_nine_dvd_succ_z_of_odd (by omega) hodd
      have hz_sub : (z + 1).primeFactors ⊆ S := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqz := Nat.dvd_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := fun h => hz_odd.not_two_dvd_nat (h ▸ hqz)
        have hq_rhs : q ∣ (2 ^ j * c) * z * ∏ p ∈ S, p :=
          heq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqz _) _
        rcases hqp.dvd_mul.mp hq_rhs with hleft | hprod
        · rcases hqp.dvd_mul.mp hleft with h2c | hqz'
          · rcases hqp.dvd_mul.mp h2c with h2j | hqc
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2j)) hq2
            · exact hcS (Nat.mem_primeFactors.mpr ⟨hqp, hqc, hc0⟩)
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hqz')) hq2
        · obtain ⟨p, hp_mem, hqp_dvd⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hprod
          have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp (hS p hp_mem).1).mp hqp_dvd
          exact hqp_eq ▸ hp_mem
      have hmax := max_prime_bound hc_odd hS heq
      have hpc_nz : ∏ p ∈ c.primeFactors, (p + 1) ^ c.factorization p ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (by omega)
      have hpS_nz : ∏ p ∈ S, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
      have hprodS_nz : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
      have hv2 : (∑ p ∈ c.primeFactors, c.factorization p * (p + 1).factorization 2) +
          (∑ p ∈ S, (p + 1).factorization 2) = j + (2 ^ k - 1) := by
        have hfac := congrArg (fun n : ℕ => n.factorization 2) heq
        rw [Nat.factorization_mul (mul_ne_zero (by positivity) hpc_nz) hpS_nz, Finsupp.add_apply,
          Nat.factorization_mul (by positivity) hpc_nz, Finsupp.add_apply,
          Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by positivity) hc0) (by positivity)) hprodS_nz,
          Finsupp.add_apply,
          Nat.factorization_mul (mul_ne_zero (by positivity) hc0) (by positivity), Finsupp.add_apply,
          Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply] at hfac
        have hz1_v2 : (z + 1).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hz_odd.not_two_dvd_nat
        have hc_v2 : c.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hc_odd.not_two_dvd_nat
        have hS_v2 : (∏ p ∈ S, p).factorization 2 = 0 := by
          rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun p hp => ?_
          exact Nat.factorization_eq_zero_of_not_dvd
            ((hS p hp).1.odd_of_ne_two (by have := (hS p hp).2; omega)).not_two_dvd_nat
        rw [hz1_v2, zero_add, hc_v2, add_zero, hS_v2, add_zero,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two, mul_one,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two, mul_one,
          Nat.factorization_prod (fun p _ => pow_ne_zero _ (by omega)), Finsupp.finsetSum_apply,
          Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hfac
        have hsum_c : (∑ p ∈ c.primeFactors, ((p + 1) ^ c.factorization p).factorization 2) =
            ∑ p ∈ c.primeFactors, c.factorization p * (p + 1).factorization 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        rw [hsum_c] at hfac
        exact hfac
      have hvr : ∀ r, Nat.Prime r → r ≠ 2 →
          (z + 1).factorization r + (S.filter fun p => r ∣ p + 1).card ≤ 1 + c.factorization r := by
        intro r hrp hr2
        have hfac := congrArg (fun n : ℕ => n.factorization r) heq
        rw [Nat.factorization_mul (mul_ne_zero (by positivity) hpc_nz) hpS_nz, Finsupp.add_apply,
          Nat.factorization_mul (by positivity) hpc_nz, Finsupp.add_apply,
          Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by positivity) hc0) (by positivity)) hprodS_nz,
          Finsupp.add_apply,
          Nat.factorization_mul (mul_ne_zero (by positivity) hc0) (by positivity), Finsupp.add_apply,
          Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply] at hfac
        have h2r : (2 : ℕ).factorization r = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd)
        have h2jr : (2 ^ j).factorization r = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h2r, mul_zero]
        have hzr : z.factorization r = 0 := by
          dsimp only [z]
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h2r, mul_zero]
        have hSr_le : (∏ p ∈ S, p).factorization r ≤ 1 := by
          rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
          have hterm : ∀ p ∈ S, p.factorization r = if p = r then 1 else 0 := by
            intro p hp
            by_cases hpr : p = r
            · subst hpr; simp [Nat.Prime.factorization_self hrp]
            · rw [if_neg hpr]
              exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
                hpr ((Nat.prime_dvd_prime_iff_eq hrp (hS p hp).1).mp hd).symm
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          split_ifs <;> omega
        have hcard_le : (S.filter fun p => r ∣ p + 1).card ≤ (∏ p ∈ S, (p + 1)).factorization r := by
          rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
          calc
            (S.filter fun p => r ∣ p + 1).card = ∑ _p ∈ S.filter (fun p => r ∣ p + 1), 1 := by simp
            _ ≤ ∑ p ∈ S.filter (fun p => r ∣ p + 1), (p + 1).factorization r := by
                refine Finset.sum_le_sum fun p hp => ?_
                exact Nat.Prime.factorization_pos_of_dvd hrp (by omega) (Finset.mem_filter.mp hp).2
            _ ≤ ∑ p ∈ S, (p + 1).factorization r :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ => Nat.zero_le _)
        rw [h2jr, zero_add, hzr, add_zero] at hfac
        omega
      exact le_trans (hL2 k S (by omega) hodd hFp hcS hS heq h3 hnot9 hz_sub hmax hv2 hvr)
        (le_trans (le_max_right L1 L2) (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R1_H2_R1
