import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-! # Simple odd prime divisors in the repeated-3 family

For a unitary perfect number with at least two repeated odd prime divisors,
one of which is 3, the number of odd prime divisors of exponent one is at
least eight if the exponent of 3 is two, and at least nine if it is larger.
The proof bounds the product of the squared-prime factors for all primes
at least five, then checks the largest possible corrections from simple
primes. The incoming valuations at 3 and 5 exclude the small-prime sets
that would otherwise be too large.

The two remaining uniform upper bounds are open. This reduction uses the
registered unitary-divisor identity and prime count from the first Erdős
1052 reduction. The normalized product argument also appears in the
second reduction of the original problem.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2
-- Credit: @rodolfoquint

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2

-- First residual family: the exponent of 3 is two.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → 5 ∣ n →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (n.factorization 5 = 1 →
      n.factorization 17 ≠ 1 ∧ n.factorization 19 ≠ 1 ∧ n.factorization 29 ≠ 1) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    padicValNat 2 n ≤ A

-- Second residual family: the exponent of 3 is at least three.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ≤ n.factorization 3 → 9 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (n.factorization 3 = 3 → n.factorization 5 = 1 → n.factorization 11 = 1 →
      n.factorization 17 ≠ 1) →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    padicValNat 2 n ≤ A

theorem baseline_one_le_explicit (k : ℕ) : 1 ≤ (1 + ((k : ℚ)^2)⁻¹) := by
  have h : (0 : ℚ) ≤ ((k : ℚ)^2)⁻¹ := by positivity
  linarith

theorem baseline_step_explicit {x : ℚ} (hx : 2 ≤ x) :
    ((x - 1) / x) * (1 + (x^2)⁻¹) ≤ x / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  field_simp
  nlinarith

theorem baseline_interval_bound_explicit {C M : ℕ} (hC : 2 ≤ C) (hCM : C ≤ M) :
    ∏ k ∈ Finset.Ico C M, (1 + ((k : ℚ)^2)⁻¹) ≤
      ((C : ℚ) / (C - 1)) * (((M : ℚ) - 1) / M) := by
  have hCQ : (2 : ℚ) ≤ C := by exact_mod_cast hC
  have hCr : (0 : ℚ) ≤ (C : ℚ) / (C - 1) := div_nonneg (by linarith) (by linarith)
  have hC0 : (C : ℚ) ≠ 0 := by linarith
  have hC1 : (C : ℚ) - 1 ≠ 0 := by linarith
  induction M, hCM using Nat.le_induction with
  | base => simp; field_simp; ring_nf; norm_num
  | succ M hCM ih =>
    have hM : (2 : ℚ) ≤ M := by exact_mod_cast (hC.trans hCM)
    rw [Finset.prod_Ico_succ_top hCM]
    calc
      (∏ k ∈ Finset.Ico C M, (1 + ((k : ℚ)^2)⁻¹)) * (1 + ((M : ℚ)^2)⁻¹) ≤
          ((C : ℚ) / (C - 1) * (((M : ℚ) - 1) / M)) * (1 + ((M : ℚ)^2)⁻¹) :=
        mul_le_mul_of_nonneg_right ih (zero_le_one.trans (baseline_one_le_explicit M))
      _ = ((C : ℚ) / (C - 1)) * ((((M : ℚ) - 1) / M) * (1 + ((M : ℚ)^2)⁻¹)) := by
        ring
      _ ≤ ((C : ℚ) / (C - 1)) * ((M : ℚ) / (M + 1)) :=
        mul_le_mul_of_nonneg_left (baseline_step_explicit hM) hCr
      _ = ((C : ℚ) / (C - 1)) * ((((M+1 : ℕ) : ℚ) - 1) / (M+1 : ℕ)) := by
        push_cast; ring

theorem baseline_tail_bound_explicit (T : Finset ℕ) {C : ℕ} (hC : 2 ≤ C)
    (hT : ∀ k ∈ T, C ≤ k) :
    ∏ k ∈ T, (1 + ((k : ℚ)^2)⁻¹) ≤ (C : ℚ) / (C - 1) := by
  let M := max C (T.sup id + 1)
  have hCM : C ≤ M := le_max_left _ _
  have hsub : T ⊆ Finset.Ico C M := by
    intro k hk
    exact Finset.mem_Ico.mpr ⟨hT k hk,
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) (le_max_right _ _)⟩
  have hCQ : (2 : ℚ) ≤ C := by exact_mod_cast hC
  have hCr : (0 : ℚ) ≤ (C : ℚ) / (C - 1) := div_nonneg (by linarith) (by linarith)
  have hM : (0 : ℚ) < M := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < C) hCM)
  calc
    (∏ k ∈ T, (1 + ((k : ℚ)^2)⁻¹)) ≤ ∏ k ∈ Finset.Ico C M, (1 + ((k : ℚ)^2)⁻¹) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun k _ => zero_le_one.trans (baseline_one_le_explicit k)) (fun k _ _ => baseline_one_le_explicit k)
    _ ≤ ((C : ℚ) / (C - 1)) * (((M : ℚ) - 1) / M) := baseline_interval_bound_explicit hC hCM
    _ ≤ ((C : ℚ) / (C - 1)) * 1 := by
      apply mul_le_mul_of_nonneg_left _ hCr
      exact (div_le_one hM).mpr (by linarith)
    _ = _ := mul_one _

theorem prime_baseline_sharp_explicit (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    ∏ p ∈ P, (1 + ((p : ℚ)^2)⁻¹) ≤ (549 / 500 : ℚ) := by
  let smallPrimes : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251}
  have smallPrime_mem : ∀ p : Fin 256,
      p.val.Prime → 5 ≤ p.val → p.val ∈ smallPrimes := by
    decide +kernel
  have small_baseline_numeric :
      (∏ p ∈ smallPrimes, (1 + ((p : ℚ)^2)⁻¹)) * (256 / 255 : ℚ) ≤ 549 / 500 := by
    decide +kernel
  have hsmall : ∏ p ∈ P.filter (fun p => p < 256), (1 + ((p : ℚ)^2)⁻¹) ≤
      ∏ p ∈ smallPrimes, (1 + ((p : ℚ)^2)⁻¹) := by
    apply Finset.prod_le_prod_of_subset_of_one_le _
      (fun p _ => zero_le_one.trans (baseline_one_le_explicit p)) (fun p _ _ => baseline_one_le_explicit p)
    intro p hp
    obtain ⟨hpP, hplt⟩ := Finset.mem_filter.mp hp
    exact smallPrime_mem ⟨p,hplt⟩ (hP p hpP).1 (hP p hpP).2
  have htail : ∏ p ∈ P.filter (fun p => ¬p < 256), (1 + ((p : ℚ)^2)⁻¹) ≤ (256 / 255 : ℚ) := by
    convert baseline_tail_bound_explicit (P.filter (fun p => ¬p < 256)) (C := 256) (by decide)
      (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) using 1; norm_num
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p < 256) (fun p => (1 + ((p : ℚ)^2)⁻¹))]
  exact (mul_le_mul hsmall htail
    (Finset.prod_nonneg fun p _ => zero_le_one.trans (baseline_one_le_explicit p))
    (Finset.prod_nonneg fun p _ => zero_le_one.trans (baseline_one_le_explicit p))).trans small_baseline_numeric


theorem prime_baseline_explicit (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    (∏ p ∈ P, (1 + ((p : ℚ)^2)⁻¹)) ≤ (11 / 10 : ℚ) :=
  (prime_baseline_sharp_explicit P hP).trans (by norm_num)

namespace SimpleSupport

/- The normalization of the unitary-divisor product and its monotonicity in
the exponent are given explicitly here. Their inputs are the product and
cardinality identities in the registered first reduction of Erdős 1052. -/
theorem ratio_product_explicit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  have hquot (p : ℕ) (hp : p ∈ n.primeFactors) :
      1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
    have hpos : 0 < (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
  have hpos : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  field_simp

theorem ratio_exponent_le_explicit {n p e : ℕ} (hp : 1 ≤ p)
    (he : e ≤ n.factorization p) :
    1 + ((p : ℚ) ^ n.factorization p)⁻¹ ≤ 1 + ((p : ℚ) ^ e)⁻¹ := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hz : (0 : ℚ) < p := lt_of_lt_of_le zero_lt_one hp'
  exact add_le_add_right
    (inv_anti₀ (pow_pos hz _) (pow_le_pow_right₀ hp' he)) 1

theorem large_ratio_bound_explicit (n : ℕ) :
    (∏ p ∈ n.primeFactors.filter (5 ≤ ·), (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) ≤
      (∏ p ∈ n.primeFactors.filter (5 ≤ ·), (1 + ((p : ℚ) ^ 2)⁻¹)) *
      ∏ p ∈ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)),
        (p : ℚ) * (p + 1) / (p ^ 2 + 1) := by
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors.filter (5 ≤ ·)) :
      1 + ((p : ℚ) ^ n.factorization p)⁻¹ ≤ (1 + ((p : ℚ) ^ 2)⁻¹) *
        (if n.factorization p = 1 then (p : ℚ) * (p + 1) / (p ^ 2 + 1) else 1) := by
    obtain ⟨hpmem, hp5⟩ := Finset.mem_filter.mp hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    by_cases he : n.factorization p = 1
    · simp only [he, pow_one, if_pos]
      apply le_of_eq
      field_simp
    · rw [if_neg he, mul_one]
      have hpos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpmem)
      exact ratio_exponent_le_explicit (by omega) (by omega)
  have h := Finset.prod_le_prod (fun p (_ : p ∈ n.primeFactors.filter (5 ≤ ·)) =>
    show 0 ≤ 1 + ((p : ℚ) ^ n.factorization p)⁻¹ by positivity) hpoint
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter] at h
  exact h

theorem unitary_abundance_exact_explicit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2mem : 2 ∈ n.primeFactors) (h3 : 2 ≤ n.factorization 3) :
    (2 : ℚ) ≤ (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (1 + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ n.primeFactors.filter (5 ≤ ·), (1 + ((p : ℚ) ^ 2)⁻¹)) *
      ∏ p ∈ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)),
        (p : ℚ) * (p + 1) / (p ^ 2 + 1) := by
  have h3mem : 3 ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr (by omega : n.factorization 3 ≠ 0)
  have hK : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h2mem
    · exact h3mem
  have hbase : n.primeFactors.filter (5 ≤ ·) = n.primeFactors \ {2, 3} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hp, hp5⟩
      exact ⟨hp, by omega, by omega⟩
    · rintro ⟨hp, hp2, hp3⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hp4 : p ≠ 4 := by rintro rfl; norm_num at hprime
      have := hprime.two_le
      exact ⟨hp, by omega⟩
  have hsplit : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) =
      (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (1 + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      ∏ p ∈ n.primeFactors.filter (5 ≤ ·), (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    rw [hbase]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Finset.prod_sdiff (f := fun p : ℕ => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) hK).symm
  calc
    (2 : ℚ) = (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        (1 + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
        ∏ p ∈ n.primeFactors.filter (5 ≤ ·), (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
      rw [← hsplit, ratio_product_explicit hn]
    _ ≤ (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        (1 + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
        ((∏ p ∈ n.primeFactors.filter (5 ≤ ·), (1 + ((p : ℚ) ^ 2)⁻¹)) *
          ∏ p ∈ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)),
            (p : ℚ) * (p + 1) / (p ^ 2 + 1)) := by
      exact mul_le_mul_of_nonneg_left (large_ratio_bound_explicit n) (by positivity)
    _ = _ := by ring

theorem scaled_balance_explicit {n a e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2mem : 2 ∈ n.primeFactors) (ha : a ≤ n.factorization 2)
    (he : e ≤ n.factorization 3) (h3 : 2 ≤ n.factorization 3) :
    (2 : ℚ) ≤ ((1 + ((2 : ℚ) ^ a)⁻¹) * (1 + ((3 : ℚ) ^ e)⁻¹) * (11 / 10)) *
      ∏ p ∈ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)),
        (p : ℚ) * (p + 1) / (p ^ 2 + 1) := by
  have hbase : (∏ p ∈ n.primeFactors.filter (5 ≤ ·), (1 + ((p : ℚ)^2)⁻¹)) ≤
      (11 / 10 : ℚ) :=
    prime_baseline_explicit _ (by
      intro p hp
      obtain ⟨hpn, hp5⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hpn, hp5⟩)
  have htwo : 1 + ((2 : ℚ)^n.factorization 2)⁻¹ ≤ 1 + ((2 : ℚ)^a)⁻¹ :=
    ratio_exponent_le_explicit (by decide) ha
  have hthree : 1 + ((3 : ℚ)^n.factorization 3)⁻¹ ≤ 1 + ((3 : ℚ)^e)⁻¹ :=
    ratio_exponent_le_explicit (by decide) he
  have hscale : (1 + ((2 : ℚ)^n.factorization 2)⁻¹) *
      (1 + ((3 : ℚ)^n.factorization 3)⁻¹) *
      (∏ p ∈ n.primeFactors.filter (5 ≤ ·), (1 + ((p : ℚ)^2)⁻¹)) ≤
        (1 + ((2 : ℚ)^a)⁻¹) * (1 + ((3 : ℚ)^e)⁻¹) * (11 / 10) := by
    exact mul_le_mul (mul_le_mul htwo hthree (by positivity) (by positivity)) hbase
      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hgain : 0 ≤ ∏ p ∈
      ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)),
        (p : ℚ) * (p + 1) / (p ^ 2 + 1) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  exact (unitary_abundance_exact_explicit hn h2mem h3).trans
    (mul_le_mul_of_nonneg_right hscale hgain)

theorem repeated_simple_count_explicit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card +
      S.card ≤ n.factorization 2 + 1 := by
  have hdisj : Disjoint
      ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)) S := by
    apply Finset.disjoint_left.mpr
    intro p hp hps
    have he := (Finset.mem_filter.mp hp).2
    have hge := ((hS p hps).1.pow_dvd_iff_le_factorization hn.2.ne').mp (hS p hps).2.2
    omega
  have hsub : ((n.primeFactors.filter (5 ≤ ·)).filter
      (fun p => n.factorization p = 1)) ∪ S ⊆ n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hpb, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpn, hp5⟩ := Finset.mem_filter.mp hpb
      exact Finset.mem_filter.mpr ⟨hpn, by omega⟩
    · obtain ⟨hpp, hp2, hpd⟩ := hS p hp
      have hd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpd
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hd, hn.2.ne'⟩, hp2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hc
  have hbound := hc.trans (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn)
  simpa only [Nat.factorization_def _ Nat.prime_two] using hbound

theorem simple_count_explicit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcard : 2 ≤ S.card) :
    ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card +
      2 ≤ n.factorization 2 + 1 := by
  have h := repeated_simple_count_explicit hn S hS
  omega

end SimpleSupport

/- The rational product bound extends the component-budget argument used in
the preceding finite kernel calculation. The valuations come from the
registered unitary-divisor product identity. -/

theorem product_majorant {ι : Type*} [DecidableEq ι]
    (P S : Finset ι) (f g : ι → ℚ) (u : ℚ) (b : ℕ)
    (hP : P.card ≤ b) (hS : S.card ≤ b) (hu : 1 ≤ u)
    (hf : ∀ p ∈ P, 0 ≤ f p)
    (hsmall : ∀ p ∈ P, p ∈ S → f p ≤ g p)
    (hlarge : ∀ p ∈ P, p ∉ S → f p ≤ u)
    (hg : ∀ p ∈ S, u ≤ g p) :
    ∏ p ∈ P, f p ≤ (∏ p ∈ S, g p) * u ^ (b - S.card) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hratio : (∏ p ∈ P, f p / u) ≤ ∏ p ∈ S, g p / u := by
    calc
      (∏ p ∈ P, f p / u) ≤ ∏ p ∈ P, (if p ∈ S then g p / u else 1) := by
        apply Finset.prod_le_prod (fun p hp => div_nonneg (hf p hp) hu0.le)
        intro p hp
        split_ifs with hs
        · exact div_le_div_of_nonneg_right (hsmall p hp hs) hu0.le
        · exact (div_le_one hu0).mpr (hlarge p hp hs)
      _ = ∏ p ∈ P ∩ S, g p / u := Finset.prod_ite_mem P S _
      _ ≤ ∏ p ∈ S, g p / u :=
        Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          (fun p hp => div_nonneg (hu0.le.trans (hg p (Finset.mem_inter.mp hp).2)) hu0.le)
          (fun p hp _ => (one_le_div hu0).mpr (hg p hp))
  simp only [Finset.prod_div_distrib, Finset.prod_const] at hratio
  have hnonneg : 0 ≤ (∏ p ∈ S, g p) / u ^ S.card := by
    exact div_nonneg (Finset.prod_nonneg fun p hp => hu0.le.trans (hg p hp))
      (pow_nonneg hu0.le _)
  calc
    (∏ p ∈ P, f p) ≤ ((∏ p ∈ S, g p) / u ^ S.card) * u ^ P.card :=
      (div_le_iff₀ (pow_pos hu0 _)).mp hratio
    _ ≤ ((∏ p ∈ S, g p) / u ^ S.card) * u ^ b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu hP) hnonneg
    _ = (∏ p ∈ S, g p) * u ^ (b - S.card) := by
      conv_lhs => arg 2; rw [show b = S.card + (b - S.card) by omega, pow_add]
      rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hu0.ne')]

theorem odd_charge_le {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (P : Finset ℕ) (hP : P ⊆ n.primeFactors)
    (charge : ℕ → ℕ) (hcert : ∀ p ∈ P, q^charge p ∣ p^n.factorization p + 1) :
    ∑ p ∈ P, charge p ≤ n.factorization q := by
  have hdvd : q ^ (∑ p ∈ P, charge p) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.prod_pow_eq_pow_sum]
    apply (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)).trans
      (Finset.prod_dvd_prod_of_subset P n.primeFactors _ hP)
    simpa only [Nat.add_comm] using hcert p hp
  have h := (hq.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hdvd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply] at h
  simpa [Ne.symm hq2,hq2] using h

theorem three_from_five_seventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 3 ≤ 2) (h5 : n.factorization 5 = 1) (h17 : n.factorization 17 = 1) : False := by
  have hsub : ({5, 17} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h5]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h17]; decide)
  have hb := odd_charge_le hn Nat.prime_three (by decide) {5, 17} hsub
    (fun p => if p = 17 then 2 else 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [h5]; decide
    · rw [h17]; decide)
  have total : (∑ p ∈ ({5, 17} : Finset ℕ), if p = 17 then 2 else 1) = 3 := by decide
  rw [total] at hb
  omega

theorem three_from_five_eleven_twenty_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 3 ≤ 2) (h5 : n.factorization 5 = 1) (h11 : n.factorization 11 = 1) (h23 : n.factorization 23 = 1) : False := by
  have hsub : ({5, 11, 23} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h5]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h11]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h23]; decide)
  have hb := odd_charge_le hn Nat.prime_three (by decide) {5, 11, 23} hsub
    (fun _ => 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [h5]; decide
    · rw [h11]; decide
    · rw [h23]; decide)
  have total : (∑ p ∈ ({5, 11, 23} : Finset ℕ), (1 : ℕ)) = 3 := by decide
  rw [total] at hb
  omega

theorem five_from_three_nineteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 5 ≤ 1) (h3 : n.factorization 3 = 2) (h19 : n.factorization 19 = 1) : False := by
  have hsub : ({3, 19} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h3]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h19]; decide)
  have hb := odd_charge_le hn Nat.prime_five (by decide) {3, 19} hsub
    (fun _ => 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [h3]; decide
    · rw [h19]; decide)
  have total : (∑ p ∈ ({3, 19} : Finset ℕ), (1 : ℕ)) = 2 := by decide
  rw [total] at hb
  omega

theorem five_from_three_twenty_nine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 5 ≤ 1) (h3 : n.factorization 3 = 2) (h29 : n.factorization 29 = 1) : False := by
  have hsub : ({3, 29} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h3]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h29]; decide)
  have hb := odd_charge_le hn Nat.prime_five (by decide) {3, 29} hsub
    (fun _ => 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [h3]; decide
    · rw [h29]; decide)
  have total : (∑ p ∈ ({3, 29} : Finset ℕ), (1 : ℕ)) = 2 := by decide
  rw [total] at hb
  omega

theorem four_from_five_eleven_seventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 3 ≤ 3) (h5 : n.factorization 5 = 1) (h11 : n.factorization 11 = 1) (h17 : n.factorization 17 = 1) : False := by
  have hsub : ({5, 11, 17} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h5]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h11]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h17]; decide)
  have hb := odd_charge_le hn Nat.prime_three (by decide) {5, 11, 17} hsub
    (fun p => if p = 17 then 2 else 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [h5]; decide
    · rw [h11]; decide
    · rw [h17]; decide)
  have total : (∑ p ∈ ({5, 11, 17} : Finset ℕ), if p = 17 then 2 else 1) = 4 := by decide
  rw [total] at hb
  omega

/-- Finite small-prime estimates and the two valuation collisions force
the lower cardinalities. T denotes the simple odd primes other than 3. -/
theorem counts_from_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 2 ≤ n.factorization 3) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hval : ∀ p ∈ T, n.factorization p = 1)
    (hcard : T.card + 2 ≤ n.factorization 2 + 1)
    (balance : ∀ a e : ℕ, a ≤ n.factorization 2 → e ≤ n.factorization 3 →
      (2 : ℚ) ≤ ((1 + ((2:ℚ)^a)⁻¹) * (1 + ((3:ℚ)^e)⁻¹) * (11/10)) *
        ∏ p ∈ T, (p:ℚ) * (p+1) / (p^2+1)) :
    (n.factorization 3 = 2 → 8 ≤ T.card) ∧
      (3 ≤ n.factorization 3 → 9 ≤ T.card) := by
  let gain (p : ℕ) : ℚ :=
    (p : ℚ) * ((p : ℚ) + 1) / ((p : ℚ) ^ 2 + 1)

  have gain_one_le {p : ℕ} (hp : 1 ≤ p) : 1 ≤ gain p := by
    have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
    unfold gain
    apply (le_div_iff₀ (by positivity)).2
    nlinarith

  have gain_antitone {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) :
      gain q ≤ gain p := by
    have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
    have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
    have hbase : (0 : ℚ) ≤ (p : ℚ) * q - p - q - 1 := by
      have h := mul_nonneg (show (0 : ℚ) ≤ (p : ℚ) - 2 by linarith)
        (show (0 : ℚ) ≤ (q : ℚ) - 2 by linarith)
      nlinarith
    have h := mul_nonneg (show (0 : ℚ) ≤ (q : ℚ) - p by linarith) hbase
    unfold gain
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith

  have gain_product_le_head (T H : Finset ℕ) (t : ℕ)
      (ht : 3 ≤ t) (hcard : T.card ≤ H.card)
      (hT : ∀ p ∈ T, 3 ≤ p)
      (hH : ∀ p ∈ H, 3 ≤ p ∧ p ≤ t)
      (hout : ∀ p ∈ T, p ∉ H → t ≤ p) :
      (∏ p ∈ T, gain p) ≤ ∏ p ∈ H, gain p := by
    have h := product_majorant T H gain gain (gain t) H.card
      hcard le_rfl (gain_one_le (by omega))
      (fun p hp => (show (0 : ℚ) ≤ 1 by norm_num).trans (gain_one_le (by have := hT p hp; omega)))
      (fun _ _ _ => le_rfl)
      (fun p hp hn => gain_antitone ht (hout p hp hn))
      (fun p hp => gain_antitone (hH p hp).1 (hH p hp).2)
    simpa using h

  /- Rational upper bound obtained by charging every prime at least five at
  the squared-prime baseline and multiplying by the correction for simple primes. -/
  let scale (a e : ℕ) : ℚ := (1 + ((2:ℚ)^a)⁻¹) * (1 + ((3:ℚ)^e)⁻¹) * (11/10)

  let HeadCertificate (a e k t : ℕ) (X H : Finset ℕ) : Prop :=
    3 ≤ t ∧ H.card = k ∧ (∀ p ∈ H, 3 ≤ p ∧ p ≤ t) ∧
      (∀ j : Fin t, (j:ℕ).Prime → 5 ≤ (j:ℕ) → (j:ℕ) ∉ X → (j:ℕ) ∈ H) ∧
      scale a e * (∏ p ∈ H, gain p) < 2

  have excludes_card {a e k t : ℕ} {X H T : Finset ℕ}
      (cert : HeadCertificate a e k t X H)
      (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hmiss : ∀ p ∈ T, p ∉ X)
      (hbalance : 2 ≤ scale a e * (∏ p ∈ T, gain p)) : k < T.card := by
    by_contra! hcard
    obtain ⟨ht0,hk,hsmall,hcover,hlt⟩ := cert
    have hprod := gain_product_le_head T H t ht0 (hk.symm ▸ hcard)
      (fun p hp => (by decide : 3 ≤ 5).trans (ht p hp).2) hsmall (by
        intro p hp hn
        by_contra! hp'
        exact hn (hcover ⟨p,hp'⟩ (ht p hp).1 (ht p hp).2 (hmiss p hp)))
    have hs : 0 ≤ scale a e := by unfold scale; positivity
    exact (not_lt_of_ge (hbalance.trans (mul_le_mul_of_nonneg_left hprod hs))) hlt

  have small1 : HeadCertificate 1 2 0 5 ∅ ∅ := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have small2 : HeadCertificate 2 2 1 5 ∅ {5} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have small3 : HeadCertificate 3 2 2 7 ∅ {5,7} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have small4 : HeadCertificate 4 2 3 11 ∅ {5,7,11} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have small5 : HeadCertificate 5 2 4 13 ∅ {5,7,11,13} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have small6 : HeadCertificate 6 2 5 17 ∅ {5,7,11,13,17} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have twoNo5 : HeadCertificate 7 2 7 29 {5} {7,11,13,17,19,23,29} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have twoNo11or19 : HeadCertificate 7 2 7 31 {11,19} {5,7,13,17,23,29,31} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have twoFourMissing : HeadCertificate 7 2 7 41 {17,19,23,29} {5,7,11,13,31,37,41} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have threeNo5 : HeadCertificate 8 3 8 31 {5} {7,11,13,17,19,23,29,31} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have threeNo11 : HeadCertificate 8 3 8 31 {11} {5,7,13,17,19,23,29,31} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have threeNo17 : HeadCertificate 8 3 8 31 {17} {5,7,11,13,19,23,29,31} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have fourUnrestricted : HeadCertificate 8 4 8 29 ∅ {5,7,11,13,17,19,23,29} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  have threeSmallA : HeadCertificate 7 3 7 23 ∅ {5,7,11,13,17,19,23} := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    norm_num [scale, gain, Finset.prod_insert]

  /- When 3 has exponent two, the factor 3²+1 consumes one factor of 5.
  If 5 is simple, neither 19 nor 29 can then be simple. The factor 5+1
  also limits how many of 11, 17, and 23 can be simple. -/
  have eight_at_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
      (hexp : ∀ p ∈ T, n.factorization p = 1) (h3 : n.factorization 3 = 2)
      (hb : 2 ≤ scale 7 2 * (∏ p ∈ T, gain p)) : 8 ≤ T.card := by
    by_cases h5 : n.factorization 5 = 1
    · have h19 : n.factorization 19 ≠ 1 := fun h =>
        five_from_three_nineteen hn h5.le h3 h
      by_cases h11 : n.factorization 11 = 1
      · apply excludes_card twoFourMissing ht _ hb
        intro p hp hbad
        have e := hexp p hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hbad
        rcases hbad with rfl | rfl | rfl | rfl
        · exact three_from_five_seventeen hn h3.le h5 e
        · exact h19 e
        · exact three_from_five_eleven_twenty_three hn h3.le h5 h11 e
        · exact five_from_three_twenty_nine hn h5.le h3 e
      · apply excludes_card twoNo11or19 ht _ hb
        intro p hp hbad
        have e := hexp p hp
        rcases Finset.mem_insert.mp hbad with rfl | h
        · exact h11 e
        · obtain rfl := Finset.mem_singleton.mp h
          exact h19 e
    · apply excludes_card twoNo5 ht _ hb
      intro p hp hbad
      obtain rfl := Finset.mem_singleton.mp hbad
      exact h5 (hexp _ hp)

  /- At exponent three, the three candidate factors at 5, 11, and 17
  cannot coexist as simple components: their total incoming valuation is four. -/
  have nine_at_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
      (hexp : ∀ p ∈ T, n.factorization p = 1) (h3 : n.factorization 3 = 3)
      (hb : 2 ≤ scale 8 3 * (∏ p ∈ T, gain p)) : 9 ≤ T.card := by
    have avoid (q : ℕ) (hq : n.factorization q ≠ 1) :
        ∀ p ∈ T, p ∉ ({q} : Finset ℕ) := by
      intro p hp hs
      obtain rfl := Finset.mem_singleton.mp hs
      exact hq (hexp _ hp)
    by_cases h5 : n.factorization 5 = 1
    · by_cases h11 : n.factorization 11 = 1
      · exact excludes_card threeNo17 ht
          (avoid 17 fun h => four_from_five_eleven_seventeen hn h3.le h5 h11 h) hb
      · exact excludes_card threeNo11 ht (avoid 11 h11) hb
    · exact excludes_card threeNo5 ht (avoid 5 h5) hb

  have hb (a e : ℕ) (ha : a ≤ n.factorization 2) (he : e ≤ n.factorization 3) :
      2 ≤ scale a e * ∏ p ∈ T, gain p := balance a e ha he
  have hnone : ∀ p ∈ T, p ∉ (∅ : Finset ℕ) := by simp
  have ha7 : 7 ≤ n.factorization 2 := by
    have ha1 : 1 ≤ n.factorization 2 := by omega
    by_contra! ha
    have hcases : n.factorization 2 = 1 ∨ n.factorization 2 = 2 ∨
        n.factorization 2 = 3 ∨ n.factorization 2 = 4 ∨
        n.factorization 2 = 5 ∨ n.factorization 2 = 6 := by omega
    rcases hcases with ha | ha | ha | ha | ha | ha
    · have h := excludes_card small1 hT hnone (hb 1 2 ha.ge h3)
      clear * - h hcard ha
      omega
    · have h := excludes_card small2 hT hnone (hb 2 2 ha.ge h3)
      clear * - h hcard ha
      omega
    · have h := excludes_card small3 hT hnone (hb 3 2 ha.ge h3)
      clear * - h hcard ha
      omega
    · have h := excludes_card small4 hT hnone (hb 4 2 ha.ge h3)
      clear * - h hcard ha
      omega
    · have h := excludes_card small5 hT hnone (hb 5 2 ha.ge h3)
      clear * - h hcard ha
      omega
    · have h := excludes_card small6 hT hnone (hb 6 2 ha.ge h3)
      clear * - h hcard ha
      omega
  constructor
  · intro he
    exact eight_at_two hn hT hval he (hb 7 2 ha7 h3)
  · intro he
    have ha8 : 8 ≤ n.factorization 2 := by
      by_contra! ha8
      have h := excludes_card threeSmallA hT hnone (hb 7 3 ha7 he)
      clear * - h hcard ha8
      omega
    by_cases heq : n.factorization 3 = 3
    · exact nine_at_three hn hT hval heq (hb 8 3 ha8 he)
    · exact excludes_card fourUnrestricted hT hnone (hb 8 4 ha8 (by omega))

/-- Count the simple odd primes in the actual prime factorization. -/
theorem simple_prime_counts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 2 ≤ n.factorization 3) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hcard : 2 ≤ S.card) :
    (n.factorization 3 = 2 → 8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card) ∧
      (3 ≤ n.factorization 3 → 9 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card) := by
  let T : Finset ℕ := ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1))
  have hclass : ∀ p ∈ T, p.Prime ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨hpbase,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpm,hp5⟩ := Finset.mem_filter.mp hpbase
    exact ⟨Nat.prime_of_mem_primeFactors hpm,hp5⟩
  have hval : ∀ p ∈ T, n.factorization p = 1 := fun _ hp => (Finset.mem_filter.mp hp).2
  have hc : T.card + 2 ≤ n.factorization 2 + 1 := SimpleSupport.simple_count_explicit hn S hS hcard
  have h2 : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr
    (by omega : n.factorization 2 ≠ 0)
  exact counts_from_balance hn h3 T hclass hval hc
    (fun a e ha he => SimpleSupport.scaled_balance_explicit hn h2 ha he h3)

/-- The two residual families cover the registered target. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcount _ h3mem h3res h5res h7res
  have h3data := (hS 3).mp h3mem
  have h3 : 2 ≤ n.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp h3data.2.2
  have hr := simple_prime_counts hn h3 S (fun p hp => (hS p).mp hp) hcount
  by_cases he : n.factorization 3 = 2
  · have h3p : 3 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 3 ≠ 0)
    have hcomponent : 1 + 3 ^ n.factorization 3 ∣ 2*n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact Finset.dvd_prod_of_mem _ h3p
    rw [he] at hcomponent
    have hfive : 5 ∣ n := (Nat.prime_five.dvd_mul.mp
      ((by decide : 5 ∣ 1 + 3^2).trans hcomponent)).resolve_left (by decide)
    apply (hA n hn S hS hcount he hfive (hr.1 he) ?_ h5res h7res).trans (le_max_left _ _)
    intro h5
    exact ⟨fun h => three_from_five_seventeen hn he.le h5 h,
      fun h => five_from_three_nineteen hn h5.le he h,
      fun h => five_from_three_twenty_nine hn h5.le he h⟩
  · have hl : 3 ≤ n.factorization 3 := by omega
    apply (hB n hn S hS hcount hl (hr.2 hl) ?_ h3res h5res h7res).trans (le_max_right _ _)
    exact fun h h5 h11 h17 => four_from_five_eleven_seventeen hn h.le h5 h11 h17

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2
