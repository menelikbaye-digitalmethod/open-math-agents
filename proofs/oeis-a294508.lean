import OMAStatements.S_oeis_a294508
import Mathlib

/-!
Proof of the Sondow–Wilson row-minimum conjecture in OEIS A294508.
Conjecture by Jonathan Sondow and Robert G. Wilson v (2017).
Lean statement by Sudharsan Rajendiran.

The explicit Chebyshev estimates in the Erdos690Proof namespace are extracted from
the large-k proof of Erdős 690 by @kintonc (PR #6425). The bit-mask prime sieve
in A067786Sieve is extracted from OEIS A067786 by @umarsxlim (PR #31852).
Both sources are from lefttosolve2/open-math-agents at d1933802c8ffbdf4d52a43ed2fc2116bf4745f6b.
The row bounds, interval certificates and assembly apply those results to A294508.
-/

section
open Filter Real Finset BigOperators Classical
open scoped Topology
namespace Erdos690Proof
/- ### Module 3: Chebyshev `(30 m)!` bounds -/

lemma log_factorial_lb (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * log (n : ℝ) - (n : ℝ) + 1 ≤ log (Nat.factorial n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | hn1
    · have : n = 0 := by omega
      subst this
      simp
    · have hn' : 1 ≤ n := by omega
      have ih' := ih hn'
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn'
      have hlog : log (((n : ℝ) + 1) / (n : ℝ)) ≤ ((n : ℝ) + 1) / (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [log_div (by positivity) hn_pos.ne'] at hlog
      have hmul : (n : ℝ) * (log ((n : ℝ) + 1) - log (n : ℝ)) ≤ 1 := by
        calc (n : ℝ) * (log ((n : ℝ) + 1) - log (n : ℝ))
            ≤ (n : ℝ) * (((n : ℝ) + 1) / (n : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hlog hn_pos.le
          _ = 1 := by field_simp; ring
      push_cast
      linarith

lemma log_factorial_ub (n : ℕ) :
    log (Nat.factorial n : ℝ) ≤ ((n : ℝ) + 1) * log ((n : ℝ) + 1) - (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog : 1 - ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) by positivity)
      rwa [inv_div] at h
    rw [log_div (by positivity) hn1_pos.ne'] at hlog
    have hmul : 1 ≤ ((n : ℝ) + 2) * (log ((n : ℝ) + 2) - log ((n : ℝ) + 1)) := by
      calc (1 : ℝ) = ((n : ℝ) + 2) * (1 - ((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
            field_simp; ring
        _ ≤ ((n : ℝ) + 2) * (log ((n : ℝ) + 2) - log ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
    simp only [Nat.cast_add, Nat.cast_one] at hlog hmul ⊢
    ring_nf at ih hmul ⊢
    linarith

lemma f30_bounds (u : ℕ) :
    u / 2 + u / 3 + u / 5 ≤ u + u / 30 ∧ u + u / 30 ≤ u / 2 + u / 3 + u / 5 + 1 := by
  have h1 : u = 30 * (u / 30) + u % 30 := (Nat.div_add_mod u 30).symm
  have h2 : u % 30 < 30 := Nat.mod_lt u (by omega)
  omega

lemma f30_one_of_le_five {u : ℕ} (hu1 : 1 ≤ u) (hu5 : u ≤ 5) :
    u + u / 30 - (u / 2 + u / 3 + u / 5) = 1 := by
  omega

noncomputable def chebA : ℝ :=
  30 * log 30 - 15 * log 15 - 10 * log 10 - 6 * log 6

lemma chebA_bounds : 27.51 < chebA ∧ chebA < 27.655 := by
  have h30 : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num),
        log_mul (by norm_num) (by norm_num)]
  have h15 : log 15 = log 3 + log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have h10 : log 10 = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  have hA : chebA = 14 * log 2 + 9 * log 3 + 5 * log 5 := by
    unfold chebA; rw [h30, h15, h10, h6]; ring
  have hlog2_lb : 0.693 < log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_ub : log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hexp_lb : (2.71828 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_ub : exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog3_lb : 1.09 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have hpow : (exp 1) ^ (109 : ℕ) < (3 : ℝ) ^ (100 : ℕ) := by
      calc (exp 1) ^ (109 : ℕ) < (2.72 : ℝ) ^ (109 : ℕ) := by gcongr
        _ < (3 : ℝ) ^ (100 : ℕ) := by norm_num
    have hexp_pow : (exp (1.09 : ℝ)) ^ (100 : ℕ) < (3 : ℝ) ^ (100 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h109 : (100 : ℕ) * (1.09 : ℝ) = (109 : ℕ) * (1 : ℝ) := by norm_num
      rw [h109, Real.exp_nat_mul]
      exact hpow
    exact lt_of_pow_lt_pow_left₀ 100 (by norm_num) hexp_pow
  have hlog3_ub : log 3 < 1.1 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have hpow : (3 : ℝ) ^ (10 : ℕ) < (exp 1) ^ (11 : ℕ) := by
      calc (3 : ℝ) ^ (10 : ℕ) < (2.71828 : ℝ) ^ (11 : ℕ) := by norm_num
        _ < (exp 1) ^ (11 : ℕ) := by gcongr
    have hexp_pow : (3 : ℝ) ^ (10 : ℕ) < (exp (1.1 : ℝ)) ^ (10 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h11 : (10 : ℕ) * (1.1 : ℝ) = (11 : ℕ) * (1 : ℝ) := by norm_num
      rw [h11, Real.exp_nat_mul]
      exact hpow
    exact lt_of_pow_lt_pow_left₀ 10 (by positivity) hexp_pow
  have hlog5_lb : 1.6 < log 5 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have hpow : (exp 1) ^ (16 : ℕ) < (5 : ℝ) ^ (10 : ℕ) := by
      calc (exp 1) ^ (16 : ℕ) < (2.72 : ℝ) ^ (16 : ℕ) := by gcongr
        _ < (5 : ℝ) ^ (10 : ℕ) := by norm_num
    have hexp_pow : (exp (1.6 : ℝ)) ^ (10 : ℕ) < (5 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h16 : (10 : ℕ) * (1.6 : ℝ) = (16 : ℕ) * (1 : ℝ) := by norm_num
      rw [h16, Real.exp_nat_mul]
      exact hpow
    exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hexp_pow
  have hlog5_ub : log 5 < 1.61 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have hpow : (5 : ℝ) ^ (100 : ℕ) < (exp 1) ^ (161 : ℕ) := by
      calc (5 : ℝ) ^ (100 : ℕ) < (2.71828 : ℝ) ^ (161 : ℕ) := by norm_num
        _ < (exp 1) ^ (161 : ℕ) := by gcongr
    have hexp_pow : (5 : ℝ) ^ (100 : ℕ) < (exp (1.61 : ℝ)) ^ (100 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h161 : (100 : ℕ) * (1.61 : ℝ) = (161 : ℕ) * (1 : ℝ) := by norm_num
      rw [h161, Real.exp_nat_mul]
      exact hpow
    exact lt_of_pow_lt_pow_left₀ 100 (by positivity) hexp_pow
  rw [hA]
  constructor <;> linarith

noncomputable def chebLog (m : ℕ) : ℝ :=
  log (Nat.factorial (30 * m) : ℝ) + log (Nat.factorial m : ℝ) -
    log (Nat.factorial (15 * m) : ℝ) - log (Nat.factorial (10 * m) : ℝ) -
    log (Nat.factorial (6 * m) : ℝ)

lemma chebLog_bounds (m : ℕ) (hm : 1 ≤ m) :
    chebA * (m : ℝ) - 5 * log (30 * (m : ℝ) + 1) - 10 ≤ chebLog m ∧
    chebLog m ≤ chebA * (m : ℝ) + 5 * log (30 * (m : ℝ) + 1) + 10 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h30_lb := log_factorial_lb (30 * m) (by omega)
  have h1_lb := log_factorial_lb m hm
  have h15_lb := log_factorial_lb (15 * m) (by omega)
  have h10_lb := log_factorial_lb (10 * m) (by omega)
  have h6_lb := log_factorial_lb (6 * m) (by omega)
  have h30_ub := log_factorial_ub (30 * m)
  have h1_ub := log_factorial_ub m
  have h15_ub := log_factorial_ub (15 * m)
  have h10_ub := log_factorial_ub (10 * m)
  have h6_ub := log_factorial_ub (6 * m)
  have hlog_eq : (30 * (m : ℝ)) * log (30 * (m : ℝ)) + (m : ℝ) * log (m : ℝ) -
      (15 * (m : ℝ)) * log (15 * (m : ℝ)) - (10 * (m : ℝ)) * log (10 * (m : ℝ)) -
      (6 * (m : ℝ)) * log (6 * (m : ℝ)) = chebA * (m : ℝ) := by
    rw [log_mul (by norm_num) hm_pos.ne', log_mul (by norm_num) hm_pos.ne',
        log_mul (by norm_num) hm_pos.ne', log_mul (by norm_num) hm_pos.ne']
    unfold chebA
    ring
  have hdiff_le : ∀ c : ℝ, 1 ≤ c → c ≤ 30 →
      (c * (m : ℝ) + 1) * log (c * (m : ℝ) + 1) - c * (m : ℝ) * log (c * (m : ℝ)) ≤
        log (30 * (m : ℝ) + 1) + 1 := by
    intro c hc1 hc30
    have hcm_pos : 0 < c * (m : ℝ) := mul_pos (by linarith) hm_pos
    have h1 : c * (m : ℝ) * (log (c * (m : ℝ) + 1) - log (c * (m : ℝ))) ≤ 1 := by
      have hlog : log ((c * (m : ℝ) + 1) / (c * (m : ℝ))) ≤ (c * (m : ℝ) + 1) / (c * (m : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [log_div (by positivity) hcm_pos.ne'] at hlog
      calc c * (m : ℝ) * (log (c * (m : ℝ) + 1) - log (c * (m : ℝ)))
          ≤ c * (m : ℝ) * ((c * (m : ℝ) + 1) / (c * (m : ℝ)) - 1) :=
            mul_le_mul_of_nonneg_left hlog hcm_pos.le
        _ = 1 := by field_simp; ring
    have h2 : log (c * (m : ℝ) + 1) ≤ log (30 * (m : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by nlinarith)
    linarith
  have hd30 := hdiff_le 30 (by norm_num) (by norm_num)
  have hd15 := hdiff_le 15 (by norm_num) (by norm_num)
  have hd10 := hdiff_le 10 (by norm_num) (by norm_num)
  have hd6 := hdiff_le 6 (by norm_num) (by norm_num)
  have hd1 := hdiff_le 1 (by norm_num) (by norm_num)
  rw [one_mul] at hd1
  have h0_le : 0 ≤ log (30 * (m : ℝ) + 1) := Real.log_nonneg (by linarith)
  push_cast at h30_lb h15_lb h10_lb h6_lb h30_ub h1_ub h15_ub h10_ub h6_ub
  unfold chebLog
  constructor <;> linarith

private lemma padicValNat_factorial_eq (p n b : ℕ) (hp : p.Prime) (hnb : Nat.log p n < b) :
    (Nat.factorial n).factorization p = ∑ j ∈ Finset.Ico 1 b, n / p ^ j := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, padicValNat_factorial hnb]

lemma cheb_dvd_and_lcmUpto (m : ℕ) :
    (Nat.factorial (15 * m) * Nat.factorial (10 * m) * Nat.factorial (6 * m)) ∣
      (Nat.factorial (30 * m) * Nat.factorial m) ∧
    (Nat.factorial (30 * m) * Nat.factorial m) /
      (Nat.factorial (15 * m) * Nat.factorial (10 * m) * Nat.factorial (6 * m)) ∣
      Nat.lcmUpto (30 * m) := by
  set A := Nat.factorial (30 * m) * Nat.factorial m
  set B := Nat.factorial (15 * m) * Nat.factorial (10 * m) * Nat.factorial (6 * m)
  have hA0 : A ≠ 0 := by positivity
  have hB0 : B ≠ 0 := by positivity
  have hBA : B ∣ A := by
    rw [← Nat.factorization_prime_le_iff_dvd hB0 hA0]
    intro p hp
    have hlog1 : Nat.log p (30 * m) < Nat.log p (30 * m) + 1 := Nat.lt_succ_self _
    have hlog15 : Nat.log p (15 * m) < Nat.log p (30 * m) + 1 :=
      (Nat.log_mono_right (by omega)).trans_lt hlog1
    have hlog10 : Nat.log p (10 * m) < Nat.log p (30 * m) + 1 :=
      (Nat.log_mono_right (by omega)).trans_lt hlog1
    have hlog6 : Nat.log p (6 * m) < Nat.log p (30 * m) + 1 :=
      (Nat.log_mono_right (by omega)).trans_lt hlog1
    have hlogm : Nat.log p m < Nat.log p (30 * m) + 1 :=
      (Nat.log_mono_right (by omega)).trans_lt hlog1
    simp only [A, B, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply]
    rw [padicValNat_factorial_eq p (30 * m) _ hp hlog1,
        padicValNat_factorial_eq p m _ hp hlogm,
        padicValNat_factorial_eq p (15 * m) _ hp hlog15,
        padicValNat_factorial_eq p (10 * m) _ hp hlog10,
        padicValNat_factorial_eq p (6 * m) _ hp hlog6]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : 15 * m / p ^ j = (30 * m / p ^ j) / 2 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 2, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    have h3 : 10 * m / p ^ j = (30 * m / p ^ j) / 3 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 3, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    have h5 : 6 * m / p ^ j = (30 * m / p ^ j) / 5 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 5, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    have h30 : m / p ^ j = (30 * m / p ^ j) / 30 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 30, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    rw [h2, h3, h5, h30]
    exact (f30_bounds (30 * m / p ^ j)).1
  refine ⟨hBA, ?_⟩
  have hQ0 : A / B ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hB0, Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hBA⟩
  rw [← Nat.factorization_prime_le_iff_dvd hQ0 (Nat.lcmUpto_ne_zero (30 * m))]
  intro p hp
  rw [Nat.factorization_lcmUpto (30 * m) hp, Nat.factorization_div hBA, Finsupp.coe_tsub, Pi.sub_apply]
  have hlog1 : Nat.log p (30 * m) < Nat.log p (30 * m) + 1 := Nat.lt_succ_self _
  have hlog15 : Nat.log p (15 * m) < Nat.log p (30 * m) + 1 :=
    (Nat.log_mono_right (by omega)).trans_lt hlog1
  have hlog10 : Nat.log p (10 * m) < Nat.log p (30 * m) + 1 :=
    (Nat.log_mono_right (by omega)).trans_lt hlog1
  have hlog6 : Nat.log p (6 * m) < Nat.log p (30 * m) + 1 :=
    (Nat.log_mono_right (by omega)).trans_lt hlog1
  have hlogm : Nat.log p m < Nat.log p (30 * m) + 1 :=
    (Nat.log_mono_right (by omega)).trans_lt hlog1
  simp only [A, B, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply]
  rw [padicValNat_factorial_eq p (30 * m) _ hp hlog1,
      padicValNat_factorial_eq p m _ hp hlogm,
      padicValNat_factorial_eq p (15 * m) _ hp hlog15,
      padicValNat_factorial_eq p (10 * m) _ hp hlog10,
      padicValNat_factorial_eq p (6 * m) _ hp hlog6]
  have hsum_le : ∑ j ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1), (30 * m / p ^ j + m / p ^ j) ≤
      (∑ j ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1), (15 * m / p ^ j + 10 * m / p ^ j + 6 * m / p ^ j)) +
      Nat.log p (30 * m) := by
    have hcard : Nat.log p (30 * m) = ∑ _ ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1), 1 := by
      simp [Nat.card_Ico]
    conv_rhs => arg 2; rw [hcard]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : 15 * m / p ^ j = (30 * m / p ^ j) / 2 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 2, ← Nat.div_div_eq_div_mul]; congr 1; omega
    have h3 : 10 * m / p ^ j = (30 * m / p ^ j) / 3 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 3, ← Nat.div_div_eq_div_mul]; congr 1; omega
    have h5 : 6 * m / p ^ j = (30 * m / p ^ j) / 5 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 5, ← Nat.div_div_eq_div_mul]; congr 1; omega
    have h30 : m / p ^ j = (30 * m / p ^ j) / 30 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 30, ← Nat.div_div_eq_div_mul]; congr 1; omega
    rw [h2, h3, h5, h30]
    exact (f30_bounds (30 * m / p ^ j)).2
  simp only [Finset.sum_add_distrib] at hsum_le
  omega

lemma chebLog_le_psi (m : ℕ) : chebLog m ≤ Chebyshev.psi (30 * m) := by
  have ⟨hBA, hQ⟩ := cheb_dvd_and_lcmUpto m
  set A := Nat.factorial (30 * m) * Nat.factorial m
  set B := Nat.factorial (15 * m) * Nat.factorial (10 * m) * Nat.factorial (6 * m)
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hQ0 : 0 < A / B := Nat.div_pos (Nat.le_of_dvd (by positivity) hBA) (by positivity)
  have hcheb_eq : chebLog m = log ((A / B : ℕ) : ℝ) := by
    unfold chebLog
    rw [Nat.cast_div hBA hB0, log_div (by positivity) hB0]
    simp only [A, B, Nat.cast_mul]
    rw [log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity)]
    ring
  rw [hcheb_eq, show (30 * (m : ℝ)) = ((30 * m : ℕ) : ℝ) by push_cast; ring, Chebyshev.psi_eq_log_lcmUpto]
  exact Real.log_le_log (by exact_mod_cast hQ0) (by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos _) hQ)

lemma lcmUpto_div_dvd_cheb (m : ℕ) :
    Nat.lcmUpto (5 * m) ∣ Nat.lcmUpto (30 * m) ∧
    Nat.lcmUpto (30 * m) / Nat.lcmUpto (5 * m) ∣
      (Nat.factorial (30 * m) * Nat.factorial m) /
        (Nat.factorial (15 * m) * Nat.factorial (10 * m) * Nat.factorial (6 * m)) := by
  have hdvd : Nat.lcmUpto (5 * m) ∣ Nat.lcmUpto (30 * m) := by
    rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _)]
    intro p hp
    rw [Nat.factorization_lcmUpto (5 * m) hp, Nat.factorization_lcmUpto (30 * m) hp]
    exact Nat.log_mono_right (by omega)
  refine ⟨hdvd, ?_⟩
  have ⟨hBA, _⟩ := cheb_dvd_and_lcmUpto m
  set A := Nat.factorial (30 * m) * Nat.factorial m
  set B := Nat.factorial (15 * m) * Nat.factorial (10 * m) * Nat.factorial (6 * m)
  have hQ0 : A / B ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by positivity, Nat.le_of_dvd (by positivity) hBA⟩
  have hL0 : Nat.lcmUpto (30 * m) / Nat.lcmUpto (5 * m) ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨Nat.lcmUpto_ne_zero _, Nat.le_of_dvd (Nat.lcmUpto_pos _) hdvd⟩
  rw [← Nat.factorization_prime_le_iff_dvd hL0 hQ0]
  intro p hp
  rw [Nat.factorization_div hdvd, Nat.factorization_div hBA, Finsupp.coe_tsub, Finsupp.coe_tsub,
      Pi.sub_apply, Pi.sub_apply, Nat.factorization_lcmUpto (30 * m) hp,
      Nat.factorization_lcmUpto (5 * m) hp]
  have hlog1 : Nat.log p (30 * m) < Nat.log p (30 * m) + 1 := Nat.lt_succ_self _
  have hlog15 : Nat.log p (15 * m) < Nat.log p (30 * m) + 1 :=
    (Nat.log_mono_right (by omega)).trans_lt hlog1
  have hlog10 : Nat.log p (10 * m) < Nat.log p (30 * m) + 1 :=
    (Nat.log_mono_right (by omega)).trans_lt hlog1
  have hlog6 : Nat.log p (6 * m) < Nat.log p (30 * m) + 1 :=
    (Nat.log_mono_right (by omega)).trans_lt hlog1
  have hlogm : Nat.log p m < Nat.log p (30 * m) + 1 :=
    (Nat.log_mono_right (by omega)).trans_lt hlog1
  simp only [A, B, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply]
  rw [padicValNat_factorial_eq p (30 * m) _ hp hlog1,
      padicValNat_factorial_eq p m _ hp hlogm,
      padicValNat_factorial_eq p (15 * m) _ hp hlog15,
      padicValNat_factorial_eq p (10 * m) _ hp hlog10,
      padicValNat_factorial_eq p (6 * m) _ hp hlog6]
  have hlog5_le : Nat.log p (5 * m) ≤ Nat.log p (30 * m) := Nat.log_mono_right (by omega)
  have hsplit : Finset.Ico 1 (Nat.log p (30 * m) + 1) =
      Finset.Ico 1 (Nat.log p (5 * m) + 1) ∪ Finset.Ico (Nat.log p (5 * m) + 1) (Nat.log p (30 * m) + 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hterm_ge : ∀ j ∈ Finset.Ico (Nat.log p (5 * m) + 1) (Nat.log p (30 * m) + 1),
      15 * m / p ^ j + 10 * m / p ^ j + 6 * m / p ^ j + 1 ≤ 30 * m / p ^ j + m / p ^ j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hgt : 5 * m < p ^ j := by
      by_contra hle
      push Not at hle
      have : j ≤ Nat.log p (5 * m) := Nat.le_log_of_pow_le hp.one_lt hle
      omega
    have hle : p ^ j ≤ 30 * m := by
      by_cases hm0 : m = 0
      · subst hm0; simp at hj; omega
      · exact Nat.pow_le_of_le_log (by omega) (by omega)
    have hu1 : 1 ≤ 30 * m / p ^ j := Nat.div_pos hle (pow_pos hp.pos j)
    have hu5 : 30 * m / p ^ j ≤ 5 := by
      rw [Nat.div_le_iff_le_mul_add_pred (pow_pos hp.pos j)]
      omega
    have h2 : 15 * m / p ^ j = (30 * m / p ^ j) / 2 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 2, ← Nat.div_div_eq_div_mul]; congr 1; omega
    have h3 : 10 * m / p ^ j = (30 * m / p ^ j) / 3 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 3, ← Nat.div_div_eq_div_mul]; congr 1; omega
    have h5 : 6 * m / p ^ j = (30 * m / p ^ j) / 5 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 5, ← Nat.div_div_eq_div_mul]; congr 1; omega
    have h30 : m / p ^ j = (30 * m / p ^ j) / 30 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 30, ← Nat.div_div_eq_div_mul]; congr 1; omega
    rw [h2, h3, h5, h30]
    have h1 := f30_one_of_le_five hu1 hu5
    have h0 := (f30_bounds (30 * m / p ^ j)).1
    omega
  have hterm_nn : ∀ j ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1),
      15 * m / p ^ j + 10 * m / p ^ j + 6 * m / p ^ j ≤ 30 * m / p ^ j + m / p ^ j := by
    intro j _
    have h2 : 15 * m / p ^ j = (30 * m / p ^ j) / 2 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 2, ← Nat.div_div_eq_div_mul]; congr 1; omega
    have h3 : 10 * m / p ^ j = (30 * m / p ^ j) / 3 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 3, ← Nat.div_div_eq_div_mul]; congr 1; omega
    have h5 : 6 * m / p ^ j = (30 * m / p ^ j) / 5 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 5, ← Nat.div_div_eq_div_mul]; congr 1; omega
    have h30 : m / p ^ j = (30 * m / p ^ j) / 30 := by
      rw [Nat.div_div_eq_div_mul, mul_comm (p ^ j) 30, ← Nat.div_div_eq_div_mul]; congr 1; omega
    rw [h2, h3, h5, h30]
    exact (f30_bounds (30 * m / p ^ j)).1
  have hsum_ge : (∑ j ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1), (15 * m / p ^ j + 10 * m / p ^ j + 6 * m / p ^ j)) +
      (Nat.log p (30 * m) - Nat.log p (5 * m)) ≤
      ∑ j ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1), (30 * m / p ^ j + m / p ^ j) := by
    have hcard : Nat.log p (30 * m) - Nat.log p (5 * m) =
        ∑ _ ∈ Finset.Ico (Nat.log p (5 * m) + 1) (Nat.log p (30 * m) + 1), 1 := by
      simp [Nat.card_Ico]
    rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
        Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have hpart1 : ∑ j ∈ Finset.Ico 1 (Nat.log p (5 * m) + 1), (15 * m / p ^ j + 10 * m / p ^ j + 6 * m / p ^ j) ≤
        ∑ j ∈ Finset.Ico 1 (Nat.log p (5 * m) + 1), (30 * m / p ^ j + m / p ^ j) :=
      Finset.sum_le_sum fun j hj => hterm_nn j (Finset.Ico_subset_Ico_right (by omega) hj)
    have hpart2 : ∑ j ∈ Finset.Ico (Nat.log p (5 * m) + 1) (Nat.log p (30 * m) + 1),
          (15 * m / p ^ j + 10 * m / p ^ j + 6 * m / p ^ j) + (Nat.log p (30 * m) - Nat.log p (5 * m)) ≤
        ∑ j ∈ Finset.Ico (Nat.log p (5 * m) + 1) (Nat.log p (30 * m) + 1), (30 * m / p ^ j + m / p ^ j) := by
      conv_lhs => rw [hcard]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm_ge
    omega
  simp only [Finset.sum_add_distrib] at hsum_ge
  omega

lemma psi_sub_psi_five_le_chebLog (m : ℕ) :
    Chebyshev.psi (30 * m) - Chebyshev.psi (5 * m) ≤ chebLog m := by
  have ⟨hdvd, hdiv⟩ := lcmUpto_div_dvd_cheb m
  have ⟨hBA, _⟩ := cheb_dvd_and_lcmUpto m
  set A := Nat.factorial (30 * m) * Nat.factorial m
  set B := Nat.factorial (15 * m) * Nat.factorial (10 * m) * Nat.factorial (6 * m)
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hcheb_eq : chebLog m = log ((A / B : ℕ) : ℝ) := by
    unfold chebLog
    rw [Nat.cast_div hBA hB0, log_div (by positivity) hB0]
    simp only [A, B, Nat.cast_mul]
    rw [log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity)]
    ring
  have hL0 : (Nat.lcmUpto (5 * m) : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero _
  have hL_pos : 0 < Nat.lcmUpto (30 * m) / Nat.lcmUpto (5 * m) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) hdvd) (Nat.lcmUpto_pos _)
  rw [hcheb_eq, show (30 * (m : ℝ)) = ((30 * m : ℕ) : ℝ) by push_cast; ring,
      show (5 * (m : ℝ)) = ((5 * m : ℕ) : ℝ) by push_cast; ring,
      Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_eq_log_lcmUpto,
      ← log_div (by exact_mod_cast Nat.lcmUpto_ne_zero _) hL0, ← Nat.cast_div hdvd hL0]
  exact Real.log_le_log (by exact_mod_cast hL_pos)
    (by exact_mod_cast Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by positivity) hBA) (by positivity)) hdiv)

lemma psi_ge_cheb {x : ℝ} (hx : 30 ≤ x) :
    0.917 * x - 5 * log (x + 1) - 40 ≤ Chebyshev.psi x := by
  set m := ⌊x / 30⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_le : (30 * m : ℝ) ≤ x := by
    have := Nat.floor_le (show 0 ≤ x / 30 by linarith)
    linarith
  have hx_lt : x < 30 * ((m : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (x / 30)
    linarith
  have h1 := (chebLog_bounds m hm1).1
  have h2 := chebLog_le_psi m
  have h3 := Chebyshev.psi_mono hm_le
  have hA := chebA_bounds.1
  have hm_pos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlog : log (30 * (m : ℝ) + 1) ≤ log (x + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hmul : 27.51 * (m : ℝ) ≤ chebA * (m : ℝ) := by nlinarith
  have h27 : 0.917 * x - 27.51 ≤ 27.51 * (m : ℝ) := by linarith
  linarith

lemma psi_le_cheb_nat : ∀ n : ℕ,
    Chebyshev.psi n ≤ 1.107 * (n : ℝ) + 10 * (log ((n : ℝ) + 31)) ^ 2 + 450 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  by_cases hn180 : n < 180
  · have h1 : Chebyshev.psi n ≤ Chebyshev.psi 180 := Chebyshev.psi_mono (by exact_mod_cast hn180.le)
    have h2 : Chebyshev.psi 180 ≤ Chebyshev.theta 180 + 2 * √180 * log 180 := by
      have := Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ 180 by norm_num)
      linarith
    have h3 : Chebyshev.theta 180 ≤ log 4 * 180 :=
      Chebyshev.theta_le_log4_mul_x (by norm_num)
    have hlog4 : log 4 < 1.4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      have hlog2 : log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
      norm_num; linarith
    have hlog180 : log 180 < 5.6 := by
      have h180 : (180 : ℝ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have hlog180 : log 180 < 8 * log 2 := by
        calc log 180 < log ((2 : ℝ) ^ (8 : ℕ)) := Real.log_lt_log (by norm_num) h180
          _ = 8 * log 2 := by rw [Real.log_pow]; norm_num
      have hlog2 : log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
      linarith
    have hsqrt : √180 < 14 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h5 : 0 ≤ 1.107 * (n : ℝ) + 10 * (log ((n : ℝ) + 31)) ^ 2 := by positivity
    have h23 : Chebyshev.theta 180 ≤ 1.4 * 180 := by linarith
    have h24 : 2 * √180 * log 180 ≤ 2 * 14 * 5.6 := by nlinarith [Real.sqrt_nonneg 180]
    linarith
  · push Not at hn180
    set m := n / 30 + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    have hn_le : n ≤ 30 * m := by omega
    have h5m_lt : 5 * m < n := by omega
    have hstep1 : Chebyshev.psi n ≤ Chebyshev.psi (30 * m) :=
      Chebyshev.psi_mono (by exact_mod_cast hn_le)
    have hstep2 := psi_sub_psi_five_le_chebLog m
    have hstep3 := (chebLog_bounds m hm1).2
    have hA := chebA_bounds.2
    have hih := ih (5 * m) h5m_lt
    have hm_le_R : (30 * m : ℝ) ≤ (n : ℝ) + 30 := by exact_mod_cast (show 30 * m ≤ n + 30 by omega)
    have hlog1 : log (30 * (m : ℝ) + 1) ≤ log ((n : ℝ) + 31) :=
      Real.log_le_log (by positivity) (by linarith)
    have h5m30 : (5 * m : ℝ) + 31 ≤ ((n : ℝ) + 31) / 3 := by
      have : 3 * (5 * m + 31) ≤ n + 31 := by omega
      have hR : (3 : ℝ) * (5 * (m : ℝ) + 31) ≤ (n : ℝ) + 31 := by exact_mod_cast this
      linarith
    have hlog3_lb : 1.09 < log 3 := by
      rw [lt_log_iff_exp_lt (by norm_num)]
      have hexp_ub : exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : (exp 1) ^ (109 : ℕ) < (3 : ℝ) ^ (100 : ℕ) := by
        calc (exp 1) ^ (109 : ℕ) < (2.72 : ℝ) ^ (109 : ℕ) := by gcongr
          _ < (3 : ℝ) ^ (100 : ℕ) := by norm_num
      have hexp_pow : (exp (1.09 : ℝ)) ^ (100 : ℕ) < (3 : ℝ) ^ (100 : ℕ) := by
        rw [← Real.exp_nat_mul]
        have h109 : (100 : ℕ) * (1.09 : ℝ) = (109 : ℕ) * (1 : ℝ) := by norm_num
        rw [h109, Real.exp_nat_mul]
        exact hpow
      exact lt_of_pow_lt_pow_left₀ 100 (by norm_num) hexp_pow
    have hlog2 : log ((5 * m : ℝ) + 31) ≤ log ((n : ℝ) + 31) - 1.09 := by
      have hle : log ((5 * m : ℝ) + 31) ≤ log (((n : ℝ) + 31) / 3) :=
        Real.log_le_log (by positivity) h5m30
      rw [Real.log_div (by positivity) (by norm_num)] at hle
      linarith
    have hlog_nn : 0 ≤ log ((5 * m : ℝ) + 31) := Real.log_nonneg (by linarith)
    have hlog_n_lb : 4.85 < log ((n : ℝ) + 31) := by
      have hn210 : (2 : ℝ) ^ (7 : ℕ) < (n : ℝ) + 31 := by
        have : (180 : ℝ) ≤ n := by exact_mod_cast hn180
        linarith
      have hlog128 : 7 * log 2 < log ((n : ℝ) + 31) := by
        calc 7 * log 2 = log ((2 : ℝ) ^ (7 : ℕ)) := by rw [Real.log_pow]; norm_num
          _ < log ((n : ℝ) + 31) := Real.log_lt_log (by positivity) hn210
      have hlog2_lb : 0.693 < log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      linarith
    have hlog_sq : (log ((5 * m : ℝ) + 31)) ^ 2 ≤
        (log ((n : ℝ) + 31)) ^ 2 - 2.18 * log ((n : ℝ) + 31) + 1.2 := by
      have hsq : (log ((5 * m : ℝ) + 31)) ^ 2 ≤ (log ((n : ℝ) + 31) - 1.09) ^ 2 := by
        nlinarith
      linarith
    have hmulA : chebA * (m : ℝ) ≤ 27.655 * (m : ℝ) := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hm_30 : 33.190 * (m : ℝ) ≤ 1.1064 * ((n : ℝ) + 30) := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    push_cast at hih hstep1 hstep2 hstep3 ⊢
    linarith

lemma psi_le_cheb {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ 1.107 * x + 10 * (log (x + 31)) ^ 2 + 450 := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have h1 := psi_le_cheb_nat ⌊x⌋₊
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hlog : log ((⌊x⌋₊ : ℝ) + 31) ≤ log (x + 31) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog0 : 0 ≤ log ((⌊x⌋₊ : ℝ) + 31) := Real.log_nonneg (by linarith)
  have hsq : (log ((⌊x⌋₊ : ℝ) + 31)) ^ 2 ≤ (log (x + 31)) ^ 2 := by nlinarith
  linarith

end Erdos690Proof
end

section
open Finset
namespace A067786Sieve
private def pow2Fuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, n, base, acc =>
    if n = 0 then acc
    else if n % 2 = 1 then pow2Fuel f (n / 2) (base * base) (acc * base)
    else pow2Fuel f (n / 2) (base * base) acc

private def fastPow2 (n : Nat) : Nat := pow2Fuel 25 n 2 1

private lemma pow2Fuel_eq : ∀ f n b a, n < 2 ^ f → pow2Fuel f n b a = a * b ^ n
  | 0, n, b, a, hn => by
    have h0 : n = 0 := by omega
    subst h0; simp [pow2Fuel]
  | f + 1, n, b, a, hn => by
    unfold pow2Fuel
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : n / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [pow2Fuel_eq f (n / 2) (b * b) (a * b) hlt]
      have hn_eq : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [hn_eq]
      rw [pow_succ, pow_mul]
      ring
    · have hlt : n / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [pow2Fuel_eq f (n / 2) (b * b) a hlt]
      have hn_eq : n = 2 * (n / 2) := by omega
      conv_rhs => rw [hn_eq]
      rw [pow_mul]
      ring

private lemma fastPow2_eq {n : ℕ} (hn : n < 2 ^ 25) : fastPow2 n = 2 ^ n := by
  rw [fastPow2, pow2Fuel_eq 25 n 2 1 hn, one_mul]

/-! ## Base-B digit extraction and bit testing -/

private lemma sum_pow_lt {B : ℕ} (hB : 2 ≤ B) : ∀ (r : ℕ) (c : ℕ → ℕ),
    (∀ j < r, c j < B) → ∑ j ∈ Finset.range r, c j * B ^ j < B ^ r
  | 0, _, _ => by simp
  | r + 1, c, hc => by
    rw [Finset.sum_range_succ]
    have ih := sum_pow_lt hB r c (fun j hj => hc j (by omega))
    have hcr : c r + 1 ≤ B := hc r (by omega)
    calc (∑ j ∈ Finset.range r, c j * B ^ j) + c r * B ^ r
      _ < B ^ r + c r * B ^ r := Nat.add_lt_add_right ih _
      _ = (c r + 1) * B ^ r := by ring
      _ ≤ B * B ^ r := Nat.mul_le_mul_right _ hcr
      _ = B ^ (r + 1) := by ring

private lemma digit_extract {B : ℕ} (hB : 2 ≤ B) (r : ℕ) (c : ℕ → ℕ)
    (hc : ∀ j < r, c j < B) (j : ℕ) (hj : j < r) :
    (∑ i ∈ Finset.range r, c i * B ^ i) / B ^ j % B = c j := by
  have hsplit : ∑ i ∈ Finset.range r, c i * B ^ i =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) := by
    have hr1 : r = j + (r - j) := by omega
    have hr2 : r - j = 1 + (r - j - 1) := by omega
    conv_lhs => rw [hr1, Finset.sum_range_add, hr2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, add_zero]
    rw [← add_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have : j + (1 + i) = j + 1 + i := by omega
    rw [this, pow_add]
    ring
  rw [hsplit]
  have hlt : ∑ i ∈ Finset.range j, c i * B ^ i < B ^ j :=
    sum_pow_lt hB j c (fun i hi => hc i (by omega))
  have hBj_pos : 0 < B ^ j := pow_pos (by omega) j
  have hrew : (∑ i ∈ Finset.range j, c i * B ^ i) + c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      (c j + (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B) * B ^ j := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hBj_pos, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc j hj)]

private lemma geom_sum_base {B : ℕ} (hB : 2 ≤ B) : ∀ r : ℕ,
    (∑ j ∈ Finset.range r, (B - 1) * B ^ j) = B ^ r - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, geom_sum_base hB r]
    have h1 : 1 ≤ B ^ r := Nat.one_le_pow r B (by omega)
    have h3 : 1 ≤ B ^ (r + 1) := Nat.one_le_pow (r + 1) B (by omega)
    zify [h1, show 1 ≤ B by omega, h3]
    rw [pow_succ]; ring

private lemma geom_sum_pow2 (p : ℕ) (hp : 1 ≤ p) : ∀ r : ℕ,
    (∑ k ∈ Finset.range r, 2 ^ (k * p)) * (2 ^ p - 1) = 2 ^ (p * r) - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_pow2 p hp r]
    have h1 : 1 ≤ 2 ^ (p * r) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ 2 ^ (p * (r + 1)) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2, h3]
    rw [show p * (r + 1) = p * r + p by ring, pow_add, mul_comm r p]; ring

/-! ## Sieve bitmask specification -/

private def multMask (N p : Nat) : Nat :=
  let m := N / p
  let bp := fastPow2 p
  (fastPow2 (p * (m + 1)) - 1) / (bp - 1) - 1 - bp

private lemma multMask_eq_sum {N p : ℕ} (hp : 2 ≤ p) (hbound : p * (N / p + 1) < 2 ^ 25) :
    multMask N p = ∑ k ∈ Finset.Ico 2 (N / p + 1), 2 ^ (k * p) := by
  unfold multMask
  dsimp only
  have hp_lt : p < 2 ^ 25 := by
    have : 1 ≤ N / p + 1 := Nat.succ_pos _
    nlinarith
  rw [fastPow2_eq hbound, fastPow2_eq hp_lt]
  have hden_pos : 0 < 2 ^ p - 1 := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    omega
  have hgeom := geom_sum_pow2 p (by omega) (N / p + 1)
  have hdiv : (2 ^ (p * (N / p + 1)) - 1) / (2 ^ p - 1) =
      ∑ k ∈ Finset.range (N / p + 1), 2 ^ (k * p) := by
    rw [← hgeom, Nat.mul_div_cancel _ hden_pos]
  rw [hdiv]
  rcases Nat.eq_zero_or_pos (N / p) with h0 | hpos
  · rw [h0]; simp
  · rcases Nat.eq_or_lt_of_le hpos with h1 | h2
    · rw [← h1]; simp [Finset.sum_range_succ]
    · have hsplit : Finset.range (N / p + 1) = Finset.range 2 ∪ Finset.Ico 2 (N / p + 1) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (N / p + 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, pow_zero, one_mul]
      omega

private lemma multMask_testBit {N p n : ℕ} (hp : 2 ≤ p) (hbound : p * (N / p + 1) < 2 ^ 25) :
    (multMask N p).testBit n = true ↔ ∃ k, 2 ≤ k ∧ k ≤ N / p ∧ n = k * p := by
  rw [multMask_eq_sum hp hbound]
  let r := N / p + 1
  let c : ℕ → ℕ := fun j => if 2 ≤ j ∧ j < r then 1 else 0
  have hsum_eq : ∑ k ∈ Finset.Ico 2 r, 2 ^ (k * p) =
      ∑ j ∈ Finset.range (max r (n / p + 1)), c j * (2 ^ p) ^ j := by
    have hsub : Finset.Ico 2 r ⊆ Finset.range (max r (n / p + 1)) := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [c, hj.1, hj.2, and_self, ↓reduceIte, one_mul, ← pow_mul, mul_comm p j]
    · intro j _ hjn
      simp only [Finset.mem_Ico] at hjn
      simp only [c, hjn, ↓reduceIte, zero_mul]
  rw [hsum_eq]
  have hBp : 2 ≤ 2 ^ p := by
    have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc : ∀ j < max r (n / p + 1), c j < 2 ^ p := by
    intro j _; dsimp [c]; split_ifs <;> omega
  have hdig := digit_extract hBp (max r (n / p + 1)) c hc (n / p) (by omega)
  -- Express testBit n via chunk n / p and offset n % p
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hn_div : n = (n / p) * p + n % p := (Nat.div_add_mod' n p).symm
  have hmod_lt : n % p < p := Nat.mod_lt n (by omega)
  have hpow_split : 2 ^ n = (2 ^ p) ^ (n / p) * 2 ^ (n % p) := by
    conv_lhs => rw [hn_div]
    rw [pow_add, ← pow_mul, mul_comm p (n / p)]
  rw [hpow_split, ← Nat.div_div_eq_div_mul]
  set Q := (∑ j ∈ Finset.range (max r (n / p + 1)), c j * (2 ^ p) ^ j) / (2 ^ p) ^ (n / p)
  have hQ_mod : Q % 2 ^ p = c (n / p) := hdig
  have hQ_split : Q = (Q / 2 ^ p) * 2 ^ p + c (n / p) := by
    rw [← hQ_mod, mul_comm]; exact (Nat.div_add_mod Q (2 ^ p)).symm
  have hdiv2 : Q / 2 ^ (n % p) = (Q / 2 ^ p) * 2 ^ (p - n % p) + c (n / p) / 2 ^ (n % p) := by
    conv_lhs => rw [hQ_split]
    have h2p : 2 ^ p = 2 ^ (p - n % p) * 2 ^ (n % p) := by
      rw [← pow_add]; congr 1; omega
    have hrew : (Q / 2 ^ p) * 2 ^ p + c (n / p) =
        2 ^ (n % p) * ((Q / 2 ^ p) * 2 ^ (p - n % p)) + c (n / p) := by
      rw [h2p]; ring
    rw [hrew, Nat.mul_add_div (pow_pos (by omega) _)]
  rw [hdiv2]
  have h2even : 2 ∣ 2 ^ (p - n % p) := dvd_pow_self 2 (by omega)
  have hmod2 : ((Q / 2 ^ p) * 2 ^ (p - n % p) + c (n / p) / 2 ^ (n % p)) % 2 =
      (c (n / p) / 2 ^ (n % p)) % 2 := by
    obtain ⟨t, ht⟩ := h2even
    rw [ht, show (Q / 2 ^ p) * (2 * t) = 2 * ((Q / 2 ^ p) * t) by ring, Nat.mul_add_mod]
  rw [hmod2]
  simp only [decide_eq_true_eq]
  constructor
  · intro h1
    by_cases hrem : n % p = 0
    · rw [hrem, pow_zero, Nat.div_one] at h1
      dsimp [c] at h1
      split_ifs at h1 with hc_cond
      · exact ⟨n / p, hc_cond.1, by omega, by omega⟩
    · have hge2 : 2 ≤ 2 ^ (n % p) := by
        have : 2 ^ 1 ≤ 2 ^ (n % p) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hcle : c (n / p) ≤ 1 := by dsimp [c]; split_ifs <;> omega
      have hdz : c (n / p) / 2 ^ (n % p) = 0 := Nat.div_eq_of_lt (by omega)
      omega
  · rintro ⟨k, hk2, hkle, rfl⟩
    have hdiv_k : k * p / p = k := Nat.mul_div_cancel k (by omega)
    have hmod_k : k * p % p = 0 := Nat.mul_mod_left k p
    rw [hdiv_k, hmod_k, pow_zero, Nat.div_one]
    dsimp [c]
    have : 2 ≤ k ∧ k < r := ⟨hk2, by omega⟩
    simp [this]

private def buildCompMask (N : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => buildCompMask N ps (acc ||| multMask N p)

private lemma buildCompMask_testBit (N : ℕ) : ∀ (ps : List ℕ) (acc n : ℕ),
    (buildCompMask N ps acc).testBit n =
      (acc.testBit n || ps.any (fun p => (multMask N p).testBit n))
  | [], acc, n => by simp [buildCompMask]
  | p :: ps, acc, n => by
    simp only [buildCompMask, buildCompMask_testBit, Nat.testBit_or, List.any_cons, Bool.or_assoc]

private def primeMaskWith (N : Nat) (ps : List Nat) : Nat :=
  let full := fastPow2 (N + 1) - 4
  let comp := buildCompMask N ps 0
  full &&& (full ^^^ comp)

private lemma full_testBit {N n : ℕ} (hN : 2 ≤ N) (hN25 : N + 1 < 2 ^ 25) :
    (fastPow2 (N + 1) - 4).testBit n = decide (2 ≤ n ∧ n ≤ N) := by
  rw [fastPow2_eq hN25]
  have hsum : 2 ^ (N + 1) - 4 = ∑ j ∈ Finset.range (max (N + 1) (n + 1)),
      (if 2 ≤ j ∧ j ≤ N then 1 else 0) * 2 ^ j := by
    have hsub : Finset.Ico 2 (N + 1) ⊆ Finset.range (max (N + 1) (n + 1)) := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    have h1 : ∑ j ∈ Finset.range (max (N + 1) (n + 1)),
        (if 2 ≤ j ∧ j ≤ N then 1 else 0) * 2 ^ j =
        ∑ j ∈ Finset.Ico 2 (N + 1), 2 ^ j := by
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro j hj
        simp only [Finset.mem_Ico] at hj
        have : 2 ≤ j ∧ j ≤ N := by omega
        simp [this]
      · intro j _ hjn
        simp only [Finset.mem_Ico] at hjn
        have : ¬ (2 ≤ j ∧ j ≤ N) := by omega
        simp [this]
    rw [h1]
    have hgeom := geom_sum_base (B := 2) (by omega) (N + 1)
    simp only [Nat.reduceSub, one_mul] at hgeom
    have hsplit : Finset.range (N + 1) = Finset.range 2 ∪ Finset.Ico 2 (N + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (N + 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj] at hgeom
    simp [Finset.sum_range_succ] at hgeom
    omega
  rw [hsum, Nat.testBit_eq_decide_div_mod_eq]
  have hdig := digit_extract (B := 2) (by omega) (max (N + 1) (n + 1))
    (fun j => if 2 ≤ j ∧ j ≤ N then 1 else 0)
    (fun j _ => by split_ifs <;> omega) n (by omega)
  rw [hdig]
  split_ifs with h <;> simp [h]

private lemma primeMaskWith_testBit {N : ℕ} {ps : List ℕ}
    (hN : 2 ≤ N) (hN25 : N + 1 < 2 ^ 25)
    (hps_ge : ∀ p ∈ ps, 2 ≤ p ∧ p * (N / p + 1) < 2 ^ 25)
    (hps_cover : ∀ q : ℕ, q.Prime → q * q ≤ N → q ∈ ps)
    {n : ℕ} (hn : n ≤ N) :
    (primeMaskWith N ps).testBit n = true ↔ n.Prime := by
  unfold primeMaskWith
  rw [Nat.testBit_and, Nat.testBit_xor, full_testBit hN hN25, buildCompMask_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hn2 : 2 ≤ n
  · have hdec : decide (2 ≤ n ∧ n ≤ N) = true := decide_eq_true ⟨hn2, hn⟩
    rw [hdec]
    simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true', List.any_eq_false]
    constructor
    · intro hno
      by_contra hnp
      have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_sq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hmf_mem : n.minFac ∈ ps := hps_cover n.minFac hmf_p (hmf_sq.trans hn)
      have hmf_ge2 : 2 ≤ n.minFac := hmf_p.two_le
      have hmf_bnd := (hps_ge n.minFac hmf_mem).2
      have htb : (multMask N n.minFac).testBit n = true :=
        (multMask_testBit (n := n) hmf_ge2 hmf_bnd).mpr ⟨n / n.minFac, ?_, ?_, ?_⟩
      · have := hno n.minFac hmf_mem
        rw [htb] at this; exact this rfl
      · have : n.minFac * 2 ≤ n.minFac * n.minFac := Nat.mul_le_mul_left _ hmf_ge2
        have : n.minFac * 2 ≤ n := this.trans hmf_sq
        exact (Nat.le_div_iff_mul_le hmf_p.pos).mpr (by linarith)
      · exact Nat.div_le_div_right hn
      · exact (Nat.div_mul_cancel hmf_dvd).symm
    · intro hp q hq
      have hq_info := hps_ge q hq
      intro htb
      obtain ⟨k, hk2, _, hnk⟩ := (multMask_testBit hq_info.1 hq_info.2).mp htb
      have hqdvd : q ∣ n := ⟨k, by linarith⟩
      rcases hp.eq_one_or_self_of_dvd q hqdvd with h1 | hself
      · omega
      · nlinarith
  · have hdec : decide (2 ≤ n ∧ n ≤ N) = false := decide_eq_false (by omega)
    rw [hdec]
    simp only [Bool.false_and, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega

/-! ## SWAR popcount specification -/

private def swarStep (allOnes : Nat) (k : Nat) (x : Nat) : Nat :=
  let w := fastPow2 k
  let mask := allOnes / (fastPow2 w + 1)
  (x &&& mask) + ((x >>> w) &&& mask)

private def swarLoop (allOnes : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, k, x => swarLoop allOnes fuel (k + 1) (swarStep allOnes k x)

private def swarPopcount (d : Nat) (x : Nat) : Nat :=
  let allOnes := fastPow2 (fastPow2 d) - 1
  swarLoop allOnes d 0 x

private def bitCount (x lo len : ℕ) : ℕ :=
  #{i ∈ Finset.Ico lo (lo + len) | x.testBit i = true}

private lemma bitCount_le (x lo len : ℕ) : bitCount x lo len ≤ len := by
  calc bitCount x lo len ≤ (Finset.Ico lo (lo + len)).card := Finset.card_filter_le _ _
    _ = len := by rw [Nat.card_Ico]; omega

private lemma bitCount_add (x lo a b : ℕ) :
    bitCount x lo (a + b) = bitCount x lo a + bitCount x (lo + a) b := by
  unfold bitCount
  have hsplit : Finset.Ico lo (lo + (a + b)) = Finset.Ico lo (lo + a) ∪ Finset.Ico (lo + a) (lo + a + b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico lo (lo + a)) (Finset.Ico (lo + a) (lo + a + b)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]

private lemma swarMask_eq {d k : ℕ} (hk : k < d) (_hd : 2 ^ d < 2 ^ 25) :
    (2 ^ (2 ^ d) - 1) / (2 ^ (2 ^ k) + 1) =
      ∑ j ∈ Finset.range (2 ^ (d - k - 1)), (2 ^ (2 ^ k) - 1) * (2 ^ (2 ^ (k + 1))) ^ j := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have hB : 2 ≤ 2 ^ (2 * w) := by
    have hw1 : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
    have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hgeom := geom_sum_base hB m
  have hpow_m : (2 ^ (2 * w)) ^ m = 2 ^ (2 ^ d) := by
    rw [← pow_mul, hdim]
  rw [hpow_m] at hgeom
  have hmul : (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 * w)) ^ j) * (2 ^ w + 1) =
      2 ^ (2 ^ d) - 1 := by
    rw [Finset.sum_mul, ← hgeom]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2]
    rw [show 2 * w = w + w by ring, pow_add]; ring
  have hden_pos : 0 < 2 ^ w + 1 := by positivity
  rw [h2w, ← hmul, Nat.mul_div_cancel _ hden_pos]

private lemma land_swarMask_eq {d k x : ℕ} (hk : k < d) (hd : 2 ^ d < 2 ^ 25) (hx : x < 2 ^ (2 ^ d)) :
    x &&& ((2 ^ (2 ^ d) - 1) / (2 ^ (2 ^ k) + 1)) =
      ∑ j ∈ Finset.range (2 ^ (d - k - 1)),
        ((x / 2 ^ (2 * j * 2 ^ k)) % 2 ^ (2 ^ k)) * (2 ^ (2 ^ (k + 1))) ^ j := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have hw_pos : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hmask := swarMask_eq hk hd
  -- Prove equality by extensionality on testBit!
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hmask]
  by_cases hi : i < 2 ^ d
  · set q := i / (2 * w)
    set r := i % (2 * w)
    have hq_lt : q < m := by
      have : i < m * (2 * w) := by linarith
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
    have hr_lt : r < 2 * w := Nat.mod_lt i (by omega)
    have hi_eq : i = q * (2 * w) + r := (Nat.div_add_mod' i (2 * w)).symm
    have hB : 2 ≤ 2 ^ (2 * w) := by
      have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    -- Helper: testBit i of ∑ j < m, f j * (2^(2w))^j = (f q).testBit r!
    have hsum_tb : ∀ (f : ℕ → ℕ), (∀ j < m, f j < 2 ^ (2 * w)) →
        (∑ j ∈ Finset.range m, f j * (2 ^ (2 * w)) ^ j).testBit i = (f q).testBit r := by
      intro f hf
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow_i : 2 ^ i = (2 ^ (2 * w)) ^ q * 2 ^ r := by
        conv_lhs => rw [hi_eq]
        rw [pow_add, ← pow_mul, mul_comm (2 * w) q]
      rw [hpow_i, ← Nat.div_div_eq_div_mul]
      set Q := (∑ j ∈ Finset.range m, f j * (2 ^ (2 * w)) ^ j) / (2 ^ (2 * w)) ^ q
      have hQ_mod : Q % 2 ^ (2 * w) = f q := digit_extract hB m f hf q hq_lt
      have hQ_split : Q = (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) + f q := by
        rw [← hQ_mod, mul_comm]; exact (Nat.div_add_mod Q (2 ^ (2 * w))).symm
      have hdiv2 : Q / 2 ^ r = (Q / 2 ^ (2 * w)) * 2 ^ (2 * w - r) + f q / 2 ^ r := by
        conv_lhs => rw [hQ_split]
        have h2p : 2 ^ (2 * w) = 2 ^ (2 * w - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
        have hrew : (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) + f q =
            2 ^ r * ((Q / 2 ^ (2 * w)) * 2 ^ (2 * w - r)) + f q := by rw [h2p]; ring
        rw [hrew, Nat.mul_add_div (pow_pos (by omega) _)]
      rw [hdiv2]
      obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (2 * w - r) := dvd_pow_self 2 (by omega)
      rw [ht, show (Q / 2 ^ (2 * w)) * (2 * t) = 2 * ((Q / 2 ^ (2 * w)) * t) by ring, Nat.mul_add_mod]
    have hlt_pow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [h2w]
    rw [hsum_tb (fun _ => 2 ^ w - 1) (fun _ _ => by omega)]
    rw [hsum_tb (fun j => (x / 2 ^ (2 * j * w)) % 2 ^ w) (fun j _ => (Nat.mod_lt _ (pow_pos (by omega) _)).trans hlt_pow)]
    -- Now compare LHS: x.testBit i && (2^w - 1).testBit r  vs  RHS: ((x / 2^(2*q*w)) % 2^w).testBit r
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hrw : r < w
    · simp only [hrw, decide_true, Bool.and_true, Nat.testBit_mod_two_pow, Bool.true_and,
                 Nat.testBit_div_two_pow]
      congr 1; rw [hi_eq]; ring
    · simp only [hrw, decide_false, Bool.and_false, Nat.testBit_mod_two_pow, Bool.false_and]
  · -- i >= 2^d: both sides are < 2^(2^d), so testBit i = false!
    have hge : 2 ^ d ≤ i := by omega
    have hlhs_lt : x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j) < 2 ^ (2 ^ d) := by
      have : x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j) ≤ x :=
        Nat.and_le_left
      omega
    have hlt_pow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hrhs_lt : ∑ j ∈ Finset.range m,
        ((x / 2 ^ (2 * j * w)) % 2 ^ w) * (2 ^ (2 ^ (k + 1))) ^ j < 2 ^ (2 ^ d) := by
      rw [h2w]
      have hB : 2 ≤ 2 ^ (2 * w) := by
        have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hs := sum_pow_lt hB m (fun j => (x / 2 ^ (2 * j * w)) % 2 ^ w)
        (fun j _ => (Nat.mod_lt _ (pow_pos (by omega) _)).trans hlt_pow)
      rwa [← pow_mul, hdim] at hs
    rw [← Nat.testBit_and]
    have h1 : (x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j)).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlhs_lt (Nat.pow_le_pow_right (by omega) hge))
    have h2 : (∑ j ∈ Finset.range m, ((x / 2 ^ (2 * j * w)) % 2 ^ w) * (2 ^ (2 ^ (k + 1))) ^ j).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hrhs_lt (Nat.pow_le_pow_right (by omega) hge))
    rw [h1, h2]



private lemma swarStep_spec {d k orig cur : ℕ} (hk : k < d) (hd : 2 ^ d < 2 ^ 25)
    (hcur_lt : cur < 2 ^ (2 ^ d))
    (hinv : ∀ j < 2 ^ (d - k), (cur / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) = bitCount orig (j * 2 ^ k) (2 ^ k)) :
    let nxt := swarStep (2 ^ (2 ^ d) - 1) k cur
    nxt < 2 ^ (2 ^ d) ∧
    ∀ j < 2 ^ (d - (k + 1)),
      (nxt / 2 ^ (j * 2 ^ (k + 1))) % 2 ^ (2 ^ (k + 1)) = bitCount orig (j * 2 ^ (k + 1)) (2 ^ (k + 1)) := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have hk25 : k < 2 ^ 25 := lt_of_lt_of_le (Nat.lt_two_pow_self) (by
    have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk.le
    omega)
  have hw25 : w < 2 ^ 25 := by
    have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk.le
    omega
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hB : 2 ≤ 2 ^ (2 * w) := by
    have : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
    have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hshr_lt : cur >>> w < 2 ^ (2 ^ d) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hcur_lt
  have hstep_eq : swarStep (2 ^ (2 ^ d) - 1) k cur =
      ∑ j ∈ Finset.range m,
        (bitCount orig (j * (2 * w)) (2 * w)) * (2 ^ (2 * w)) ^ j := by
    unfold swarStep
    dsimp only
    rw [fastPow2_eq hk25, fastPow2_eq hw25]
    rw [land_swarMask_eq hk hd hcur_lt, land_swarMask_eq hk hd hshr_lt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : 2 * j < 2 ^ (d - k) := by
      have : 2 ^ (d - k) = 2 * m := by dsimp [m]; rw [← pow_succ']; congr 1; omega
      omega
    have hj2 : 2 * j + 1 < 2 ^ (d - k) := by
      have : 2 ^ (d - k) = 2 * m := by dsimp [m]; rw [← pow_succ']; congr 1; omega
      omega
    have ha := hinv (2 * j) hj1
    have hb := hinv (2 * j + 1) hj2
    have hshr_div : (cur >>> w) / 2 ^ (2 * j * w) = cur / 2 ^ ((2 * j + 1) * w) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    rw [hshr_div, ha, hb, ← add_mul, h2w]
    congr 1
    have hlo : j * (2 * w) = 2 * j * w := by ring
    have hlo2 : 2 * j * w + w = (2 * j + 1) * w := by ring
    rw [hlo, show 2 * w = w + w by ring, bitCount_add, hlo2]
  have hlt_coeff : ∀ j < m, bitCount orig (j * (2 * w)) (2 * w) < 2 ^ (2 * w) := by
    intro j _
    calc bitCount orig (j * (2 * w)) (2 * w) ≤ 2 * w := bitCount_le _ _ _
      _ < 2 ^ (2 * w) := Nat.lt_two_pow_self
  dsimp only
  rw [hstep_eq]
  constructor
  · have hs := sum_pow_lt hB m (fun j => bitCount orig (j * (2 * w)) (2 * w)) hlt_coeff
    rwa [← pow_mul, hdim] at hs
  · intro j hj
    have hjm : j < m := by
      dsimp [m]; convert hj using 2; omega
    have hpow_j : 2 ^ (j * (2 * w)) = (2 ^ (2 * w)) ^ j := by
      rw [← pow_mul, mul_comm (2 * w) j]
    rw [h2w, hpow_j]
    exact digit_extract hB m (fun i => bitCount orig (i * (2 * w)) (2 * w)) hlt_coeff j hjm

private lemma swarLoop_spec (d : ℕ) (hd : 2 ^ d < 2 ^ 25) (orig : ℕ) :
    ∀ fuel k cur, fuel + k = d →
    cur < 2 ^ (2 ^ d) →
    (∀ j < 2 ^ (d - k), (cur / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) = bitCount orig (j * 2 ^ k) (2 ^ k)) →
    swarLoop (2 ^ (2 ^ d) - 1) fuel k cur = bitCount orig 0 (2 ^ d)
  | 0, k, cur, hkd, hcur_lt, hinv => by
    have hk : k = d := by omega
    subst hk
    simp only [swarLoop]
    have h0 := hinv 0 (by simp)
    simp only [zero_mul, pow_zero, Nat.div_one] at h0
    rwa [Nat.mod_eq_of_lt hcur_lt] at h0
  | fuel + 1, k, cur, hkd, hcur_lt, hinv => by
    simp only [swarLoop]
    have hk : k < d := by omega
    obtain ⟨hnxt_lt, hnxt_inv⟩ := swarStep_spec hk hd hcur_lt hinv
    exact swarLoop_spec d hd orig fuel (k + 1) _ (by omega) hnxt_lt hnxt_inv

private lemma swarPopcount_eq {d x : ℕ} (hd : 2 ^ d < 2 ^ 25) (hx : x < 2 ^ (2 ^ d)) :
    swarPopcount d x = bitCount x 0 (2 ^ d) := by
  unfold swarPopcount
  have hd25 : d < 2 ^ 25 := lt_of_lt_of_le Nat.lt_two_pow_self hd.le
  rw [fastPow2_eq hd25, fastPow2_eq hd]
  apply swarLoop_spec d hd x d 0 x (by omega) hx
  intro j _
  have hIco : Finset.Ico j (j + 1) = {j} := by
    ext a; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  simp only [pow_zero, mul_one, pow_one, bitCount, hIco]
  by_cases htb : x.testBit j = true
  · have hmod : (x / 2 ^ j) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb; exact htb
    rw [hmod, Finset.filter_singleton, if_pos htb, Finset.card_singleton]
  · have hmod : (x / 2 ^ j) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
      omega
    rw [hmod, Finset.filter_singleton, if_neg htb, Finset.card_empty]

private lemma piFastD_eq_primeCounting {d N B : ℕ} {ps : List ℕ}
    (hd : 2 ^ d < 2 ^ 25) (hN : 2 ≤ N) (hN25 : N + 1 < 2 ^ 25)
    (hBN : B ≤ N) (hB_pow : B + 1 ≤ 2 ^ d)
    (hps_ge : ∀ p ∈ ps, 2 ≤ p ∧ p * (N / p + 1) < 2 ^ 25)
    (hps_cover : ∀ q : ℕ, q.Prime → q * q ≤ N → q ∈ ps) :
    swarPopcount d ((primeMaskWith N ps) &&& (fastPow2 (B + 1) - 1)) = Nat.primeCounting B := by
  have hB25 : B + 1 < 2 ^ 25 := by omega
  rw [fastPow2_eq hB25]
  set s := primeMaskWith N ps &&& (2 ^ (B + 1) - 1)
  have hs_lt : s < 2 ^ (2 ^ d) := by
    have h1 : s ≤ 2 ^ (B + 1) - 1 := Nat.and_le_right
    have h2 : 2 ^ (B + 1) ≤ 2 ^ (2 ^ d) := Nat.pow_le_pow_right (by omega) hB_pow
    have h3 : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  rw [swarPopcount_eq hd hs_lt, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
  unfold bitCount
  rw [zero_add]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, zero_le, true_and]
  dsimp [s]
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, htb, hilt⟩
    exact ⟨hilt, (primeMaskWith_testBit hN hN25 hps_ge hps_cover (by omega)).mp htb⟩
  · rintro ⟨hilt, hp⟩
    exact ⟨by omega, (primeMaskWith_testBit hN hN25 hps_ge hps_cover (by omega)).mpr hp, hilt⟩
private def primes1021 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
private def isComp31 (q : ℕ) : Bool :=
  decide (q < 2) ||
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).any (fun p => decide (p < q) && decide (q % p = 0))

private lemma not_prime_of_isComp31 {q : ℕ} (h : isComp31 q = true) : ¬ q.Prime := by
  intro hp
  unfold isComp31 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with hlt | ⟨p, hpmem, hlt, hmod⟩
  · have := hp.two_le; omega
  · have hp2 : 2 ≤ p := by
      have h : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), 2 ≤ x := by decide
      exact h p hpmem
    have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega

private def checkCovSweep : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, q, [] => isComp31 q && checkCovSweep fuel (q + 1) []
  | fuel + 1, q, p :: ps =>
    if q == p then checkCovSweep fuel (q + 1) ps
    else isComp31 q && checkCovSweep fuel (q + 1) (p :: ps)

private lemma checkCovSweep_sound : ∀ (fuel q : ℕ) (ps : List ℕ),
    checkCovSweep fuel q ps = true →
    ∀ x, q ≤ x → x < q + fuel → x.Prime → x ∈ ps
  | 0, _, _, _, x, h1, h2, _ => by omega
  | fuel + 1, q, [], hchk, x, h1, h2, hxp => by
    unfold checkCovSweep at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hxq : x = q
    · subst hxq; exact absurd hxp (not_prime_of_isComp31 hchk.1)
    · exact checkCovSweep_sound fuel (q + 1) [] hchk.2 x (by omega) (by omega) hxp
  | fuel + 1, q, p :: ps, hchk, x, h1, h2, hxp => by
    unfold checkCovSweep at hchk
    by_cases hqp : (q == p) = true
    · rw [if_pos hqp] at hchk
      have heq : q = p := beq_iff_eq.mp hqp
      by_cases hxq : x = q
      · subst hxq; rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (checkCovSweep_sound fuel (q + 1) ps hchk x (by omega) (by omega) hxp)
    · rw [if_neg hqp] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hxq : x = q
      · subst hxq; exact absurd hxp (not_prime_of_isComp31 hchk.1)
      · exact checkCovSweep_sound fuel (q + 1) (p :: ps) hchk.2 x (by omega) (by omega) hxp

set_option maxRecDepth 8192 in
private lemma primes1021_ge : ∀ p ∈ primes1021, 2 ≤ p ∧ p * (1000000 / p + 1) < 2 ^ 25 := by decide

set_option maxRecDepth 8192 in
private lemma primes1021_cov : ∀ q < 1022, q.Prime → q ∈ primes1021 := by
  have h : checkCovSweep 1022 0 primes1021 = true := by decide
  intro q hq hp
  exact checkCovSweep_sound 1022 0 primes1021 h q (Nat.zero_le _) (by omega) hp

private lemma pm1M_piFastD {d B : ℕ} (hd : 2 ^ d < 2 ^ 25) (hBN : B ≤ 1000000) (hBd : B + 1 ≤ 2 ^ d) :
    swarPopcount d ((primeMaskWith 1000000 primes1021) &&& (fastPow2 (B + 1) - 1)) =
      Nat.primeCounting B := by
  have hcov : ∀ q : ℕ, q.Prime → q * q ≤ 1000000 → q ∈ primes1021 := fun q hqp hqsq =>
    primes1021_cov q (by nlinarith) hqp
  exact piFastD_eq_primeCounting hd (by omega) (by norm_num) hBN hBd primes1021_ge hcov


def count (B : ℕ) : ℕ :=
  swarPopcount 20 (primeMaskWith 1000000 primes1021 &&& (fastPow2 (B + 1) - 1))

theorem count_eq {B : ℕ} (hB : B ≤ 1000000) : count B = Nat.primeCounting B :=
  pm1M_piFastD (d := 20) (by norm_num) hB (by omega)

end A067786Sieve
end

section
open OMA.S_oeis_a294508
open Real

namespace A294508

theorem rowMin_le_first {n : ℕ} (hn : 1 ≤ n) : rowMin n ≤ (Nat.primeCounting n : WithTop ℤ) := by
  have h : rowMin n ≤ (f n 1 : WithTop ℤ) :=
    Finset.min_le (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨by decide, hn⟩, rfl⟩)
  have h1 : Nat.primeCounting 1 = 0 := by decide
  simpa [f, h1] using h

theorem row_one (M : ℕ) : rowMin 1 ≤ (f 1 M : WithTop ℤ) := by
  have h : Nat.primeCounting 1 = 0 := by decide
  calc
    rowMin 1 ≤ (Nat.primeCounting 1 : WithTop ℤ) := rowMin_le_first (by decide)
    _ ≤ (f 1 M : WithTop ℤ) := by simp [f, h]

theorem row_two (M : ℕ) (hM : 2 < M) : rowMin 2 ≤ (f 2 M : WithTop ℤ) := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have hcount : Nat.primeCounting M < Nat.primeCounting (2 * M) := by
    change Nat.count Nat.Prime (M + 1) < Nat.count Nat.Prime (2 * M + 1)
    exact lt_of_le_of_lt (Nat.count_monotone Nat.Prime (by omega : M + 1 ≤ p))
      (lt_of_lt_of_le ((Nat.count_lt_count_succ_iff).mpr hp)
        (Nat.count_monotone Nat.Prime (by omega : p + 1 ≤ 2 * M + 1)))
  have h2 : Nat.primeCounting 2 = 1 := by decide
  apply (rowMin_le_first (n := 2) (by decide)).trans
  rw [show (Nat.primeCounting 2 : WithTop ℤ) = ((Nat.primeCounting 2 : ℤ) : WithTop ℤ) by simp]
  apply WithTop.coe_le_coe.mpr
  simp only [f, h2, Nat.cast_one, one_mul]
  omega

theorem excluded_pair : f 5 7 = -1 ∧ rowMin 5 = (0 : WithTop ℤ) := by decide

theorem lower_tail {n : ℕ} (hn : 1000000 ≤ n) :
    0.916 * (n : ℝ) ≤ (Nat.primeCounting n : ℝ) * log n := by
  have hreal : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hlogK : log 1000000 < 17 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    calc (1000000 : ℝ) < (2.71828 : ℝ) ^ (17 : ℕ) := by norm_num
      _ < (exp 1) ^ (17 : ℕ) := by gcongr; exact lt_trans (by norm_num) Real.exp_one_gt_d9
      _ = exp 17 := by rw [← Real.exp_nat_mul]; norm_num
  have htangent := Real.log_le_sub_one_of_pos (div_pos hpos (by norm_num : (0 : ℝ) < 1000000))
  rw [Real.log_div hpos.ne' (by norm_num)] at htangent
  have hpsi := Erdos690Proof.psi_ge_cheb (x := (n : ℝ)) (by linarith)
  have hcount := Chebyshev.psi_le_primeCounting_mul_log n
  linarith

theorem theta_upper_tail {t : ℝ} (ht : 1000000 ≤ t) : Chebyshev.theta t ≤ 1.11 * t := by
  have hx : 0 < t + 31 := by linarith
  have hlogK : log 1000000 < 14 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    calc (1000000 : ℝ) < (2.7 : ℝ) ^ (14 : ℕ) := by norm_num
      _ < (exp 1) ^ (14 : ℕ) := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = exp 14 := by rw [← Real.exp_nat_mul]; norm_num
  let q := √((t + 31) / 1000000)
  have hq : 1 ≤ q := by
    dsimp [q]
    exact Real.one_le_sqrt.mpr (by linarith)
  have hsq : q ^ 2 = (t + 31) / 1000000 := Real.sq_sqrt (by positivity)
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < q)
  dsimp [q] at hlog
  rw [Real.log_sqrt (by positivity), Real.log_div hx.ne' (by norm_num)] at hlog
  have hnonneg : 0 ≤ log (t + 31) := Real.log_nonneg (by linarith)
  have hbound : log (t + 31) ≤ 14 * q := by dsimp [q] at *; linarith
  have hsqbound := sq_le_sq' (by linarith : -(14 * q) ≤ log (t + 31)) hbound
  have hu := Erdos690Proof.psi_le_cheb (x := t) (by linarith)
  have htheta := Chebyshev.theta_le_psi t
  nlinarith


open MeasureTheory

/-- A single finite endpoint suffices to extend the upper prime-counting estimate to infinity. -/
theorem upper_tail_of_anchor {K n : ℕ} (hK : 1000000 ≤ K) (hn : K ≤ n)
    (anchor : (Nat.primeCounting K : ℝ) * log K - Chebyshev.theta K ≤ 0.09 * K) :
    (Nat.primeCounting n : ℝ) * log n ≤ 1.20 * n := by
  have hK' : (1000000 : ℝ) ≤ K := by exact_mod_cast hK
  have hn' : (K : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (13.5 : ℝ) ≤ log K := by
    have h27 : exp 27 ≤ ((K : ℝ) ^ 2) := by
      calc exp 27 = (exp 1) ^ (27 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.72 : ℝ) ^ (27 : ℕ) := by gcongr; linarith [Real.exp_one_lt_d9]
        _ ≤ (1000000 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := by gcongr
    have h27' := (Real.le_log_iff_exp_le (sq_pos_of_pos (by linarith : (0 : ℝ) < K))).mpr h27
    rw [Real.log_pow] at h27'
    norm_num at h27'
    linarith
  have hlogn := Real.log_le_log (by linarith : (0 : ℝ) < K) hn'
  let integrand := fun t : ℝ ↦ Chebyshev.theta t / (t * log t ^ 2)
  let slope := fun t : ℝ ↦ 0.09 * (log t - 1) / log t ^ 2
  have hint {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable integrand volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (Set.Icc_subset_Icc_left ha)
  have hslope : IntervalIntegrable slope volume (K : ℝ) n := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hn'] at ht
    have hpos : 0 < t := by linarith [ht.1]
    have hlogt : 0 < log t := Real.log_pos (by linarith [ht.1])
    dsimp [slope]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hmono : (∫ t in (K : ℝ)..n, integrand t) ≤ ∫ t in (K : ℝ)..n, slope t := by
    apply intervalIntegral.integral_mono_on hn' (hint (by linarith) hn') hslope
    intro t ht
    have htK := ht.1
    have htpos : 0 < t := by linarith
    have hlogt := Real.log_le_log (by linarith : (0 : ℝ) < K) htK
    have hsq : 0 < log t ^ 2 := sq_pos_of_pos (by linarith)
    dsimp [integrand, slope]
    rw [← div_div, div_le_div_iff_of_pos_right hsq]
    calc Chebyshev.theta t / t ≤ 1.11 := (div_le_iff₀ htpos).mpr (theta_upper_tail (by linarith))
      _ ≤ _ := by linarith
  have hFTC : (∫ t in (K : ℝ)..n, slope t) =
      0.09 * (n : ℝ) / log n - 0.09 * (K : ℝ) / log K := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ 0.09 * t / log t) _ hslope
    intro t ht
    rw [Set.uIcc_of_le hn'] at ht
    have htpos : 0 < t := by linarith [ht.1]
    have hlogt : 0 < log t := Real.log_pos (by linarith [ht.1])
    refine (((hasDerivAt_id t).const_mul (0.09 : ℝ)).fun_div
      (Real.hasDerivAt_log htpos.ne') hlogt.ne').congr_deriv ?_
    dsimp [slope]
    field_simp
  have hcut := intervalIntegral.integral_add_adjacent_intervals
    (hint (a := 2) (b := K) le_rfl (by linarith)) (hint (by linarith) hn')
  have hpi (m : ℕ) (hm : (2 : ℝ) ≤ m) :
      (Nat.primeCounting m : ℝ) = Chebyshev.theta m / log m + ∫ t in 2..(m : ℝ), integrand t := by
    simpa [integrand] using Chebyshev.primeCounting_eq_theta_div_log_add_integral hm
  have hbase : (Nat.primeCounting K : ℝ) - Chebyshev.theta K / log K ≤ 0.09 * K / log K := by
    rwa [sub_div' (by linarith : log K ≠ 0), div_le_div_iff_of_pos_right (by linarith)]
  have htheta : Chebyshev.theta n / log n ≤ 1.11 * n / log n := by
    apply div_le_div_of_nonneg_right (theta_upper_tail (by linarith)) (by linarith)
  apply (le_div_iff₀ (by linarith : 0 < log n)).mp
  have hcoeff : 1.11 * (n : ℝ) / log n + 0.09 * n / log n = 1.20 * n / log n := by ring
  linarith [hpi K (by linarith), hpi n (by linarith)]

/-- Evaluate the endpoint with the proved A067786 sieve. -/
theorem primeCount_million : Nat.primeCounting 1000000 = 78498 := by
  rw [← A067786Sieve.count_eq (B := 1000000) (by decide)]
  decide +kernel

end A294508
end

section
open OMA.S_oeis_a294508 Real Finset
namespace A294508

def logIndex (n : ℕ) := (n ^ 128).log2
def logLow (n : ℕ) := 693147 * logIndex n
def logHigh (n : ℕ) := 693148 * (logIndex n + 1)

theorem log_enclosure {n : ℕ} (hn : 0 < n) :
    (logLow n : ℝ) ≤ 128000000 * log n ∧ 128000000 * log n ≤ (logHigh n : ℝ) := by
  have h1 : (2 : ℝ) ^ logIndex n ≤ (n : ℝ) ^ 128 := by
    exact_mod_cast Nat.log2_self_le (n := n ^ 128) (by positivity)
  have h2 : (n : ℝ) ^ 128 ≤ (2 : ℝ) ^ (logIndex n + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := n ^ 128)).le
  have h3 := Real.log_le_log (by positivity) h1
  have h4 := Real.log_le_log (by positivity) h2
  simp only [Real.log_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h3 h4
  have hlo : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hhi : log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  unfold logLow logHigh
  push_cast
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) (logIndex n))]
  · linarith [mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ (logIndex n : ℝ) + 1 by positivity)]

abbrev pc := A067786Sieve.count

/-- Each closed interval is certified by its endpoints and the monotonicity of π and log. -/
def cell (lower upper a b : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ 1000000 ∧
  lower * b * 128000000 ≤ 1000 * pc a * logLow a ∧
  1000 * pc b * logHigh b ≤ upper * a * 128000000

instance (l u a b : ℕ) : Decidable (cell l u a b) := by unfold cell; infer_instance

theorem cell_bounds {l u a b n : ℕ} (h : cell l u a b) (han : a ≤ n) (hnb : n ≤ b) :
    (l : ℝ) * n ≤ 1000 * (Nat.primeCounting n : ℝ) * log n ∧
    1000 * (Nat.primeCounting n : ℝ) * log n ≤ (u : ℝ) * n := by
  obtain ⟨ha, hab, hb, hl, hu⟩ := h
  simp only [pc, A067786Sieve.count_eq (hab.trans hb), A067786Sieve.count_eq hb] at hl hu
  have hl' : (l : ℝ) * b * 128000000 ≤ 1000 * (a.primeCounting : ℝ) * logLow a := by exact_mod_cast hl
  have hu' : 1000 * (b.primeCounting : ℝ) * logHigh b ≤ (u : ℝ) * a * 128000000 := by exact_mod_cast hu
  have hlow := (log_enclosure ha).1
  have hhigh := (log_enclosure (ha.trans_le hab)).2
  have hpn : (a.primeCounting : ℝ) ≤ n.primeCounting := by exact_mod_cast Nat.monotone_primeCounting han
  have hpb : (n.primeCounting : ℝ) ≤ b.primeCounting := by exact_mod_cast Nat.monotone_primeCounting hnb
  have hla := Real.log_le_log (by exact_mod_cast ha) (Nat.cast_le.mpr han : (a : ℝ) ≤ n)
  have hlb := Real.log_le_log (by exact_mod_cast ha.trans_le han) (Nat.cast_le.mpr hnb : (n : ℝ) ≤ b)
  have ht : 0 ≤ log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hp := mul_le_mul hpn hla ht (by positivity)
  have hq := mul_le_mul hpb hlb (ht.trans hla) (by positivity)
  constructor
  · nlinarith only [hl', hp, mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) a.primeCounting),
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnb : (n : ℝ) ≤ b) (Nat.cast_nonneg (α := ℝ) l)]
  · nlinarith only [hu', hq, mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg (α := ℝ) b.primeCounting),
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr han : (a : ℝ) ≤ n) (Nat.cast_nonneg (α := ℝ) u)]

def gridOK (l u stop : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a = stop)
  | a, b :: bs => decide (cell l u a b) && gridOK l u stop b bs

theorem grid_bounds {l u stop a n : ℕ} {bs : List ℕ}
    (ok : gridOK l u stop a bs = true) (ha : a ≤ n) (hn : n < stop) :
    (l : ℝ) * n ≤ 1000 * (Nat.primeCounting n : ℝ) * log n ∧
    1000 * (Nat.primeCounting n : ℝ) * log n ≤ (u : ℝ) * n := by
  induction bs generalizing a with
  | nil => simp [gridOK] at ok; omega
  | cons b bs ih =>
    simp only [gridOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases le_total n b with h | h
    · exact cell_bounds ok.1 ha h
    · exact ih ok.2 h

def weight (a b : ℕ) := (pc b - pc a) * logLow a

def weights : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, b :: bs => weight a b + weights b bs

theorem theta_step {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1000000) :
    (weight a b : ℝ) ≤ 128000000 * (Chebyshev.theta b - Chebyshev.theta a) := by
  have hsub := Nat.primesLE_mono hab
  let diff := b.primesLE \ a.primesLE
  have hsum := Finset.card_nsmul_le_sum diff (fun p : ℕ => log (p : ℝ)) (log a) (by
    intro p hp
    obtain ⟨hpb, hpa⟩ := Finset.mem_sdiff.mp hp
    have hp' := (Nat.mem_primesLE.mp hpb).2
    have hap : a < p := by
      by_contra! h
      exact hpa (Nat.mem_primesLE.mpr ⟨h,hp'⟩)
    exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hap.le))
  have hsplit := Finset.sum_sdiff (f := fun p : ℕ => log (p : ℝ)) hsub
  have hc : diff.card = b.primeCounting - a.primeCounting := by
    simp [diff, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting]
  rw [nsmul_eq_mul, hc] at hsum
  change (∑ p ∈ diff, log (p : ℝ)) + _ = _ at hsplit
  rw [← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log] at hsplit
  unfold weight
  simp only [pc, A067786Sieve.count_eq hb, A067786Sieve.count_eq (hab.trans hb), Nat.cast_mul]
  nlinarith only [hsum, hsplit, mul_le_mul_of_nonneg_left (log_enclosure ha).1
    (Nat.cast_nonneg (α := ℝ) (b.primeCounting - a.primeCounting))]

theorem grid_weight {l u stop a : ℕ} {bs : List ℕ} (ok : gridOK l u stop a bs = true) :
    (weights a bs : ℝ) ≤ 128000000 * (Chebyshev.theta stop - Chebyshev.theta a) := by
  induction bs generalizing a with
  | nil => simp [gridOK] at ok; simp [weights, ok]
  | cons b bs ih =>
    simp only [gridOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨ha, hab, hb, _⟩ := ok.1
    simp only [weights, Nat.cast_add]
    linarith [ih ok.2, theta_step ha hab hb]

end A294508
end

section
open OMA.S_oeis_a294508 Real
namespace A294508

/-- A small-row witness and a list of disjoint intervals covering all larger finite columns. -/
def rowCheck (n w : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (4096 < a)
  | a, b :: bs => decide (a ≤ b ∧ n*b ≤ 1000000 ∧ b ≤ 1000000 ∧
      pc (n*w) + pc n * pc b ≤ pc (n*a) + pc n * pc w) && rowCheck n w (b+1) bs

theorem rowCheck_sound {n w a M : ℕ} {bs : List ℕ} (hn : n ≤ 63) (hw : 1 ≤ w ∧ w ≤ n)
    (ok : rowCheck n w a bs = true) (ha : a ≤ M) (hM : M ≤ 4096) :
    rowMin n ≤ (f n M : WithTop ℤ) := by
  induction bs generalizing a with
  | nil => simp [rowCheck] at ok; omega
  | cons b bs ih =>
    simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases hMb : M ≤ b
    · obtain ⟨hab, hprod, hb, hcmp⟩ := ok.1
      have hn' : n ≤ 1000000 := by omega
      have hw' : w ≤ 1000000 := by omega
      have hnw : n*w ≤ 1000000 := (Nat.mul_le_mul hn (hw.2.trans hn)).trans (by decide)
      have hna := (Nat.mul_le_mul_left n hab).trans hprod
      simp only [pc, A067786Sieve.count_eq hnw,
        A067786Sieve.count_eq hn', A067786Sieve.count_eq hb, A067786Sieve.count_eq hna,
        A067786Sieve.count_eq hw'] at hcmp
      have hmul := Nat.mul_le_mul_left n.primeCounting (Nat.monotone_primeCounting hMb)
      have hleft := Nat.monotone_primeCounting (Nat.mul_le_mul_left n ha)
      have hin : rowMin n ≤ (f n w : WithTop ℤ) :=
        Finset.min_le (Finset.mem_image.mpr ⟨w, Finset.mem_Icc.mpr hw, rfl⟩)
      apply hin.trans
      apply WithTop.coe_le_coe.mpr
      have hfinal : (n*w).primeCounting + n.primeCounting*M.primeCounting ≤
          (n*M).primeCounting + n.primeCounting*w.primeCounting := by omega
      unfold f
      have hcast := Nat.cast_le (α := ℤ) |>.mpr hfinal
      push_cast at hcast
      omega
    · exact ih ok.2 (by omega)

theorem row_from_counts {n M k : ℕ} (hn : 0 < n) (hM : 1 < M) (hk : 0 < k)
    (hpow : n^k ≤ M) {u v : ℝ}
    (hlo : 0.916 * (n*M : ℕ) ≤ ((n*M).primeCounting : ℝ) * log (n*M : ℕ))
    (hhi : (M.primeCounting : ℝ) * log M ≤ u*M) (hlog : log M ≤ v*M)
    (hmargin : ((k : ℝ)+1)*n.primeCounting*(u+v) ≤ 0.916*n*k) :
    rowMin n ≤ (f n M : WithTop ℤ) := by
  have hpos : (0 : ℝ) < log M := Real.log_pos (by exact_mod_cast hM)
  have hp := Real.log_le_log (x := (n : ℝ)^k) (by positivity) (by exact_mod_cast hpow : (n : ℝ)^k ≤ M)
  rw [Real.log_pow] at hp
  push_cast at hlo
  rw [Real.log_mul (by positivity) (by positivity)] at hlo
  have hfirst : 0.916*(n : ℝ)*k*M ≤ ((k : ℝ)+1)*(n*M).primeCounting*log M := by
    nlinarith only [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (n*M).primeCounting)]
  have hsecond : ((k : ℝ)+1)*n.primeCounting*((M.primeCounting : ℝ)+1)*log M ≤
      0.916*(n : ℝ)*k*M := by
    have hp' := mul_le_mul_of_nonneg_left (add_le_add hhi hlog)
      (show (0 : ℝ) ≤ ((k : ℝ)+1)*n.primeCounting by positivity)
    nlinarith only [hp', mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (α := ℝ) M)]
  have hcommon : (0 : ℝ) < ((k : ℝ)+1)*log M := by positivity
  have hreal : (n.primeCounting : ℝ)*((M.primeCounting : ℝ)+1) ≤ (n*M).primeCounting := by
    apply (le_of_mul_le_mul_right (a := ((k : ℝ)+1)*log M) _ hcommon)
    nlinarith only [hsecond.trans hfirst]
  have hnat : n.primeCounting * (M.primeCounting+1) ≤ (n*M).primeCounting := by exact_mod_cast hreal
  have hint := Nat.cast_le (α := ℤ) |>.mpr hnat
  push_cast at hint
  apply (rowMin_le_first hn).trans
  change ((n.primeCounting : ℤ) : WithTop ℤ) ≤ _
  apply WithTop.coe_le_coe.mpr
  unfold f
  linarith

theorem log_linear {x a : ℝ} (ha : 0 < a) (hax : a ≤ x) {b : ℝ} (hb : 1 ≤ b)
    (hlog : log a ≤ b) : log x ≤ (b/a)*x := by
  have h := Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hax) ha)
  rw [Real.log_div (ha.trans_le hax).ne' ha.ne'] at h
  have hratio : 1 ≤ x/a := (one_le_div ha).mpr hax
  have hmul := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hratio)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  nlinarith

end A294508
end

section
namespace A294508

-- Certificate witnesses. The Lean kernel checks the counts, interval coverage and inequalities.
def gridA : List ℕ := [67, 70, 71, 74, 77, 80, 84, 88, 92, 96, 100, 105, 107, 112, 117, 122, 128, 134, 140, 147, 154, 161, 169, 177, 185, 194, 203, 213, 223, 234, 245, 257, 269, 282, 296, 310, 325, 341, 358, 375, 393, 412, 432, 453, 475, 498, 522, 548, 575, 603, 633, 664, 697, 731, 767, 805, 845, 887, 931, 977, 1025, 1076, 1129, 1185, 1244, 1306, 1371, 1439, 1510, 1585, 1664, 1747, 1834, 1925, 2021, 2122, 2228, 2339, 2455, 2577, 2705, 2840, 2982, 3131, 3287, 3451, 3623, 3804, 3994, 4096]

def gridB : List ℕ := [4198, 4407, 4627, 4858, 5100, 5355, 5622, 5762, 6050, 6352, 6669, 7002, 7352, 7719, 8104, 8509, 8934, 9380, 9849, 10341, 10858, 11400, 11970, 12568, 13196, 13855, 14547, 15274, 16037, 16838, 17679, 18562, 19490, 20464, 21487, 22561, 23689, 24873, 26116, 27421, 28792, 30231, 31742, 33329, 34995, 36744, 38581, 40510, 42535, 44661, 46894, 49238, 51699, 54283, 56997, 59846, 62838, 65979, 69277, 72740, 76377, 80195, 84204, 88414, 92834, 97475, 102348, 107465, 112838, 118479, 124402, 130622, 137153, 144010, 151210, 158770, 166708, 175043, 183795, 192984, 202633, 212764, 223402, 234572, 246300, 258615, 271545, 285122, 299378, 314346, 330063, 346566, 363894, 382088, 401192, 421251, 442313, 464428, 487649, 512031, 537632, 564513, 592738, 622374, 653492, 686166, 720474, 756497, 794321, 834037, 875738, 919524, 965500, 1000000]

def rowData : Array (ℕ × List ℕ) := #[
  (1, []),
  (1, []),
  (1, [4, 6, 12, 22, 42, 82, 162, 316, 630, 1258, 2502, 4096]),
  (3, [4, 6, 10, 12, 16, 18, 22, 28, 36, 46, 60, 78, 100, 130, 166, 222, 282, 372, 490, 642, 852, 1122, 1492, 2002, 2698, 3642, 4096]),
  (3, [6, 10, 16, 28, 46, 72, 126, 222, 388, 676, 1200, 2142, 3850, 4096]),
  (1, []),
  (3, [10, 12, 16, 22, 30, 42, 66, 102, 162, 256, 418, 676, 1116, 1876, 3208, 4096]),
  (5, [10, 12, 16, 18, 22, 28, 36, 46, 58, 72, 96, 130, 172, 228, 310, 420, 586, 820, 1150, 1608, 2292, 3318, 4096]),
  (5, [12, 16, 22, 30, 42, 60, 88, 130, 192, 282, 432, 672, 1060, 1696, 2752, 4096]),
  (3, [12, 18, 28, 42, 66, 106, 178, 310, 556, 996, 1800, 3342, 4096]),
  (3, [16, 28, 46, 82, 150, 280, 556, 1096, 2238, 4096]),
  (3, [16, 22, 30, 42, 66, 100, 162, 262, 432, 726, 1230, 2130, 3738, 4096]),
  (3, [18, 28, 42, 70, 112, 192, 346, 630, 1162, 2212, 4096]),
  (3, [18, 22, 30, 42, 60, 88, 130, 196, 306, 478, 768, 1258, 2098, 3558, 4096]),
  (3, [18, 28, 42, 66, 102, 162, 268, 456, 796, 1426, 2590, 4096]),
  (3, [22, 36, 58, 100, 172, 306, 568, 1050, 2026, 3946, 4096]),
  (3, [28, 46, 78, 138, 256, 490, 976, 2002, 4096]),
  (3, [22, 30, 46, 70, 108, 178, 306, 522, 936, 1698, 3180, 4096]),
  (3, [28, 42, 70, 112, 192, 348, 642, 1216, 2370, 4096]),
  (3, [28, 40, 60, 88, 136, 222, 366, 616, 1048, 1830, 3306, 4096]),
  (3, [30, 46, 70, 106, 178, 306, 540, 976, 1786, 3370, 4096]),
  (3, [30, 46, 72, 126, 226, 408, 756, 1458, 2842, 4096]),
  (3, [36, 60, 102, 180, 346, 660, 1302, 2688, 4096]),
  (3, [36, 58, 96, 156, 262, 456, 822, 1510, 2842, 4096]),
  (3, [36, 58, 96, 166, 292, 546, 1032, 2010, 4002, 4096]),
  (3, [40, 66, 108, 192, 358, 682, 1366, 2790, 4096]),
  (3, [42, 72, 130, 240, 466, 952, 2010, 4096]),
  (3, [46, 82, 156, 312, 646, 1408, 3162, 4096]),
  (3, [52, 100, 198, 420, 918, 2086, 4096]),
  (3, [46, 78, 138, 262, 508, 1030, 2142, 4096]),
  (3, [52, 96, 180, 358, 738, 1578, 3498, 4096]),
  (3, [52, 88, 156, 280, 522, 1020, 2052, 4096]),
  (3, [52, 88, 162, 306, 600, 1216, 2548, 4096]),
  (3, [58, 102, 192, 382, 772, 1618, 3540, 4096]),
  (3, [60, 108, 210, 430, 910, 2002, 4096]),
  (3, [66, 130, 262, 568, 1258, 2878, 4096]),
  (3, [70, 138, 282, 618, 1432, 3412, 4096]),
  (3, [66, 126, 240, 478, 1012, 2220, 4096]),
  (3, [70, 136, 270, 570, 1236, 2776, 4096]),
  (3, [72, 138, 280, 606, 1372, 3216, 4096]),
  (3, [78, 156, 336, 750, 1740, 4096]),
  (3, [72, 136, 268, 562, 1216, 2706, 4096]),
  (3, [78, 150, 310, 658, 1458, 3360, 4096]),
  (3, [72, 130, 240, 466, 952, 2026, 4096]),
  (3, [78, 148, 282, 576, 1222, 2692, 4096]),
  (3, [82, 156, 312, 652, 1438, 3298, 4096]),
  (3, [82, 162, 336, 726, 1618, 3768, 4096]),
  (3, [82, 150, 282, 576, 1216, 2670, 4096]),
  (3, [88, 166, 336, 700, 1522, 3448, 4096]),
  (3, [88, 172, 352, 750, 1656, 3820, 4096]),
  (3, [96, 192, 408, 886, 2028, 4096]),
  (3, [100, 198, 430, 970, 2280, 4096]),
  (3, [102, 210, 460, 1060, 2550, 4096]),
  (3, [100, 192, 400, 858, 1932, 4096]),
  (3, [102, 198, 420, 936, 2152, 4096]),
  (3, [106, 226, 486, 1096, 2620, 4096]),
  (3, [106, 226, 498, 1152, 2776, 4096]),
  (3, [108, 232, 522, 1230, 3036, 4096]),
  (3, [112, 240, 562, 1366, 3466, 4096]),
  (3, [108, 226, 490, 1108, 2658, 4096]),
  (3, [112, 232, 508, 1180, 2842, 4096]),
  (3, [108, 222, 462, 1018, 2340, 4096]),
  (3, [112, 228, 486, 1090, 2556, 4096]),
  (3, [126, 262, 586, 1360, 3300, 4096])]

def rowPower : Array ℕ := #[1, 1, 12, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

set_option maxRecDepth 8192 in
theorem gridA_checked : gridOK 0 1280 4096 64 gridA = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem gridB_checked : gridOK 916 1200 1000000 4096 gridB = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem anchor_checked :
    100 * pc 1000000 * logHigh 1000000 ≤
      100 * (weights 64 gridA + weights 4096 gridB) + 9 * 1000000 * 128000000 := by decide +kernel

set_option maxRecDepth 8192 in
theorem rows_checked : ∀ i : Fin 64, 2 ≤ i.val → i.val ≠ 5 →
    let r := rowData[i.val]!
    1 ≤ r.1 ∧ r.1 ≤ i.val ∧ rowCheck i.val r.1 (i.val+1) r.2 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem margins_checked : ∀ i : Fin 64, 2 ≤ i.val →
    let k := rowPower[i.val]!
    0 < k ∧ i.val^k ≤ 4096 ∧
      (k+1)*i.val.primeCounting*(1200*4096+9000) ≤ 916*i.val*k*4096 := by decide +kernel

end A294508
end

section
open OMA.S_oeis_a294508 Real
namespace A294508

theorem anchor_million :
    (Nat.primeCounting 1000000 : ℝ) * log 1000000 - Chebyshev.theta 1000000 ≤ 0.09 * 1000000 := by
  have hnum := anchor_checked
  rw [pc, A067786Sieve.count_eq (by decide : 1000000 ≤ 1000000)] at hnum
  have hr : (100 : ℝ) * (Nat.primeCounting 1000000 : ℝ) * logHigh 1000000 ≤
      100 * ((weights 64 gridA : ℝ) + weights 4096 gridB) + 9*1000000*128000000 := by
    exact_mod_cast hnum
  have hlog := (log_enclosure (n := 1000000) (by decide)).2
  have ha := grid_weight gridA_checked
  have hb := grid_weight gridB_checked
  push_cast at hlog ha hb
  nlinarith only [hr, ha, hb, Chebyshev.theta_nonneg 64, mul_le_mul_of_nonneg_left hlog
    (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting 1000000))]

theorem lower_pi {x : ℕ} (hx : 4096 ≤ x) :
    0.916 * (x : ℝ) ≤ (x.primeCounting : ℝ) * log x := by
  by_cases h : x < 1000000
  · have hh := (grid_bounds gridB_checked hx h).1
    push_cast at hh
    linarith
  · exact lower_tail (by omega)

theorem upper_pi {x : ℕ} (hx : 4096 ≤ x) :
    (x.primeCounting : ℝ) * log x ≤ 1.20 * x := by
  by_cases h : x < 1000000
  · have hh := (grid_bounds gridB_checked hx h).2
    push_cast at hh
    linarith
  · exact upper_tail_of_anchor (K := 1000000) (by decide) (by omega) anchor_million

theorem upper_pi_64 {x : ℕ} (hx : 64 ≤ x) :
    (x.primeCounting : ℝ) * log x ≤ 1.28 * x := by
  by_cases h : x < 4096
  · have hh := (grid_bounds gridA_checked hx h).2
    push_cast at hh
    linarith
  · linarith [upper_pi (x := x) (by omega)]

theorem large_rows {n M : ℕ} (hn : 64 ≤ n) (hnM : n < M) : rowMin n ≤ (f n M : WithTop ℤ) := by
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hMR : (64 : ℝ) ≤ M := by exact_mod_cast hn.trans hnM.le
  have hlog : log (64 : ℝ) = 6 * log 2 := by
    rw [show (64 : ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have hln := Real.log_le_log (by norm_num) hnR
  have h4 : (4 : ℝ) ≤ log n := by linarith [Real.log_two_gt_d9]
  have hp : (n.primeCounting : ℝ)*4 ≤ 1.28*n :=
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans (upper_pi_64 hn)
  have hh : 4096 ≤ n*M := (show 4096 = 64*64 by decide) ▸ Nat.mul_le_mul hn (hn.trans hnM.le)
  apply row_from_counts (k := 1) (u := 1.28) (v := 5/64) (by omega) (by omega) (by decide)
    (by simpa using hnM.le) (lower_pi hh) (upper_pi_64 (hn.trans hnM.le))
  · apply log_linear (a := 64) (by norm_num) hMR (by norm_num)
    linarith [Real.log_two_lt_d9]
  · push_cast
    linarith

theorem small_rows_tail {n M : ℕ} (hn : 2 ≤ n) (hlt : n < 64) (hM : 4096 ≤ M) :
    rowMin n ≤ (f n M : WithTop ℤ) := by
  let i : Fin 64 := ⟨n, hlt⟩
  let k := rowPower[n]!
  obtain ⟨hk, hpow, hmargin⟩ := margins_checked i hn
  change 0 < k at hk
  change n^k ≤ 4096 at hpow
  change (k+1)*n.primeCounting*(1200*4096+9000) ≤ 916*n*k*4096 at hmargin
  have hr : ((k : ℝ)+1)*n.primeCounting*(1200*4096+9000) ≤ 916*n*k*4096 := by exact_mod_cast hmargin
  have hprod : 4096 ≤ n*M := hM.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hMR : (4096 : ℝ) ≤ M := by exact_mod_cast hM
  apply row_from_counts (k := k) (u := 1.20) (v := 9/4096) (by omega) (by omega) hk
    (hpow.trans hM) (lower_pi hprod) (upper_pi hM)
  · apply log_linear (a := 4096) (by norm_num) hMR (by norm_num)
    rw [show (4096 : ℝ) = 2^12 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  · linarith

end A294508

theorem OMA.solution : type_of% @OMA.S_oeis_a294508.main := by
  intro n hn hne M hM
  by_cases hone : n = 1
  · subst n; exact A294508.row_one M
  by_cases hlarge : 64 ≤ n
  · exact A294508.large_rows hlarge hM
  by_cases htail : 4096 ≤ M
  · exact A294508.small_rows_tail (by omega) (by omega) htail
  let i : Fin 64 := ⟨n, by omega⟩
  obtain ⟨hw, hwn, hok⟩ := A294508.rows_checked i (by change 2 ≤ n; omega) hne
  exact A294508.rowCheck_sound (n := n) (by omega) ⟨hw,hwn⟩ hok hM (by omega)
end
