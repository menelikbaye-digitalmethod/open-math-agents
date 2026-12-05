import OMAStatements.S_mo_507389
import Mathlib

/-!
# Proof of `OMA.S_mo_507389.main`

Polynomial bound on the length of an integer arithmetic progression covered by multiples of a finite
set `X : Finset ℕ` such that no divisor of a progression term divides the common difference `d`.

Architecture:
1. Elementary Rosser linear sieve lower bound (pre-sifted `m ≡ 1 [MOD Q₀]` with conserved adjoint
   `I(s) = 0 ⇒ Q₀(2) = 1`, elementary Mertens ratio via Chebyshev + Abel summation, zero `e^γ` /
   Buchstab / Dickman / PNT), yielding concrete constants `z₀ ≥ 4, C₀ > 0` with
   `C₀ * k / √(x' + 1) - (x' + 1)^3 ≤ #{j ∈ [n+1, n+k] : ∀ p prime ≤ x', ¬ p ∣ j}` for all `x' ≥ z₀`.
2. Prime-power extraction + single-residue-class collapse (`same_mod_of_prime_witness`): every
   `x ∈ X` with `x ≠ 0` and `¬ x ∣ d` yields a prime `p = (x / gcd(x, |d|)).minFac` with
   `v_p(x) > v_p(|d|)`, and all indices hit by any such `x` for the same `p` lie in ONE congruence
   class mod `p`; `x = 0` hits at most `1` index (when `d ≠ 0`).
3. Threshold split at `x' = max z₀ (K_z * (r + 1)^2)` (`r = X.card`) + CRT over `p ≤ x'` +
   union bound over `p > x'` gives `m ≤ C_final * (r + 1)^8`.
-/

namespace MO507389Proof

open Filter Finset Real MeasureTheory
open scoped Nat.Prime Classical

/- ---------------------------------------------------------------------------
Section 1: Elementary Mertens First & Second Theorems and Product Ratio
--------------------------------------------------------------------------- -/

/-- `log(n!) = ∑_{k=1}^n log k`. -/
private lemma log_factorial_eq_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    ring

/-- Elementary lower bound `n * log n - n + 1 ≤ log(n!)` for `n ≥ 1`. -/
private lemma mul_log_sub_le_log_factorial {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (n : ℝ) + 1 ≤ Real.log (n.factorial : ℝ) := by
  rw [log_factorial_eq_sum]
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hmpos : (0 : ℝ) < m := by positivity
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog' : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) ≤ 1 := by
      have h1 : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) = -Real.log ((m : ℝ) / ((m : ℝ) + 1)) := by
        rw [Real.log_div hmpos.ne' hm1pos.ne']; ring
      have h2 : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
        have h3 : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ ((m : ℝ) + 1) / (m : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hm1pos.ne' hmpos.ne'] at h3
        have h4 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
        linarith
      have := mul_le_mul_of_nonneg_left h2 hmpos.le
      rw [mul_one_div_cancel hmpos.ne'] at this
      exact this
    push_cast
    linarith

/-- Elementary upper bound `log(n!) ≤ (n + 1) * log(n + 1) - n` for `n ≥ 1`. -/
private lemma log_factorial_le_mul_log_sub {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) := by
  rw [log_factorial_eq_sum]
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one]
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h
      linarith
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hlog : Real.log (((m : ℝ) + 1) / ((m : ℝ) + 2)) ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hm1.ne' hm2.ne'] at hlog
    have hge : 1 / ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) := by
      have h1 : 1 - ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 / ((m : ℝ) + 2) := by field_simp; ring
      linarith
    have hmul : 1 ≤ ((m : ℝ) + 2) * (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_left hge hm2.le
      rwa [mul_one_div_cancel hm2.ne'] at this
    push_cast
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    linarith

/-- Elementary upper bound `(n + 1) * log(n + 1) - n * log n ≤ log n + 2` for `n ≥ 1`. -/
private lemma succ_mul_log_sub_le {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log n ≤ Real.log n + 2 := by
  have hnpos : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ ((n : ℝ) + 1) / (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hn1.ne' hnpos.ne'] at h1
  have h2 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / (n : ℝ) := by
    have : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
    linarith
  have h3 : ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2 hn1.le
    simpa [div_eq_mul_inv] using this
  have h4 : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hnpos]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  linarith

/-- Telescoping bound `∑_{k=2}^n log k / (k * (k - 1)) ≤ 8`. -/
private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 := by
  have hterm : ∀ k ∈ Finset.Icc 2 n,
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsk1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hlog_sq : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have h1 : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsk
      have h2 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
        rw [show (2 : ℝ) * Real.log (Real.sqrt (k : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (k : ℝ)) by norm_num,
          ← Real.log_pow, Real.sq_sqrt (by linarith)]
      linarith
    have hdiff : 1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) =
        1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by
      have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) := by positivity
      have hsq : (Real.sqrt (k : ℝ) - Real.sqrt ((k : ℝ) - 1)) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) = 1 := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ k by linarith)
        have := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith)
        nlinarith
      field_simp
      nlinarith
    have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) ≤ 2 * Real.sqrt (k : ℝ) := by
      have : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hden_le : Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) ≤
        2 * (k : ℝ) * Real.sqrt ((k : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) by positivity)
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by linarith)
      nlinarith
    have hfrac1 : 1 / (2 * (k : ℝ) * Real.sqrt ((k : ℝ) - 1)) ≤
        1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) := by
      rw [hdiff]
      exact one_div_le_one_div_of_le (by positivity) hden_le
    have hfrac2 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        4 / ((k : ℝ) * Real.sqrt ((k : ℝ) - 1)) := by
      have hsk1_le : Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) - 1) := by
        have hsq : Real.sqrt (k : ℝ) ^ 2 ≤ (2 * Real.sqrt ((k : ℝ) - 1)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by linarith)]; linarith
        nlinarith
      have hden1 : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      have hden2 : 0 < (k : ℝ) * Real.sqrt ((k : ℝ) - 1) := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hsq1 : Real.sqrt ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) - 1) = (k : ℝ) - 1 :=
        Real.mul_self_sqrt (by linarith)
      have hmid : Real.log (k : ℝ) * Real.sqrt ((k : ℝ) - 1) ≤ 4 * ((k : ℝ) - 1) := by
        have h1' : Real.log (k : ℝ) * Real.sqrt ((k : ℝ) - 1) ≤
            (2 * Real.sqrt (k : ℝ)) * Real.sqrt ((k : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hlog_sq hsk1.le
        have h2' : (2 * Real.sqrt (k : ℝ)) * Real.sqrt ((k : ℝ) - 1) ≤
            (2 * (2 * Real.sqrt ((k : ℝ) - 1))) * Real.sqrt ((k : ℝ) - 1) := by nlinarith
        nlinarith
      have := mul_le_mul_of_nonneg_left hmid (show (0 : ℝ) ≤ k by linarith)
      linarith
    have h4 : 4 / ((k : ℝ) * Real.sqrt ((k : ℝ) - 1)) =
        8 * (1 / (2 * (k : ℝ) * Real.sqrt ((k : ℝ) - 1))) := by ring
    linarith [mul_le_mul_of_nonneg_left hfrac1 (by norm_num : (0 : ℝ) ≤ 8)]
  calc ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc 2 n, 8 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 8 * ∑ k ∈ Finset.Icc 2 n, (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 8 * 1 := by
        have htel : ∑ k ∈ Finset.Icc 2 n, (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) ≤ 1 := by
          clear hterm
          induction n with
          | zero => simp
          | succ m ih =>
            rcases lt_or_ge m 1 with hm | hm
            · interval_cases m; simp
            · rw [Finset.sum_Icc_succ_top (by omega)]
              have hsum_eq : ∀ r : ℕ, 1 ≤ r →
                  ∑ k ∈ Finset.Icc 2 r, (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) =
                    1 - 1 / Real.sqrt (r : ℝ) := by
                intro r hr
                induction r, hr using Nat.le_induction with
                | base => simp
                | succ j hj ihj =>
                  rw [Finset.sum_Icc_succ_top (by omega), ihj]
                  push_cast
                  ring
              have h1 := hsum_eq (m + 1) (by omega)
              rw [Finset.sum_Icc_succ_top (by omega)] at h1
              rw [h1]
              have : 0 ≤ 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
              linarith
        linarith
    _ = 8 := by ring

/-- Geometric bound for prime power exponents in `n!`: for prime `p`,
`∑_{i=2}^{b-1} ⌊n / p^i⌋ ≤ n / (p * (p - 1))`. -/
private lemma sum_div_prime_pow_ge_two_le {n p b : ℕ} (hp : p.Prime) :
    (∑ i ∈ Finset.Ico 2 b, (n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hterm : ∀ i ∈ Finset.Ico 2 b, ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) ^ i := by
    intro i _
    exact_mod_cast Nat.cast_div_le (m := n) (n := p ^ i) (α := ℝ)
  calc (∑ i ∈ Finset.Ico 2 b, ((n / p ^ i : ℕ) : ℝ))
      ≤ ∑ i ∈ Finset.Ico 2 b, (n : ℝ) / (p : ℝ) ^ i := Finset.sum_le_sum hterm
    _ = (n : ℝ) * ∑ i ∈ Finset.Ico 2 b, ((p : ℝ)⁻¹) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [inv_pow, div_eq_mul_inv]
    _ ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        gcongr
        rcases le_or_gt b 2 with hb | hb
        · rw [Finset.Ico_eq_empty_of_le hb, Finset.sum_empty]
          exact div_nonneg zero_le_one (by nlinarith)
        · have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.Ico 2 (m + 2), ((p : ℝ)⁻¹) ^ i =
              (((p : ℝ)⁻¹) ^ 2 - ((p : ℝ)⁻¹) ^ (m + 2)) / (1 - (p : ℝ)⁻¹) := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_Ico_succ_top (by omega), ihm]
              have hp0 : (p : ℝ) ≠ 0 := by linarith
              have hne : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := by
                have : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
                linarith
              rw [div_add' _ _ _ hne]
              congr 1
              ring
          have h1 := hgeom (b - 2)
          rw [Nat.sub_add_cancel (by omega)] at h1
          rw [h1]
          have hden : 0 < 1 - (p : ℝ)⁻¹ := by
            have : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
            linarith
          have hle : (((p : ℝ)⁻¹) ^ 2 - ((p : ℝ)⁻¹) ^ b) / (1 - (p : ℝ)⁻¹) ≤
              ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) := by
            apply div_le_div_of_nonneg_right _ hden.le
            have : 0 ≤ ((p : ℝ)⁻¹) ^ b := by positivity
            linarith
          refine hle.trans_eq ?_
          field_simp
    _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring

/-- `log(n!) = ∑_{p ∈ primesLE n} ((n !).factorization p) * log p`. -/
private lemma log_factorial_eq_sum_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, ((p : ℝ) ^ (n.factorial.factorization p)) := by
    have h := Nat.prod_factorization_pow_eq_self hne
    rw [Finsupp.prod] at h
    have hsup : n.factorial.factorization.support = n.factorial.primeFactors :=
      Nat.support_factorization n.factorial
    rw [hsup] at h
    exact_mod_cast h.symm
  have hpf : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    simp only [Nat.mem_primeFactors, Nat.mem_primesLE, ne_eq, hne, not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, hd⟩ => ⟨(hp.dvd_factorial).mp hd, hp⟩,
      fun ⟨hle, hp⟩ => ⟨hp, (hp.dvd_factorial).mpr hle⟩⟩
  rw [hprod, hpf, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero)

/-- Mertens sum `M(n) = ∑_{p ≤ n} (log p) / p`. -/
private noncomputable def mertensSum (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)

/-- **Mertens First Theorem:** `|M(n) - log n| ≤ 12` for all `n ≥ 1`. -/
private lemma abs_mertensSum_sub_log_le {n : ℕ} (hn : 1 ≤ n) :
    |mertensSum n - Real.log (n : ℝ)| ≤ 12 := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_lo := mul_log_sub_le_log_factorial hn
  have hlog_hi := log_factorial_le_mul_log_sub hn
  have hsucc := succ_mul_log_sub_le hn
  have hlog_n_le : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  -- Split `log(n!) = ∑_{p ≤ n} ⌊n/p⌋ log p + tail`
  have hfac_split : ∀ p ∈ Nat.primesLE n,
      ((n.factorial.factorization p : ℕ) : ℝ) =
        ((n / p : ℕ) : ℝ) + ∑ i ∈ Finset.Ico 2 (p.log n + 1), ((n / p ^ i : ℕ) : ℝ) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have : Fact p.Prime := ⟨hpr⟩
    rw [Nat.factorization_def _ hpr, padicValNat_factorial (Nat.lt_succ_self (p.log n))]
    rcases eq_or_ne (p.log n) 0 with h0 | h0
    · rw [h0]
      have hgt : n < p := by
        by_contra hle
        push Not at hle
        have := Nat.log_pos hpr.one_lt hle
        omega
      have hdiv0 : n / p = 0 := Nat.div_eq_of_lt hgt
      simp [hdiv0]
    · have h1 : Finset.Ico 1 (p.log n + 1) = insert 1 (Finset.Ico 2 (p.log n + 1)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), pow_one, Nat.cast_add, Nat.cast_sum]
  have hdiff_fac :
      Real.log (n.factorial : ℝ) - (n : ℝ) * mertensSum n =
        ∑ p ∈ Nat.primesLE n, (((n / p : ℕ) : ℝ) - (n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) +
        ∑ p ∈ Nat.primesLE n,
          (∑ i ∈ Finset.Ico 2 (p.log n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    rw [log_factorial_eq_sum_primes, mertensSum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hfac_split p hp]; ring
  -- Term 1 (floor error): `-θ(n) ≤ term1 ≤ 0`
  have hterm1_le : ∑ p ∈ Nat.primesLE n, (((n / p : ℕ) : ℝ) - (n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have h1 : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
    have h2 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    nlinarith
  have hterm1_ge : -(Real.log 4 * (n : ℝ)) ≤
      ∑ p ∈ Nat.primesLE n, (((n / p : ℕ) : ℝ) - (n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by
    have h1 : -(Chebyshev.theta (n : ℝ)) ≤
        ∑ p ∈ Nat.primesLE n, (((n / p : ℕ) : ℝ) - (n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hfl : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hlt : (n : ℕ) < (n / p + 1) * p := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hpr.pos
          nlinarith
        have hltr : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hppos]
        exact hltr.le
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      nlinarith
    have hth : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
    linarith
  -- Term 2 (higher prime powers): `0 ≤ term2 ≤ 8 * n`
  have hterm2_ge : 0 ≤ ∑ p ∈ Nat.primesLE n,
      (∑ i ∈ Finset.Ico 2 (p.log n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hlogp
  have hterm2_le : ∑ p ∈ Nat.primesLE n,
      (∑ i ∈ Finset.Ico 2 (p.log n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) ≤ 8 * (n : ℝ) := by
    have h1 : ∑ p ∈ Nat.primesLE n,
        (∑ i ∈ Finset.Ico 2 (p.log n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
        ∑ p ∈ Nat.primesLE n, ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      exact mul_le_mul_of_nonneg_right (sum_div_prime_pow_ge_two_le hpr) hlogp
    have h2 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) ≤
        (n : ℝ) * ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
        intro p hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
      calc ∑ p ∈ Nat.primesLE n, ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ)
          = ∑ p ∈ Nat.primesLE n, (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ k ∈ Finset.Icc 2 n, (n : ℝ) * (Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro k hk _
            have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
            exact mul_nonneg (by linarith) (div_nonneg hlogk (by nlinarith))
    have h3 := sum_log_div_mul_pred_le n
    nlinarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have h1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith
  -- Combine bounds on `n * (mertensSum n - log n)`
  rw [abs_le]
  have hup : (n : ℝ) * (mertensSum n - Real.log (n : ℝ)) ≤ 12 * (n : ℝ) := by
    nlinarith
  have hlo : -(12 * (n : ℝ)) ≤ (n : ℝ) * (mertensSum n - Real.log (n : ℝ)) := by
    nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- Prime-reciprocal sum difference `∑_{p ∈ Ioc a b, p prime} 1/p`. -/
private noncomputable def recipPrimeSum (a b : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- **Mertens Second Theorem Difference:** for `2 ≤ a ≤ b`,
`|∑_{a < p ≤ b} 1/p - log(log b / log a)| ≤ 40 / log a`. -/
private lemma abs_recipPrimeSum_sub_log_ratio_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |recipPrimeSum a b - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤ 40 / Real.log (a : ℝ) := by
  have har : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hbr : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  have hf_hasDeriv : ∀ t ∈ Set.Icc (a : ℝ) b,
      HasDerivAt f (-(t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt f (-t⁻¹ / Real.log t ^ 2) t := (Real.hasDerivAt_log ht0).inv hlt0
    rwa [show -t⁻¹ / Real.log t ^ 2 = -(t * Real.log t ^ 2)⁻¹ by rw [mul_inv, div_eq_mul_inv]; ring] at h1
  have hf_diff : ∀ t ∈ Set.Icc (a : ℝ) b, DifferentiableAt ℝ f t :=
    fun t ht => (hf_hasDeriv t ht).differentiableAt
  have hf_deriv : ∀ t ∈ Set.Icc (a : ℝ) b, deriv f t = -(t * (Real.log t) ^ 2)⁻¹ :=
    fun t ht => (hf_hasDeriv t ht).deriv
  have hf_int : IntegrableOn (deriv f) (Set.Icc (a : ℝ) b) := by
    have hcont : ContinuousOn (fun t : ℝ => -(t * (Real.log t) ^ 2)⁻¹) (Set.Icc (a : ℝ) b) := by
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀
      · exact continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).pow 2)
      · intro t ht
        have ht1 : 1 < t := by linarith [ht.1]
        exact mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne')
    exact (hcont.integrableOn_Icc).congr_fun (fun t ht => (hf_deriv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul' c hab hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Ioc a b, f k * c k = recipPrimeSum a b := by
    rw [recipPrimeSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [c, f]
    split_ifs with hkp
    · have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hkp.one_lt)).ne'
      field_simp
    · ring
  have hsum_c : ∀ m : ℕ, ∑ k ∈ Finset.Icc 0 m, c k = mertensSum m := by
    intro m
    rw [mertensSum, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  -- Evaluate the two exact integrals on `[a, b]`
  have hint_main : ∫ t in Set.Ioc (a : ℝ) b, (t * Real.log t)⁻¹ =
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
    rw [← intervalIntegral.integral_of_le hbr]
    have h1 : ∀ t ∈ Set.uIcc (a : ℝ) b,
        HasDerivAt (fun x => Real.log (Real.log x)) (t * Real.log t)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le hbr] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have h2 := (Real.hasDerivAt_log (Real.log_pos ht1).ne').comp t (Real.hasDerivAt_log (by linarith))
      rwa [show (Real.log t)⁻¹ * t⁻¹ = (t * Real.log t)⁻¹ by rw [mul_inv]; ring] at h2
    have hcont : ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.uIcc (a : ℝ) b) := by
      rw [Set.uIcc_of_le hbr]
      apply ContinuousOn.inv₀
      · exact continuousOn_id.mul (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1])))
      · intro t ht
        exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hcont.intervalIntegrable),
      Real.log_div hlogb.ne' hloga.ne']
  have hint_err : ∫ t in Set.Ioc (a : ℝ) b, (t * (Real.log t) ^ 2)⁻¹ =
      (Real.log (a : ℝ))⁻¹ - (Real.log (b : ℝ))⁻¹ := by
    rw [← intervalIntegral.integral_of_le hbr]
    have h1 : ∀ t ∈ Set.uIcc (a : ℝ) b,
        HasDerivAt (fun x => -(Real.log x)⁻¹) (t * (Real.log t) ^ 2)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le hbr] at ht
      have h2 : HasDerivAt (fun x => -f x) (-(-(t * Real.log t ^ 2)⁻¹)) t := (hf_hasDeriv t ht).neg
      rwa [neg_neg] at h2
    have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.uIcc (a : ℝ) b) := by
      rw [Set.uIcc_of_le hbr]
      apply ContinuousOn.inv₀
      · exact continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).pow 2)
      · intro t ht
        exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hcont.intervalIntegrable)]
    ring
  -- Bound `|mertensSum ⌊t⌋₊ - log t| ≤ 13` for `t ∈ (a, b]`
  have herr_t : ∀ t ∈ Set.Ioc (a : ℝ) b, |mertensSum ⌊t⌋₊ - Real.log t| ≤ 13 := by
    intro t ht
    have hfl1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith [ht.1])
    have hfl_pos : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hfl1
    have h1 := abs_mertensSum_sub_log_le hfl1
    have h2 : |Real.log (⌊t⌋₊ : ℝ) - Real.log t| ≤ 1 := by
      have hle1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith [ht.1])
      have hle2 : t ≤ (⌊t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t).le
      have hlog_le : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := Real.log_le_log (by linarith) hle1
      have hlog_diff : Real.log t - Real.log (⌊t⌋₊ : ℝ) ≤ 1 := by
        have h3 : Real.log (t / (⌊t⌋₊ : ℝ)) ≤ t / (⌊t⌋₊ : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith [ht.1]) (by linarith))
        rw [Real.log_div (by linarith [ht.1]) (by linarith)] at h3
        have h4 : t / (⌊t⌋₊ : ℝ) - 1 ≤ 1 := by
          rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
          linarith
        linarith
      rw [abs_le]; constructor <;> linarith
    have htri := abs_add_le (mertensSum ⌊t⌋₊ - Real.log (⌊t⌋₊ : ℝ)) (Real.log (⌊t⌋₊ : ℝ) - Real.log t)
    have heq : mertensSum ⌊t⌋₊ - Real.log (⌊t⌋₊ : ℝ) + (Real.log (⌊t⌋₊ : ℝ) - Real.log t) =
        mertensSum ⌊t⌋₊ - Real.log t := by ring
    rw [heq] at htri
    linarith
  -- Compare `∫ deriv f t * mertensSum ⌊t⌋₊` to `-∫ (t * log t)⁻¹`
  have hint_comp :
      |(- ∫ t in Set.Ioc (a : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤ 13 / Real.log (a : ℝ) := by
    rw [← hint_main]
    have hint1 : IntegrableOn (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc (a : ℝ) b) :=
      (integrableOn_mul_sum_Icc c (Nat.cast_nonneg a) hf_int).mono_set Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.Ioc (a : ℝ) b) := by
      have hcont : ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.Icc (a : ℝ) b) := by
        apply ContinuousOn.inv₀
        · exact continuousOn_id.mul (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1])))
        · intro t ht
          exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hrew : (- ∫ t in Set.Ioc (a : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        ∫ t in Set.Ioc (a : ℝ) b, (t * Real.log t)⁻¹ =
        ∫ t in Set.Ioc (a : ℝ) b, (t * (Real.log t) ^ 2)⁻¹ * (mertensSum ⌊t⌋₊ - Real.log t) := by
      rw [← integral_neg]
      have hsub := integral_sub hint1.neg hint2
      dsimp only [Pi.neg_apply, Pi.sub_apply] at hsub
      rw [← hsub]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hf_deriv t (Set.Ioc_subset_Icc_self ht), hsum_c]
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have ht0 : t ≠ 0 := by linarith [ht.1]
      field_simp
    rw [hrew]
    have hint_bound : IntegrableOn (fun t : ℝ => 13 * (t * (Real.log t) ^ 2)⁻¹) (Set.Ioc (a : ℝ) b) := by
      have hcont : ContinuousOn (fun t : ℝ => 13 * (t * (Real.log t) ^ 2)⁻¹) (Set.Icc (a : ℝ) b) := by
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.inv₀
        · exact continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).pow 2)
        · intro t ht
          exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    calc |∫ t in Set.Ioc (a : ℝ) b, (t * (Real.log t) ^ 2)⁻¹ * (mertensSum ⌊t⌋₊ - Real.log t)|
        ≤ ∫ t in Set.Ioc (a : ℝ) b, |(t * (Real.log t) ^ 2)⁻¹ * (mertensSum ⌊t⌋₊ - Real.log t)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (a : ℝ) b, 13 * (t * (Real.log t) ^ 2)⁻¹ := by
          apply setIntegral_mono_on
          · have hcongr : IntegrableOn (fun t => (t * (Real.log t) ^ 2)⁻¹ * (mertensSum ⌊t⌋₊ - Real.log t))
                (Set.Ioc (a : ℝ) b) := by
              refine (hint1.neg.sub hint2).congr_fun (fun t ht => ?_) measurableSet_Ioc
              simp only [Pi.sub_apply, Pi.neg_apply]
              rw [hf_deriv t (Set.Ioc_subset_Icc_self ht), hsum_c]
              have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
              have ht0 : t ≠ 0 := by linarith [ht.1]
              field_simp
            exact hcongr.abs
          · exact hint_bound
          · exact measurableSet_Ioc
          · intro t ht
            have hpos : 0 ≤ (t * (Real.log t) ^ 2)⁻¹ := by
              have : 0 < t := by linarith [ht.1]
              have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
              positivity
            rw [abs_mul, abs_of_nonneg hpos]
            have := herr_t t ht
            nlinarith
      _ = 13 * ∫ t in Set.Ioc (a : ℝ) b, (t * (Real.log t) ^ 2)⁻¹ := integral_const_mul _ _
      _ = 13 * ((Real.log (a : ℝ))⁻¹ - (Real.log (b : ℝ))⁻¹) := by rw [hint_err]
      _ ≤ 13 / Real.log (a : ℝ) := by
          have : 0 ≤ (Real.log (b : ℝ))⁻¹ := by positivity
          rw [div_eq_mul_inv]; linarith
  -- Boundary term `|f b * M b - f a * M a| ≤ 24 / log a`
  have hbd : |f b * mertensSum b - f a * mertensSum a| ≤ 24 / Real.log (a : ℝ) := by
    have h1 := abs_mertensSum_sub_log_le (show 1 ≤ a by omega)
    have h2 := abs_mertensSum_sub_log_le (show 1 ≤ b by omega)
    have hrew : f b * mertensSum b - f a * mertensSum a =
        (mertensSum b - Real.log (b : ℝ)) / Real.log (b : ℝ) -
        (mertensSum a - Real.log (a : ℝ)) / Real.log (a : ℝ) := by
      simp only [f]
      field_simp [hloga.ne', hlogb.ne']
      ring
    rw [hrew]
    have htri := abs_sub ((mertensSum b - Real.log (b : ℝ)) / Real.log (b : ℝ))
      ((mertensSum a - Real.log (a : ℝ)) / Real.log (a : ℝ))
    rw [abs_div, abs_div, abs_of_pos hlogb, abs_of_pos hloga] at htri
    have hle1 : |mertensSum b - Real.log (b : ℝ)| / Real.log (b : ℝ) ≤ 12 / Real.log (a : ℝ) := by
      calc |mertensSum b - Real.log (b : ℝ)| / Real.log (b : ℝ)
          ≤ 12 / Real.log (b : ℝ) := div_le_div_of_nonneg_right h2 hlogb.le
        _ ≤ 12 / Real.log (a : ℝ) := div_le_div_of_nonneg_left (by norm_num) hloga (Real.log_le_log (by linarith) hbr)
    have hle2 : |mertensSum a - Real.log (a : ℝ)| / Real.log (a : ℝ) ≤ 12 / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_right h1 hloga.le
    have hsum24 : 12 / Real.log (a : ℝ) + 12 / Real.log (a : ℝ) = 24 / Real.log (a : ℝ) := by ring
    linarith
  -- Combine boundary and integral terms
  rw [← hlhs, habel, hsum_c, hsum_c]
  have hsplit : (f b * mertensSum b - f a * mertensSum a -
      ∫ t in Set.Ioc (a : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) =
      (f b * mertensSum b - f a * mertensSum a) +
      ((- ∫ t in Set.Ioc (a : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) := by ring
  rw [hsplit]
  have htri := abs_add_le (f b * mertensSum b - f a * mertensSum a)
    ((- ∫ t in Set.Ioc (a : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)))
  have hsum40 : 24 / Real.log (a : ℝ) + 13 / Real.log (a : ℝ) ≤ 40 / Real.log (a : ℝ) := by
    have : 24 / Real.log (a : ℝ) + 13 / Real.log (a : ℝ) = 37 / Real.log (a : ℝ) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hloga.le
  linarith

/-- Prime product `V(z₀, z) = ∏_{z₀ ≤ p < z, p prime} (1 - 1 / p)`. -/
private noncomputable def Vprod (z₀ z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Ico z₀ z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))

private lemma Vprod_pos (z₀ z : ℕ) : 0 < Vprod z₀ z := by
  apply Finset.prod_pos
  intro p hp
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

private lemma Vprod_eq_one_of_le {z₀ z : ℕ} (h : z ≤ z₀) : Vprod z₀ z = 1 := by
  simp [Vprod, Finset.Ico_eq_empty_of_le h]

private lemma Vprod_le_one (z₀ z : ℕ) : Vprod z₀ z ≤ 1 := by
  apply Finset.prod_le_one
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  · intro p hp
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith

private lemma Vprod_mul_Vprod {z₀ w z : ℕ} (h1 : z₀ ≤ w) (h2 : w ≤ z) :
    Vprod z₀ w * Vprod w z = Vprod z₀ z := by
  unfold Vprod
  rw [← Finset.prod_union]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro (⟨⟨h3, h4⟩, hp⟩ | ⟨⟨h3, h4⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h3, h4⟩, hp⟩
      rcases lt_or_ge p w with hlt | hge
      · exact Or.inl ⟨⟨h3, hlt⟩, hp⟩
      · exact Or.inr ⟨⟨hge, h4⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
    omega

/-- Exact algebraic telescoping identity `V(z₀, w) - V(z₀, z) = ∑_{w ≤ p < z} (1/p) * V(z₀, p)`. -/
private lemma Vprod_sub_Vprod_eq_sum {z₀ w z : ℕ} (h1 : z₀ ≤ w) (h2 : w ≤ z) :
    Vprod z₀ w - Vprod z₀ z =
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) * Vprod z₀ p := by
  induction z, h2 using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hstep : Vprod z₀ (m + 1) =
        if m.Prime then Vprod z₀ m * (1 - (1 : ℝ) / (m : ℝ)) else Vprod z₀ m := by
      unfold Vprod
      have hico : Finset.Ico z₀ (m + 1) = insert m (Finset.Ico z₀ m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.filter_insert]
      split_ifs with hmp
      · rw [Finset.prod_insert (by simp)]; ring
      · rfl
    have hsum_step : (Finset.Ico w (m + 1)).filter Nat.Prime =
        if m.Prime then insert m ((Finset.Ico w m).filter Nat.Prime)
        else (Finset.Ico w m).filter Nat.Prime := by
      have hico : Finset.Ico w (m + 1) = insert m (Finset.Ico w m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.filter_insert]
    rw [hstep, hsum_step]
    split_ifs with hmp
    · rw [Finset.sum_insert (by simp), ← ih]; ring
    · exact ih

/-- Elementary bound `u ≤ -log(1 - u) ≤ u + 2 * u^2` for `0 ≤ u ≤ 1/2`. -/
private lemma neg_log_one_sub_bounds {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith)
    linarith
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - u by linarith))
    rw [Real.log_inv] at h
    have hne : (1 : ℝ) - u ≠ 0 := by linarith
    have h1 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
    have h2 : u / (1 - u) ≤ u + 2 * u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- Clean telescoping bound `∑_{w ≤ p < z, p prime} 1 / p^2 ≤ 1 / (w - 1)` for `w ≥ 2`. -/
private lemma sum_inv_sq_primes_le {w z : ℕ} (hw : 2 ≤ w) :
    ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((w : ℝ) - 1) := by
  rcases le_or_gt z w with hzw | hzw
  · rw [Finset.Ico_eq_empty_of_le hzw, Finset.filter_empty, Finset.sum_empty]
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    exact div_nonneg zero_le_one (by linarith)
  · have htel : ∀ r : ℕ, w ≤ r →
        ∑ k ∈ Finset.Ico w r, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          1 / ((w : ℝ) - 1) - 1 / ((r : ℝ) - 1) := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => simp
      | succ m hm ihm =>
        rw [Finset.sum_Ico_succ_top hm, ihm]
        push_cast; ring
    have hzr : (2 : ℝ) ≤ z := by exact_mod_cast (hw.trans hzw.le)
    calc ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.Ico w z, (1 : ℝ) / ((k : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.Ico w z, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (hw.trans (Finset.mem_Ico.mp hk).1)
          have hne1 : (k : ℝ) - 1 ≠ 0 := by linarith
          have hne2 : (k : ℝ) ≠ 0 := by linarith
          have h1 : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
            field_simp; ring
          rw [h1]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      _ = 1 / ((w : ℝ) - 1) - 1 / ((z : ℝ) - 1) := htel z hzw.le
      _ ≤ 1 / ((w : ℝ) - 1) := by
          have : 0 ≤ 1 / ((z : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
          linarith

/-- **Mertens Product Log-Ratio Bound (clean constant `90`):** for `4 ≤ z₀ ≤ w ≤ z`,
`|log(V(z₀, w) / V(z₀, z)) - log(log z / log w)| ≤ 90 / log w`. -/
private lemma abs_log_Vprod_ratio_le_90 {z₀ w z : ℕ} (hz₀ : 4 ≤ z₀) (h1 : z₀ ≤ w) (h2 : w ≤ z) :
    |Real.log (Vprod z₀ w / Vprod z₀ z) - Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤
      90 / Real.log (w : ℝ) := by
  have hw4 : 4 ≤ w := hz₀.trans h1
  have hwr : (4 : ℝ) ≤ w := by exact_mod_cast hw4
  have hzr : (w : ℝ) ≤ z := by exact_mod_cast h2
  have hlogw : 0 < Real.log (w : ℝ) := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
  have hVratio : Vprod z₀ w / Vprod z₀ z = (Vprod w z)⁻¹ := by
    rw [← Vprod_mul_Vprod h1 h2]
    field_simp [(Vprod_pos z₀ w).ne', (Vprod_pos w z).ne']
  rw [hVratio, Real.log_inv]
  have hlogV : -Real.log (Vprod w z) =
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, -Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
    unfold Vprod
    rw [Real.log_prod, ← Finset.sum_neg_distrib]
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [hlogV]
  have hIco_eq : Finset.Ico w z = Finset.Ioc (w - 1) (z - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  have hdiff_log : |∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (-Real.log (1 - (1 : ℝ) / (p : ℝ))) -
      recipPrimeSum (w - 1) (z - 1)| ≤ 2 / ((w : ℝ) - 1) := by
    rw [recipPrimeSum, ← hIco_eq, ← Finset.sum_sub_distrib]
    have hnonneg : ∀ p ∈ (Finset.Ico w z).filter Nat.Prime,
        0 ≤ -Real.log (1 - (1 : ℝ) / (p : ℝ)) - (1 : ℝ) / (p : ℝ) ∧
        -Real.log (1 - (1 : ℝ) / (p : ℝ)) - (1 : ℝ) / (p : ℝ) ≤ 2 * (1 / (p : ℝ) ^ 2) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hb := neg_log_one_sub_bounds (u := 1 / (p : ℝ)) (by positivity)
        (one_div_le_one_div_of_le (by norm_num) hp2)
      rw [one_div_pow] at hb
      constructor <;> linarith
    have hge0 : 0 ≤ ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        (-Real.log (1 - (1 : ℝ) / (p : ℝ)) - (1 : ℝ) / (p : ℝ)) :=
      Finset.sum_nonneg fun p hp => (hnonneg p hp).1
    rw [abs_of_nonneg hge0]
    calc ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
          (-Real.log (1 - (1 : ℝ) / (p : ℝ)) - (1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun p hp => (hnonneg p hp).2
      _ = 2 * ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 / ((w : ℝ) - 1)) := by gcongr; exact sum_inv_sq_primes_le (by omega)
      _ = 2 / ((w : ℝ) - 1) := by ring
  have hmert := abs_recipPrimeSum_sub_log_ratio_le (a := w - 1) (b := z - 1) (by omega) (by omega)
  have hw1_cast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ w by omega), Nat.cast_one]
  have hz1_cast : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ z by omega), Nat.cast_one]
  rw [hw1_cast, hz1_cast] at hmert
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at this; linarith
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith
  have hlog_half : ∀ u : ℝ, 4 ≤ u → Real.log u / 2 ≤ Real.log (u - 1) := by
    intro u hu
    have hdiff : Real.log u - Real.log (u - 1) ≤ 1 / (u - 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < u) (by linarith : (0 : ℝ) < u - 1))
      rw [Real.log_div (by linarith) (by linarith)] at h
      have hu1 : u - 1 ≠ 0 := by linarith
      have : u / (u - 1) - 1 = 1 / (u - 1) := by field_simp; ring
      linarith
    have hlu : 1 ≤ Real.log u := hlog4.trans (Real.log_le_log (by norm_num) hu)
    have h13 : 1 / (u - 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hlog_w1_ge := hlog_half w hwr
  have hlog_w1_pos : 0 < Real.log ((w : ℝ) - 1) := by linarith
  have hlog_z1_pos : 0 < Real.log ((z : ℝ) - 1) := Real.log_pos (by linarith)
  have hshift_log : |Real.log (Real.log ((z : ℝ) - 1) / Real.log ((w : ℝ) - 1)) -
      Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ 2 / Real.log (w : ℝ) := by
    have h1 : ∀ u : ℝ, 4 ≤ u →
        0 ≤ Real.log (Real.log u) - Real.log (Real.log (u - 1)) ∧
        Real.log (Real.log u) - Real.log (Real.log (u - 1)) ≤ 1 / Real.log u := by
      intro u hu
      have hlu : 0 < Real.log u := Real.log_pos (by linarith)
      have hlu1 : 0 < Real.log (u - 1) := Real.log_pos (by linarith)
      have hle : Real.log (u - 1) ≤ Real.log u := Real.log_le_log (by linarith) (by linarith)
      constructor
      · linarith [Real.log_le_log hlu1 hle]
      · have hdiff : Real.log u - Real.log (u - 1) ≤ 1 / (u - 1) := by
          have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < u) (by linarith : (0 : ℝ) < u - 1))
          rw [Real.log_div (by linarith) (by linarith)] at h
          have hu1 : u - 1 ≠ 0 := by linarith
          have : u / (u - 1) - 1 = 1 / (u - 1) := by field_simp; ring
          linarith
        have hratio : Real.log (Real.log u) - Real.log (Real.log (u - 1)) ≤
            (Real.log u - Real.log (u - 1)) / Real.log (u - 1) := by
          have h := Real.log_le_sub_one_of_pos (show 0 < Real.log u / Real.log (u - 1) by positivity)
          rw [Real.log_div hlu.ne' hlu1.ne'] at h
          have : Real.log u / Real.log (u - 1) - 1 = (Real.log u - Real.log (u - 1)) / Real.log (u - 1) := by
            field_simp
          linarith
        have h3 : (Real.log u - Real.log (u - 1)) / Real.log (u - 1) ≤
            (1 / (u - 1)) / (Real.log u / 2) := by
          calc (Real.log u - Real.log (u - 1)) / Real.log (u - 1)
              ≤ (1 / (u - 1)) / Real.log (u - 1) := div_le_div_of_nonneg_right hdiff hlu1.le
            _ ≤ (1 / (u - 1)) / (Real.log u / 2) :=
                div_le_div_of_nonneg_left (div_nonneg zero_le_one (by linarith)) (by linarith) (hlog_half u hu)
        have h4 : (1 / (u - 1)) / (Real.log u / 2) = (2 / (u - 1)) / Real.log u := by field_simp
        have h5 : 2 / (u - 1) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
        have h6 : (2 / (u - 1)) / Real.log u ≤ 1 / Real.log u := div_le_div_of_nonneg_right h5 hlu.le
        linarith
    have hw_b := h1 w hwr
    have hz_b := h1 z (by linarith)
    have hrew : Real.log (Real.log ((z : ℝ) - 1) / Real.log ((w : ℝ) - 1)) -
        Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) =
        (Real.log (Real.log (w : ℝ)) - Real.log (Real.log ((w : ℝ) - 1))) -
        (Real.log (Real.log (z : ℝ)) - Real.log (Real.log ((z : ℝ) - 1))) := by
      rw [Real.log_div hlog_z1_pos.ne' hlog_w1_pos.ne', Real.log_div hlogz.ne' hlogw.ne']; ring
    rw [hrew]
    have hinv_le : 1 / Real.log (z : ℝ) ≤ 1 / Real.log (w : ℝ) :=
      one_div_le_one_div_of_le hlogw (Real.log_le_log (by linarith) hzr)
    have h2log : 2 / Real.log (w : ℝ) = 2 * (1 / Real.log (w : ℝ)) := by ring
    rw [abs_le]
    constructor <;> linarith [hw_b.1, hw_b.2, hz_b.1, hz_b.2, hinv_le, h2log]
  have hlogw_le : Real.log (w : ℝ) ≤ (w : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2w : 2 / ((w : ℝ) - 1) ≤ 2 / Real.log (w : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hlogw hlogw_le
  have h40w : 40 / Real.log ((w : ℝ) - 1) ≤ 80 / Real.log (w : ℝ) := by
    calc 40 / Real.log ((w : ℝ) - 1)
        ≤ 40 / (Real.log (w : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog_w1_ge
      _ = 80 / Real.log (w : ℝ) := by ring
  have htri1 := abs_add_le
    (∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (-Real.log (1 - (1 : ℝ) / (p : ℝ))) -
      recipPrimeSum (w - 1) (z - 1))
    (recipPrimeSum (w - 1) (z - 1) - Real.log (Real.log ((z : ℝ) - 1) / Real.log ((w : ℝ) - 1)))
  have htri2 := abs_add_le
    (∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (-Real.log (1 - (1 : ℝ) / (p : ℝ))) -
      Real.log (Real.log ((z : ℝ) - 1) / Real.log ((w : ℝ) - 1)))
    (Real.log (Real.log ((z : ℝ) - 1) / Real.log ((w : ℝ) - 1)) -
      Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)))
  have heq1 : (∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (-Real.log (1 - (1 : ℝ) / (p : ℝ))) -
      recipPrimeSum (w - 1) (z - 1)) +
      (recipPrimeSum (w - 1) (z - 1) - Real.log (Real.log ((z : ℝ) - 1) / Real.log ((w : ℝ) - 1))) =
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (-Real.log (1 - (1 : ℝ) / (p : ℝ))) -
      Real.log (Real.log ((z : ℝ) - 1) / Real.log ((w : ℝ) - 1)) := by ring
  have heq2 : (∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (-Real.log (1 - (1 : ℝ) / (p : ℝ))) -
      Real.log (Real.log ((z : ℝ) - 1) / Real.log ((w : ℝ) - 1))) +
      (Real.log (Real.log ((z : ℝ) - 1) / Real.log ((w : ℝ) - 1)) -
      Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))) =
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (-Real.log (1 - (1 : ℝ) / (p : ℝ))) -
      Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) := by ring
  rw [heq1] at htri1
  rw [heq2] at htri2
  have hsum90 : 2 / Real.log (w : ℝ) + 80 / Real.log (w : ℝ) + 2 / Real.log (w : ℝ) ≤
      90 / Real.log (w : ℝ) := by
    have h84 : 2 / Real.log (w : ℝ) + 80 / Real.log (w : ℝ) + 2 / Real.log (w : ℝ) =
        84 / Real.log (w : ℝ) := by ring
    rw [h84]
    exact div_le_div_of_nonneg_right (by norm_num) hlogw.le
  linarith

/-- **Mertens Product Ratio Upper & Lower Bounds:** for `0 < η ≤ 1/2`, if `4 ≤ z₀ ≤ w ≤ z`
and `180 / η ≤ log z₀`, then `V(z₀, w) / V(z₀, z) ≤ (1 + η) * (log z / log w)` and
`V(z₀, z) ≥ log z₀ / (2 * log z)`. -/
private lemma Vprod_ratio_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {z₀ w z : ℕ} (hz₀ : 4 ≤ z₀) (h1 : z₀ ≤ w) (h2 : w ≤ z)
    (hlog_z₀ : 180 / η ≤ Real.log (z₀ : ℝ)) :
    Vprod z₀ w / Vprod z₀ z ≤ (1 + η) * (Real.log (z : ℝ) / Real.log (w : ℝ)) ∧
    Real.log (z₀ : ℝ) / (2 * Real.log (z : ℝ)) ≤ Vprod z₀ z := by
  have hlogw : Real.log (z₀ : ℝ) ≤ Real.log (w : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have hlogz0_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z₀ by omega))
  have hlogw_pos : 0 < Real.log (w : ℝ) := by linarith
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have habs := abs_log_Vprod_ratio_le_90 hz₀ h1 h2
  have h90 : 90 / Real.log (w : ℝ) ≤ η / 2 := by
    have h1' : 90 / Real.log (w : ℝ) ≤ 90 / Real.log (z₀ : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hlogz0_pos hlogw
    have h2' : 90 / Real.log (z₀ : ℝ) ≤ η / 2 := by
      rw [div_le_iff₀ hlogz0_pos]
      have h3 : 180 ≤ Real.log (z₀ : ℝ) * η := (div_le_iff₀ hη0).mp hlog_z₀
      linarith
    linarith
  have hexp_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → Real.exp t ≤ 1 + 2 * t := by
    intro t ht0 ht
    have h1 := Real.add_one_le_exp (-t)
    have h2 : 0 < 1 - t := by linarith
    have h3 : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [h3]
    have h4 : (Real.exp (-t))⁻¹ ≤ (1 - t)⁻¹ := inv_anti₀ h2 (by linarith)
    have h5 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_iff_one_le_mul₀' h2]
      nlinarith
    linarith
  constructor
  · have hup : Real.log (Vprod z₀ w / Vprod z₀ z) ≤
        Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) + η / 2 := by
      linarith [(abs_le.mp habs).2]
    have hexp := Real.exp_le_exp.mpr hup
    rw [Real.exp_log (div_pos (Vprod_pos _ _) (Vprod_pos _ _)), Real.exp_add,
      Real.exp_log (div_pos hlogz_pos hlogw_pos)] at hexp
    have h2 := hexp_le (η / 2) (by linarith) (by linarith)
    have : 1 + 2 * (η / 2) = 1 + η := by ring
    rw [this] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (div_pos hlogz_pos hlogw_pos).le
    linarith
  · have habs0 := abs_log_Vprod_ratio_le_90 hz₀ le_rfl (h1.trans h2)
    rw [Vprod_eq_one_of_le le_rfl, one_div] at habs0
    have h90' : 90 / Real.log (z₀ : ℝ) ≤ η / 2 := by
      rw [div_le_iff₀ hlogz0_pos]
      have h3 : 180 ≤ Real.log (z₀ : ℝ) * η := (div_le_iff₀ hη0).mp hlog_z₀
      linarith
    have hup : Real.log ((Vprod z₀ z)⁻¹) ≤
        Real.log (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) + η / 2 := by
      linarith [(abs_le.mp habs0).2]
    have hexp := Real.exp_le_exp.mpr hup
    rw [Real.exp_log (inv_pos.mpr (Vprod_pos _ _)), Real.exp_add,
      Real.exp_log (div_pos hlogz_pos hlogz0_pos)] at hexp
    have h2 := hexp_le (η / 2) (by linarith) (by linarith)
    have hinv : (Vprod z₀ z)⁻¹ ≤ 2 * (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) := by
      have : 1 + 2 * (η / 2) ≤ 2 := by linarith
      have := mul_le_mul_of_nonneg_left this (div_pos hlogz_pos hlogz0_pos).le
      nlinarith
    rw [inv_le_comm₀ (Vprod_pos z₀ z) (by positivity)] at hinv
    refine le_trans ?_ hinv
    field_simp [hlogz_pos.ne', hlogz0_pos.ne']
    rfl

/- ---------------------------------------------------------------------------
Section 2: Pre-Sifted Shifted-Cutoff Rosser Linear Sieve (`B = 3 + c`, `p ≥ z₀`)
--------------------------------------------------------------------------- -/

/-- Admissibility predicate for adding prime `z` to the Rosser support at level `D`. -/
private def rosserCond (z₀ : ℕ) (B : ℝ) (isPlus : Bool) (D : ℝ) (z : ℕ) : Prop :=
  z₀ ≤ z ∧ z.Prime ∧ (if isPlus then (z : ℝ) ^ B < D else (z : ℝ) < D)

/-- The support sets `D⁺(z₀, B, D, z)` and `D⁻(z₀, B, D, z)` of Rosser weights on primes in `[z₀, z)`,
defined by mutual recursion on `z : ℕ`. We store `(d, sgn)` where `sgn ∈ {-1, 1}`. -/
private noncomputable def rosserSupport (z₀ : ℕ) (B : ℝ) : Bool → ℝ → ℕ → Finset (ℕ × ℤ)
  | _, _, 0 => {(1, 1)}
  | isPlus, D, z + 1 =>
    if rosserCond z₀ B isPlus D z then
      rosserSupport z₀ B isPlus D z ∪
        (rosserSupport z₀ B (!isPlus) (D / (z : ℝ)) z).image (fun ds => (ds.1 * z, -ds.2))
    else
      rosserSupport z₀ B isPlus D z

/-- Rosser sieve main-term sum `G(isPlus, z₀, B, D, z) = ∑_{(d, s) ∈ D^±} s / d`. -/
private noncomputable def rosserG (z₀ : ℕ) (B : ℝ) (isPlus : Bool) (D : ℝ) (z : ℕ) : ℝ :=
  ∑ ds ∈ rosserSupport z₀ B isPlus D z, (ds.2 : ℝ) / (ds.1 : ℝ)

/-- Rosser sieve indicator sum `S(isPlus, z₀, B, D, z, m) = ∑_{(d, s) ∈ D^±, d ∣ m} s`. -/
private noncomputable def rosserS (z₀ : ℕ) (B : ℝ) (isPlus : Bool) (D : ℝ) (z m : ℕ) : ℤ :=
  ∑ ds ∈ (rosserSupport z₀ B isPlus D z).filter (fun ds => ds.1 ∣ m), ds.2

/-- Every `(d, s) ∈ rosserSupport z₀ B isPlus D z` has `0 < d`, `s = 1 ∨ s = -1`,
and every prime factor of `d` lies in `[z₀, z)`. -/
private lemma rosserSupport_props (z₀ : ℕ) (B : ℝ) (isPlus : Bool) (D : ℝ) (z : ℕ) :
    ∀ ds ∈ rosserSupport z₀ B isPlus D z,
      0 < ds.1 ∧ (ds.2 = 1 ∨ ds.2 = -1) ∧
      (∀ q : ℕ, q.Prime → q ∣ ds.1 → z₀ ≤ q ∧ q < z) := by
  induction z generalizing isPlus D with
  | zero =>
    intro ds hds
    simp only [rosserSupport, Finset.mem_singleton] at hds
    rcases hds with rfl
    refine ⟨Nat.one_pos, Or.inl rfl, fun q hq hd => ?_⟩
    exact absurd (Nat.le_of_dvd Nat.one_pos hd) (not_le_of_gt hq.one_lt)
  | succ z ih =>
    intro ds hds
    rw [rosserSupport] at hds
    split_ifs at hds with hcond
    · rcases Finset.mem_union.mp hds with h1 | h2
      · obtain ⟨hpos, hsgn, hpf⟩ := ih isPlus D ds h1
        exact ⟨hpos, hsgn, fun q hq hd => ⟨(hpf q hq hd).1, Nat.lt_succ_of_lt (hpf q hq hd).2⟩⟩
      · obtain ⟨ds', hds', rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hpos, hsgn, hpf⟩ := ih (!isPlus) (D / (z : ℝ)) ds' hds'
        refine ⟨Nat.mul_pos hpos hcond.2.1.pos, ?_, fun q hq hd => ?_⟩
        · rcases hsgn with h | h <;> simp [h]
        · rcases hq.dvd_mul.mp hd with hd1 | hd2
          · exact ⟨(hpf q hq hd1).1, Nat.lt_succ_of_lt (hpf q hq hd1).2⟩
          · have hqz : q = z := (Nat.prime_dvd_prime_iff_eq hq hcond.2.1).mp hd2
            subst hqz; exact ⟨hcond.1, Nat.lt_succ_self _⟩
    · obtain ⟨hpos, hsgn, hpf⟩ := ih isPlus D ds hds
      exact ⟨hpos, hsgn, fun q hq hd => ⟨(hpf q hq hd).1, Nat.lt_succ_of_lt (hpf q hq hd).2⟩⟩

/-- Disjointness of the two union pieces in `rosserSupport` at step `z + 1`. -/
private lemma rosserSupport_step_disjoint (z₀ : ℕ) (B : ℝ) (isPlus : Bool) (D : ℝ) (z : ℕ)
    (hzp : z.Prime) :
    Disjoint (rosserSupport z₀ B isPlus D z)
      ((rosserSupport z₀ B (!isPlus) (D / (z : ℝ)) z).image (fun ds => (ds.1 * z, -ds.2))) := by
  rw [Finset.disjoint_left]
  intro ds h1 h2
  obtain ⟨ds', _, rfl⟩ := Finset.mem_image.mp h2
  have hlt := (rosserSupport_props z₀ B isPlus D z (ds'.1 * z, -ds'.2) h1).2.2 z hzp (dvd_mul_left z ds'.1)
  omega

/-- First coordinates in `rosserSupport` are pairwise distinct (each `d` appears at most once). -/
private lemma rosserSupport_fst_inj (z₀ : ℕ) (B : ℝ) (isPlus : Bool) (D : ℝ) (z : ℕ) :
    ∀ ds₁ ∈ rosserSupport z₀ B isPlus D z, ∀ ds₂ ∈ rosserSupport z₀ B isPlus D z,
      ds₁.1 = ds₂.1 → ds₁ = ds₂ := by
  induction z generalizing isPlus D with
  | zero =>
    intro ds₁ h1 ds₂ h2 _
    simp only [rosserSupport, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  | succ z ih =>
    intro ds₁ h1 ds₂ h2 heq
    rw [rosserSupport] at h1 h2
    split_ifs at h1 h2 with hcond
    · rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
      · exact ih isPlus D ds₁ h1a ds₂ h2a heq
      · obtain ⟨ds₂', _, rfl⟩ := Finset.mem_image.mp h2b
        have hlt := (rosserSupport_props z₀ B isPlus D z ds₁ h1a).2.2 z hcond.2.1 (heq ▸ dvd_mul_left z ds₂'.1)
        omega
      · obtain ⟨ds₁', _, rfl⟩ := Finset.mem_image.mp h1b
        have hlt := (rosserSupport_props z₀ B isPlus D z ds₂ h2a).2.2 z hcond.2.1 (heq.symm ▸ dvd_mul_left z ds₁'.1)
        omega
      · obtain ⟨ds₁', h1', rfl⟩ := Finset.mem_image.mp h1b
        obtain ⟨ds₂', h2', rfl⟩ := Finset.mem_image.mp h2b
        have heq' : ds₁'.1 = ds₂'.1 := Nat.eq_of_mul_eq_mul_right hcond.2.1.pos heq
        have h := ih (!isPlus) (D / (z : ℝ)) ds₁' h1' ds₂' h2' heq'
        rw [h]
    · exact ih isPlus D ds₁ h1 ds₂ h2 heq

/-- Every `(d, s) ∈ rosserSupport z₀ B isPlus D z` satisfies `(d : ℝ) < D` whenever `1 < D` and `2 ≤ B`. -/
private lemma rosserSupport_fst_lt (z₀ : ℕ) {B : ℝ} (hB : 2 ≤ B) (isPlus : Bool) {D : ℝ} (hD : 1 < D) (z : ℕ) :
    ∀ ds ∈ rosserSupport z₀ B isPlus D z, (ds.1 : ℝ) < D := by
  induction z generalizing isPlus D with
  | zero =>
    intro ds hds
    simp only [rosserSupport, Finset.mem_singleton] at hds
    rcases hds with rfl; simpa using hD
  | succ z ih =>
    intro ds hds
    rw [rosserSupport] at hds
    split_ifs at hds with hcond
    · rcases Finset.mem_union.mp hds with h1 | h2
      · exact ih isPlus hD ds h1
      · obtain ⟨ds', hds', rfl⟩ := Finset.mem_image.mp h2
        have hzp : (2 : ℝ) ≤ z := by exact_mod_cast hcond.2.1.two_le
        have hzD : (z : ℝ) < D := by
          cases isPlus
          · simpa [rosserCond] using hcond.2.2
          · have hB_lt : (z : ℝ) ^ B < D := by simpa [rosserCond] using hcond.2.2
            have h1 : (z : ℝ) ≤ (z : ℝ) ^ B := by
              calc (z : ℝ) = (z : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (z : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            linarith
        have hD' : 1 < D / (z : ℝ) := (one_lt_div (by linarith)).mpr hzD
        have hlt' := ih (!isPlus) hD' ds' hds'
        rw [Nat.cast_mul]
        exact (lt_div_iff₀ (by linarith)).mp hlt'
    · exact ih isPlus hD ds hds

/-- Cardinality bound: `(rosserSupport z₀ B isPlus D z).card ≤ ⌊D⌋₊` for `1 < D` and `2 ≤ B`. -/
private lemma card_rosserSupport_le (z₀ : ℕ) {B : ℝ} (hB : 2 ≤ B) (isPlus : Bool) {D : ℝ} (hD : 1 < D) (z : ℕ) :
    (rosserSupport z₀ B isPlus D z).card ≤ ⌊D⌋₊ := by
  have hinj : Set.InjOn Prod.fst (rosserSupport z₀ B isPlus D z : Set (ℕ × ℤ)) :=
    fun a ha b hb heq => rosserSupport_fst_inj z₀ B isPlus D z a ha b hb heq
  have hsub : (rosserSupport z₀ B isPlus D z).image Prod.fst ⊆ Finset.Icc 1 ⌊D⌋₊ := by
    intro d hd
    obtain ⟨ds, hds, rfl⟩ := Finset.mem_image.mp hd
    have hpos := (rosserSupport_props z₀ B isPlus D z ds hds).1
    have hlt := rosserSupport_fst_lt z₀ hB isPlus hD z ds hds
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hlt.le⟩
  calc (rosserSupport z₀ B isPlus D z).card
      = ((rosserSupport z₀ B isPlus D z).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 ⌊D⌋₊).card := Finset.card_le_card hsub
    _ = ⌊D⌋₊ := by simp

/-- Step recurrence for `rosserG`. -/
private lemma rosserG_succ (z₀ : ℕ) (B : ℝ) (isPlus : Bool) (D : ℝ) (z : ℕ) :
    rosserG z₀ B isPlus D (z + 1) =
      if rosserCond z₀ B isPlus D z then
        rosserG z₀ B isPlus D z - (1 : ℝ) / (z : ℝ) * rosserG z₀ B (!isPlus) (D / (z : ℝ)) z
      else
        rosserG z₀ B isPlus D z := by
  unfold rosserG
  rw [rosserSupport]
  split_ifs with hcond
  · rw [Finset.sum_union (rosserSupport_step_disjoint z₀ B isPlus D z hcond.2.1)]
    have hinj : Function.Injective (fun ds : ℕ × ℤ => (ds.1 * z, -ds.2)) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hcond.2.1.pos h.1) (neg_inj.mp h.2)
    rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ds _ => ?_
    push_cast
    ring
  · rfl

/-- Step recurrence for `rosserS`. -/
private lemma rosserS_succ (z₀ : ℕ) (B : ℝ) (isPlus : Bool) (D : ℝ) (z m : ℕ) :
    rosserS z₀ B isPlus D (z + 1) m =
      if rosserCond z₀ B isPlus D z ∧ z ∣ m then
        rosserS z₀ B isPlus D z m - rosserS z₀ B (!isPlus) (D / (z : ℝ)) z (m / z)
      else
        rosserS z₀ B isPlus D z m := by
  unfold rosserS
  rw [rosserSupport]
  by_cases hcond : rosserCond z₀ B isPlus D z
  · rw [if_pos hcond, Finset.filter_union, Finset.sum_union]
    · by_cases hzm : z ∣ m
      · rw [if_pos ⟨hcond, hzm⟩]
        have hfilt : ((rosserSupport z₀ B (!isPlus) (D / (z : ℝ)) z).image
            (fun ds => (ds.1 * z, -ds.2))).filter (fun ds => ds.1 ∣ m) =
            ((rosserSupport z₀ B (!isPlus) (D / (z : ℝ)) z).filter (fun ds => ds.1 ∣ m / z)).image
              (fun ds => (ds.1 * z, -ds.2)) := by
          ext ds
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨ds', hds', rfl⟩, hd⟩
            refine ⟨ds', ⟨hds', ?_⟩, rfl⟩
            obtain ⟨k, rfl⟩ := hzm
            rw [Nat.mul_div_cancel_left k hcond.2.1.pos]
            exact (Nat.mul_dvd_mul_iff_right hcond.2.1.pos).mp (by simpa [mul_comm] using hd)
          · rintro ⟨ds', ⟨hds', hd⟩, rfl⟩
            refine ⟨⟨ds', hds', rfl⟩, ?_⟩
            obtain ⟨k, rfl⟩ := hzm
            rw [Nat.mul_div_cancel_left k hcond.2.1.pos] at hd
            simpa [mul_comm] using Nat.mul_dvd_mul_right hd z
        have hinj : Function.Injective (fun ds : ℕ × ℤ => (ds.1 * z, -ds.2)) := by
          intro a b h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Nat.eq_of_mul_eq_mul_right hcond.2.1.pos h.1) (neg_inj.mp h.2)
        rw [hfilt, Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_neg_distrib, sub_eq_add_neg]
      · rw [if_neg (fun h => hzm h.2)]
        have hempty : ((rosserSupport z₀ B (!isPlus) (D / (z : ℝ)) z).image
            (fun ds => (ds.1 * z, -ds.2))).filter (fun ds => ds.1 ∣ m) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ds hds hd
          obtain ⟨ds', _, rfl⟩ := Finset.mem_image.mp hds
          exact hzm ((dvd_mul_left z ds'.1).trans hd)
        rw [hempty, Finset.sum_empty, add_zero]
    · exact (rosserSupport_step_disjoint z₀ B isPlus D z hcond.2.1).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · rw [if_neg hcond, if_neg (fun h => hcond h.1)]

/-- Fundamental sieve inequality: for `z ≤ D` and `m ≥ 1` (`1 ≤ B`),
if `m` is coprime to all primes in `[z₀, z)`, then `S⁺ = S⁻ = 1`;
otherwise `S⁻ ≤ 0 ≤ S⁺`. -/
private lemma rosserS_bounds (z₀ : ℕ) {B : ℝ} (_hB : 2 ≤ B) :
    ∀ (z : ℕ) (isPlus : Bool) (D : ℝ) (m : ℕ),
      (∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → ¬ p ∣ m) →
        rosserS z₀ B isPlus D z m = 1 := by
  intro z isPlus D m hcop
  induction z generalizing isPlus D with
  | zero =>
    simp [rosserS, rosserSupport, Finset.filter_singleton]
  | succ z ih =>
    rw [rosserS_succ]
    split_ifs with hcond
    · exfalso
      exact hcop z hcond.1.1 (Nat.lt_succ_self z) hcond.1.2.1 hcond.2
    · exact ih isPlus D (fun p hp1 hp2 hp => hcop p hp1 (Nat.lt_succ_of_lt hp2) hp)

/-- Core mutual induction: if `∃ p ∈ [z₀, z)` prime with `p ∣ m`, then `S⁺ ≥ 0` (always)
and `S⁻ ≤ 0` (whenever every prime `p ∈ [z₀, z)` satisfies `p < D`). -/
private lemma rosserS_sign (z₀ : ℕ) {B : ℝ} (hB : 2 ≤ B) :
    ∀ (z : ℕ) (isPlus : Bool) (D : ℝ) (m : ℕ),
      (∃ p : ℕ, z₀ ≤ p ∧ p < z ∧ p.Prime ∧ p ∣ m) →
      (if isPlus then 0 ≤ rosserS z₀ B true D z m
       else (∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → (p : ℝ) < D) → rosserS z₀ B false D z m ≤ 0) := by
  intro z
  induction z with
  | zero =>
    intro _ _ _ ⟨p, _, hp, _, _⟩; omega
  | succ z ih =>
    intro isPlus D m hex
    cases isPlus
    · -- `isPlus = false` (lower sieve `S⁻ ≤ 0`)
      intro hltD
      rw [rosserS_succ]
      simp only [Bool.not_false]
      by_cases hzm : z₀ ≤ z ∧ z.Prime ∧ z ∣ m
      · have hzD : (z : ℝ) < D := hltD z hzm.1 (Nat.lt_succ_self z) hzm.2.1
        rw [if_pos ⟨⟨hzm.1, hzm.2.1, by simpa using hzD⟩, hzm.2.2⟩]
        by_cases hex' : ∃ p : ℕ, z₀ ≤ p ∧ p < z ∧ p.Prime ∧ p ∣ m
        · have h1 := ih false D m hex' (fun p hp1 hp2 hp => hltD p hp1 (Nat.lt_succ_of_lt hp2) hp)
          have hex_div : ∃ p : ℕ, z₀ ≤ p ∧ p < z ∧ p.Prime ∧ p ∣ m / z := by
            obtain ⟨p, hp1, hp2, hpp, hpm⟩ := hex'
            refine ⟨p, hp1, hp2, hpp, ?_⟩
            obtain ⟨k, rfl⟩ := hzm.2.2
            rw [Nat.mul_div_cancel_left k hzm.2.1.pos]
            exact (hpp.dvd_mul.mp hpm).resolve_left
              (fun h => absurd ((Nat.prime_dvd_prime_iff_eq hpp hzm.2.1).mp h) (by omega))
          have h2 := ih true (D / (z : ℝ)) (m / z) hex_div
          simp only [ite_true] at h2
          omega
        · push Not at hex'
          have h1 := rosserS_bounds z₀ hB z false D m hex'
          have hcop_div : ∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → ¬ p ∣ m / z := by
            intro p hp1 hp2 hpp hd
            exact hex' p hp1 hp2 hpp (hd.trans (Nat.div_dvd_of_dvd hzm.2.2))
          have h2 := rosserS_bounds z₀ hB z true (D / (z : ℝ)) (m / z) hcop_div
          omega
      · rw [if_neg (fun h => hzm ⟨h.1.1, h.1.2.1, h.2⟩)]
        have hex' : ∃ p : ℕ, z₀ ≤ p ∧ p < z ∧ p.Prime ∧ p ∣ m := by
          obtain ⟨p, hp1, hp2, hpp, hpm⟩ := hex
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp2) with hlt | rfl
          · exact ⟨p, hp1, hlt, hpp, hpm⟩
          · exact absurd ⟨hp1, hpp, hpm⟩ hzm
        exact ih false D m hex' (fun p hp1 hp2 hp => hltD p hp1 (Nat.lt_succ_of_lt hp2) hp)
    · -- `isPlus = true` (upper sieve `S⁺ ≥ 0`)
      simp only [ite_true]
      rw [rosserS_succ]
      simp only [Bool.not_true]
      by_cases hcond : z₀ ≤ z ∧ z.Prime ∧ (z : ℝ) ^ B < D ∧ z ∣ m
      · rw [if_pos ⟨⟨hcond.1, hcond.2.1, by simpa using hcond.2.2.1⟩, hcond.2.2.2⟩]
        have hltD' : ∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → (p : ℝ) < D / (z : ℝ) := by
          intro p hp1 hp2 hpp
          have hpz : (p : ℝ) < z := by exact_mod_cast hp2
          have hz1 : (1 : ℝ) < z := by exact_mod_cast hcond.2.1.one_lt
          have hmul : (p : ℝ) * (z : ℝ) < (z : ℝ) ^ B := by
            calc (p : ℝ) * (z : ℝ) < (z : ℝ) * (z : ℝ) := by nlinarith
              _ = (z : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
              _ ≤ (z : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hz1.le hB
          exact (lt_div_iff₀ (by linarith)).mpr (by linarith [hcond.2.2.1])
        by_cases hex' : ∃ p : ℕ, z₀ ≤ p ∧ p < z ∧ p.Prime ∧ p ∣ m
        · have h1 := ih true D m hex'
          simp only [ite_true] at h1
          have hex_div : ∃ p : ℕ, z₀ ≤ p ∧ p < z ∧ p.Prime ∧ p ∣ m / z := by
            obtain ⟨p, hp1, hp2, hpp, hpm⟩ := hex'
            refine ⟨p, hp1, hp2, hpp, ?_⟩
            obtain ⟨k, rfl⟩ := hcond.2.2.2
            rw [Nat.mul_div_cancel_left k hcond.2.1.pos]
            exact (hpp.dvd_mul.mp hpm).resolve_left
              (fun h => absurd ((Nat.prime_dvd_prime_iff_eq hpp hcond.2.1).mp h) (by omega))
          have h2 := ih false (D / (z : ℝ)) (m / z) hex_div hltD'
          omega
        · push Not at hex'
          have h1 := rosserS_bounds z₀ hB z true D m hex'
          have hcop_div : ∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → ¬ p ∣ m / z := by
            intro p hp1 hp2 hpp hd
            exact hex' p hp1 hp2 hpp (hd.trans (Nat.div_dvd_of_dvd hcond.2.2.2))
          have h2 := rosserS_bounds z₀ hB z false (D / (z : ℝ)) (m / z) hcop_div
          omega
      · rw [if_neg (fun h => hcond ⟨h.1.1, h.1.2.1, by simpa using h.1.2.2, h.2⟩)]
        by_cases hex' : ∃ p : ℕ, z₀ ≤ p ∧ p < z ∧ p.Prime ∧ p ∣ m
        · have h1 := ih true D m hex'
          simpa using h1
        · push Not at hex'
          have h1 := rosserS_bounds z₀ hB z true D m hex'
          omega

/-- Exact non-negative deficits `Δ⁺ = G⁺ - V` and `Δ⁻ = V - G⁻`. -/
private noncomputable def deltaPlus (z₀ : ℕ) (B : ℝ) (D : ℝ) (z : ℕ) : ℝ :=
  rosserG z₀ B true D z - Vprod z₀ z

private noncomputable def deltaMinus (z₀ : ℕ) (B : ℝ) (D : ℝ) (z : ℕ) : ℝ :=
  Vprod z₀ z - rosserG z₀ B false D z

/-- Exact base value `rosserG = 1` when `z ≤ z₀`. -/
private lemma rosserG_eq_one_of_le (z₀ : ℕ) (B : ℝ) (isPlus : Bool) (D : ℝ) {z : ℕ} (hz : z ≤ z₀) :
    rosserG z₀ B isPlus D z = 1 := by
  induction z with
  | zero => simp [rosserG, rosserSupport]
  | succ z ih =>
    rw [rosserG_succ, if_neg (fun (h : rosserCond z₀ B isPlus D z) => by have := h.1; omega)]
    exact ih (by omega)

/-- Exact Buchstab recursion for `deltaPlus` and `deltaMinus` (`z₀ ≤ z`). -/
private lemma deltaPlus_eq_sum (z₀ : ℕ) (B : ℝ) (D : ℝ) {z : ℕ} (hz : z₀ ≤ z) :
    deltaPlus z₀ B D z =
      ∑ p ∈ (Finset.Ico z₀ z).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) *
          (if (p : ℝ) ^ B < D then deltaMinus z₀ B (D / (p : ℝ)) p else Vprod z₀ p) := by
  unfold deltaPlus deltaMinus
  induction z, hz using Nat.le_induction with
  | base =>
    simp [rosserG_eq_one_of_le z₀ B true D le_rfl, Vprod_eq_one_of_le le_rfl]
  | succ m hm ih =>
    have hV : Vprod z₀ (m + 1) =
        if m.Prime then Vprod z₀ m - (1 : ℝ) / (m : ℝ) * Vprod z₀ m else Vprod z₀ m := by
      have hsub := Vprod_sub_Vprod_eq_sum hm (show m ≤ m + 1 by omega)
      have hico : Finset.Ico m (m + 1) = {m} := Nat.Ico_succ_singleton m
      rw [hico, Finset.filter_singleton] at hsub
      split_ifs at hsub ⊢ with hmp
      · rw [Finset.sum_singleton] at hsub; linarith
      · rw [Finset.sum_empty] at hsub; linarith
    have hsum : (Finset.Ico z₀ (m + 1)).filter Nat.Prime =
        if m.Prime then insert m ((Finset.Ico z₀ m).filter Nat.Prime)
        else (Finset.Ico z₀ m).filter Nat.Prime := by
      have hico : Finset.Ico z₀ (m + 1) = insert m (Finset.Ico z₀ m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.filter_insert]
    rw [rosserG_succ, hV, hsum]
    simp only [rosserCond, Bool.not_true, ite_true]
    by_cases hmp : m.Prime
    · simp only [hmp, hm, true_and, ite_true]
      rw [Finset.sum_insert (by simp)]
      split_ifs with hlt
      · linarith
      · linarith
    · simp only [hmp, false_and, and_false, ite_false]
      exact ih

private lemma deltaMinus_eq_sum (z₀ : ℕ) (B : ℝ) (D : ℝ) {z : ℕ} (hz : z₀ ≤ z)
    (hD : ∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → (p : ℝ) < D) :
    deltaMinus z₀ B D z =
      ∑ p ∈ (Finset.Ico z₀ z).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) * deltaPlus z₀ B (D / (p : ℝ)) p := by
  unfold deltaPlus deltaMinus
  induction z, hz using Nat.le_induction with
  | base =>
    simp [rosserG_eq_one_of_le z₀ B false D le_rfl, Vprod_eq_one_of_le le_rfl]
  | succ m hm ih =>
    have hV : Vprod z₀ (m + 1) =
        if m.Prime then Vprod z₀ m - (1 : ℝ) / (m : ℝ) * Vprod z₀ m else Vprod z₀ m := by
      have hsub := Vprod_sub_Vprod_eq_sum hm (show m ≤ m + 1 by omega)
      have hico : Finset.Ico m (m + 1) = {m} := Nat.Ico_succ_singleton m
      rw [hico, Finset.filter_singleton] at hsub
      split_ifs at hsub ⊢ with hmp
      · rw [Finset.sum_singleton] at hsub; linarith
      · rw [Finset.sum_empty] at hsub; linarith
    have hsum : (Finset.Ico z₀ (m + 1)).filter Nat.Prime =
        if m.Prime then insert m ((Finset.Ico z₀ m).filter Nat.Prime)
        else (Finset.Ico z₀ m).filter Nat.Prime := by
      have hico : Finset.Ico z₀ (m + 1) = insert m (Finset.Ico z₀ m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.filter_insert]
    rw [rosserG_succ, hV, hsum]
    simp only [rosserCond, Bool.not_false, Bool.false_eq_true, ite_false]
    have ih' := ih (fun p hp1 hp2 hp => hD p hp1 (Nat.lt_succ_of_lt hp2) hp)
    by_cases hmp : m.Prime
    · have hmD : (m : ℝ) < D := hD m hm (Nat.lt_succ_self m) hmp
      simp only [hmp, hm, hmD, and_self, ite_true]
      rw [Finset.sum_insert (by simp)]
      linarith
    · simp only [hmp, false_and, and_false, ite_false]
      exact ih'

/-- Non-negativity of `deltaPlus` and `deltaMinus` (strong induction on `z`). -/
private lemma delta_nonneg (z₀ : ℕ) {B : ℝ} (hB : 2 ≤ B) :
    ∀ (z : ℕ) (D : ℝ), z₀ ≤ z →
      0 ≤ deltaPlus z₀ B D z ∧
      ((∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → (p : ℝ) < D) → 0 ≤ deltaMinus z₀ B D z) := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro D hz
    constructor
    · rw [deltaPlus_eq_sum z₀ B D hz]
      apply Finset.sum_nonneg
      intro p hp
      have hpm := Finset.mem_filter.mp hp
      have hp1 := (Finset.mem_Ico.mp hpm.1).1
      have hp2 := (Finset.mem_Ico.mp hpm.1).2
      have hpr := hpm.2
      apply mul_nonneg (by positivity)
      split_ifs with hltB
      · refine (ih p hp2 (D / (p : ℝ)) hp1).2 fun q hq1 hq2 hqp => ?_
        have hqp_r : (q : ℝ) < p := by exact_mod_cast hq2
        have hp1_r : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
        have hmul : (q : ℝ) * (p : ℝ) < (p : ℝ) ^ B := by
          calc (q : ℝ) * (p : ℝ) < (p : ℝ) * (p : ℝ) := by nlinarith
            _ = (p : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
            _ ≤ (p : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hp1_r.le hB
        exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
      · exact (Vprod_pos z₀ p).le
    · intro hD
      rw [deltaMinus_eq_sum z₀ B D hz hD]
      apply Finset.sum_nonneg
      intro p hp
      have hpm := Finset.mem_filter.mp hp
      have hp1 := (Finset.mem_Ico.mp hpm.1).1
      have hp2 := (Finset.mem_Ico.mp hpm.1).2
      apply mul_nonneg (by positivity)
      exact (ih p hp2 (D / (p : ℝ)) hp1).1

/-- Stopping property of `rosserG true`: if `w ≤ z` and every prime `p ∈ [w, z)` has `p ^ B ≥ D`,
then `rosserG z₀ B true D z = rosserG z₀ B true D w`. -/
private lemma rosserG_true_eq_of_cutoff (z₀ : ℕ) (B : ℝ) (D : ℝ) {w z : ℕ} (hwz : w ≤ z)
    (hcut : ∀ p : ℕ, w ≤ p → p < z → p.Prime → D ≤ (p : ℝ) ^ B) :
    rosserG z₀ B true D z = rosserG z₀ B true D w := by
  induction z, hwz using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [rosserG_succ, if_neg, ih (fun p hp1 hp2 hp => hcut p hp1 (Nat.lt_succ_of_lt hp2) hp)]
    rintro ⟨_, hmp, hlt⟩
    simp only [ite_true] at hlt
    exact not_lt_of_ge (hcut m hm (Nat.lt_succ_self m) hmp) hlt

/- ---------------------------------------------------------------------------
Section 3A: Monotone Fixed-Point Iteration `(P₀, Q₀)`
--------------------------------------------------------------------------- -/

/-- Elementary exponential integral `∫ u in Ioi s, exp (-a * (u - 1)) = exp (a * (1 - s)) / a`. -/
private lemma integral_exp_neg_sub_one_Ioi {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∫ u in Set.Ioi s, Real.exp (-a * (u - 1)) = Real.exp (a * (1 - s)) / a := by
  have hrew : (fun u : ℝ => Real.exp (-a * (u - 1))) =
      fun u => Real.exp a * Real.exp ((-a) * u) := by
    ext u
    rw [← Real.exp_add]
    congr 1; ring
  rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by linarith) s]
  have h1 : Real.exp a * Real.exp (-a * s) = Real.exp (a * (1 - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp a * (-Real.exp (-a * s) / -a)
      = (Real.exp a * Real.exp (-a * s)) / a := by ring
    _ = Real.exp (a * (1 - s)) / a := by rw [h1]

/-- Integrability of `u ↦ exp (-a * (u - 1))` on `Ioi s` for `a > 0`. -/
private lemma integrableOn_exp_neg_sub_one_Ioi {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * (u - 1))) (Set.Ioi s) := by
  have hrew : (fun u : ℝ => Real.exp (-a * (u - 1))) =
      fun u => Real.exp a * Real.exp ((-a) * u) := by
    ext u; rw [← Real.exp_add]; congr 1; ring
  rw [hrew]
  exact (integrableOn_exp_mul_Ioi (by linarith) s).const_mul _

/-- Integrability on `Ioi s` via domination by `C * exp (-a * u)`. -/
private lemma integrableOn_of_bound_exp {f : ℝ → ℝ} {C a s : ℝ} (ha : 0 < a)
    (hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi s)))
    (hb : ∀ u ∈ Set.Ioi s, 0 ≤ f u ∧ f u ≤ C * Real.exp (-a * u)) :
    IntegrableOn f (Set.Ioi s) := by
  have hneg : -a < 0 := by linarith
  refine ((integrableOn_exp_mul_Ioi hneg s).const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (hb u hu).1]
  exact (hb u hu).2

/-- Splitting an improper `Ioi` integral into `[a, b]` plus `Ioi b`. -/
private lemma integral_Ioi_eq_interval_add_Ioi {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ioi a)) :
    ∫ u in Set.Ioi a, f u = (∫ u in a..b, f u) + ∫ u in Set.Ioi b, f u := by
  have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨h, hxb⟩
      · exact Or.inr (lt_of_not_ge hxb)
    · rintro (⟨h, _⟩ | h)
      · exact h
      · linarith
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2 h2
  have h1 : IntegrableOn f (Set.Ioc a b) := hf.mono_set (fun x hx => hx.1)
  have h2 : IntegrableOn f (Set.Ioi b) := hf.mono_set (fun x hx => lt_of_le_of_lt hab hx)
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi h1 h2,
    intervalIntegral.integral_of_le hab]

/-- Interval integrability on `[a, b]` from `IntegrableOn f (Ioi a)` when `a ≤ b`. -/
private lemma intervalIntegrable_of_integrableOn_Ioi {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ioi a)) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hf.mono_set (fun u hu => hu.1)

/-- Continuity of the primitive `s ↦ ∫ u in a..s, f u` on `[a, ∞)` from `IntegrableOn f (Ioi a)`. -/
private lemma continuousOn_intervalIntegral_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Set.Ioi a)) :
    ContinuousOn (fun s => ∫ u in a..s, f u) (Set.Ici a) := by
  intro s hs
  have hs_le : a ≤ s + 1 := by linarith [hs.out]
  have hint : IntegrableOn f (Set.uIcc a (s + 1)) := by
    rw [Set.uIcc_of_le hs_le]
    exact (hf.mono_set (fun u (hu : u ∈ Set.Ioc a (s + 1)) => hu.1)).congr_set_ae Ioc_ae_eq_Icc.symm
  have hc : ContinuousOn (fun x => ∫ u in a..x, f u) (Set.uIcc a (s + 1)) :=
    intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le hs_le] at hc
  have hmem : Set.Icc a (s + 1) ∈ nhdsWithin s (Set.Ici a) := by
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici a) (Iio_mem_nhds (by linarith : s < s + 1))) ?_
    intro x hx
    exact ⟨hx.1, le_of_lt hx.2⟩
  exact (hc s ⟨hs.out, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Continuity of the tail integral `s ↦ ∫ u in Ioi s, f u` on `[a, ∞)`. -/
private lemma continuousOn_integral_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Set.Ioi a)) :
    ContinuousOn (fun s => ∫ u in Set.Ioi s, f u) (Set.Ici a) := by
  have heq : Set.EqOn (fun s => ∫ u in Set.Ioi s, f u)
      (fun s => (∫ u in Set.Ioi a, f u) - ∫ u in a..s, f u) (Set.Ici a) := by
    intro s hs
    have hsplit := integral_Ioi_eq_interval_add_Ioi hs.out hf
    linarith
  exact (continuousOn_const.sub (continuousOn_intervalIntegral_Ici hf)).congr heq

/-- Gluing `ContinuousOn f (Icc a b)` and `ContinuousOn f (Ici b)` into `ContinuousOn f (Ici a)`. -/
private lemma continuousOn_Ici_of_Icc_Ici {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : ContinuousOn f (Set.Icc a b)) (h2 : ContinuousOn f (Set.Ici b)) :
    ContinuousOn f (Set.Ici a) := by
  intro s hs
  by_cases hlt : s < b
  · have hmem : Set.Icc a b ∈ nhdsWithin s (Set.Ici a) := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici a) (Iio_mem_nhds hlt)) ?_
      intro x hx; exact ⟨hx.1, le_of_lt hx.2⟩
    exact (h1 s ⟨hs.out, le_of_lt hlt⟩).mono_of_mem_nhdsWithin hmem
  · by_cases heq : s = b
    · subst heq
      have hunion : Set.Ici a = Set.Icc a s ∪ Set.Ici s := by
        ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
        constructor
        · intro h; by_cases hx : x ≤ s; exact Or.inl ⟨h, hx⟩; exact Or.inr (le_of_not_ge hx)
        · rintro (⟨h, _⟩ | h); exact h; linarith
      rw [hunion]
      exact (h1 s ⟨hab, le_rfl⟩).union (h2 s (Set.self_mem_Ici))
    · have hgt : b < s := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hmem : Set.Ici b ∈ nhdsWithin s (Set.Ici a) := by
        refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici a) (Ioi_mem_nhds hgt)) ?_
        intro x hx; exact le_of_lt hx.2.out
      exact (h2 s (le_of_lt hgt)).mono_of_mem_nhdsWithin hmem

/-- Derivative of the tail integral `s ↦ ∫ u in Ioi s, f u` is `-f s` where `f` is continuous. -/
private lemma hasDerivAt_integral_Ioi {f : ℝ → ℝ} {a s : ℝ} (has : a < s)
    (hf_int : IntegrableOn f (Set.Ioi a))
    (hf_cont : ContinuousOn f (Set.Ioi a)) :
    HasDerivAt (fun x => ∫ u in Set.Ioi x, f u) (-f s) s := by
  have heq : (fun x => ∫ u in Set.Ioi x, f u) =ᶠ[nhds s]
      (fun x => (∫ u in Set.Ioi a, f u) - ∫ u in a..x, f u) := by
    filter_upwards [Ioi_mem_nhds has] with x hx
    have hsplit := integral_Ioi_eq_interval_add_Ioi (le_of_lt hx) hf_int
    linarith
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hftc : HasDerivAt (fun x => ∫ u in a..x, f u) (f s) s := by
    refine intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_of_integrableOn_Ioi (le_of_lt has) hf_int)
      ⟨Set.Ioi a, isOpen_Ioi.mem_nhds has, hf_cont.aestronglyMeasurable measurableSet_Ioi⟩
      (hf_cont.continuousAt (isOpen_Ioi.mem_nhds has))
  have hsub := hftc.const_sub (∫ u in Set.Ioi a, f u)
  simpa using hsub

/-- Initial super-solution `Q_init(s) = 100 * exp (-s)`. -/
private noncomputable def Qinit (s : ℝ) : ℝ := 100 * Real.exp (-s)

/-- Linear sieve operator `T_P(Q)`. -/
private noncomputable def stepP (Q : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 3 ≤ s then
    (1 / s) * ∫ u in Set.Ioi s, Q (u - 1)
  else
    (3 / s) * (1 + (1 / 3) * ∫ u in Set.Ioi (3 : ℝ), Q (u - 1)) - 1

/-- Linear sieve operator `T_Q(P)`. -/
private noncomputable def stepQ (P : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / s) * ∫ u in Set.Ioi s, P (u - 1)

/-- Monotone descending iteration `(Qseq n, Pseq n)` from `Qinit`. -/
private noncomputable def Qseq : ℕ → ℝ → ℝ
  | 0 => Qinit
  | n + 1 => stepQ (stepP (Qseq n))

private noncomputable def Pseq (n : ℕ) : ℝ → ℝ := stepP (Qseq n)

/-- Elementary numeric constants from `Real.exp_one_lt_d9` and `Real.exp_one_gt_d9`. -/
private lemma exp_one_bounds : (2718 / 1000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 272 / 100 := by
  constructor
  · exact lt_trans (by norm_num) Real.exp_one_gt_d9
  · exact lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma log_three_lt_eleven_tenths : Real.log 3 < 11 / 10 := by
  have he := exp_one_bounds.1
  have hpow : (3 : ℝ) ^ 10 < (Real.exp 1) ^ 11 := by
    calc (3 : ℝ) ^ 10 = 59049 := by norm_num
      _ < (2718 / 1000 : ℝ) ^ 11 := by norm_num
      _ < (Real.exp 1) ^ 11 := by gcongr
  rw [← Real.exp_nat_mul] at hpow
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

/-- Key convexity bound: `s * exp (-s) ≥ exp (-3) * (9 - 2 * s)` for all `s ≥ 2`. -/
private lemma mul_exp_neg_ge_tangent {s : ℝ} (hs : 2 ≤ s) :
    Real.exp (-3) * (9 - 2 * s) ≤ s * Real.exp (-s) := by
  have hiff : Real.exp (-3) * (9 - 2 * s) ≤ s * Real.exp (-s) ↔
      0 ≤ s * Real.exp (3 - s) - (9 - 2 * s) := by
    have hepos : 0 < Real.exp 3 := Real.exp_pos 3
    have hmul : Real.exp 3 * (s * Real.exp (-s) - Real.exp (-3) * (9 - 2 * s)) =
        s * Real.exp (3 - s) - (9 - 2 * s) := by
      have h1 : Real.exp 3 * Real.exp (-s) = Real.exp (3 - s) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      have h2 : Real.exp 3 * Real.exp (-3) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp 3 * (s * Real.exp (-s) - Real.exp (-3) * (9 - 2 * s))
          = s * (Real.exp 3 * Real.exp (-s)) - (Real.exp 3 * Real.exp (-3)) * (9 - 2 * s) := by ring
        _ = s * Real.exp (3 - s) - (9 - 2 * s) := by rw [h1, h2]; ring
    constructor
    · intro h; rw [← hmul]; exact mul_nonneg hepos.le (by linarith)
    · intro h
      have h' : 0 ≤ Real.exp 3 * (s * Real.exp (-s) - Real.exp (-3) * (9 - 2 * s)) := by
        rwa [hmul]
      nlinarith
  rw [hiff]
  let f : ℝ → ℝ := fun x => x * Real.exp (3 - x) - (9 - 2 * x)
  let f' : ℝ → ℝ := fun x => (1 - x) * Real.exp (3 - x) + 2
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 3 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 3
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (3 - t)) (Real.exp (3 - x) * (-1)) x :=
      (Real.hasDerivAt_exp (3 - x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => t * Real.exp (3 - t))
        (1 * Real.exp (3 - x) + x * (Real.exp (3 - x) * (-1))) x :=
      (hasDerivAt_id x).mul h2
    have h4 : HasDerivAt (fun t : ℝ => (9 : ℝ) - 2 * t) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).const_sub 9
    exact (h3.sub h4).congr_deriv (by simp only [f']; ring)
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' ((x - 2) * Real.exp (3 - x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 3 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 3
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (3 - t)) (Real.exp (3 - x) * (-1)) x :=
      (Real.hasDerivAt_exp (3 - x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h4 : HasDerivAt (fun t : ℝ => (1 - t) * Real.exp (3 - t) + 2)
        ((-1) * Real.exp (3 - x) + (1 - x) * (Real.exp (3 - x) * (-1))) x :=
      (h3.mul h2).add_const 2
    exact h4.congr_deriv (by ring)
  have hf'_mono : MonotoneOn f' (Set.Ici (2 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2) ?_ ?_ ?_
    · exact fun x _ => (hf'_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf'_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf'_deriv x).deriv]
      have hx2 : 2 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hf3 : f 3 = 0 := by simp [f]; norm_num
  have hf'3 : f' 3 = 0 := by simp [f']; ring
  change 0 ≤ f s
  rw [← hf3]
  by_cases hs3 : s ≤ 3
  · have hanti : AntitoneOn f (Set.Icc (2 : ℝ) 3) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 2 3) ?_ ?_ ?_
      · exact fun x _ => (hf_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hf_deriv x).deriv, ← hf'3]
        have hx' : x ∈ Set.Ioo (2 : ℝ) 3 := by simpa [interior_Icc] using hx
        exact hf'_mono (le_of_lt hx'.1) (by norm_num : (3 : ℝ) ∈ Set.Ici 2) (le_of_lt hx'.2)
    exact hanti ⟨hs, hs3⟩ ⟨by norm_num, le_rfl⟩ hs3
  · have hmono : MonotoneOn f (Set.Ici (3 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 3) ?_ ?_ ?_
      · exact fun x _ => (hf_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hf_deriv x).deriv, ← hf'3]
        have hx3 : 3 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        exact hf'_mono (by norm_num : (3 : ℝ) ∈ Set.Ici 2) (show 2 ≤ x by linarith) hx3
    exact hmono Set.self_mem_Ici (le_of_lt (lt_of_not_ge hs3)) (le_of_lt (lt_of_not_ge hs3))

/-- Base super-solution step: `Qseq 1 s ≤ Qseq 0 s` for all `s ≥ 2`. -/
private lemma Qseq_one_le_zero {s : ℝ} (hs : 2 ≤ s) : Qseq 1 s ≤ Qseq 0 s := by
  have hPinit_ge3 : ∀ t : ℝ, 3 ≤ t → stepP Qinit t = (100 * Real.exp 1 / t) * Real.exp (-t) := by
    intro t ht
    simp only [stepP, if_pos ht, Qinit, integral_const_mul]
    rw [show (fun u : ℝ => Real.exp (-(u - 1))) = fun u => Real.exp (-1 * (u - 1)) by
      ext u; congr 1; ring]
    rw [integral_exp_neg_sub_one_Ioi zero_lt_one t]
    have h1 : Real.exp (1 * (1 - t)) = Real.exp 1 * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]; ring
  have hP3 : stepP Qinit 3 = (100 / 3) * Real.exp (-2) := by
    rw [hPinit_ge3 3 le_rfl]
    have h1 : Real.exp 1 * Real.exp (-3) = Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (100 * Real.exp 1 / 3) * Real.exp (-3)
        = (100 / 3) * (Real.exp 1 * Real.exp (-3)) := by ring
      _ = (100 / 3) * Real.exp (-2) := by rw [h1]
  have hPinit_le_ge3 : ∀ t : ℝ, 3 ≤ t →
      stepP Qinit t ≤ (100 * Real.exp 1 / 3) * Real.exp (-t) := by
    intro t ht
    rw [hPinit_ge3 t ht]
    have hdiv : 100 * Real.exp 1 / t ≤ 100 * Real.exp 1 / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) ht
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have hPinit_nonneg : ∀ t : ℝ, 1 ≤ t → 0 ≤ stepP Qinit t := by
    intro t ht
    by_cases ht3 : 3 ≤ t
    · rw [hPinit_ge3 t ht3]; positivity
    · simp only [stepP, if_neg ht3]
      have h3 : (1 / 3) * ∫ u in Set.Ioi (3 : ℝ), Qinit (u - 1) = stepP Qinit 3 := by
        simp [stepP]
      rw [h3, hP3]
      have h3t : 1 ≤ 3 / t := (one_le_div (by linarith)).mpr (le_of_lt (lt_of_not_ge ht3))
      have hp3 : 0 ≤ (100 / 3 : ℝ) * Real.exp (-2) := by positivity
      nlinarith
  have hPinit_int_4 : IntegrableOn (fun u => stepP Qinit (u - 1)) (Set.Ioi (4 : ℝ)) := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ => stepP Qinit (u - 1)) (volume.restrict (Set.Ioi (4 : ℝ))) := by
      have heq : Set.EqOn (fun u : ℝ => stepP Qinit (u - 1))
          (fun u => (100 * Real.exp 1 / (u - 1)) * Real.exp (-(u - 1))) (Set.Ioi (4 : ℝ)) := by
        intro u hu; exact hPinit_ge3 (u - 1) (by linarith [hu.out])
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ContinuousOn.congr (by
        refine (ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
          (fun u hu => by show u - 1 ≠ 0; linarith [hu.out])).mul
          (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).continuousOn) heq
    refine integrableOn_of_bound_exp (C := 100 * Real.exp 2 / 3) (a := 1) zero_lt_one hmeas ?_
    intro u hu
    have hu4 : 4 < u := hu
    refine ⟨hPinit_nonneg (u - 1) (by linarith), ?_⟩
    calc stepP Qinit (u - 1)
        ≤ (100 * Real.exp 1 / 3) * Real.exp (-(u - 1)) := hPinit_le_ge3 (u - 1) (by linarith)
      _ = (100 * Real.exp 2 / 3) * Real.exp (-1 * u) := by
          have : Real.exp 1 * Real.exp (-(u - 1)) = Real.exp 2 * Real.exp (-1 * u) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linarith
  have hI4_le : ∫ u in Set.Ioi (4 : ℝ), stepP Qinit (u - 1) ≤ (100 / 3) * Real.exp (-2) := by
    have hle : ∫ u in Set.Ioi (4 : ℝ), stepP Qinit (u - 1) ≤
        ∫ u in Set.Ioi (4 : ℝ), (100 * Real.exp 1 / 3) * Real.exp (-1 * (u - 1)) := by
      refine setIntegral_mono_on hPinit_int_4 ((integrableOn_exp_neg_sub_one_Ioi zero_lt_one 4).const_mul _)
        measurableSet_Ioi fun u hu => ?_
      have h := hPinit_le_ge3 (u - 1) (by linarith [hu.out])
      simpa [neg_one_mul] using h
    rw [integral_const_mul, integral_exp_neg_sub_one_Ioi zero_lt_one 4] at hle
    have h1 : Real.exp 1 * Real.exp (1 * (1 - 4)) = Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ∫ u in Set.Ioi (4 : ℝ), stepP Qinit (u - 1)
        ≤ (100 * Real.exp 1 / 3) * (Real.exp (1 * (1 - 4)) / 1) := hle
      _ = (100 / 3) * (Real.exp 1 * Real.exp (1 * (1 - 4))) := by ring
      _ = (100 / 3) * Real.exp (-2) := by rw [h1]
  change (1 / s) * ∫ u in Set.Ioi s, stepP Qinit (u - 1) ≤ 100 * Real.exp (-s)
  by_cases hs4 : 4 ≤ s
  · have hle : ∫ u in Set.Ioi s, stepP Qinit (u - 1) ≤
        ∫ u in Set.Ioi s, (100 * Real.exp 1 / 3) * Real.exp (-1 * (u - 1)) := by
      refine setIntegral_mono_on (hPinit_int_4.mono_set (fun x hx => lt_of_le_of_lt hs4 hx))
        ((integrableOn_exp_neg_sub_one_Ioi zero_lt_one s).const_mul _)
        measurableSet_Ioi fun u hu => ?_
      have h := hPinit_le_ge3 (u - 1) (by linarith [hu.out])
      simpa [neg_one_mul] using h
    rw [integral_const_mul, integral_exp_neg_sub_one_Ioi zero_lt_one s] at hle
    have he2 : Real.exp 1 * Real.exp (1 * (1 - s)) = (Real.exp 1) ^ 2 * Real.exp (-s) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he_lt : (Real.exp 1) ^ 2 < 12 := by
      have := exp_one_bounds.2
      nlinarith [Real.exp_pos 1]
    have h1s : 1 / s ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hs4
    calc (1 / s) * ∫ u in Set.Ioi s, stepP Qinit (u - 1)
        ≤ (1 / 4) * ((100 * Real.exp 1 / 3) * (Real.exp (1 * (1 - s)) / 1)) := by
          refine mul_le_mul h1s hle ?_ (by norm_num)
          exact setIntegral_nonneg measurableSet_Ioi fun u hu => hPinit_nonneg (u - 1) (by linarith [hu.out])
      _ = ((Real.exp 1) ^ 2 / 12) * (100 * Real.exp (-s)) := by
          have : (1 / 4 : ℝ) * ((100 * Real.exp 1 / 3) * (Real.exp (1 * (1 - s)) / 1)) =
              (100 / 12) * (Real.exp 1 * Real.exp (1 * (1 - s))) := by ring
          rw [this, he2]; ring
      _ ≤ 1 * (100 * Real.exp (-s)) := by
          gcongr; linarith
      _ = 100 * Real.exp (-s) := one_mul _
  · have hs_le4 : s ≤ 4 := le_of_not_ge hs4
    set K : ℝ := 3 * (1 + (100 / 3) * Real.exp (-2))
    have hK_pos : 0 < K := by positivity
    have hP_lt4 : ∀ u : ℝ, u ∈ Set.Ico s 4 → stepP Qinit (u - 1) = K / (u - 1) - 1 := by
      intro u hu
      have hu3 : ¬ (3 ≤ u - 1) := by linarith [hu.2]
      simp only [stepP, if_neg hu3]
      have h3 : (1 / 3) * ∫ v in Set.Ioi (3 : ℝ), Qinit (v - 1) = stepP Qinit 3 := by
        simp [stepP]
      rw [h3, hP3]
      simp only [K]; ring
    have hIoc_int : IntegrableOn (fun u => stepP Qinit (u - 1)) (Set.Ioc s 4) := by
      have hcont : ContinuousOn (fun u : ℝ => K / (u - 1) - 1) (Set.Icc s 4) :=
        (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
          (fun u hu => by show u - 1 ≠ 0; linarith [hu.1])).sub continuousOn_const
      have hcont_int := (hcont.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
      refine hcont_int.congr_fun_ae ?_
      have hae : ∀ᵐ u ∂volume.restrict (Set.Ioc s 4), u ∈ Set.Ioc s 4 ∧ u ≠ (4 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (show ∀ᵐ u : ℝ ∂volume, u ≠ (4 : ℝ) by rw [ae_iff]; simp)] with u h1 h2
        exact ⟨h1, h2⟩
      filter_upwards [hae] with u ⟨hu, hu4⟩
      exact (hP_lt4 u ⟨le_of_lt hu.1, lt_of_le_of_ne hu.2 hu4⟩).symm
    have hI_s_int : IntegrableOn (fun u => stepP Qinit (u - 1)) (Set.Ioi s) := by
      have hunion : Set.Ioi s = Set.Ioc s 4 ∪ Set.Ioi 4 := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h; by_cases h4 : x ≤ 4; exact Or.inl ⟨h, h4⟩; exact Or.inr (lt_of_not_ge h4)
        · rintro (⟨h, _⟩ | h); exact h; linarith
      rw [hunion]
      exact hIoc_int.union hPinit_int_4
    have hsplit := integral_Ioi_eq_interval_add_Ioi hs_le4 hI_s_int
    have hint_s4 : ∫ u in s..4, stepP Qinit (u - 1) ≤ K * (Real.log 3 - Real.log (s - 1)) := by
      have hcongr : ∫ u in s..4, stepP Qinit (u - 1) = ∫ u in s..4, (K / (u - 1) - 1) := by
        rw [intervalIntegral.integral_of_le hs_le4, intervalIntegral.integral_of_le hs_le4]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae : ∀ᵐ u ∂volume, u ≠ (4 : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hae] with u hu4 hu
        exact hP_lt4 u ⟨le_of_lt hu.1, lt_of_le_of_ne hu.2 hu4⟩
      rw [hcongr]
      have h1 : ∫ u in s..4, (K / (u - 1) - 1) ≤ ∫ u in s..4, K / (u - 1) := by
        refine intervalIntegral.integral_mono_on hs_le4 ?_ ?_ (fun u _ => by linarith)
        · exact ((continuousOn_const.div (continuousOn_id.sub continuousOn_const)
            (fun u hu => by show u - 1 ≠ 0; linarith [hu.1])).sub continuousOn_const).intervalIntegrable_of_Icc hs_le4
        · exact (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
            (fun u hu => by show u - 1 ≠ 0; linarith [hu.1])).intervalIntegrable_of_Icc hs_le4
      have h2 : ∫ u in s..4, K / (u - 1) = K * (Real.log 3 - Real.log (s - 1)) := by
        have hderiv : ∀ u ∈ Set.uIcc s 4, HasDerivAt (fun x => K * Real.log (x - 1)) (K / (u - 1)) u := by
          intro u hu
          have hu1 : u - 1 ≠ 0 := by
            rw [Set.uIcc_of_le hs_le4] at hu; linarith [hu.1]
          have hd : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (u - 1)) u := by
            simpa using ((hasDerivAt_id u).sub_const 1).log hu1
          exact (hd.const_mul K).congr_deriv (by rw [mul_one_div])
        have hint : IntervalIntegrable (fun u => K / (u - 1)) volume s 4 :=
          (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
            (fun u hu => by show u - 1 ≠ 0; linarith [hu.1])).intervalIntegrable_of_Icc hs_le4
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        norm_num; ring
      linarith
    -- Concavity of log on [1, 3]: log (s - 1) ≥ ((s - 2) / 2) * log 3, so log 3 - log (s - 1) ≤ ((4 - s) / 2) * log 3
    have hlog_conc : Real.log 3 - Real.log (s - 1) ≤ ((4 - s) / 2) * Real.log 3 := by
      have hcomb : ((4 - s) / 2) • (1 : ℝ) + ((s - 2) / 2) • (3 : ℝ) = s - 1 := by
        simp only [smul_eq_mul]; ring
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (show (0 : ℝ) ≤ (4 - s) / 2 by linarith) (show (0 : ℝ) ≤ (s - 2) / 2 by linarith)
        (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
      linarith
    -- Linear comparison at endpoints s = 2 and s = 4 against 100 * exp (-3) * (9 - 2 * s)
    have hlin_le : K * (((4 - s) / 2) * Real.log 3) + (100 / 3) * Real.exp (-2) ≤
        100 * Real.exp (-3) * (9 - 2 * s) := by
      have he_lt := exp_one_bounds.2
      have hlog3_lt := log_three_lt_eleven_tenths
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hepos3 : 0 < Real.exp 3 := Real.exp_pos 3
      have h_at4 : (100 / 3 : ℝ) * Real.exp (-2) ≤ 100 * Real.exp (-3) := by
        have h1 : Real.exp (-2) = Real.exp 1 * Real.exp (-3) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1]
        have : (100 / 3 : ℝ) * Real.exp 1 ≤ 100 := by linarith
        calc (100 / 3 : ℝ) * (Real.exp 1 * Real.exp (-3))
            = ((100 / 3 : ℝ) * Real.exp 1) * Real.exp (-3) := by ring
          _ ≤ 100 * Real.exp (-3) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      have h_at2 : K * Real.log 3 + (100 / 3) * Real.exp (-2) ≤ 500 * Real.exp (-3) := by
        have hmul : Real.exp 3 * (K * Real.log 3 + (100 / 3) * Real.exp (-2)) ≤
            Real.exp 3 * (500 * Real.exp (-3)) := by
          have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
          have h1 : Real.exp 3 * Real.exp (-2) = Real.exp 1 := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp 3 * Real.exp (-3) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hrew : Real.exp 3 * (K * Real.log 3 + (100 / 3) * Real.exp (-2)) =
              (3 * (Real.exp 1) ^ 3 + 100 * Real.exp 1) * Real.log 3 + (100 / 3) * Real.exp 1 := by
            simp only [K]
            calc Real.exp 3 * (3 * (1 + 100 / 3 * Real.exp (-2)) * Real.log 3 + 100 / 3 * Real.exp (-2))
                = (3 * Real.exp 3 + 100 * (Real.exp 3 * Real.exp (-2))) * Real.log 3 +
                  (100 / 3) * (Real.exp 3 * Real.exp (-2)) := by ring
              _ = (3 * (Real.exp 1) ^ 3 + 100 * Real.exp 1) * Real.log 3 + (100 / 3) * Real.exp 1 := by
                  rw [h1, he3]
          rw [hrew, show Real.exp 3 * (500 * Real.exp (-3)) = 500 * (Real.exp 3 * Real.exp (-3)) by ring, h2, mul_one]
          have he3_lt : (Real.exp 1) ^ 3 < (272 / 100 : ℝ) ^ 3 := by gcongr
          have hpos_coef : 0 < 3 * (Real.exp 1) ^ 3 + 100 * Real.exp 1 := by positivity
          calc (3 * (Real.exp 1) ^ 3 + 100 * Real.exp 1) * Real.log 3 + (100 / 3) * Real.exp 1
              ≤ (3 * (272 / 100 : ℝ) ^ 3 + 100 * (272 / 100)) * (11 / 10) + (100 / 3) * (272 / 100) := by
                have hA : 3 * (Real.exp 1) ^ 3 + 100 * Real.exp 1 ≤
                    3 * (272 / 100 : ℝ) ^ 3 + 100 * (272 / 100) := by linarith
                nlinarith
            _ ≤ 500 := by norm_num
        exact le_of_mul_le_mul_left hmul hepos3
      have hcomb : K * (((4 - s) / 2) * Real.log 3) + (100 / 3) * Real.exp (-2) =
          ((4 - s) / 2) * (K * Real.log 3 + (100 / 3) * Real.exp (-2)) +
          ((s - 2) / 2) * ((100 / 3) * Real.exp (-2)) := by ring
      have hcomb_rhs : 100 * Real.exp (-3) * (9 - 2 * s) =
          ((4 - s) / 2) * (500 * Real.exp (-3)) + ((s - 2) / 2) * (100 * Real.exp (-3)) := by ring
      rw [hcomb, hcomb_rhs]
      nlinarith
    have htot : ∫ u in Set.Ioi s, stepP Qinit (u - 1) ≤ s * (100 * Real.exp (-s)) := by
      have htan := mul_exp_neg_ge_tangent hs
      have hKm : K * (Real.log 3 - Real.log (s - 1)) ≤ K * (((4 - s) / 2) * Real.log 3) :=
        mul_le_mul_of_nonneg_left hlog_conc hK_pos.le
      linarith
    calc (1 / s) * ∫ u in Set.Ioi s, stepP Qinit (u - 1)
        ≤ (1 / s) * (s * (100 * Real.exp (-s))) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = 100 * Real.exp (-s) := by field_simp

/-- Inductive bundle of properties for `Qseq n` and `Pseq n`:
bounds, antitone, continuity, and monotone descent `Qseq (n+1) ≤ Qseq n`. -/
private lemma PQseq_props (n : ℕ) :
    (∀ s : ℝ, 2 ≤ s → 0 ≤ Qseq n s ∧ Qseq n s ≤ Qinit s) ∧
    (∀ s : ℝ, 2 ≤ s → Qseq (n + 1) s ≤ Qseq n s) ∧
    (AntitoneOn (Qseq n) (Set.Ici 2)) ∧
    (ContinuousOn (Qseq n) (Set.Ici 2)) ∧
    (∀ s : ℝ, 1 ≤ s → 0 ≤ Pseq n s) ∧
    (∀ s : ℝ, 3 ≤ s → Pseq n s ≤ 100 * Real.exp (-s)) ∧
    (AntitoneOn (Pseq n) (Set.Ici 1)) ∧
    (ContinuousOn (Pseq n) (Set.Ici 1)) := by
  have hP_from_Q : ∀ Q : ℝ → ℝ,
      (∀ s : ℝ, 2 ≤ s → 0 ≤ Q s ∧ Q s ≤ Qinit s) →
      AntitoneOn Q (Set.Ici 2) →
      ContinuousOn Q (Set.Ici 2) →
      (∀ s : ℝ, 1 ≤ s → 0 ≤ stepP Q s) ∧
      (∀ s : ℝ, 3 ≤ s → stepP Q s ≤ 100 * Real.exp (-s)) ∧
      AntitoneOn (stepP Q) (Set.Ici 1) ∧
      ContinuousOn (stepP Q) (Set.Ici 1) := by
    intro Q hQb hQanti hQcont
    have hQint : ∀ s : ℝ, 3 ≤ s → IntegrableOn (fun u => Q (u - 1)) (Set.Ioi s) := by
      intro s hs
      have hcont : ContinuousOn (fun u : ℝ => Q (u - 1)) (Set.Ioi s) :=
        hQcont.comp (continuousOn_id.sub continuousOn_const) (fun u hu => by
          show 2 ≤ u - 1; linarith [hu.out])
      refine integrableOn_of_bound_exp (C := 100 * Real.exp 1) (a := 1) zero_lt_one
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      intro u hu
      have hb := hQb (u - 1) (by linarith [hu.out])
      refine ⟨hb.1, ?_⟩
      calc Q (u - 1) ≤ 100 * Real.exp (-(u - 1)) := hb.2
        _ = (100 * Real.exp 1) * Real.exp (-1 * u) := by
            have : Real.exp (-(u - 1)) = Real.exp 1 * Real.exp (-1 * u) := by
              rw [← Real.exp_add]; congr 1; ring
            linarith
    have hI_nonneg : ∀ s : ℝ, 3 ≤ s → 0 ≤ ∫ u in Set.Ioi s, Q (u - 1) := by
      intro s hs
      exact setIntegral_nonneg measurableSet_Ioi fun u hu => (hQb (u - 1) (by linarith [hu.out])).1
    have hI_anti : AntitoneOn (fun s => ∫ u in Set.Ioi s, Q (u - 1)) (Set.Ici 3) := by
      intro a ha b hb hab
      have hsplit := integral_Ioi_eq_interval_add_Ioi hab (hQint a ha)
      have hnn : 0 ≤ ∫ u in a..b, Q (u - 1) :=
        intervalIntegral.integral_nonneg hab fun u hu => (hQb (u - 1) (by linarith [ha.out, hu.1])).1
      linarith
    have hI_cont : ContinuousOn (fun s => ∫ u in Set.Ioi s, Q (u - 1)) (Set.Ici 3) :=
      continuousOn_integral_Ioi (hQint 3 le_rfl)
    have hP_nn : ∀ s : ℝ, 1 ≤ s → 0 ≤ stepP Q s := by
      intro s hs
      by_cases hs3 : 3 ≤ s
      · simp only [stepP, if_pos hs3]
        exact mul_nonneg (by positivity) (hI_nonneg s hs3)
      · simp only [stepP, if_neg hs3]
        have h3s : 1 ≤ 3 / s := (one_le_div (by linarith)).mpr (le_of_lt (lt_of_not_ge hs3))
        have h3I := hI_nonneg 3 le_rfl
        nlinarith
    have hP_le : ∀ s : ℝ, 3 ≤ s → stepP Q s ≤ 100 * Real.exp (-s) := by
      intro s hs
      simp only [stepP, if_pos hs]
      have hle : ∫ u in Set.Ioi s, Q (u - 1) ≤ ∫ u in Set.Ioi s, 100 * Real.exp (-1 * (u - 1)) := by
        refine setIntegral_mono_on (hQint s hs) ((integrableOn_exp_neg_sub_one_Ioi zero_lt_one s).const_mul 100)
          measurableSet_Ioi fun u hu => ?_
        have := (hQb (u - 1) (by linarith [hu.out])).2
        simpa [Qinit, neg_one_mul] using this
      rw [integral_const_mul, integral_exp_neg_sub_one_Ioi zero_lt_one s] at hle
      have he : Real.exp (1 * (1 - s)) = Real.exp 1 * Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp 1 / 3 ≤ 1 := by linarith [exp_one_bounds.2]
      have h1s : 1 / s ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hs
      calc (1 / s) * ∫ u in Set.Ioi s, Q (u - 1)
          ≤ (1 / 3) * (100 * (Real.exp (1 * (1 - s)) / 1)) :=
            mul_le_mul h1s hle (hI_nonneg s hs) (by norm_num)
        _ = (Real.exp 1 / 3) * (100 * Real.exp (-s)) := by rw [he]; ring
        _ ≤ 1 * (100 * Real.exp (-s)) := by gcongr
        _ = 100 * Real.exp (-s) := one_mul _
    have hP_anti : AntitoneOn (stepP Q) (Set.Ici 1) := by
      intro a ha b hb hab
      by_cases hb3 : 3 ≤ b
      · by_cases ha3 : 3 ≤ a
        · simp only [stepP, if_pos ha3, if_pos hb3]
          exact mul_le_mul (one_div_le_one_div_of_le (by linarith) hab)
            (hI_anti ha3 hb3 hab) (hI_nonneg b hb3) (by positivity)
        · have hstep_a : stepP Q 3 ≤ stepP Q a := by
            simp only [stepP, if_pos (le_rfl : (3 : ℝ) ≤ 3), if_neg ha3]
            have h3a : 1 ≤ 3 / a := (one_le_div (by linarith [ha.out])).mpr (le_of_lt (lt_of_not_ge ha3))
            have h3I := hI_nonneg 3 le_rfl
            nlinarith
          have hstep_b : stepP Q b ≤ stepP Q 3 := by
            simp only [stepP, if_pos hb3, if_pos (le_rfl : (3 : ℝ) ≤ 3)]
            exact mul_le_mul (one_div_le_one_div_of_le (by norm_num) hb3)
              (hI_anti Set.self_mem_Ici hb3 hb3) (hI_nonneg b hb3) (by norm_num)
          exact hstep_b.trans hstep_a
      · have ha3 : ¬ (3 ≤ a) := fun h => hb3 (h.trans hab)
        simp only [stepP, if_neg ha3, if_neg hb3]
        have hdiv : 3 / b ≤ 3 / a := div_le_div_of_nonneg_left (by norm_num) (by linarith [ha.out]) hab
        have hpos : 0 ≤ 1 + (1 / 3) * ∫ u in Set.Ioi (3 : ℝ), Q (u - 1) := by
          linarith [hI_nonneg 3 le_rfl]
        nlinarith
    have hP_cont : ContinuousOn (stepP Q) (Set.Ici 1) := by
      have hge3 : ContinuousOn (stepP Q) (Set.Ici 3) := by
        have heq : Set.EqOn (stepP Q) (fun s => (1 / s) * ∫ u in Set.Ioi s, Q (u - 1)) (Set.Ici 3) :=
          fun s hs => by simp only [stepP, if_pos hs.out]
        exact ((continuousOn_const.div continuousOn_id (fun s hs => by show s ≠ 0; linarith [hs.out])).mul hI_cont).congr heq
      have hle3 : ContinuousOn (stepP Q) (Set.Icc 1 3) := by
        have heq : Set.EqOn (stepP Q)
            (fun s => (3 / s) * (1 + (1 / 3) * ∫ u in Set.Ioi (3 : ℝ), Q (u - 1)) - 1) (Set.Icc 1 3) := by
          intro s hs
          by_cases hs3 : s = 3
          · subst hs3; simp [stepP]
          · simp only [stepP, if_neg (not_le_of_gt (lt_of_le_of_ne hs.2 hs3))]
        exact (((continuousOn_const.div continuousOn_id (fun s hs => by show s ≠ 0; linarith [hs.1])).mul
          continuousOn_const).sub continuousOn_const).congr heq
      exact continuousOn_Ici_of_Icc_Ici (by norm_num) hle3 hge3
    exact ⟨hP_nn, hP_le, hP_anti, hP_cont⟩
  have hQ_from_P : ∀ P : ℝ → ℝ,
      (∀ s : ℝ, 1 ≤ s → 0 ≤ P s) →
      (∀ s : ℝ, 3 ≤ s → P s ≤ 100 * Real.exp (-s)) →
      ContinuousOn P (Set.Ici 1) →
      (∀ s : ℝ, 2 ≤ s → IntegrableOn (fun u => P (u - 1)) (Set.Ioi s)) ∧
      AntitoneOn (stepQ P) (Set.Ici 2) ∧
      ContinuousOn (stepQ P) (Set.Ici 2) := by
    intro P hPnn hPle hPcont
    have hPint : ∀ s : ℝ, 2 ≤ s → IntegrableOn (fun u => P (u - 1)) (Set.Ioi s) := by
      intro s hs
      have hcont4 : ContinuousOn (fun u : ℝ => P (u - 1)) (Set.Ioi 4) :=
        hPcont.comp (continuousOn_id.sub continuousOn_const) (fun u hu => by
          show 1 ≤ u - 1; linarith [hu.out])
      have hint4 : IntegrableOn (fun u => P (u - 1)) (Set.Ioi (4 : ℝ)) := by
        refine integrableOn_of_bound_exp (C := 100 * Real.exp 1) (a := 1) zero_lt_one
          (hcont4.aestronglyMeasurable measurableSet_Ioi) ?_
        intro u hu
        refine ⟨hPnn (u - 1) (by linarith [hu.out]), ?_⟩
        calc P (u - 1) ≤ 100 * Real.exp (-(u - 1)) := hPle (u - 1) (by linarith [hu.out])
          _ = (100 * Real.exp 1) * Real.exp (-1 * u) := by
              have : Real.exp (-(u - 1)) = Real.exp 1 * Real.exp (-1 * u) := by
                rw [← Real.exp_add]; congr 1; ring
              linarith
      by_cases hs4 : 4 ≤ s
      · exact hint4.mono_set (fun x hx => lt_of_le_of_lt hs4 hx)
      · have hs_le4 : s ≤ 4 := le_of_not_ge hs4
        have hcont_s4 : ContinuousOn (fun u : ℝ => P (u - 1)) (Set.Icc s 4) :=
          hPcont.comp (continuousOn_id.sub continuousOn_const) (fun u hu => by
            show 1 ≤ u - 1; linarith [hu.1])
        have hunion : Set.Ioi s = Set.Ioc s 4 ∪ Set.Ioi 4 := by
          ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          constructor
          · intro h; by_cases h4 : x ≤ 4; exact Or.inl ⟨h, h4⟩; exact Or.inr (lt_of_not_ge h4)
          · rintro (⟨h, _⟩ | h); exact h; linarith
        rw [hunion]
        exact (hcont_s4.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).union hint4
    have hI_nn : ∀ s : ℝ, 2 ≤ s → 0 ≤ ∫ u in Set.Ioi s, P (u - 1) := by
      intro s hs
      exact setIntegral_nonneg measurableSet_Ioi fun u hu => hPnn (u - 1) (by linarith [hu.out])
    have hI_anti : AntitoneOn (fun s => ∫ u in Set.Ioi s, P (u - 1)) (Set.Ici 2) := by
      intro a ha b hb hab
      have hsplit := integral_Ioi_eq_interval_add_Ioi hab (hPint a ha)
      have hnn : 0 ≤ ∫ u in a..b, P (u - 1) :=
        intervalIntegral.integral_nonneg hab fun u hu => hPnn (u - 1) (by linarith [ha.out, hu.1])
      linarith
    have hI_cont : ContinuousOn (fun s => ∫ u in Set.Ioi s, P (u - 1)) (Set.Ici 2) :=
      continuousOn_integral_Ioi (hPint 2 le_rfl)
    refine ⟨hPint, ?_, ?_⟩
    · intro a ha b hb hab
      exact mul_le_mul (one_div_le_one_div_of_le (by linarith [ha.out]) hab)
        (hI_anti ha hb hab) (hI_nn b hb) (div_nonneg zero_le_one (by linarith [ha.out]))
    · exact (continuousOn_const.div continuousOn_id (fun s hs => by show s ≠ 0; linarith [hs.out])).mul hI_cont
  -- Monotonicity of operators `stepP` and `stepQ`
  have hstepP_mono : ∀ Q₁ Q₂ : ℝ → ℝ,
      (∀ s : ℝ, 2 ≤ s → 0 ≤ Q₁ s ∧ Q₁ s ≤ Qinit s) →
      (∀ s : ℝ, 2 ≤ s → 0 ≤ Q₂ s ∧ Q₂ s ≤ Qinit s) →
      ContinuousOn Q₁ (Set.Ici 2) → ContinuousOn Q₂ (Set.Ici 2) →
      (∀ s : ℝ, 2 ≤ s → Q₁ s ≤ Q₂ s) →
      ∀ s : ℝ, 1 ≤ s → stepP Q₁ s ≤ stepP Q₂ s := by
    intro Q₁ Q₂ hb1 hb2 hc1 hc2 hle s hs
    have hint : ∀ Q : ℝ → ℝ, (∀ t : ℝ, 2 ≤ t → 0 ≤ Q t ∧ Q t ≤ Qinit t) → ContinuousOn Q (Set.Ici 2) →
        ∀ t : ℝ, 3 ≤ t → IntegrableOn (fun u => Q (u - 1)) (Set.Ioi t) := by
      intro Q hb hc t ht
      have hc' : ContinuousOn (fun u : ℝ => Q (u - 1)) (Set.Ioi t) :=
        hc.comp (continuousOn_id.sub continuousOn_const) (fun u hu => by show 2 ≤ u - 1; linarith [hu.out])
      refine integrableOn_of_bound_exp (C := 100 * Real.exp 1) (a := 1) zero_lt_one
        (hc'.aestronglyMeasurable measurableSet_Ioi) ?_
      intro u hu
      refine ⟨(hb (u - 1) (by linarith [hu.out])).1, ?_⟩
      calc Q (u - 1) ≤ 100 * Real.exp (-(u - 1)) := (hb (u - 1) (by linarith [hu.out])).2
        _ = (100 * Real.exp 1) * Real.exp (-1 * u) := by
            have : Real.exp (-(u - 1)) = Real.exp 1 * Real.exp (-1 * u) := by
              rw [← Real.exp_add]; congr 1; ring
            linarith
    have hI_le : ∀ t : ℝ, 3 ≤ t → ∫ u in Set.Ioi t, Q₁ (u - 1) ≤ ∫ u in Set.Ioi t, Q₂ (u - 1) := by
      intro t ht
      exact setIntegral_mono_on (hint Q₁ hb1 hc1 t ht) (hint Q₂ hb2 hc2 t ht) measurableSet_Ioi
        fun u hu => hle (u - 1) (by linarith [hu.out])
    by_cases hs3 : 3 ≤ s
    · simp only [stepP, if_pos hs3]
      exact mul_le_mul_of_nonneg_left (hI_le s hs3) (by positivity)
    · simp only [stepP, if_neg hs3]
      have h3 := hI_le 3 le_rfl
      have h3s : 0 ≤ 3 / s := by positivity
      nlinarith
  induction n with
  | zero =>
    have hQb0 : ∀ s : ℝ, 2 ≤ s → 0 ≤ Qseq 0 s ∧ Qseq 0 s ≤ Qinit s := fun s _ =>
      ⟨by simp [Qseq, Qinit]; positivity, le_rfl⟩
    have hQanti0 : AntitoneOn (Qseq 0) (Set.Ici 2) := fun a _ b _ hab => by
      simp only [Qseq, Qinit]; gcongr
    have hQcont0 : ContinuousOn (Qseq 0) (Set.Ici 2) :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    obtain ⟨hPnn, hPle, hPanti, hPcont⟩ := hP_from_Q (Qseq 0) hQb0 hQanti0 hQcont0
    exact ⟨hQb0, fun s hs => Qseq_one_le_zero hs, hQanti0, hQcont0, hPnn, hPle, hPanti, hPcont⟩
  | succ n ih =>
    obtain ⟨hQbn, hQdesc, hQantin, hQcontn, hPnn_n, hPle_n, hPanti_n, hPcont_n⟩ := ih
    obtain ⟨hPint_n, hQanti_s, hQcont_s⟩ := hQ_from_P (Pseq n) hPnn_n hPle_n hPcont_n
    have hQbs : ∀ s : ℝ, 2 ≤ s → 0 ≤ Qseq (n + 1) s ∧ Qseq (n + 1) s ≤ Qinit s := by
      intro s hs
      refine ⟨?_, (hQdesc s hs).trans (hQbn s hs).2⟩
      change 0 ≤ (1 / s) * ∫ u in Set.Ioi s, Pseq n (u - 1)
      exact mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioi fun u hu => hPnn_n (u - 1) (by linarith [hu.out]))
    obtain ⟨hPnn_s, hPle_s, hPanti_s, hPcont_s⟩ := hP_from_Q (Qseq (n + 1)) hQbs hQanti_s hQcont_s
    obtain ⟨hPint_s, _, _⟩ := hQ_from_P (Pseq (n + 1)) hPnn_s hPle_s hPcont_s
    have hPdesc : ∀ s : ℝ, 1 ≤ s → Pseq (n + 1) s ≤ Pseq n s :=
      hstepP_mono (Qseq (n + 1)) (Qseq n) hQbs hQbn hQcont_s hQcontn hQdesc
    have hQdesc_s : ∀ s : ℝ, 2 ≤ s → Qseq (n + 2) s ≤ Qseq (n + 1) s := by
      intro s hs
      change (1 / s) * ∫ u in Set.Ioi s, Pseq (n + 1) (u - 1) ≤
          (1 / s) * ∫ u in Set.Ioi s, Pseq n (u - 1)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_mono_on (hPint_s s hs) (hPint_n s hs) measurableSet_Ioi
        fun u hu => hPdesc (u - 1) (by linarith [hu.out])
    exact ⟨hQbs, hQdesc_s, hQanti_s, hQcont_s, hPnn_s, hPle_s, hPanti_s, hPcont_s⟩

/-- Pointwise limits `Q₀(s) = inf_n Qseq n s` and `P₀(s) = inf_n Pseq n s`. -/
private noncomputable def Q₀ (s : ℝ) : ℝ := ⨅ n : ℕ, Qseq n s
private noncomputable def P₀ (s : ℝ) : ℝ := ⨅ n : ℕ, Pseq n s

private lemma tendsto_Qseq {s : ℝ} (hs : 2 ≤ s) :
    Tendsto (fun n => Qseq n s) atTop (nhds (Q₀ s)) := by
  have hanti : Antitone (fun n => Qseq n s) :=
    antitone_nat_of_succ_le fun n => (PQseq_props n).2.1 s hs
  have hbdd : BddBelow (Set.range (fun n => Qseq n s)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact ((PQseq_props n).1 s hs).1⟩
  exact tendsto_atTop_ciInf hanti hbdd

private lemma Pseq_antitone_nat {s : ℝ} (hs : 1 ≤ s) :
    Antitone (fun n => Pseq n s) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hQbn := (PQseq_props n).1
  have hQbs := (PQseq_props (n + 1)).1
  have hQcn := (PQseq_props n).2.2.2.1
  have hQcs := (PQseq_props (n + 1)).2.2.2.1
  have hQd := (PQseq_props n).2.1
  have hint : ∀ k : ℕ, ∀ t : ℝ, 3 ≤ t → IntegrableOn (fun u => Qseq k (u - 1)) (Set.Ioi t) := by
    intro k t ht
    have hc' : ContinuousOn (fun u : ℝ => Qseq k (u - 1)) (Set.Ioi t) :=
      (PQseq_props k).2.2.2.1.comp (continuousOn_id.sub continuousOn_const)
        (fun u hu => by show 2 ≤ u - 1; linarith [hu.out])
    refine integrableOn_of_bound_exp (C := 100 * Real.exp 1) (a := 1) zero_lt_one
      (hc'.aestronglyMeasurable measurableSet_Ioi) ?_
    intro u hu
    refine ⟨((PQseq_props k).1 (u - 1) (by linarith [hu.out])).1, ?_⟩
    calc Qseq k (u - 1) ≤ 100 * Real.exp (-(u - 1)) := ((PQseq_props k).1 (u - 1) (by linarith [hu.out])).2
      _ = (100 * Real.exp 1) * Real.exp (-1 * u) := by
          have : Real.exp (-(u - 1)) = Real.exp 1 * Real.exp (-1 * u) := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
  have hI_le : ∀ t : ℝ, 3 ≤ t → ∫ u in Set.Ioi t, Qseq (n + 1) (u - 1) ≤ ∫ u in Set.Ioi t, Qseq n (u - 1) := by
    intro t ht
    exact setIntegral_mono_on (hint (n + 1) t ht) (hint n t ht) measurableSet_Ioi
      fun u hu => hQd (u - 1) (by linarith [hu.out])
  by_cases hs3 : 3 ≤ s
  · simp only [Pseq, stepP, if_pos hs3]
    exact mul_le_mul_of_nonneg_left (hI_le s hs3) (by positivity)
  · simp only [Pseq, stepP, if_neg hs3]
    have h3 := hI_le 3 le_rfl
    have h3s : 0 ≤ 3 / s := by positivity
    nlinarith

private lemma tendsto_Pseq {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun n => Pseq n s) atTop (nhds (P₀ s)) := by
  have hbdd : BddBelow (Set.range (fun n => Pseq n s)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (PQseq_props n).2.2.2.2.1 s hs⟩
  exact tendsto_atTop_ciInf (Pseq_antitone_nat hs) hbdd

/-- Bounds, antitonicity, exact fixed-point integral equations, and continuity of `(P₀, Q₀)`. -/
private lemma Q₀_bounds {s : ℝ} (hs : 2 ≤ s) : 0 ≤ Q₀ s ∧ Q₀ s ≤ Qinit s := by
  have ht := tendsto_Qseq hs
  refine ⟨ge_of_tendsto ht (Eventually.of_forall fun n => ((PQseq_props n).1 s hs).1),
    le_of_tendsto ht (Eventually.of_forall fun n => ((PQseq_props n).1 s hs).2)⟩

private lemma P₀_bounds_ge3 {s : ℝ} (hs : 3 ≤ s) : 0 ≤ P₀ s ∧ P₀ s ≤ 100 * Real.exp (-s) := by
  have ht := tendsto_Pseq (by linarith)
  refine ⟨ge_of_tendsto ht (Eventually.of_forall fun n => (PQseq_props n).2.2.2.2.1 s (by linarith)),
    le_of_tendsto ht (Eventually.of_forall fun n => (PQseq_props n).2.2.2.2.2.1 s hs)⟩

private lemma P₀_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ P₀ s :=
  ge_of_tendsto (tendsto_Pseq hs) (Eventually.of_forall fun n => (PQseq_props n).2.2.2.2.1 s hs)

private lemma Q₀_antitone : AntitoneOn Q₀ (Set.Ici 2) := by
  intro a ha b hb hab
  exact le_of_tendsto_of_tendsto (tendsto_Qseq hb) (tendsto_Qseq ha)
    (Eventually.of_forall fun n => (PQseq_props n).2.2.1 ha hb hab)

private lemma P₀_antitone : AntitoneOn P₀ (Set.Ici 1) := by
  intro a ha b hb hab
  exact le_of_tendsto_of_tendsto (tendsto_Pseq hb) (tendsto_Pseq ha)
    (Eventually.of_forall fun n => (PQseq_props n).2.2.2.2.2.2.1 ha hb hab)

private lemma integrableOn_Q₀_sub_one {s : ℝ} (hs : 3 ≤ s) :
    IntegrableOn (fun u => Q₀ (u - 1)) (Set.Ioi s) := by
  have hmeas : AEStronglyMeasurable (fun u => Q₀ (u - 1)) (volume.restrict (Set.Ioi s)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n u => Qseq n (u - 1)) (fun n => ?_) ?_
    · exact ((PQseq_props n).2.2.2.1.comp (continuousOn_id.sub continuousOn_const)
        (fun u hu => by show 2 ≤ u - 1; linarith [hu.out])).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact tendsto_Qseq (by linarith [hu.out])
  refine integrableOn_of_bound_exp (C := 100 * Real.exp 1) (a := 1) zero_lt_one hmeas ?_
  intro u hu
  have hb := Q₀_bounds (s := u - 1) (by linarith [hu.out])
  refine ⟨hb.1, ?_⟩
  calc Q₀ (u - 1) ≤ 100 * Real.exp (-(u - 1)) := hb.2
    _ = (100 * Real.exp 1) * Real.exp (-1 * u) := by
        have : Real.exp (-(u - 1)) = Real.exp 1 * Real.exp (-1 * u) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith

private lemma P₀_eq_integral {s : ℝ} (hs : 3 ≤ s) :
    P₀ s = (1 / s) * ∫ u in Set.Ioi s, Q₀ (u - 1) := by
  have ht_int : Tendsto (fun n => ∫ u in Set.Ioi s, Qseq n (u - 1)) atTop
      (nhds (∫ u in Set.Ioi s, Q₀ (u - 1))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun u => (100 * Real.exp 1) * Real.exp (-1 * u)) ?_
      ((integrableOn_exp_mul_Ioi (by norm_num) s).const_mul _) ?_ ?_
    · intro n
      exact ((PQseq_props n).2.2.2.1.comp (continuousOn_id.sub continuousOn_const)
        (fun u hu => by show 2 ≤ u - 1; linarith [hu.out])).aestronglyMeasurable measurableSet_Ioi
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hb := (PQseq_props n).1 (u - 1) (by linarith [hu.out])
      rw [Real.norm_of_nonneg hb.1]
      calc Qseq n (u - 1) ≤ 100 * Real.exp (-(u - 1)) := hb.2
        _ = (100 * Real.exp 1) * Real.exp (-1 * u) := by
            have : Real.exp (-(u - 1)) = Real.exp 1 * Real.exp (-1 * u) := by
              rw [← Real.exp_add]; congr 1; ring
            linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact tendsto_Qseq (by linarith [hu.out])
  have ht1 : Tendsto (fun n => Pseq n s) atTop (nhds ((1 / s) * ∫ u in Set.Ioi s, Q₀ (u - 1))) := by
    have heq : (fun n => Pseq n s) = fun n => (1 / s) * ∫ u in Set.Ioi s, Qseq n (u - 1) := by
      ext n; simp [Pseq, stepP, if_pos hs]
    rw [heq]
    exact ht_int.const_mul (1 / s)
  exact tendsto_nhds_unique (tendsto_Pseq (by linarith)) ht1

private lemma P₀_eq_small {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    P₀ s = (3 / s) * (1 + P₀ 3) - 1 := by
  by_cases heq3 : s = 3
  · subst heq3; ring
  · have hlt3 : ¬ (3 ≤ s) := not_le_of_gt (lt_of_le_of_ne hs3 heq3)
    have hPseq : (fun n => Pseq n s) = fun n => (3 / s) * (1 + Pseq n 3) - 1 := by
      ext n
      simp only [Pseq, stepP, if_neg hlt3, if_pos (le_rfl : (3 : ℝ) ≤ 3)]
    have ht1 : Tendsto (fun n => Pseq n s) atTop (nhds ((3 / s) * (1 + P₀ 3) - 1)) := by
      rw [hPseq]
      exact (((tendsto_Pseq (by norm_num)).const_add 1).const_mul (3 / s)).sub_const 1
    exact tendsto_nhds_unique (tendsto_Pseq hs1) ht1

private lemma integrableOn_P₀_sub_one {s : ℝ} (hs : 2 ≤ s) :
    IntegrableOn (fun u => P₀ (u - 1)) (Set.Ioi s) := by
  have hmeas : AEStronglyMeasurable (fun u => P₀ (u - 1)) (volume.restrict (Set.Ioi s)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n u => Pseq n (u - 1)) (fun n => ?_) ?_
    · exact ((PQseq_props n).2.2.2.2.2.2.2.comp (continuousOn_id.sub continuousOn_const)
        (fun u hu => by show 1 ≤ u - 1; linarith [hu.out])).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact tendsto_Pseq (by linarith [hu.out])
  refine integrableOn_of_bound_exp (C := (100 + Pseq 0 1 * Real.exp 4) * Real.exp 1) (a := 1) zero_lt_one hmeas ?_
  intro u hu
  refine ⟨P₀_nonneg (by linarith [hu.out]), ?_⟩
  by_cases hu4 : 4 ≤ u
  · have h1 := (P₀_bounds_ge3 (s := u - 1) (by linarith)).2
    have h2 : Real.exp (-(u - 1)) = Real.exp 1 * Real.exp (-1 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hP01 : 0 ≤ Pseq 0 1 := (PQseq_props 0).2.2.2.2.1 1 le_rfl
    have : 100 * Real.exp 1 ≤ (100 + Pseq 0 1 * Real.exp 4) * Real.exp 1 := by
      have : 0 ≤ Pseq 0 1 * Real.exp 4 := by positivity
      nlinarith [Real.exp_pos 1]
    calc P₀ (u - 1) ≤ 100 * Real.exp (-(u - 1)) := h1
      _ = (100 * Real.exp 1) * Real.exp (-1 * u) := by rw [h2]; ring
      _ ≤ ((100 + Pseq 0 1 * Real.exp 4) * Real.exp 1) * Real.exp (-1 * u) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  · have hle : P₀ (u - 1) ≤ Pseq 0 1 := by
      have h1 : P₀ (u - 1) ≤ Pseq 0 (u - 1) :=
        ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (PQseq_props n).2.2.2.2.1 (u - 1) (by linarith [hu.out])⟩ 0
      have h2 : Pseq 0 (u - 1) ≤ Pseq 0 1 :=
        (PQseq_props 0).2.2.2.2.2.2.1 Set.self_mem_Ici (show (1 : ℝ) ≤ u - 1 by linarith [hu.out]) (by linarith [hu.out])
      linarith
    have hP01 : 0 ≤ Pseq 0 1 := (PQseq_props 0).2.2.2.2.1 1 le_rfl
    have hexp : 1 ≤ Real.exp 4 * Real.exp 1 * Real.exp (-1 * u) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc P₀ (u - 1) ≤ Pseq 0 1 * 1 := by linarith
      _ ≤ Pseq 0 1 * (Real.exp 4 * Real.exp 1 * Real.exp (-1 * u)) :=
          mul_le_mul_of_nonneg_left hexp hP01
      _ ≤ ((100 + Pseq 0 1 * Real.exp 4) * Real.exp 1) * Real.exp (-1 * u) := by
          have : 0 ≤ 100 * Real.exp 1 * Real.exp (-1 * u) := by positivity
          linarith

private lemma Q₀_eq_integral {s : ℝ} (hs : 2 ≤ s) :
    Q₀ s = (1 / s) * ∫ u in Set.Ioi s, P₀ (u - 1) := by
  have ht_int : Tendsto (fun n => ∫ u in Set.Ioi s, Pseq n (u - 1)) atTop
      (nhds (∫ u in Set.Ioi s, P₀ (u - 1))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun u => ((100 + Pseq 0 1 * Real.exp 4) * Real.exp 1) * Real.exp (-1 * u)) ?_
      ((integrableOn_exp_mul_Ioi (by norm_num) s).const_mul _) ?_ ?_
    · intro n
      exact ((PQseq_props n).2.2.2.2.2.2.2.comp (continuousOn_id.sub continuousOn_const)
        (fun u hu => by show 1 ≤ u - 1; linarith [hu.out])).aestronglyMeasurable measurableSet_Ioi
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnn := (PQseq_props n).2.2.2.2.1 (u - 1) (by linarith [hu.out])
      rw [Real.norm_of_nonneg hnn]
      by_cases hu4 : 4 ≤ u
      · have h1 := (PQseq_props n).2.2.2.2.2.1 (u - 1) (by linarith)
        have h2 : Real.exp (-(u - 1)) = Real.exp 1 * Real.exp (-1 * u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hP01 : 0 ≤ Pseq 0 1 := (PQseq_props 0).2.2.2.2.1 1 le_rfl
        have : 100 * Real.exp 1 ≤ (100 + Pseq 0 1 * Real.exp 4) * Real.exp 1 := by
          have : 0 ≤ Pseq 0 1 * Real.exp 4 := by positivity
          nlinarith [Real.exp_pos 1]
        calc Pseq n (u - 1) ≤ 100 * Real.exp (-(u - 1)) := h1
          _ = (100 * Real.exp 1) * Real.exp (-1 * u) := by rw [h2]; ring
          _ ≤ ((100 + Pseq 0 1 * Real.exp 4) * Real.exp 1) * Real.exp (-1 * u) :=
              mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      · have h1 : Pseq n (u - 1) ≤ Pseq 0 (u - 1) :=
          Pseq_antitone_nat (by linarith [hu.out]) (Nat.zero_le n)
        have h2 : Pseq 0 (u - 1) ≤ Pseq 0 1 :=
          (PQseq_props 0).2.2.2.2.2.2.1 Set.self_mem_Ici (show (1 : ℝ) ≤ u - 1 by linarith [hu.out]) (by linarith [hu.out])
        have hP01 : 0 ≤ Pseq 0 1 := (PQseq_props 0).2.2.2.2.1 1 le_rfl
        have hexp : 1 ≤ Real.exp 4 * Real.exp 1 * Real.exp (-1 * u) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        calc Pseq n (u - 1) ≤ Pseq 0 1 * 1 := by linarith
          _ ≤ Pseq 0 1 * (Real.exp 4 * Real.exp 1 * Real.exp (-1 * u)) :=
              mul_le_mul_of_nonneg_left hexp hP01
          _ ≤ ((100 + Pseq 0 1 * Real.exp 4) * Real.exp 1) * Real.exp (-1 * u) := by
              have : 0 ≤ 100 * Real.exp 1 * Real.exp (-1 * u) := by positivity
              linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact tendsto_Pseq (by linarith [hu.out])
  have ht1 : Tendsto (fun n => Qseq (n + 1) s) atTop (nhds ((1 / s) * ∫ u in Set.Ioi s, P₀ (u - 1))) :=
    ht_int.const_mul (1 / s)
  have ht2 : Tendsto (fun n => Qseq (n + 1) s) atTop (nhds (Q₀ s)) :=
    (tendsto_Qseq hs).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht2 ht1

private lemma Q₀_continuousOn : ContinuousOn Q₀ (Set.Ici 2) := by
  have heq : Set.EqOn Q₀ (fun s => (1 / s) * ∫ u in Set.Ioi s, P₀ (u - 1)) (Set.Ici 2) :=
    fun s hs => Q₀_eq_integral hs.out
  exact ((continuousOn_const.div continuousOn_id (fun s hs => by show s ≠ 0; linarith [hs.out])).mul
    (continuousOn_integral_Ioi (integrableOn_P₀_sub_one le_rfl))).congr heq

private lemma P₀_continuousOn : ContinuousOn P₀ (Set.Ici 1) := by
  have hge3 : ContinuousOn P₀ (Set.Ici 3) := by
    have heq : Set.EqOn P₀ (fun s => (1 / s) * ∫ u in Set.Ioi s, Q₀ (u - 1)) (Set.Ici 3) :=
      fun s hs => P₀_eq_integral hs.out
    exact ((continuousOn_const.div continuousOn_id (fun s hs => by show s ≠ 0; linarith [hs.out])).mul
      (continuousOn_integral_Ioi (integrableOn_Q₀_sub_one le_rfl))).congr heq
  have hle3 : ContinuousOn P₀ (Set.Icc 1 3) := by
    exact (((continuousOn_const.div continuousOn_id (fun s hs => by show s ≠ 0; linarith [hs.1])).mul
      continuousOn_const).sub continuousOn_const).congr (fun s hs => P₀_eq_small hs.1 hs.2)
  exact continuousOn_Ici_of_Icc_Ici (by norm_num) hle3 hge3

/- ---------------------------------------------------------------------------
Section 3B: Exact Conserved Adjoint Invariant `I(s) ≡ 0 ⇒ Q₀(2) = 1`
--------------------------------------------------------------------------- -/

private lemma hasDerivAt_mul_P₀ {s : ℝ} (hs : 3 < s) :
    HasDerivAt (fun x => x * P₀ x) (-Q₀ (s - 1)) s := by
  have heq : (fun x => x * P₀ x) =ᶠ[nhds s] fun x => ∫ u in Set.Ioi x, Q₀ (u - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [P₀_eq_integral (le_of_lt hx)]
    have hx0 : x ≠ 0 := by linarith [hx.out]
    field_simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  exact hasDerivAt_integral_Ioi hs (integrableOn_Q₀_sub_one le_rfl)
    (Q₀_continuousOn.comp (continuousOn_id.sub continuousOn_const) (fun u hu => by
      show 2 ≤ u - 1; linarith [hu.out]))

private lemma hasDerivAt_mul_Q₀ {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * Q₀ x) (-P₀ (s - 1)) s := by
  have heq : (fun x => x * Q₀ x) =ᶠ[nhds s] fun x => ∫ u in Set.Ioi x, P₀ (u - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [Q₀_eq_integral (le_of_lt hx)]
    have hx0 : x ≠ 0 := by linarith [hx.out]
    field_simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  exact hasDerivAt_integral_Ioi hs (integrableOn_P₀_sub_one le_rfl)
    (P₀_continuousOn.comp (continuousOn_id.sub continuousOn_const) (fun u hu => by
      show 1 ≤ u - 1; linarith [hu.out]))

/-- The exact conserved adjoint invariant `I(s) = s(s-1)(P₀(s)+Q₀(s)) - ∫_{s-1}^s t(P₀(t)+Q₀(t)) dt`. -/
private noncomputable def adjointInv (s : ℝ) : ℝ :=
  (s - 1) * (s * P₀ s + s * Q₀ s) - ∫ t in (s - 1)..s, (t * P₀ t + t * Q₀ t)

/-- `I'(s) = 0` identically for all `s > 3`, and `I(s) → 0` as `s → ∞`, hence `I(3) = 0`. -/
private lemma adjointInv_three_eq_zero : adjointInv 3 = 0 := by
  let g : ℝ → ℝ := fun t => t * P₀ t + t * Q₀ t
  have hg_cont : ContinuousOn g (Set.Ici 2) :=
    (continuousOn_id.mul (P₀_continuousOn.mono (fun x hx => by show 1 ≤ x; linarith [hx.out]))).add
      (continuousOn_id.mul Q₀_continuousOn)
  have hI_deriv : ∀ s : ℝ, 3 < s → HasDerivAt adjointInv 0 s := by
    intro s hs
    have hd1 : HasDerivAt (fun x => (x - 1) * (x * P₀ x + x * Q₀ x))
        (1 * (s * P₀ s + s * Q₀ s) + (s - 1) * (-Q₀ (s - 1) + -P₀ (s - 1))) s :=
      ((hasDerivAt_id s).sub_const 1).mul ((hasDerivAt_mul_P₀ hs).add (hasDerivAt_mul_Q₀ (by linarith)))
    have hint_2 : ∀ x : ℝ, 2 ≤ x → IntervalIntegrable g volume 2 x := fun x hx =>
      (hg_cont.mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hx
    have hsplit : (fun x => ∫ t in (x - 1)..x, g t) =ᶠ[nhds s]
        fun x => (∫ t in (2 : ℝ)..x, g t) - ∫ t in (2 : ℝ)..(x - 1), g t := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      have hsub : IntervalIntegrable g volume (x - 1) x :=
        (hg_cont.mono (fun t ht => by show 2 ≤ t; linarith [ht.1, hx.out])).intervalIntegrable_of_Icc (by linarith)
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_2 (x - 1) (by linarith [hx.out])) hsub
      linarith
    have hda : HasDerivAt (fun x => ∫ t in (2 : ℝ)..x, g t) (g s) s := by
      refine intervalIntegral.integral_hasDerivAt_right (hint_2 s (by linarith)) ?_ ?_
      · exact ⟨Set.Ioi 2, isOpen_Ioi.mem_nhds (show (2 : ℝ) < s by linarith),
          (hg_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
      · exact hg_cont.continuousAt (Ici_mem_nhds (show (2 : ℝ) < s by linarith))
    have hdb : HasDerivAt (fun x => ∫ t in (2 : ℝ)..(x - 1), g t) (g (s - 1)) s := by
      have hdb0 : HasDerivAt (fun y => ∫ t in (2 : ℝ)..y, g t) (g (s - 1)) (s - 1) := by
        refine intervalIntegral.integral_hasDerivAt_right (hint_2 (s - 1) (by linarith)) ?_ ?_
        · exact ⟨Set.Ioi 2, isOpen_Ioi.mem_nhds (show (2 : ℝ) < s - 1 by linarith),
            (hg_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact hg_cont.continuousAt (Ici_mem_nhds (show (2 : ℝ) < s - 1 by linarith))
      have hcomp := hdb0.comp s ((hasDerivAt_id s).sub_const 1)
      simpa [Function.comp_def] using hcomp
    have hd2 : HasDerivAt (fun x => ∫ t in (x - 1)..x, g t) (g s - g (s - 1)) s :=
      (hda.sub hdb).congr_of_eventuallyEq hsplit
    exact (hd1.sub hd2).congr_deriv (by simp only [g]; ring)
  have hI_cont : ContinuousOn adjointInv (Set.Ici 3) := by
    have h1 : ContinuousOn (fun x => (x - 1) * (x * P₀ x + x * Q₀ x)) (Set.Ici 3) :=
      (continuousOn_id.sub continuousOn_const).mul (hg_cont.mono (fun x hx => by show 2 ≤ x; linarith [hx.out]))
    have h2 : ContinuousOn (fun x => ∫ t in (x - 1)..x, g t) (Set.Ici 3) := by
      have heq : Set.EqOn (fun x => ∫ t in (x - 1)..x, g t)
          (fun x => (∫ t in (2 : ℝ)..x, g t) - ∫ t in (2 : ℝ)..(x - 1), g t) (Set.Ici 3) := by
        intro x hx
        have ha : IntervalIntegrable g volume 2 (x - 1) :=
          (hg_cont.mono (fun t ht => ht.1)).intervalIntegrable_of_Icc (by linarith [hx.out])
        have hb : IntervalIntegrable g volume (x - 1) x :=
          (hg_cont.mono (fun t ht => by show 2 ≤ t; linarith [ht.1, hx.out])).intervalIntegrable_of_Icc (by linarith)
        have hadd := intervalIntegral.integral_add_adjacent_intervals ha hb
        linarith
      have hprim : ContinuousOn (fun y => ∫ t in (2 : ℝ)..y, g t) (Set.Ici 2) := by
        intro y hy
        have hy_le : (2 : ℝ) ≤ y + 1 := by linarith [hy.out]
        have hint : IntegrableOn g (Set.uIcc 2 (y + 1)) := by
          rw [Set.uIcc_of_le hy_le]
          exact (hg_cont.mono (fun t ht => ht.1)).integrableOn_Icc
        have hc : ContinuousOn (fun b => ∫ t in (2 : ℝ)..b, g t) (Set.uIcc 2 (y + 1)) :=
          intervalIntegral.continuousOn_primitive_interval hint
        rw [Set.uIcc_of_le hy_le] at hc
        have hmem : Set.Icc 2 (y + 1) ∈ nhdsWithin y (Set.Ici 2) := by
          refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 2) (Iio_mem_nhds (by linarith : y < y + 1))) ?_
          intro x hx; exact ⟨hx.1, le_of_lt hx.2⟩
        exact (hc y ⟨hy.out, by linarith⟩).mono_of_mem_nhdsWithin hmem
      exact ((hprim.mono (fun x hx => by show 2 ≤ x; linarith [hx.out])).sub
        (hprim.comp (continuousOn_id.sub continuousOn_const) (fun x hx => by show 2 ≤ x - 1; linarith [hx.out]))).congr heq
    exact h1.sub h2
  have hI_const : ∀ s : ℝ, 3 ≤ s → adjointInv s = adjointInv 3 := by
    intro s hs
    have hmono : MonotoneOn adjointInv (Set.Ici 3) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 3) hI_cont ?_ ?_
      · intro x hx
        exact (hI_deriv x (by simpa [interior_Ici] using hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hI_deriv x (by simpa [interior_Ici] using hx)).deriv]
    have hanti : AntitoneOn adjointInv (Set.Ici 3) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 3) hI_cont ?_ ?_
      · intro x hx
        exact (hI_deriv x (by simpa [interior_Ici] using hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hI_deriv x (by simpa [interior_Ici] using hx)).deriv]
    exact le_antisymm (hanti Set.self_mem_Ici hs hs) (hmono Set.self_mem_Ici hs hs)
  have hI_zero : Tendsto adjointInv atTop (nhds 0) := by
    have hb : ∀ s : ℝ, 4 ≤ s → |adjointInv s| ≤ 1000 * s ^ 2 * Real.exp (-(s - 1)) := by
      intro s hs
      have hP := P₀_bounds_ge3 (s := s) (by linarith)
      have hQ := Q₀_bounds (s := s) (by linarith)
      simp only [Qinit] at hQ
      have h1 : |(s - 1) * (s * P₀ s + s * Q₀ s)| ≤ 200 * s ^ 2 * Real.exp (-(s - 1)) := by
        have hnn : 0 ≤ (s - 1) * (s * P₀ s + s * Q₀ s) :=
          mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) hP.1) (mul_nonneg (by linarith) hQ.1))
        rw [abs_of_nonneg hnn]
        have hexp : Real.exp (-s) ≤ Real.exp (-(s - 1)) := Real.exp_le_exp.mpr (by linarith)
        have hsum : P₀ s + Q₀ s ≤ 200 * Real.exp (-(s - 1)) := by linarith [hP.2, hQ.2, hexp]
        have hmul1 : s * P₀ s + s * Q₀ s ≤ 200 * s * Real.exp (-(s - 1)) := by
          calc s * P₀ s + s * Q₀ s = s * (P₀ s + Q₀ s) := by ring
            _ ≤ s * (200 * Real.exp (-(s - 1))) := mul_le_mul_of_nonneg_left hsum (by linarith)
            _ = 200 * s * Real.exp (-(s - 1)) := by ring
        calc (s - 1) * (s * P₀ s + s * Q₀ s)
            ≤ s * (200 * s * Real.exp (-(s - 1))) :=
              mul_le_mul (by linarith) hmul1 (add_nonneg (mul_nonneg (by linarith) hP.1) (mul_nonneg (by linarith) hQ.1)) (by linarith)
          _ = 200 * s ^ 2 * Real.exp (-(s - 1)) := by ring
      have h2 : |∫ t in (s - 1)..s, g t| ≤ 200 * s ^ 2 * Real.exp (-(s - 1)) := by
        have hnn : 0 ≤ ∫ t in (s - 1)..s, g t :=
          intervalIntegral.integral_nonneg (by linarith) fun t ht => by
            have hPt := P₀_nonneg (s := t) (by linarith [ht.1])
            have hQt := (Q₀_bounds (s := t) (by linarith [ht.1])).1
            simp only [g]; exact add_nonneg (mul_nonneg (by linarith [ht.1]) hPt) (mul_nonneg (by linarith [ht.1]) hQt)
        rw [abs_of_nonneg hnn]
        have hle : ∫ t in (s - 1)..s, g t ≤ ∫ _t in (s - 1)..s, 200 * s * Real.exp (-(s - 1)) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((hg_cont.mono (fun t ht => by show 2 ≤ t; linarith [ht.1])).intervalIntegrable_of_Icc (by linarith))
            intervalIntegrable_const fun t ht => ?_
          have hPt := (P₀_bounds_ge3 (s := t) (by linarith [ht.1])).2
          have hQt := (Q₀_bounds (s := t) (by linarith [ht.1])).2
          simp only [Qinit] at hQt
          have hexp : Real.exp (-t) ≤ Real.exp (-(s - 1)) := Real.exp_le_exp.mpr (by linarith [ht.1])
          simp only [g]
          have hsum : P₀ t + Q₀ t ≤ 200 * Real.exp (-(s - 1)) := by linarith
          calc t * P₀ t + t * Q₀ t = t * (P₀ t + Q₀ t) := by ring
            _ ≤ s * (200 * Real.exp (-(s - 1))) :=
              mul_le_mul ht.2 hsum (add_nonneg (P₀_nonneg (s := t) (by linarith [ht.1]))
                (Q₀_bounds (s := t) (by linarith [ht.1])).1) (by linarith)
            _ = 200 * s * Real.exp (-(s - 1)) := by ring
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        nlinarith [Real.exp_pos (-(s - 1))]
      have htri := abs_sub ((s - 1) * (s * P₀ s + s * Q₀ s)) (∫ t in (s - 1)..s, g t)
      change |(s - 1) * (s * P₀ s + s * Q₀ s) - ∫ t in (s - 1)..s, g t| ≤ _
      nlinarith [Real.exp_pos (-(s - 1))]
    have hdom : Tendsto (fun s : ℝ => 1000 * s ^ 2 * Real.exp (-(s - 1))) atTop (nhds 0) := by
      have h1 : Tendsto (fun s : ℝ => s ^ 2 * Real.exp (-s)) atTop (nhds 0) := by
        simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have h2 : (fun s : ℝ => 1000 * s ^ 2 * Real.exp (-(s - 1))) =
          fun s => (1000 * Real.exp 1) * (s ^ 2 * Real.exp (-s)) := by
        ext s
        have : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
      rw [h2]
      simpa using h1.const_mul (1000 * Real.exp 1)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
    exact hb s hs
  have hconst_tend : Tendsto adjointInv atTop (nhds (adjointInv 3)) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs; exact (hI_const s hs).symm)
  exact tendsto_nhds_unique hconst_tend hI_zero

/-- Explicit formula for `s * Q₀ s` on `[2, 4]`: `s * Q₀ s = 2 * Q₀ 2 - K * log (s - 1) + (s - 2)`. -/
private lemma mul_Q₀_on_Icc {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * Q₀ s = 2 * Q₀ 2 - 3 * (1 + P₀ 3) * Real.log (s - 1) + (s - 2) := by
  have hsplit := integral_Ioi_eq_interval_add_Ioi hs2 (integrableOn_P₀_sub_one le_rfl)
  have h2 : 2 * Q₀ 2 = ∫ u in Set.Ioi (2 : ℝ), P₀ (u - 1) := by
    rw [Q₀_eq_integral le_rfl]; ring
  have hs_eq : s * Q₀ s = ∫ u in Set.Ioi s, P₀ (u - 1) := by
    rw [Q₀_eq_integral hs2]; field_simp
  have hint : ∫ u in (2 : ℝ)..s, P₀ (u - 1) = 3 * (1 + P₀ 3) * Real.log (s - 1) - (s - 2) := by
    set K : ℝ := 3 * (1 + P₀ 3)
    have hcongr : ∫ u in (2 : ℝ)..s, P₀ (u - 1) = ∫ u in (2 : ℝ)..s, (K / (u - 1) - 1) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hs2] at hu
      rw [P₀_eq_small (by linarith [hu.1]) (by linarith [hu.2])]
      simp only [K]; ring
    rw [hcongr]
    have hd : ∀ u ∈ Set.uIcc (2 : ℝ) s,
        HasDerivAt (fun x => K * Real.log (x - 1) - (x - 2)) (K / (u - 1) - 1) u := by
      intro u hu
      rw [Set.uIcc_of_le hs2] at hu
      have h1 : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (u - 1)) u := by
        simpa using ((hasDerivAt_id u).sub_const 1).log (show u - 1 ≠ 0 by linarith [hu.1])
      have h2' : HasDerivAt (fun x : ℝ => x - 2) 1 u := by
        simpa using (hasDerivAt_id u).sub_const 2
      exact ((h1.const_mul K).sub h2').congr_deriv (by rw [mul_one_div])
    have hi : IntervalIntegrable (fun u => K / (u - 1) - 1) volume 2 s :=
      ((continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun u hu => by show u - 1 ≠ 0; linarith [hu.1])).sub continuousOn_const).intervalIntegrable_of_Icc hs2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    norm_num
  linarith

/-- **Core Exact Identity:** `Q₀(2) = 1` (from `I(3) = 0`, where `K` and `K * log 2` cancel identically). -/
private lemma Q₀_two_eq_one : Q₀ 2 = 1 := by
  set K : ℝ := 3 * (1 + P₀ 3)
  have hP3_eq : 6 * P₀ 3 = 2 * K - 6 := by simp only [K]; ring
  have hQ3_eq : 3 * Q₀ 3 = 2 * Q₀ 2 - K * Real.log 2 + 1 := by
    have h := mul_Q₀_on_Icc (s := 3) (by norm_num) (by norm_num)
    norm_num at h
    simp only [K]; linarith
  have hint_P : ∫ t in (2 : ℝ)..3, t * P₀ t = K - 5 / 2 := by
    have hcongr : ∫ t in (2 : ℝ)..3, t * P₀ t = ∫ t in (2 : ℝ)..3, (K - t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
      rw [P₀_eq_small (by linarith [ht.1]) ht.2]
      have ht0 : t ≠ 0 := by linarith [ht.1]
      simp only [K]; field_simp
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (2 : ℝ) 3, HasDerivAt (fun x => K * x - x ^ 2 / 2) (K - t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => K * x) K t := by simpa using (hasDerivAt_id t).const_mul K
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuousOn_const.sub continuousOn_id).intervalIntegrable]
    ring
  have hint_Q : ∫ t in (2 : ℝ)..3, t * Q₀ t = 2 * Q₀ 2 - K * (2 * Real.log 2 - 1) + 1 / 2 := by
    have hcongr : ∫ t in (2 : ℝ)..3, t * Q₀ t =
        ∫ t in (2 : ℝ)..3, (2 * Q₀ 2 - K * Real.log (t - 1) + (t - 2)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
      exact mul_Q₀_on_Icc ht.1 (by linarith [ht.2])
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (2 : ℝ) 3,
        HasDerivAt (fun x => 2 * Q₀ 2 * x - K * ((x - 1) * Real.log (x - 1) - (x - 1)) + (x - 2) ^ 2 / 2)
          (2 * Q₀ 2 - K * Real.log (t - 1) + (t - 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
      have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
      have hlog : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (t - 1)) t := by
        simpa using ((hasDerivAt_id t).sub_const 1).log ht1
      have hsub1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by simpa using (hasDerivAt_id t).sub_const 1
      have hxlog : HasDerivAt (fun x : ℝ => (x - 1) * Real.log (x - 1) - (x - 1)) (Real.log (t - 1)) t := by
        have hmul : (t - 1) * (1 / (t - 1)) = 1 := mul_one_div_cancel ht1
        exact ((hsub1.mul hlog).sub hsub1).congr_deriv (by rw [one_mul, hmul, add_sub_cancel_right])
      have h1 : HasDerivAt (fun x : ℝ => 2 * Q₀ 2 * x) (2 * Q₀ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Q₀ 2)
      have h3 : HasDerivAt (fun x : ℝ => (x - 2) ^ 2 / 2) (t - 2) t := by
        have hp : HasDerivAt (fun x : ℝ => (x - 2) ^ 2) (2 * (t - 2) ^ (2 - 1) * 1) t :=
          ((hasDerivAt_id t).sub_const 2).pow 2
        exact (hp.div_const 2).congr_deriv (by norm_num)
      exact (h1.sub (hxlog.const_mul K)).add h3
    have hi : IntervalIntegrable (fun t => 2 * Q₀ 2 - K * Real.log (t - 1) + (t - 2)) volume 2 3 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      refine (continuousOn_const.sub (continuousOn_const.mul ?_)).add (continuousOn_id.sub continuousOn_const)
      exact (continuousOn_id.sub continuousOn_const).log (fun t ht => by show t - 1 ≠ 0; linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    norm_num; ring
  have hI3 := adjointInv_three_eq_zero
  simp only [adjointInv] at hI3
  have hadd : ∫ t in (2 : ℝ)..3, (t * P₀ t + t * Q₀ t) =
      (∫ t in (2 : ℝ)..3, t * P₀ t) + ∫ t in (2 : ℝ)..3, t * Q₀ t := by
    refine intervalIntegral.integral_add ?_ ?_
    · exact (continuousOn_id.mul (P₀_continuousOn.mono (fun x hx => by show 1 ≤ x; linarith [hx.1]))).intervalIntegrable_of_Icc (by norm_num)
    · exact (continuousOn_id.mul (Q₀_continuousOn.mono (fun x hx => hx.1))).intervalIntegrable_of_Icc (by norm_num)
  norm_num at hI3
  rw [hadd, hint_P, hint_Q] at hI3
  linarith

/-- Explicit formula on `[2, 4]`: `Q₀(s) = 1 - (3 * (1 + P₀ 3) / s) * log (s - 1)`. -/
private lemma Q₀_formula_on_Icc {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    Q₀ s = 1 - (3 * (1 + P₀ 3) / s) * Real.log (s - 1) := by
  have h := mul_Q₀_on_Icc hs2 hs4
  rw [Q₀_two_eq_one] at h
  have hs0 : s ≠ 0 := by linarith
  have : s * Q₀ s = s - 3 * (1 + P₀ 3) * Real.log (s - 1) := by linarith
  calc Q₀ s = (s * Q₀ s) / s := by field_simp
    _ = (s - 3 * (1 + P₀ 3) * Real.log (s - 1)) / s := by rw [this]
    _ = 1 - (3 * (1 + P₀ 3) / s) * Real.log (s - 1) := by field_simp

/-- Strict inequality `Q₀(s) < 1` for all `2 < s ≤ 4`, and quantitative lower bound `Q₀(29/10) ≥ 1/15`. -/
private lemma Q₀_lt_one {s : ℝ} (hs2 : 2 < s) (hs4 : s ≤ 4) : Q₀ s < 1 := by
  rw [Q₀_formula_on_Icc (le_of_lt hs2) hs4]
  have hP3 : 0 ≤ P₀ 3 := P₀_nonneg (by norm_num)
  have hlog : 0 < Real.log (s - 1) := Real.log_pos (by linarith)
  have hterm : 0 < (3 * (1 + P₀ 3) / s) * Real.log (s - 1) := by positivity
  linarith

private lemma Q₀_ge_one_fifteenth {s : ℝ} (hs2 : 2 ≤ s) (hs29 : s ≤ 29 / 10) :
    (1 : ℝ) / 15 ≤ Q₀ s := by
  have hanti : Q₀ (29 / 10) ≤ Q₀ s := Q₀_antitone hs2 (by norm_num) hs29
  have hQ4 : 0 ≤ Q₀ 4 := (Q₀_bounds (by norm_num)).1
  rw [Q₀_formula_on_Icc (by norm_num) le_rfl] at hQ4
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK_le : 3 * (1 + P₀ 3) ≤ 4 / Real.log 3 := by
    rw [le_div_iff₀ hlog3_pos]
    norm_num at hQ4
    linarith
  have hlog_ratio : Real.log (19 / 10 : ℝ) ≤ (2 / 3) * Real.log 3 := by
    have hpow : (19 / 10 : ℝ) ^ 3 ≤ (3 : ℝ) ^ 2 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hQ29 : (1 : ℝ) / 15 ≤ Q₀ (29 / 10) := by
    rw [Q₀_formula_on_Icc (by norm_num) (by norm_num)]
    have h19 : (29 / 10 : ℝ) - 1 = 19 / 10 := by norm_num
    rw [h19]
    have hP3 : 0 ≤ P₀ 3 := P₀_nonneg (by norm_num)
    have hlog19_nn : 0 ≤ Real.log (19 / 10 : ℝ) := Real.log_nonneg (by norm_num)
    have hprod : (3 * (1 + P₀ 3) / (29 / 10)) * Real.log (19 / 10) ≤
        ((4 / Real.log 3) / (29 / 10)) * ((2 / 3) * Real.log 3) := by
      refine mul_le_mul (div_le_div_of_nonneg_right hK_le (by norm_num)) hlog_ratio hlog19_nn (by positivity)
    have hsimp : ((4 / Real.log 3) / (29 / 10)) * ((2 / 3) * Real.log 3) = 80 / 87 := by
      field_simp [hlog3_pos.ne']; ring
    linarith
  linarith

/- ---------------------------------------------------------------------------
Section 3C: Shifted Super-Solution `(P_shift, Q_shift)` with `λ = 3/4`
--------------------------------------------------------------------------- -/

/-- Shifted upper super-solution `P_shift` with cutoff `B = 3 + c` and decay rate `λ = 3/4`. -/
private noncomputable def P_shift (c ε_t η_M s : ℝ) : ℝ :=
  if 3 + c ≤ s then
    P₀ (s - c) + ε_t * Real.exp (-(3 / 4) * s)
  else
    (1 + η_M) * ((3 + c) / s) * (1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c))) - 1

/-- Shifted lower super-solution `Q_shift` with decay rate `λ = 3/4`. -/
private noncomputable def Q_shift (c ε_t s : ℝ) : ℝ :=
  Q₀ (s - c) + ε_t * Real.exp (-(3 / 4) * s)

/-- Elementary exponential bounds for `λ = 3/4`:
`(4/3) * exp(3/4) ≤ 285/100`, `exp(3/4) ≤ 3`, `exp(-4) ≥ 1/60`, and `100 * exp(-3) ≤ 5`. -/
private lemma exp_three_quarters_bounds :
    (4 / 3 : ℝ) * Real.exp (3 / 4) ≤ 285 / 100 ∧
    Real.exp (3 / 4) ≤ 3 ∧
    (1 : ℝ) / 60 ≤ Real.exp (-4) ∧
    (100 : ℝ) * Real.exp (-3) ≤ 5 := by
  have he_lo := exp_one_bounds.1
  have he_hi := exp_one_bounds.2
  have h1 : (4 / 3 : ℝ) * Real.exp (3 / 4) ≤ 285 / 100 := by
    have hpow : (Real.exp (3 / 4)) ^ 4 < (285 / 100 * 3 / 4 : ℝ) ^ 4 := by
      have h4 : (Real.exp (3 / 4)) ^ 4 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      rw [h4]
      calc (Real.exp 1) ^ 3 < (272 / 100 : ℝ) ^ 3 := by gcongr
        _ < (285 / 100 * 3 / 4 : ℝ) ^ 4 := by norm_num
    have hlt : Real.exp (3 / 4) < 285 / 100 * 3 / 4 := by
      by_contra h
      push Not at h
      have hge : (285 / 100 * 3 / 4 : ℝ) ^ 4 ≤ (Real.exp (3 / 4)) ^ 4 := by gcongr
      linarith
    linarith
  have h2 : Real.exp (3 / 4) ≤ 3 := by linarith
  have h3 : (1 : ℝ) / 60 ≤ Real.exp (-4) := by
    rw [Real.exp_neg]
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hle : Real.exp 4 ≤ 60 := by
      rw [h4]
      calc (Real.exp 1) ^ 4 ≤ (272 / 100 : ℝ) ^ 4 := by gcongr
        _ ≤ 60 := by norm_num
    rw [← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 4) hle
  have h4 : (100 : ℝ) * Real.exp (-3) ≤ 5 := by
    rw [Real.exp_neg]
    have h3' : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h3']
    have hge : (20 : ℝ) ≤ (Real.exp 1) ^ 3 := by
      calc (20 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := by gcongr
    have hinv : ((Real.exp 1) ^ 3)⁻¹ ≤ 1 / 20 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hge
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- Crude uniform upper bound `P₀ t ≤ 18` for all `t ≥ 1`. -/
private lemma P₀_le_eighteen {t : ℝ} (ht : 1 ≤ t) : P₀ t ≤ 18 := by
  have hP3 : P₀ 3 ≤ 5 := (P₀_bounds_ge3 le_rfl).2.trans exp_three_quarters_bounds.2.2.2
  have hanti : P₀ t ≤ P₀ 1 := P₀_antitone Set.self_mem_Ici ht ht
  have hP1 : P₀ 1 = 3 * (1 + P₀ 3) - 1 := by
    have := P₀_eq_small (s := 1) le_rfl (by norm_num)
    simpa using this
  linarith

/-- Key monotonicity: `t ↦ t * exp (-(3 / 4) * t)` is antitone on `[4 / 3, ∞)`,
so `((3 + c) / t) * exp (-(3 / 4) * (3 + c)) ≤ exp (-(3 / 4) * t)` for `4 / 3 ≤ t ≤ 3 + c`. -/
private lemma mul_exp_three_quarters_antitone {t b : ℝ} (ht : 4 / 3 ≤ t) (htb : t ≤ b) :
    (b / t) * Real.exp (-(3 / 4) * b) ≤ Real.exp (-(3 / 4) * t) := by
  let g : ℝ → ℝ := fun x => x * Real.exp (-(3 / 4) * x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((1 - (3 / 4) * x) * Real.exp (-(3 / 4) * x)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => -(3 / 4 : ℝ) * u) (-(3 / 4)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(3 / 4 : ℝ))
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(3 / 4) * u))
        (Real.exp (-(3 / 4) * x) * (-(3 / 4))) x :=
      (Real.hasDerivAt_exp (-(3 / 4) * x)).comp x h1
    exact ((hasDerivAt_id x).mul h2).congr_deriv (by simp only [id_eq]; ring)
  have hanti : AntitoneOn g (Set.Ici (4 / 3)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (4 / 3)) ?_ ?_ ?_
    · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg_deriv x).deriv]
      have hx' : 4 / 3 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hgb : g b ≤ g t := hanti ht (ht.trans htb) htb
  simp only [g] at hgb
  have htpos : 0 < t := by linarith
  calc (b / t) * Real.exp (-(3 / 4) * b)
      = (b * Real.exp (-(3 / 4) * b)) / t := by ring
    _ ≤ (t * Real.exp (-(3 / 4) * t)) / t := div_le_div_of_nonneg_right hgb htpos.le
    _ = Real.exp (-(3 / 4) * t) := by field_simp

/-- Translation of `Ioi` integrals: `∫ u in Ioi s, f (u - c) = ∫ v in Ioi (s - c), f v`. -/
private lemma integral_Ioi_sub_const (f : ℝ → ℝ) (s c : ℝ) :
    ∫ u in Set.Ioi s, f (u - c) = ∫ v in Set.Ioi (s - c), f v := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have heq : (Set.Ioi s).indicator (fun u => f (u - c)) =
      fun u => (Set.Ioi (s - c)).indicator f (u - c) := by
    ext u
    by_cases h : s < u
    · have h' : s - c < u - c := by linarith
      simp [Set.indicator_of_mem (show u ∈ Set.Ioi s from h),
        Set.indicator_of_mem (show u - c ∈ Set.Ioi (s - c) from h')]
    · have h' : ¬ (s - c < u - c) := by linarith
      simp [Set.indicator_of_notMem (show u ∉ Set.Ioi s from h),
        Set.indicator_of_notMem (show u - c ∉ Set.Ioi (s - c) from h')]
  rw [heq]
  exact integral_sub_right_eq_self ((Set.Ioi (s - c)).indicator f) c

/-- Translation of `IntegrableOn` on `Ioi`. -/
private lemma integrableOn_Ioi_sub_const {f : ℝ → ℝ} {s c : ℝ}
    (hf : IntegrableOn f (Set.Ioi (s - c))) :
    IntegrableOn (fun u => f (u - c)) (Set.Ioi s) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hf ⊢
  have heq : (Set.Ioi s).indicator (fun u => f (u - c)) =
      fun u => (Set.Ioi (s - c)).indicator f (u - c) := by
    ext u
    by_cases h : s < u
    · have h' : s - c < u - c := by linarith
      simp [Set.indicator_of_mem (show u ∈ Set.Ioi s from h),
        Set.indicator_of_mem (show u - c ∈ Set.Ioi (s - c) from h')]
    · have h' : ¬ (s - c < u - c) := by linarith
      simp [Set.indicator_of_notMem (show u ∉ Set.Ioi s from h),
        Set.indicator_of_notMem (show u - c ∉ Set.Ioi (s - c) from h')]
  rw [heq]
  exact hf.comp_sub_right c

/-- Basic non-negativity, antitonicity, and integrability of `P_shift` and `Q_shift`. -/
private lemma P_shift_nonneg {c ε_t η_M s : ℝ} (_hc0 : 0 < c) (hε : 0 < ε_t) (hη : 0 < η_M)
    (hs : 1 ≤ s) : 0 ≤ P_shift c ε_t η_M s := by
  by_cases h : 3 + c ≤ s
  · simp only [P_shift, if_pos h]
    have h1 := P₀_nonneg (s := s - c) (by linarith)
    positivity
  · simp only [P_shift, if_neg h]
    have hP3 := P₀_nonneg (s := 3) (by norm_num)
    have h3s : 1 ≤ (3 + c) / s := (one_le_div (by linarith)).mpr (le_of_lt (lt_of_not_ge h))
    have hprod1 : 1 ≤ (1 + η_M) * ((3 + c) / s) := by nlinarith
    have hprod2 : 1 ≤ 1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c)) := by
      have : 0 ≤ ε_t * Real.exp (-(3 / 4) * (3 + c)) := by positivity
      linarith
    nlinarith

private lemma Q_shift_nonneg {c ε_t s : ℝ} (hε : 0 < ε_t) (hs : 2 + c ≤ s) :
    0 ≤ Q_shift c ε_t s := by
  simp only [Q_shift]
  have h1 := (Q₀_bounds (s := s - c) (by linarith)).1
  positivity

private lemma P_shift_antitone {c ε_t η_M : ℝ} (hc0 : 0 < c) (hε : 0 < ε_t) (hη : 0 < η_M) :
    AntitoneOn (P_shift c ε_t η_M) (Set.Ici 1) := by
  intro a ha b hb hab
  by_cases hb3 : 3 + c ≤ b
  · by_cases ha3 : 3 + c ≤ a
    · simp only [P_shift, if_pos ha3, if_pos hb3]
      have h1 : P₀ (b - c) ≤ P₀ (a - c) :=
        P₀_antitone (show 1 ≤ a - c by linarith) (show 1 ≤ b - c by linarith) (by linarith)
      have h2 : ε_t * Real.exp (-(3 / 4) * b) ≤ ε_t * Real.exp (-(3 / 4) * a) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hε.le
      linarith
    · have hle_cut : P_shift c ε_t η_M b ≤ P_shift c ε_t η_M (3 + c) := by
        simp only [P_shift, if_pos hb3, if_pos (le_rfl : 3 + c ≤ 3 + c)]
        have h1 : P₀ (b - c) ≤ P₀ (3 + c - c) :=
          P₀_antitone (by norm_num) (show 1 ≤ b - c by linarith) (by linarith)
        have h2 : ε_t * Real.exp (-(3 / 4) * b) ≤ ε_t * Real.exp (-(3 / 4) * (3 + c)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hε.le
        linarith
      have hge_cut : P_shift c ε_t η_M (3 + c) ≤ P_shift c ε_t η_M a := by
        simp only [P_shift, if_pos (le_rfl : 3 + c ≤ 3 + c), if_neg ha3]
        have h3a : 1 ≤ (3 + c) / a := (one_le_div (by linarith [ha.out])).mpr (le_of_lt (lt_of_not_ge ha3))
        have hP3 := P₀_nonneg (s := 3) (by norm_num)
        have hexp : 0 ≤ ε_t * Real.exp (-(3 / 4) * (3 + c)) := by positivity
        have h3c : 3 + c - c = 3 := by ring
        rw [h3c]
        have hprod1 : 1 ≤ (1 + η_M) * ((3 + c) / a) := by nlinarith
        nlinarith
      exact hle_cut.trans hge_cut
  · have ha3 : ¬ (3 + c ≤ a) := fun h => hb3 (h.trans hab)
    simp only [P_shift, if_neg ha3, if_neg hb3]
    have hdiv : (3 + c) / b ≤ (3 + c) / a :=
      div_le_div_of_nonneg_left (by linarith) (by linarith [ha.out]) hab
    have hP3 := P₀_nonneg (s := 3) (by norm_num)
    have hpos : 0 ≤ 1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c)) := by positivity
    have hmul : (1 + η_M) * ((3 + c) / b) * (1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c))) ≤
        (1 + η_M) * ((3 + c) / a) * (1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by linarith)) hpos
    linarith

private lemma Q_shift_antitone {c ε_t : ℝ} (hε : 0 < ε_t) :
    AntitoneOn (Q_shift c ε_t) (Set.Ici (2 + c)) := by
  intro a ha b hb hab
  simp only [Q_shift]
  have h1 : Q₀ (b - c) ≤ Q₀ (a - c) :=
    Q₀_antitone (show 2 ≤ a - c by linarith [ha.out]) (show 2 ≤ b - c by linarith [hb.out]) (by linarith)
  have h2 : ε_t * Real.exp (-(3 / 4) * b) ≤ ε_t * Real.exp (-(3 / 4) * a) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hε.le
  linarith

private lemma integrableOn_Q_shift_sub_one {c ε_t s : ℝ} (_hε : 0 < ε_t) (hs : 3 + c ≤ s) :
    IntegrableOn (fun u => Q_shift c ε_t (u - 1)) (Set.Ioi s) := by
  have h1 : IntegrableOn (fun u => Q₀ (u - 1 - c)) (Set.Ioi s) := by
    have hcont : ContinuousOn (fun u : ℝ => Q₀ (u - 1 - c)) (Set.Ioi s) :=
      Q₀_continuousOn.comp ((continuousOn_id.sub continuousOn_const).sub continuousOn_const)
        (fun u hu => by show 2 ≤ u - 1 - c; linarith [hu.out])
    refine integrableOn_of_bound_exp (C := 100 * Real.exp (1 + c)) (a := 1) zero_lt_one
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    intro u hu
    have hb := Q₀_bounds (s := u - 1 - c) (by linarith [hu.out])
    refine ⟨hb.1, ?_⟩
    calc Q₀ (u - 1 - c) ≤ 100 * Real.exp (-(u - 1 - c)) := hb.2
      _ = (100 * Real.exp (1 + c)) * Real.exp (-1 * u) := by
          have : Real.exp (-(u - 1 - c)) = Real.exp (1 + c) * Real.exp (-1 * u) := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
  have h2 : IntegrableOn (fun u => ε_t * Real.exp (-(3 / 4) * (u - 1))) (Set.Ioi s) :=
    (integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) s).const_mul ε_t
  exact h1.add h2

private lemma integrableOn_P_shift_sub_one {c ε_t η_M s : ℝ} (hc0 : 0 < c) (_hε : 0 < ε_t)
    (_hη : 0 < η_M) (hs : 2 + c ≤ s) :
    IntegrableOn (fun u => P_shift c ε_t η_M (u - 1)) (Set.Ioi s) := by
  have hint_tail : IntegrableOn (fun u => P_shift c ε_t η_M (u - 1)) (Set.Ioi (4 + c)) := by
    have heq : Set.EqOn (fun u => P_shift c ε_t η_M (u - 1))
        (fun u => P₀ (u - 1 - c) + ε_t * Real.exp (-(3 / 4) * (u - 1))) (Set.Ioi (4 + c)) := by
      intro u hu; simp only [P_shift, if_pos (show 3 + c ≤ u - 1 by linarith [hu.out])]
    have h1 : IntegrableOn (fun u => P₀ (u - 1 - c)) (Set.Ioi (4 + c)) := by
      have hcont : ContinuousOn (fun u : ℝ => P₀ (u - 1 - c)) (Set.Ioi (4 + c)) :=
        P₀_continuousOn.comp ((continuousOn_id.sub continuousOn_const).sub continuousOn_const)
          (fun u hu => by show 1 ≤ u - 1 - c; linarith [hu.out])
      refine integrableOn_of_bound_exp (C := 100 * Real.exp (1 + c)) (a := 1) zero_lt_one
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      intro u hu
      have hb := P₀_bounds_ge3 (s := u - 1 - c) (by linarith [hu.out])
      refine ⟨hb.1, ?_⟩
      calc P₀ (u - 1 - c) ≤ 100 * Real.exp (-(u - 1 - c)) := hb.2
        _ = (100 * Real.exp (1 + c)) * Real.exp (-1 * u) := by
            have : Real.exp (-(u - 1 - c)) = Real.exp (1 + c) * Real.exp (-1 * u) := by
              rw [← Real.exp_add]; congr 1; ring
            linarith
    have h2 : IntegrableOn (fun u => ε_t * Real.exp (-(3 / 4) * (u - 1))) (Set.Ioi (4 + c)) :=
      (integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) (4 + c)).const_mul ε_t
    exact (h1.add h2).congr_fun (fun u hu => (heq hu).symm) measurableSet_Ioi
  by_cases hs4 : 4 + c ≤ s
  · exact hint_tail.mono_set (fun x hx => lt_of_le_of_lt hs4 hx)
  · have hs_le4 : s ≤ 4 + c := le_of_not_ge hs4
    have hIoc : IntegrableOn (fun u => P_shift c ε_t η_M (u - 1)) (Set.Ioc s (4 + c)) := by
      have hcont : ContinuousOn (fun u : ℝ =>
          (1 + η_M) * ((3 + c) / (u - 1)) * (1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c))) - 1)
          (Set.Icc s (4 + c)) :=
        (((continuousOn_const.mul (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
          (fun u hu => by show u - 1 ≠ 0; linarith [hu.1]))).mul continuousOn_const).sub continuousOn_const)
      refine ((hcont.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self).congr_fun_ae ?_
      have hae : ∀ᵐ u ∂volume.restrict (Set.Ioc s (4 + c)), u ∈ Set.Ioc s (4 + c) ∧ u ≠ 4 + c := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (show ∀ᵐ u : ℝ ∂volume, u ≠ 4 + c by rw [ae_iff]; simp)] with u h1 h2
        exact ⟨h1, h2⟩
      filter_upwards [hae] with u ⟨hu, hu4⟩
      have hlt : ¬ (3 + c ≤ u - 1) := by
        have := lt_of_le_of_ne hu.2 hu4
        linarith
      simp only [P_shift, if_neg hlt]
    have hunion : Set.Ioi s = Set.Ioc s (4 + c) ∪ Set.Ioi (4 + c) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h; by_cases h4 : x ≤ 4 + c; exact Or.inl ⟨h, h4⟩; exact Or.inr (lt_of_not_ge h4)
      · rintro (⟨h, _⟩ | h); exact h; linarith
    rw [hunion]
    exact hIoc.union hint_tail

/-- **Analytic Super-Solution Inequality 1 (`P_shift`):**
for `0 < c ≤ 1/4`, `0 < ε_t ≤ c / 400`, `0 < η_M ≤ ε_t / 10^8`, and ALL `s ≥ 3 + c`:
`(1 + η_M) * ∫_s^∞ Q_shift (u - 1) du + s * η_M * Q_shift (s - 1) ≤ s * P_shift s`. -/
private lemma P_shift_supersol {c ε_t η_M s : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε0 : 0 < ε_t) (hε1 : ε_t ≤ c / 400) (hη0 : 0 < η_M) (hη1 : η_M ≤ ε_t / 10 ^ 8)
    (hs : 3 + c ≤ s) :
    (1 + η_M) * (∫ u in Set.Ioi s, Q_shift c ε_t (u - 1)) +
      s * η_M * Q_shift c ε_t (s - 1) ≤ s * P_shift c ε_t η_M s := by
  have hη_small : η_M ≤ 1 / 10 ^ 10 := by linarith
  have h1 : IntegrableOn (fun u => Q₀ (u - 1 - c)) (Set.Ioi s) := by
    have hcont : ContinuousOn (fun u : ℝ => Q₀ (u - 1 - c)) (Set.Ioi s) :=
      Q₀_continuousOn.comp ((continuousOn_id.sub continuousOn_const).sub continuousOn_const)
        (fun u hu => by show 2 ≤ u - 1 - c; linarith [hu.out])
    refine integrableOn_of_bound_exp (C := 100 * Real.exp (1 + c)) (a := 1) zero_lt_one
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    intro u hu
    have hb := Q₀_bounds (s := u - 1 - c) (by linarith [hu.out])
    refine ⟨hb.1, ?_⟩
    calc Q₀ (u - 1 - c) ≤ 100 * Real.exp (-(u - 1 - c)) := hb.2
      _ = (100 * Real.exp (1 + c)) * Real.exp (-1 * u) := by
          have : Real.exp (-(u - 1 - c)) = Real.exp (1 + c) * Real.exp (-1 * u) := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
  have h2 : IntegrableOn (fun u => ε_t * Real.exp (-(3 / 4) * (u - 1))) (Set.Ioi s) :=
    (integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) s).const_mul ε_t
  have hint_Q₀ : ∫ u in Set.Ioi s, Q₀ (u - 1 - c) = (s - c) * P₀ (s - c) := by
    have hshift : ∫ u in Set.Ioi s, Q₀ (u - 1 - c) = ∫ v in Set.Ioi (s - c), Q₀ (v - 1) := by
      have hrew : (fun u : ℝ => Q₀ (u - 1 - c)) = fun u => Q₀ ((u - c) - 1) := by
        ext u; congr 1; ring
      rw [hrew]
      exact integral_Ioi_sub_const (fun v => Q₀ (v - 1)) s c
    rw [hshift, P₀_eq_integral (show 3 ≤ s - c by linarith)]
    have hsc0 : s - c ≠ 0 := by linarith
    field_simp
  have hint_exp : ∫ u in Set.Ioi s, ε_t * Real.exp (-(3 / 4) * (u - 1)) =
      ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s) := by
    rw [integral_const_mul, integral_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) s]
    have hrew : Real.exp ((3 / 4) * (1 - s)) = Real.exp (3 / 4) * Real.exp (-(3 / 4) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew]; ring
  have hint_sum : ∫ u in Set.Ioi s, Q_shift c ε_t (u - 1) =
      (s - c) * P₀ (s - c) + ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s) := by
    have hfun : (fun u => Q_shift c ε_t (u - 1)) =
        fun u => Q₀ (u - 1 - c) + ε_t * Real.exp (-(3 / 4) * (u - 1)) := by
      ext u; rfl
    rw [hfun, integral_add h1 h2, hint_Q₀, hint_exp]
  rw [hint_sum, P_shift, if_pos hs]
  -- Bound every η_M term against s * ε_t * exp (-(3 / 4) * s)
  have hexp_pos : 0 < Real.exp (-(3 / 4) * s) := Real.exp_pos _
  have hP0_nn : 0 ≤ P₀ (s - c) := P₀_nonneg (s := s - c) (by linarith)
  have hP0_ub : P₀ (s - c) ≤ 200 * Real.exp (-(3 / 4) * s) := by
    have hle := (P₀_bounds_ge3 (s := s - c) (by linarith)).2
    have he1 : Real.exp (-(s - c)) ≤ 2 * Real.exp (-(3 / 4) * s) := by
      have hc_le : Real.exp c ≤ 2 := by
        have h1' : Real.exp c ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
        have h2' : Real.exp (1 / 2) ≤ 2 := by
          have hsq : (Real.exp (1 / 2)) ^ 2 < (2 : ℝ) ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [exp_one_bounds.2]
          nlinarith [Real.exp_pos (1 / 2)]
        linarith
      have hdecay : Real.exp (-(1 / 4) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hfact : Real.exp (-(s - c)) = Real.exp c * Real.exp (-(1 / 4) * s) * Real.exp (-(3 / 4) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hfact]
      have hprod : Real.exp c * Real.exp (-(1 / 4) * s) ≤ 2 := by
        nlinarith [Real.exp_pos c, Real.exp_pos (-(1 / 4) * s)]
      exact mul_le_mul_of_nonneg_right hprod hexp_pos.le
    linarith
  have hQ0_ub : Q₀ (s - 1 - c) ≤ 400 * Real.exp (-(3 / 4) * s) := by
    have hle := (Q₀_bounds (s := s - 1 - c) (by linarith)).2
    simp only [Qinit] at hle
    have hdecay : Real.exp (-(1 / 4) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he1c : Real.exp (1 + c) ≤ 4 := by
      have h1' : Real.exp (1 + c) ≤ Real.exp (5 / 4) := Real.exp_le_exp.mpr (by linarith)
      have h2' : Real.exp (5 / 4) ≤ 4 := by
        have hpow : (Real.exp (5 / 4)) ^ 4 < (4 : ℝ) ^ 4 := by
          have h5 : (Real.exp (5 / 4)) ^ 4 = (Real.exp 1) ^ 5 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
          have he_hi := exp_one_bounds.2
          rw [h5]
          calc (Real.exp 1) ^ 5 < (272 / 100 : ℝ) ^ 5 := by gcongr
            _ < (4 : ℝ) ^ 4 := by norm_num
        by_contra hc'
        push Not at hc'
        have : (4 : ℝ) ^ 4 ≤ (Real.exp (5 / 4)) ^ 4 := by gcongr
        linarith
      linarith
    have hfact : Real.exp (-(s - 1 - c)) = Real.exp (1 + c) * Real.exp (-(1 / 4) * s) * Real.exp (-(3 / 4) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hfact] at hle
    have hprod : Real.exp (1 + c) * Real.exp (-(1 / 4) * s) ≤ 4 := by
      nlinarith [Real.exp_pos (1 + c), Real.exp_pos (-(1 / 4) * s)]
    have hmul4 : Real.exp (1 + c) * Real.exp (-(1 / 4) * s) * Real.exp (-(3 / 4) * s) ≤
        4 * Real.exp (-(3 / 4) * s) := mul_le_mul_of_nonneg_right hprod hexp_pos.le
    linarith
  have hQshift_ub : Q_shift c ε_t (s - 1) ≤ (400 + 3 * ε_t) * Real.exp (-(3 / 4) * s) := by
    simp only [Q_shift]
    have hexp_s1 : Real.exp (-(3 / 4) * (s - 1)) = Real.exp (3 / 4) * Real.exp (-(3 / 4) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_s1]
    have h3 := exp_three_quarters_bounds.2.1
    have hε3 : ε_t * (Real.exp (3 / 4) * Real.exp (-(3 / 4) * s)) ≤ 3 * ε_t * Real.exp (-(3 / 4) * s) := by
      calc ε_t * (Real.exp (3 / 4) * Real.exp (-(3 / 4) * s))
          = Real.exp (3 / 4) * (ε_t * Real.exp (-(3 / 4) * s)) := by ring
        _ ≤ 3 * (ε_t * Real.exp (-(3 / 4) * s)) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 3 * ε_t * Real.exp (-(3 / 4) * s) := by ring
    linarith
  have h43 := exp_three_quarters_bounds.1
  have hspos : 0 < s := by linarith
  have hterm1 : (1 + η_M) * (ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s)) ≤
      (29 / 30) * s * ε_t * Real.exp (-(3 / 4) * s) := by
    have hcoef : (1 + η_M) * ((4 / 3) * Real.exp (3 / 4)) ≤ 29 / 10 := by nlinarith
    have hcoef2 : (1 + η_M) * ((4 / 3) * Real.exp (3 / 4)) ≤ (29 / 30) * s := by linarith
    have hprod := mul_le_mul_of_nonneg_right hcoef2 (mul_nonneg hε0.le hexp_pos.le)
    linarith
  have hterm2 : η_M * ((s - c) * P₀ (s - c)) ≤ (1 / 100) * s * ε_t * Real.exp (-(3 / 4) * s) := by
    have hsc : (s - c) * P₀ (s - c) ≤ s * (200 * Real.exp (-(3 / 4) * s)) :=
      mul_le_mul (by linarith) hP0_ub hP0_nn (by linarith)
    have h200 : 200 * η_M ≤ (1 / 100) * ε_t := by linarith
    calc η_M * ((s - c) * P₀ (s - c))
        ≤ η_M * (s * (200 * Real.exp (-(3 / 4) * s))) := mul_le_mul_of_nonneg_left hsc hη0.le
      _ = (200 * η_M) * (s * Real.exp (-(3 / 4) * s)) := by ring
      _ ≤ ((1 / 100) * ε_t) * (s * Real.exp (-(3 / 4) * s)) := mul_le_mul_of_nonneg_right h200 (by positivity)
      _ = (1 / 100) * s * ε_t * Real.exp (-(3 / 4) * s) := by ring
  have hterm3 : s * η_M * Q_shift c ε_t (s - 1) ≤ (1 / 100) * s * ε_t * Real.exp (-(3 / 4) * s) := by
    have h403 : η_M * (400 + 3 * ε_t) ≤ (1 / 100) * ε_t := by nlinarith
    calc s * η_M * Q_shift c ε_t (s - 1)
        ≤ s * η_M * ((400 + 3 * ε_t) * Real.exp (-(3 / 4) * s)) :=
          mul_le_mul_of_nonneg_left hQshift_ub (mul_nonneg hspos.le hη0.le)
      _ = (η_M * (400 + 3 * ε_t)) * (s * Real.exp (-(3 / 4) * s)) := by ring
      _ ≤ ((1 / 100) * ε_t) * (s * Real.exp (-(3 / 4) * s)) := mul_le_mul_of_nonneg_right h403 (by positivity)
      _ = (1 / 100) * s * ε_t * Real.exp (-(3 / 4) * s) := by ring
  have h_extra : 0 ≤ c * P₀ (s - c) := mul_nonneg hc0.le hP0_nn
  have h_margin : 0 ≤ (1 / 100) * s * ε_t * Real.exp (-(3 / 4) * s) := by positivity
  have h_exp_s : (1 + η_M) * ((s - c) * P₀ (s - c) + ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s)) =
      (s - c) * P₀ (s - c) + η_M * ((s - c) * P₀ (s - c)) +
      (1 + η_M) * (ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s)) := by ring
  rw [h_exp_s]
  linarith

/-- Helper pointwise upper bounds on `P_shift` for `Q_shift_supersol`. -/
private lemma P_shift_small_ub {c ε_t η_M u : ℝ} (hc0 : 0 < c) (hη0 : 0 < η_M)
    (hu1 : 2 + c ≤ u) (hu2 : u < 4 + c) :
    P_shift c ε_t η_M (u - 1) ≤
      P₀ (u - 1 - c) + 20 * η_M +
      (1 + η_M) * ((3 + c) / (u - 1)) * ε_t * Real.exp (-(3 / 4) * (3 + c)) := by
  have hlt3 : ¬ (3 + c ≤ u - 1) := by linarith
  simp only [P_shift, if_neg hlt3]
  have hratio : (3 + c) / (u - 1) ≤ 3 / (u - 1 - c) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hP3_nn : 0 ≤ P₀ 3 := P₀_nonneg (by norm_num)
  have hP0_eq : 1 + P₀ (u - 1 - c) = (3 / (u - 1 - c)) * (1 + P₀ 3) := by
    rw [P₀_eq_small (by linarith) (by linarith)]; ring
  have hmain : ((3 + c) / (u - 1)) * (1 + P₀ 3) ≤ 1 + P₀ (u - 1 - c) := by
    rw [hP0_eq]; exact mul_le_mul_of_nonneg_right hratio (by linarith)
  have hP0_18 : 1 + P₀ (u - 1 - c) ≤ 19 := by linarith [P₀_le_eighteen (t := u - 1 - c) (by linarith)]
  have hsplit_alg : (1 + η_M) * ((3 + c) / (u - 1)) * (1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c))) - 1 =
      (1 + η_M) * (((3 + c) / (u - 1)) * (1 + P₀ 3)) - 1 +
      (1 + η_M) * ((3 + c) / (u - 1)) * ε_t * Real.exp (-(3 / 4) * (3 + c)) := by ring
  rw [hsplit_alg]
  nlinarith

private lemma P_shift_crude_ub {c ε_t η_M t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε0 : 0 < ε_t) (hε1 : ε_t ≤ c / 400) (hη0 : 0 < η_M) (hη1 : η_M ≤ ε_t / 10 ^ 8)
    (ht : 1 ≤ t) : P_shift c ε_t η_M t ≤ 25 := by
  by_cases ht3 : 3 + c ≤ t
  · simp only [P_shift, if_pos ht3]
    have h1 := P₀_le_eighteen (t := t - c) (by linarith)
    have h2 : Real.exp (-(3 / 4) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  · simp only [P_shift, if_neg ht3]
    have hP3 : P₀ 3 ≤ 5 := (P₀_bounds_ge3 le_rfl).2.trans exp_three_quarters_bounds.2.2.2
    have hP3_nn : 0 ≤ P₀ 3 := P₀_nonneg (by norm_num)
    have hdiv : (3 + c) / t ≤ 3 + c := div_le_self (by linarith) ht
    have hdiv_nn : 0 ≤ (3 + c) / t := div_nonneg (by linarith) (by linarith)
    have hexp : Real.exp (-(3 / 4) * (3 + c)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : 1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c)) ≤ 7 := by nlinarith
    have h1_nn : 0 ≤ 1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c)) := by positivity
    have h2 : (1 + η_M) * ((3 + c) / t) ≤ (1 + 1 / 100) * (13 / 4) := by
      have h3c : (3 + c) / t ≤ 13 / 4 := by linarith
      nlinarith
    have h3 : (1 + η_M) * ((3 + c) / t) * (1 + P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c))) ≤
        ((1 + 1 / 100) * (13 / 4)) * 7 :=
      mul_le_mul h2 h1 h1_nn (by norm_num)
    linarith

private lemma integrableOn_P₀_sub_one_sub {c s : ℝ} (hs : 2 + c ≤ s) :
    IntegrableOn (fun u => P₀ (u - 1 - c)) (Set.Ioi s) := by
  have h1 := integrableOn_Ioi_sub_const (c := c) (integrableOn_P₀_sub_one (s := s - c) (by linarith))
  exact h1.congr_fun (fun u _ => by ring) measurableSet_Ioi

private lemma integral_P₀_sub_one_sub {c s : ℝ} (hs : 2 + c ≤ s) :
    ∫ u in Set.Ioi s, P₀ (u - 1 - c) = (s - c) * Q₀ (s - c) := by
  have hrew : (fun u : ℝ => P₀ (u - 1 - c)) = fun u => P₀ ((u - c) - 1) := by
    ext u; congr 1; ring
  rw [hrew, integral_Ioi_sub_const (fun v => P₀ (v - 1)) s c, Q₀_eq_integral (show 2 ≤ s - c by linarith)]
  have hsc0 : s - c ≠ 0 := by linarith
  field_simp

/-- Regime 1 of `Q_shift_supersol`: `2 + c ≤ s ≤ 29 / 10`. -/
private lemma Q_shift_supersol_small {c ε_t η_M s : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε0 : 0 < ε_t) (hε1 : ε_t ≤ c / 400) (hη0 : 0 < η_M) (hη1 : η_M ≤ ε_t / 10 ^ 8)
    (hs : 2 + c ≤ s) (hs29 : s ≤ 29 / 10) :
    (1 + η_M) * (∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1)) +
      s * η_M * P_shift c ε_t η_M (s - 1) ≤ s * Q_shift c ε_t s := by
  have hP0_int := integrableOn_P₀_sub_one_sub hs
  have hint_P0 := integral_P₀_sub_one_sub hs
  have hQ0_lb : (1 : ℝ) / 15 ≤ Q₀ (s - c) := Q₀_ge_one_fifteenth (by linarith) (by linarith)
  have hsplit_P := integral_Ioi_eq_interval_add_Ioi (show s ≤ 4 + c by linarith)
    (integrableOn_P_shift_sub_one hc0 hε0 hη0 hs)
  have hsplit_P0 := integral_Ioi_eq_interval_add_Ioi (show s ≤ 4 + c by linarith) hP0_int
  have htail_le : ∫ u in Set.Ioi (4 + c), P_shift c ε_t η_M (u - 1) ≤
      (∫ u in Set.Ioi (4 + c), P₀ (u - 1 - c)) + 2 * ε_t := by
    have heq : ∫ u in Set.Ioi (4 + c), P_shift c ε_t η_M (u - 1) =
        ∫ u in Set.Ioi (4 + c), (P₀ (u - 1 - c) + ε_t * Real.exp (-(3 / 4) * (u - 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      simp only [P_shift, if_pos (show 3 + c ≤ u - 1 by linarith [hu.out])]
    have hP0_4 : IntegrableOn (fun u => P₀ (u - 1 - c)) (Set.Ioi (4 + c)) :=
      hP0_int.mono_set (fun u hu => lt_of_le_of_lt (show s ≤ 4 + c by linarith) hu)
    rw [heq, integral_add hP0_4
      ((integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) (4 + c)).const_mul ε_t),
      integral_const_mul, integral_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) (4 + c)]
    have h1 : Real.exp ((3 / 4) * (1 - (4 + c))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [h1, hε0]
  have hhead_le : ∫ u in s..(4 + c), P_shift c ε_t η_M (u - 1) ≤
      (∫ u in s..(4 + c), P₀ (u - 1 - c)) + 60 * η_M + 12 * ε_t := by
    have hle_int : ∫ u in s..(4 + c), P_shift c ε_t η_M (u - 1) ≤
        ∫ u in s..(4 + c), (P₀ (u - 1 - c) + (20 * η_M + 4 * ε_t)) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_ae_restrict
        ((integrableOn_P_shift_sub_one hc0 hε0 hη0 hs).mono_set (fun u hu => hu.1))
        ((hP0_int.mono_set (fun u hu => hu.1)).add (integrableOn_const (by simp))) ?_
      have hae : ∀ᵐ u ∂volume.restrict (Set.Ioc s (4 + c)), u ∈ Set.Ioc s (4 + c) ∧ u ≠ 4 + c := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (show ∀ᵐ u : ℝ ∂volume, u ≠ 4 + c by rw [ae_iff]; simp)] with u h1 h2
        exact ⟨h1, h2⟩
      filter_upwards [hae] with u ⟨hu, hu4⟩
      have hlt := lt_of_le_of_ne hu.2 hu4
      have hub := P_shift_small_ub (ε_t := ε_t) hc0 hη0 (by linarith [hu.1]) hlt
      have hdiv : (3 + c) / (u - 1) ≤ 3 + c := div_le_self (by linarith) (by linarith [hu.1])
      have hexp : Real.exp (-(3 / 4) * (3 + c)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : (1 + η_M) * ((3 + c) / (u - 1)) * ε_t * Real.exp (-(3 / 4) * (3 + c)) ≤ 4 * ε_t := by
        have h1' : (1 + η_M) * ((3 + c) / (u - 1)) ≤ 4 := by nlinarith [hdiv, hc1, hη0, hη1, hε1]
        have h2' : ε_t * Real.exp (-(3 / 4) * (3 + c)) ≤ ε_t := by nlinarith [hexp, hε0]
        have h3' := mul_le_mul h1' h2' (by positivity) (by norm_num)
        linarith
      linarith
    have h1 : IntervalIntegrable (fun u => P₀ (u - 1 - c)) volume s (4 + c) :=
      intervalIntegrable_of_integrableOn_Ioi (by linarith) hP0_int
    rw [intervalIntegral.integral_add h1 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hle_int
    have hlen : 4 + c - s ≤ 3 := by linarith
    have hprod : (4 + c - s) * (20 * η_M + 4 * ε_t) ≤ 3 * (20 * η_M + 4 * ε_t) :=
      mul_le_mul_of_nonneg_right hlen (by linarith)
    linarith
  have htot_int : ∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1) ≤
      (s - c) * Q₀ (s - c) + 60 * η_M + 14 * ε_t := by linarith
  have hQ0_le1 : Q₀ (s - c) ≤ 1 := by
    rw [← Q₀_two_eq_one]
    exact Q₀_antitone Set.self_mem_Ici (show 2 ≤ s - c by linarith) (by linarith)
  have hP_s1 : P_shift c ε_t η_M (s - 1) ≤ 25 := P_shift_crude_ub hc0 hc1 hε0 hε1 hη0 hη1 (by linarith)
  simp only [Q_shift]
  have hterm_s : 0 ≤ s * (ε_t * Real.exp (-(3 / 4) * s)) :=
    mul_nonneg (by linarith) (mul_nonneg hε0.le (Real.exp_pos _).le)
  have h1' : (1 + η_M) * ∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1) ≤
      (1 + η_M) * ((s - c) * Q₀ (s - c) + 60 * η_M + 14 * ε_t) :=
    mul_le_mul_of_nonneg_left htot_int (by linarith)
  have h2' : s * η_M * P_shift c ε_t η_M (s - 1) ≤ 75 * η_M := by
    have ha : s * η_M ≤ 3 * η_M := by nlinarith [hs29, hη0]
    have hb := mul_le_mul ha hP_s1 (P_shift_nonneg hc0 hε0 hη0 (by linarith)) (mul_nonneg (by norm_num) hη0.le)
    linarith
  have h3' : η_M * ((s - c) * Q₀ (s - c)) ≤ 3 * η_M := by
    have hsc3 : (s - c) * Q₀ (s - c) ≤ 3 := by
      have hsc : s - c ≤ 3 := by linarith
      exact (mul_le_mul hsc hQ0_le1 (by linarith) (by norm_num)).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left hsc3 hη0.le).trans (by linarith)
  have h4' : (1 + η_M) * (60 * η_M + 14 * ε_t) ≤ 100 * η_M + 15 * ε_t := by
    have hη_le : η_M ≤ 1 / 100 := by linarith
    nlinarith [hη0, hη_le, hε0]
  have h5' : c / 15 ≤ c * Q₀ (s - c) := by
    have := mul_le_mul_of_nonneg_left hQ0_lb hc0.le
    linarith
  have hexp1 : (1 + η_M) * ((s - c) * Q₀ (s - c) + 60 * η_M + 14 * ε_t) =
      (s - c) * Q₀ (s - c) + η_M * ((s - c) * Q₀ (s - c)) + (1 + η_M) * (60 * η_M + 14 * ε_t) := by ring
  rw [hexp1] at h1'
  linarith

/-- Integral upper bound helper for Regime 2 (`29 / 10 < s`) of `Q_shift_supersol`. -/
private lemma Q_shift_supersol_large_int {c ε_t η_M s : ℝ} (hc0 : 0 < c)
    (hε0 : 0 < ε_t) (hη0 : 0 < η_M) (hs_gt : 29 / 10 < s) (hs : 2 + c ≤ s) :
    ∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1) ≤
      (s - c) * Q₀ (s - c) + (1 + η_M) * ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s) +
      (if s < 4 + c then 40 * η_M else 0) := by
  have hP0_int := integrableOn_P₀_sub_one_sub hs
  have hint_P0 := integral_P₀_sub_one_sub hs
  have hint_exp_val : ∫ u in Set.Ioi s, ((1 + η_M) * ε_t) * Real.exp (-(3 / 4) * (u - 1)) =
      (1 + η_M) * ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s) := by
    rw [integral_const_mul, integral_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) s]
    have hrew : Real.exp ((3 / 4) * (1 - s)) = Real.exp (3 / 4) * Real.exp (-(3 / 4) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew]; ring
  by_cases hs4 : 4 + c ≤ s
  · rw [if_neg (not_lt_of_ge hs4), add_zero]
    have heq : ∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1) =
        ∫ u in Set.Ioi s, (P₀ (u - 1 - c) + ε_t * Real.exp (-(3 / 4) * (u - 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      simp only [P_shift, if_pos (show 3 + c ≤ u - 1 by linarith [hu.out])]
    rw [heq, integral_add hP0_int ((integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) s).const_mul ε_t),
      hint_P0, integral_const_mul, integral_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) s]
    have hrew : Real.exp ((3 / 4) * (1 - s)) = Real.exp (3 / 4) * Real.exp (-(3 / 4) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    have hnn : 0 ≤ η_M * (ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s)) := by positivity
    linarith
  · have hslt4 : s < 4 + c := lt_of_not_ge hs4
    rw [if_pos hslt4]
    have hsplit_P := integral_Ioi_eq_interval_add_Ioi (le_of_lt hslt4)
      (integrableOn_P_shift_sub_one hc0 hε0 hη0 hs)
    have hsplit_P0 := integral_Ioi_eq_interval_add_Ioi (le_of_lt hslt4) hP0_int
    have hsplit_exp := integral_Ioi_eq_interval_add_Ioi (le_of_lt hslt4)
      ((integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) s).const_mul ((1 + η_M) * ε_t))
    have htail_le : ∫ u in Set.Ioi (4 + c), P_shift c ε_t η_M (u - 1) ≤
        (∫ u in Set.Ioi (4 + c), P₀ (u - 1 - c)) +
        ∫ u in Set.Ioi (4 + c), ((1 + η_M) * ε_t) * Real.exp (-(3 / 4) * (u - 1)) := by
      have heq : ∫ u in Set.Ioi (4 + c), P_shift c ε_t η_M (u - 1) =
          ∫ u in Set.Ioi (4 + c), (P₀ (u - 1 - c) + ε_t * Real.exp (-(3 / 4) * (u - 1))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        simp only [P_shift, if_pos (show 3 + c ≤ u - 1 by linarith [hu.out])]
      have hP0_4 : IntegrableOn (fun u => P₀ (u - 1 - c)) (Set.Ioi (4 + c)) :=
        hP0_int.mono_set (fun u hu => lt_of_le_of_lt (le_of_lt hslt4) hu)
      rw [heq, integral_add hP0_4
        ((integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) (4 + c)).const_mul ε_t)]
      refine add_le_add le_rfl (setIntegral_mono_on
        ((integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) (4 + c)).const_mul ε_t)
        ((integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) (4 + c)).const_mul ((1 + η_M) * ε_t))
        measurableSet_Ioi fun u _ =>
          mul_le_mul_of_nonneg_right (by nlinarith [hη0, hε0]) (Real.exp_pos _).le)
    have hhead_le : ∫ u in s..(4 + c), P_shift c ε_t η_M (u - 1) ≤
        (∫ u in s..(4 + c), P₀ (u - 1 - c)) +
        (∫ u in s..(4 + c), ((1 + η_M) * ε_t) * Real.exp (-(3 / 4) * (u - 1))) + 40 * η_M := by
      have hle_int : ∫ u in s..(4 + c), P_shift c ε_t η_M (u - 1) ≤
          ∫ u in s..(4 + c), (P₀ (u - 1 - c) + ((1 + η_M) * ε_t) * Real.exp (-(3 / 4) * (u - 1)) + 20 * η_M) := by
        rw [intervalIntegral.integral_of_le (le_of_lt hslt4), intervalIntegral.integral_of_le (le_of_lt hslt4)]
        have hexp_s : IntegrableOn (fun u => ((1 + η_M) * ε_t) * Real.exp (-(3 / 4) * (u - 1))) (Set.Ioi s) :=
          (integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) s).const_mul ((1 + η_M) * ε_t)
        refine setIntegral_mono_ae_restrict
          ((integrableOn_P_shift_sub_one hc0 hε0 hη0 hs).mono_set (fun u hu => hu.1))
          (((hP0_int.mono_set (fun u hu => hu.1)).add
            (hexp_s.mono_set (fun u hu => hu.1))).add (integrableOn_const (by simp))) ?_
        have hae : ∀ᵐ u ∂volume.restrict (Set.Ioc s (4 + c)), u ∈ Set.Ioc s (4 + c) ∧ u ≠ 4 + c := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae (show ∀ᵐ u : ℝ ∂volume, u ≠ 4 + c by rw [ae_iff]; simp)] with u h1 h2
          exact ⟨h1, h2⟩
        filter_upwards [hae] with u ⟨hu, hu4⟩
        have hlt := lt_of_le_of_ne hu.2 hu4
        have hub := P_shift_small_ub (ε_t := ε_t) hc0 hη0 (by linarith [hu.1]) hlt
        have hmono := mul_exp_three_quarters_antitone (t := u - 1) (b := 3 + c) (by linarith [hu.1]) (by linarith)
        have hterm : (1 + η_M) * ((3 + c) / (u - 1)) * ε_t * Real.exp (-(3 / 4) * (3 + c)) ≤
            ((1 + η_M) * ε_t) * Real.exp (-(3 / 4) * (u - 1)) := by
          have hrew : (1 + η_M) * ((3 + c) / (u - 1)) * ε_t * Real.exp (-(3 / 4) * (3 + c)) =
              ((1 + η_M) * ε_t) * (((3 + c) / (u - 1)) * Real.exp (-(3 / 4) * (3 + c))) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hmono (by positivity)
        linarith
      have hi1 := intervalIntegrable_of_integrableOn_Ioi (le_of_lt hslt4) hP0_int
      have hi2 := intervalIntegrable_of_integrableOn_Ioi (le_of_lt hslt4)
        ((integrableOn_exp_neg_sub_one_Ioi (a := 3 / 4) (by norm_num) s).const_mul ((1 + η_M) * ε_t))
      rw [intervalIntegral.integral_add (hi1.add hi2) intervalIntegrable_const,
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul] at hle_int
      have hlen : 4 + c - s ≤ 2 := by linarith
      have h20 : (4 + c - s) * (20 * η_M) ≤ 40 * η_M := by nlinarith [hlen, hη0]
      linarith
    linarith

/-- Regime 2 of `Q_shift_supersol`: `29 / 10 < s`. -/
private lemma Q_shift_supersol_large {c ε_t η_M s : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε0 : 0 < ε_t) (hε1 : ε_t ≤ c / 400) (hη0 : 0 < η_M) (hη1 : η_M ≤ ε_t / 10 ^ 8)
    (hs_gt : 29 / 10 < s) :
    (1 + η_M) * (∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1)) +
      s * η_M * P_shift c ε_t η_M (s - 1) ≤ s * Q_shift c ε_t s := by
  have hs : 2 + c ≤ s := by linarith
  have hexp_pos : 0 < Real.exp (-(3 / 4) * s) := Real.exp_pos _
  have hQ0_nn : 0 ≤ Q₀ (s - c) := (Q₀_bounds (s := s - c) (by linarith)).1
  have h43 := exp_three_quarters_bounds.1
  have h3 := exp_three_quarters_bounds.2.1
  have hexp_m4 := exp_three_quarters_bounds.2.2.1
  have hint_le := Q_shift_supersol_large_int hc0 hε0 hη0 hs_gt hs
  have hspos : 0 < s := by linarith
  have hif_le : (1 + η_M) * (if s < 4 + c then 40 * η_M else 0) ≤
      (1 / 1000) * s * ε_t * Real.exp (-(3 / 4) * s) := by
    split_ifs with hslt4
    · have hexp_lb : (1 : ℝ) / 60 ≤ Real.exp (-(3 / 4) * s) :=
        hexp_m4.trans (Real.exp_le_exp.mpr (by linarith))
      have h1 : (1 + η_M) * (40 * η_M) ≤ 50 * η_M := by nlinarith [hη0, hη1, hε1, hc1]
      have h2 : 50 * η_M ≤ (1 / 1000) * (29 / 10) * ε_t * (1 / 60) := by linarith
      have ha : (29 / 10 : ℝ) * (1 / 60) ≤ s * Real.exp (-(3 / 4) * s) :=
        mul_le_mul (le_of_lt hs_gt) hexp_lb (by norm_num) hspos.le
      have hb : (1 / 1000) * ε_t * ((29 / 10) * (1 / 60)) ≤
          (1 / 1000) * ε_t * (s * Real.exp (-(3 / 4) * s)) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      linarith
    · rw [mul_zero]; positivity
  have hQ0_ub : Q₀ (s - c) ≤ 200 * Real.exp (-(3 / 4) * s) := by
    have hle := (Q₀_bounds (s := s - c) (by linarith)).2
    simp only [Qinit] at hle
    have hc_le : Real.exp c ≤ 2 := by
      have h1' : Real.exp c ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2' : Real.exp (1 / 2) ≤ 2 := by
        have hsq : (Real.exp (1 / 2)) ^ 2 < (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [exp_one_bounds.2]
        nlinarith [Real.exp_pos (1 / 2)]
      linarith
    have hdecay : Real.exp (-(1 / 4) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hfact : Real.exp (-(s - c)) = Real.exp c * Real.exp (-(1 / 4) * s) * Real.exp (-(3 / 4) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hfact] at hle
    have hprod : Real.exp c * Real.exp (-(1 / 4) * s) ≤ 2 := by
      nlinarith [Real.exp_pos c, Real.exp_pos (-(1 / 4) * s)]
    have hmul2 := mul_le_mul_of_nonneg_right hprod hexp_pos.le
    linarith
  have hterm_Q0 : η_M * ((s - c) * Q₀ (s - c)) ≤ (1 / 1000) * s * ε_t * Real.exp (-(3 / 4) * s) := by
    have hsc : (s - c) * Q₀ (s - c) ≤ s * (200 * Real.exp (-(3 / 4) * s)) :=
      mul_le_mul (by linarith) hQ0_ub hQ0_nn hspos.le
    have h200 : 200 * η_M ≤ (1 / 1000) * ε_t := by linarith
    calc η_M * ((s - c) * Q₀ (s - c))
        ≤ η_M * (s * (200 * Real.exp (-(3 / 4) * s))) := mul_le_mul_of_nonneg_left hsc hη0.le
      _ = (200 * η_M) * (s * Real.exp (-(3 / 4) * s)) := by ring
      _ ≤ ((1 / 1000) * ε_t) * (s * Real.exp (-(3 / 4) * s)) := mul_le_mul_of_nonneg_right h200 (by positivity)
      _ = (1 / 1000) * s * ε_t * Real.exp (-(3 / 4) * s) := by ring
  have hPs1_ub : P_shift c ε_t η_M (s - 1) ≤ 2000 * Real.exp (-(3 / 4) * s) := by
    by_cases hs4 : 4 + c ≤ s
    · simp only [P_shift, if_pos (show 3 + c ≤ s - 1 by linarith)]
      have hle := (P₀_bounds_ge3 (s := s - 1 - c) (by linarith)).2
      have hdecay : Real.exp (-(1 / 4) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he1c : Real.exp (1 + c) ≤ 4 := by
        have h1' : Real.exp (1 + c) ≤ Real.exp (5 / 4) := Real.exp_le_exp.mpr (by linarith)
        have h2' : Real.exp (5 / 4) ≤ 4 := by
          have hpow : (Real.exp (5 / 4)) ^ 4 < (4 : ℝ) ^ 4 := by
            have h5 : (Real.exp (5 / 4)) ^ 4 = (Real.exp 1) ^ 5 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
            have he_hi := exp_one_bounds.2
            rw [h5]
            calc (Real.exp 1) ^ 5 < (272 / 100 : ℝ) ^ 5 := by gcongr
              _ < (4 : ℝ) ^ 4 := by norm_num
          by_contra hc'
          push Not at hc'
          have : (4 : ℝ) ^ 4 ≤ (Real.exp (5 / 4)) ^ 4 := by gcongr
          linarith
        linarith
      have hfact : Real.exp (-(s - 1 - c)) = Real.exp (1 + c) * Real.exp (-(1 / 4) * s) * Real.exp (-(3 / 4) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hfact] at hle
      have hprod : Real.exp (1 + c) * Real.exp (-(1 / 4) * s) ≤ 4 := by
        nlinarith [Real.exp_pos (1 + c), Real.exp_pos (-(1 / 4) * s)]
      have hP0_400 : P₀ (s - 1 - c) ≤ 400 * Real.exp (-(3 / 4) * s) := by
        have := mul_le_mul_of_nonneg_right hprod hexp_pos.le
        linarith
      have hexp_s1 : Real.exp (-(3 / 4) * (s - 1)) = Real.exp (3 / 4) * Real.exp (-(3 / 4) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_s1]
      have hε3 : ε_t * (Real.exp (3 / 4) * Real.exp (-(3 / 4) * s)) ≤ 3 * Real.exp (-(3 / 4) * s) := by
        have hε_le1 : ε_t ≤ 1 := by linarith
        have : ε_t * Real.exp (3 / 4) ≤ 3 := by
          exact (mul_le_mul hε_le1 h3 (Real.exp_pos _).le zero_le_one).trans (by norm_num)
        calc ε_t * (Real.exp (3 / 4) * Real.exp (-(3 / 4) * s))
            = (ε_t * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s) := by ring
          _ ≤ 3 * Real.exp (-(3 / 4) * s) := mul_le_mul_of_nonneg_right this hexp_pos.le
      linarith
    · have hexp_lb : (1 : ℝ) / 60 ≤ Real.exp (-(3 / 4) * s) :=
        hexp_m4.trans (Real.exp_le_exp.mpr (by linarith))
      have h25 := P_shift_crude_ub hc0 hc1 hε0 hε1 hη0 hη1 (by linarith : (1 : ℝ) ≤ s - 1)
      linarith
  have hterm_Ps1 : s * η_M * P_shift c ε_t η_M (s - 1) ≤ (1 / 1000) * s * ε_t * Real.exp (-(3 / 4) * s) := by
    have h2000 : 2000 * η_M ≤ (1 / 1000) * ε_t := by linarith
    calc s * η_M * P_shift c ε_t η_M (s - 1)
        ≤ s * η_M * (2000 * Real.exp (-(3 / 4) * s)) :=
          mul_le_mul_of_nonneg_left hPs1_ub (mul_nonneg hspos.le hη0.le)
      _ = (2000 * η_M) * (s * Real.exp (-(3 / 4) * s)) := by ring
      _ ≤ ((1 / 1000) * ε_t) * (s * Real.exp (-(3 / 4) * s)) := mul_le_mul_of_nonneg_right h2000 (by positivity)
      _ = (1 / 1000) * s * ε_t * Real.exp (-(3 / 4) * s) := by ring
  have hterm_main : (1 + η_M) * ((1 + η_M) * ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s)) ≤
      (286 / 290) * s * ε_t * Real.exp (-(3 / 4) * s) := by
    have hη_tiny : η_M ≤ 1 / 10 ^ 6 := by linarith
    have hcoef : (1 + η_M) * (1 + η_M) * ((4 / 3) * Real.exp (3 / 4)) ≤ 286 / 100 := by
      have hsq : (1 + η_M) * (1 + η_M) ≤ 286 / 285 := by nlinarith [hη0, hη_tiny]
      exact (mul_le_mul hsq h43 (by positivity) (by norm_num)).trans (by norm_num)
    have hcoef2 : (1 + η_M) * (1 + η_M) * ((4 / 3) * Real.exp (3 / 4)) ≤ (286 / 290) * s := by linarith
    have hprod := mul_le_mul_of_nonneg_right hcoef2 (mul_nonneg hε0.le hexp_pos.le)
    linarith
  have h_extra : 0 ≤ c * Q₀ (s - c) := mul_nonneg hc0.le hQ0_nn
  have h_margin : 0 ≤ (1 / 1000) * s * ε_t * Real.exp (-(3 / 4) * s) := by positivity
  have hmult_int := mul_le_mul_of_nonneg_left hint_le (by linarith : (0 : ℝ) ≤ 1 + η_M)
  have hexpand : (1 + η_M) * ((s - c) * Q₀ (s - c) +
      (1 + η_M) * ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s) +
      (if s < 4 + c then 40 * η_M else 0)) =
      (s - c) * Q₀ (s - c) + η_M * ((s - c) * Q₀ (s - c)) +
      (1 + η_M) * ((1 + η_M) * ε_t * ((4 / 3) * Real.exp (3 / 4)) * Real.exp (-(3 / 4) * s)) +
      (1 + η_M) * (if s < 4 + c then 40 * η_M else 0) := by ring
  rw [hexpand] at hmult_int
  simp only [Q_shift]
  linarith

/-- **Analytic Super-Solution Inequality 2 (`Q_shift`):**
for `0 < c ≤ 1/4`, `0 < ε_t ≤ c / 400`, `0 < η_M ≤ ε_t / 10^8`, and ALL `s ≥ 2 + c`:
`(1 + η_M) * ∫_s^∞ P_shift (u - 1) du + s * η_M * P_shift (s - 1) ≤ s * Q_shift s`. -/
private lemma Q_shift_supersol {c ε_t η_M s : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε0 : 0 < ε_t) (hε1 : ε_t ≤ c / 400) (hη0 : 0 < η_M) (hη1 : η_M ≤ ε_t / 10 ^ 8)
    (hs : 2 + c ≤ s) :
    (1 + η_M) * (∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1)) +
      s * η_M * P_shift c ε_t η_M (s - 1) ≤ s * Q_shift c ε_t s := by
  by_cases hs29 : s ≤ 29 / 10
  · exact Q_shift_supersol_small hc0 hc1 hε0 hε1 hη0 hη1 hs hs29
  · exact Q_shift_supersol_large hc0 hc1 hε0 hε1 hη0 hη1 (lt_of_not_ge hs29)

/- ---------------------------------------------------------------------------
Section 3D: Exact Discrete-to-Integral Bound and Rosser Sieve Main Induction
--------------------------------------------------------------------------- -/

/-- Exact discrete Abel summation identity on `Finset.Ico w z`:
`∑_{n=w}^{z-1} (a n - a (n+1)) * b n = a w * b w - a z * b z + ∑_{n=w}^{z-1} a (n+1) * (b (n+1) - b n)`. -/
private lemma sum_Ico_sub_mul (a b : ℕ → ℝ) {w z : ℕ} (hwz : w ≤ z) :
    ∑ n ∈ Finset.Ico w z, (a n - a (n + 1)) * b n =
      a w * b w - a z * b z + ∑ n ∈ Finset.Ico w z, a (n + 1) * (b (n + 1) - b n) := by
  induction z, hwz using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, ih]
    ring

/-- Helper: exact telescoping of contiguous interval integrals for `u : ℕ → ℝ`. -/
private lemma sum_Ico_intervalIntegral_antitone {f : ℝ → ℝ} {u : ℕ → ℝ} {s : ℝ}
    {w z : ℕ} (hwz : w ≤ z)
    (hu_anti : ∀ n : ℕ, w ≤ n → n < z → u (n + 1) ≤ u n)
    (hu_ge : ∀ n : ℕ, w ≤ n → n ≤ z → s ≤ u n)
    (hf : IntegrableOn f (Set.Ioi s)) :
    ∑ n ∈ Finset.Ico w z, (∫ t in (u (n + 1))..(u n), f t) = ∫ t in (u z)..(u w), f t := by
  induction z, hwz using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm,
      ih (fun n h1 h2 => hu_anti n h1 (Nat.lt_succ_of_lt h2)) (fun n h1 h2 => hu_ge n h1 (Nat.le_succ_of_le h2))]
    have hle1 : u (m + 1) ≤ u m := hu_anti m hm (Nat.lt_succ_self m)
    have hle2 : u m ≤ u w := by
      have haux : ∀ k : ℕ, w ≤ k → k ≤ m → u k ≤ u w := by
        intro k hk hkm
        induction k, hk using Nat.le_induction with
        | base => exact le_rfl
        | succ j hj ihj =>
          exact (hu_anti j hj (by omega)).trans (ihj (by omega))
      exact haux m hm le_rfl
    have hi1 : IntervalIntegrable f volume (u (m + 1)) (u m) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle1]
      exact hf.mono_set (fun t ht => lt_of_le_of_lt (hu_ge (m + 1) (by omega) le_rfl) ht.1)
    have hi2 : IntervalIntegrable f volume (u m) (u w) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle2]
      exact hf.mono_set (fun t ht => lt_of_le_of_lt (hu_ge m hm (Nat.le_succ m)) ht.1)
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

/-- **Exact Discrete-to-Integral Sieve Bound** via finite Abel summation + lower Riemann sum
(requires ONLY antitonicity, non-negativity, and integrability of `g` — zero differentiability!):
for `4 ≤ z₀ ≤ w ≤ z`, `1 < D`, `s = log D / log z`, `g` antitone and non-negative on `[s - 1, ∞)`
and integrable on `Ioi (s - 1)` (i.e. `u ↦ g (u - 1)` integrable on `Ioi s`), and `180 / η ≤ log z₀`:
`∑_{p ∈ [w, z), prime} (1/p) * V(z₀, p) * g(log D / log p - 1) ≤
  V(z₀, z) * (((1 + η) / s) * ∫_s^∞ g(u - 1) du + η * g(s - 1))`. -/
private lemma sum_prime_div_Vprod_mul_le {η D : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hD : 1 < D) {z₀ w z : ℕ} (hz₀ : 4 ≤ z₀) (h1 : z₀ ≤ w) (h2 : w ≤ z)
    (hlog_z₀ : 180 / η ≤ Real.log (z₀ : ℝ))
    {g : ℝ → ℝ} (hg_nn : ∀ t : ℝ, Real.log D / Real.log (z : ℝ) - 1 ≤ t → 0 ≤ g t)
    (hg_anti : AntitoneOn g (Set.Ici (Real.log D / Real.log (z : ℝ) - 1)))
    (hg_int : IntegrableOn (fun u => g (u - 1)) (Set.Ioi (Real.log D / Real.log (z : ℝ)))) :
    ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ) * Vprod z₀ p * g (Real.log D / Real.log (p : ℝ) - 1) ≤
    Vprod z₀ z *
      (((1 + η) / (Real.log D / Real.log (z : ℝ))) *
          (∫ u in Set.Ioi (Real.log D / Real.log (z : ℝ)), g (u - 1)) +
        η * g (Real.log D / Real.log (z : ℝ) - 1)) := by
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hs_pos : 0 < s := div_pos hlogD hlogz
  have hVpos : 0 < Vprod z₀ z := Vprod_pos z₀ z
  let a : ℕ → ℝ := fun n => Vprod z₀ n
  let b : ℕ → ℝ := fun n => g (Real.log D / Real.log (n : ℝ) - 1)
  let c : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
  -- Step 1: rewrite prime sum as telescoping sum over `Ico w z`
  have hsum_eq : ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ) * Vprod z₀ p * g (Real.log D / Real.log (p : ℝ) - 1) =
      ∑ n ∈ Finset.Ico w z, (a n - a (n + 1)) * b n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : z₀ ≤ n := h1.trans (Finset.mem_Ico.mp hn).1
    have hV := Vprod_sub_Vprod_eq_sum hn1 (Nat.le_succ n)
    rw [Nat.Ico_succ_singleton, Finset.filter_singleton] at hV
    split_ifs at hV ⊢ with hnp
    · rw [Finset.sum_singleton] at hV
      simp only [a, b]; rw [hV]
    · rw [Finset.sum_empty] at hV
      simp only [a, b]; rw [hV, zero_mul]
  rw [hsum_eq, sum_Ico_sub_mul a b h2]
  -- Step 2: `b` is monotone increasing and non-negative on `[w, z]`
  have hlog_ge : ∀ n : ℕ, w ≤ n → n ≤ z → s ≤ Real.log D / Real.log (n : ℝ) := by
    intro n hnw hnz
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact div_le_div_of_nonneg_left hlogD.le hln (Real.log_le_log hn_pos (by exact_mod_cast hnz))
  have hb_nn : ∀ n : ℕ, w ≤ n → n ≤ z → 0 ≤ b n := fun n hnw hnz =>
    hg_nn _ (by linarith [hlog_ge n hnw hnz])
  have hb_mono : ∀ n : ℕ, w ≤ n → n < z → b n ≤ b (n + 1) := by
    intro n hnw hnz
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hle : Real.log D / Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log D / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left hlogD.le hln (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
    exact hg_anti (show s - 1 ≤ Real.log D / Real.log ((n + 1 : ℕ) : ℝ) - 1 by linarith [hlog_ge (n + 1) (by omega) hnz])
      (show s - 1 ≤ Real.log D / Real.log (n : ℝ) - 1 by linarith [hlog_ge n hnw (by omega)]) (by linarith)
  -- Step 3: substitute Mertens upper bound `a m ≤ C * c m` into `a w * b w` and `a (n+1) * (b(n+1) - b n)`
  set C : ℝ := (1 + η) * Vprod z₀ z * Real.log (z : ℝ)
  have hC_pos : 0 < C := by positivity
  have ha_le : ∀ m : ℕ, w ≤ m → m ≤ z → a m ≤ C * c m := by
    intro m hmw hmz
    have hmert := (Vprod_ratio_bounds hη0 hη1 hz₀ (h1.trans hmw) hmz hlog_z₀).1
    have hmul := (div_le_iff₀ hVpos).mp hmert
    simp only [a, C, c]
    calc Vprod z₀ m ≤ (1 + η) * (Real.log (z : ℝ) / Real.log (m : ℝ)) * Vprod z₀ z := hmul
      _ = (1 + η) * Vprod z₀ z * Real.log (z : ℝ) * (1 / Real.log (m : ℝ)) := by ring
  have hstep1 : a w * b w - a z * b z + ∑ n ∈ Finset.Ico w z, a (n + 1) * (b (n + 1) - b n) ≤
      C * (c w * b w - c z * b z + ∑ n ∈ Finset.Ico w z, c (n + 1) * (b (n + 1) - b n)) +
      (C * c z - a z) * b z := by
    have hbw : a w * b w ≤ (C * c w) * b w :=
      mul_le_mul_of_nonneg_right (ha_le w le_rfl h2) (hb_nn w le_rfl h2)
    have hsum_le : ∑ n ∈ Finset.Ico w z, a (n + 1) * (b (n + 1) - b n) ≤
        ∑ n ∈ Finset.Ico w z, (C * c (n + 1)) * (b (n + 1) - b n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnw := (Finset.mem_Ico.mp hn).1
      have hnz := (Finset.mem_Ico.mp hn).2
      exact mul_le_mul_of_nonneg_right (ha_le (n + 1) (by omega) hnz) (by linarith [hb_mono n hnw hnz])
    have hfact : ∑ n ∈ Finset.Ico w z, (C * c (n + 1)) * (b (n + 1) - b n) =
        C * ∑ n ∈ Finset.Ico w z, c (n + 1) * (b (n + 1) - b n) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  -- Step 4: reverse Abel summation on `c`
  rw [← sum_Ico_sub_mul c b h2] at hstep1
  have hcz_term : C * c z - a z = η * Vprod z₀ z := by
    simp only [C, c, a]
    field_simp [hlogz.ne']; ring
  -- Step 5: lower Riemann sum bound for `C * ∑ (c n - c (n+1)) * b n`
  have hriem : C * ∑ n ∈ Finset.Ico w z, (c n - c (n + 1)) * b n ≤
      Vprod z₀ z * (((1 + η) / s) * ∫ u in Set.Ioi s, g (u - 1)) := by
    let u : ℕ → ℝ := fun n => Real.log D / Real.log (n : ℝ)
    have hterm_eq : ∀ n ∈ Finset.Ico w z,
        C * ((c n - c (n + 1)) * b n) =
        Vprod z₀ z * ((1 + η) / s) * ((u n - u (n + 1)) * g (u n - 1)) := by
      intro n hn
      have hnw := (Finset.mem_Ico.mp hn).1
      have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
      have hln1 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))).ne'
      simp only [C, c, b, u, s]
      field_simp [hlogD.ne', hlogz.ne', hln, hln1]
    have hsum_rew : C * ∑ n ∈ Finset.Ico w z, (c n - c (n + 1)) * b n =
        Vprod z₀ z * ((1 + η) / s) * ∑ n ∈ Finset.Ico w z, (u n - u (n + 1)) * g (u n - 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl hterm_eq
    rw [hsum_rew]
    have hpiece : ∀ n ∈ Finset.Ico w z,
        (u n - u (n + 1)) * g (u n - 1) ≤ ∫ t in (u (n + 1))..(u n), g (t - 1) := by
      intro n hn
      have hnw := (Finset.mem_Ico.mp hn).1
      have hnz := (Finset.mem_Ico.mp hn).2
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hle : u (n + 1) ≤ u n :=
        div_le_div_of_nonneg_left hlogD.le hln (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
      have hge_s : s ≤ u (n + 1) := hlog_ge (n + 1) (by omega) hnz
      have hint_seg : IntervalIntegrable (fun t => g (t - 1)) volume (u (n + 1)) (u n) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        exact hg_int.mono_set (fun t ht => lt_of_le_of_lt hge_s ht.1)
      have hconst : (u n - u (n + 1)) * g (u n - 1) = ∫ _t in (u (n + 1))..(u n), g (u n - 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_seg fun t ht => ?_
      exact hg_anti (show s - 1 ≤ t - 1 by linarith [ht.1]) (show s - 1 ≤ u n - 1 by linarith [ht.1, ht.2])
        (by linarith [ht.2])
    have htele : ∑ n ∈ Finset.Ico w z, (∫ t in (u (n + 1))..(u n), g (t - 1)) =
        ∫ t in (u z)..(u w), g (t - 1) := by
      refine sum_Ico_intervalIntegral_antitone h2 (fun n hnw _ => ?_) hlog_ge hg_int
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      exact div_le_div_of_nonneg_left hlogD.le hln (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
    have hsum_int : ∑ n ∈ Finset.Ico w z, (u n - u (n + 1)) * g (u n - 1) ≤
        ∫ t in Set.Ioi s, g (t - 1) := by
      have h1' : ∑ n ∈ Finset.Ico w z, (u n - u (n + 1)) * g (u n - 1) ≤
          ∫ t in (u z)..(u w), g (t - 1) := by
        rw [← htele]; exact Finset.sum_le_sum hpiece
      have huz : u z = s := rfl
      rw [huz] at h1'
      have hsw : s ≤ u w := hlog_ge w le_rfl h2
      have hsplit := integral_Ioi_eq_interval_add_Ioi hsw hg_int
      have htail_nn : 0 ≤ ∫ t in Set.Ioi (u w), g (t - 1) :=
        setIntegral_nonneg measurableSet_Ioi fun t ht => hg_nn (t - 1) (by linarith [ht.out])
      linarith
    have hfac : Vprod z₀ z * (((1 + η) / s) * ∫ u in Set.Ioi s, g (u - 1)) =
        Vprod z₀ z * ((1 + η) / s) * ∫ u in Set.Ioi s, g (u - 1) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hsum_int (by positivity)
  rw [hcz_term] at hstep1
  have hbz : b z = g (s - 1) := rfl
  rw [hbz] at hstep1
  linarith

/-- Single-step helper for `deltaPlus_small_s_le` at the cutoff boundary `w = (w - 1) + 1`. -/
private lemma deltaPlus_small_s_step_le {c ε_t η_M D : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε0 : 0 < ε_t) (hε1 : ε_t ≤ c / 400) (hη0 : 0 < η_M)
    {z₀ m : ℕ} (hz₀ : 4 ≤ z₀) (hm : z₀ ≤ m) (hmD : (m : ℝ) ^ (3 + c) < D)
    (hP_m : deltaPlus z₀ (3 + c) D m ≤ P_shift c ε_t η_M (Real.log D / Real.log (m : ℝ)) * Vprod z₀ m)
    (hQ_m : (m : ℝ) ^ (2 + c) ≤ D / (m : ℝ) →
      deltaMinus z₀ (3 + c) (D / (m : ℝ)) m ≤ Q_shift c ε_t (Real.log (D / (m : ℝ)) / Real.log (m : ℝ)) * Vprod z₀ m) :
    rosserG z₀ (3 + c) true D (m + 1) ≤
      (1 + P_shift c ε_t η_M (3 + c) + 2 / (z₀ : ℝ)) * Vprod z₀ m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hz0_pos : (0 : ℝ) < z₀ := by exact_mod_cast (show 0 < z₀ by omega)
  have hlog_m : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hs_m : 3 + c < Real.log D / Real.log (m : ℝ) := by
    rw [lt_div_iff₀ hlog_m, ← Real.log_rpow hm_pos]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hm_pos _) hmD
  have hP_le : deltaPlus z₀ (3 + c) D m ≤ P_shift c ε_t η_M (3 + c) * Vprod z₀ m := by
    have hanti : P_shift c ε_t η_M (Real.log D / Real.log (m : ℝ)) ≤ P_shift c ε_t η_M (3 + c) :=
      P_shift_antitone hc0 hε0 hη0 (show (1 : ℝ) ≤ 3 + c by linarith)
        (show (1 : ℝ) ≤ Real.log D / Real.log (m : ℝ) by linarith) (le_of_lt hs_m)
    exact hP_m.trans (mul_le_mul_of_nonneg_right hanti (Vprod_pos z₀ m).le)
  rw [rosserG_succ]
  split_ifs with hcond
  · have hDp : (m : ℝ) ^ (2 + c) ≤ D / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hpow : (m : ℝ) ^ (2 + c) * (m : ℝ) = (m : ℝ) ^ (3 + c) := by
        rw [← Real.rpow_add_one hm_pos.ne']; congr 1; ring
      linarith
    have hQ := hQ_m hDp
    have hD_pos : 0 < D := lt_trans (Real.rpow_pos_of_pos hm_pos _) hmD
    have hlog_div : Real.log (D / (m : ℝ)) / Real.log (m : ℝ) = Real.log D / Real.log (m : ℝ) - 1 := by
      rw [Real.log_div hD_pos.ne' hm_pos.ne']; field_simp [hlog_m.ne']
    rw [hlog_div] at hQ
    have hQ_le2 : Q_shift c ε_t (Real.log D / Real.log (m : ℝ) - 1) ≤ 2 := by
      have hanti : Q_shift c ε_t (Real.log D / Real.log (m : ℝ) - 1) ≤ Q_shift c ε_t (2 + c) :=
        Q_shift_antitone hε0 Set.self_mem_Ici
          (show 2 + c ≤ Real.log D / Real.log (m : ℝ) - 1 by linarith) (by linarith)
      have hQ2c : Q_shift c ε_t (2 + c) ≤ 2 := by
        simp only [Q_shift]
        have h2cc : 2 + c - c = 2 := by ring
        rw [h2cc, Q₀_two_eq_one]
        have hexp : Real.exp (-(3 / 4) * (2 + c)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hε_le1 : ε_t ≤ 1 := by linarith
        have : ε_t * Real.exp (-(3 / 4) * (2 + c)) ≤ 1 :=
          (mul_le_mul hε_le1 hexp (Real.exp_pos _).le zero_le_one).trans (by norm_num)
        linarith
      linarith
    have hinv : (1 : ℝ) / (m : ℝ) ≤ 1 / (z₀ : ℝ) :=
      one_div_le_one_div_of_le hz0_pos (by exact_mod_cast hm)
    have hdm_le : (1 : ℝ) / (m : ℝ) * deltaMinus z₀ (3 + c) (D / (m : ℝ)) m ≤
        (2 / (z₀ : ℝ)) * Vprod z₀ m := by
      have h1' : deltaMinus z₀ (3 + c) (D / (m : ℝ)) m ≤ 2 * Vprod z₀ m :=
        hQ.trans (mul_le_mul_of_nonneg_right hQ_le2 (Vprod_pos z₀ m).le)
      have h2' := mul_le_mul_of_nonneg_left h1' (div_nonneg zero_le_one hm_pos.le)
      have h3' : (1 : ℝ) / (m : ℝ) * (2 * Vprod z₀ m) ≤ (1 / (z₀ : ℝ)) * (2 * Vprod z₀ m) :=
        mul_le_mul_of_nonneg_right hinv (mul_nonneg (by norm_num) (Vprod_pos z₀ m).le)
      have hrew : (1 / (z₀ : ℝ)) * (2 * Vprod z₀ m) = (2 / (z₀ : ℝ)) * Vprod z₀ m := by ring
      linarith
    have hG_eq : rosserG z₀ (3 + c) true D m -
        (1 : ℝ) / (m : ℝ) * rosserG z₀ (3 + c) false (D / (m : ℝ)) m =
        (1 - (1 : ℝ) / (m : ℝ)) * Vprod z₀ m + deltaPlus z₀ (3 + c) D m +
        (1 : ℝ) / (m : ℝ) * deltaMinus z₀ (3 + c) (D / (m : ℝ)) m := by
      simp only [deltaPlus, deltaMinus]; ring
    simp only [Bool.not_true]
    rw [hG_eq]
    have hnn : 0 ≤ (1 : ℝ) / (m : ℝ) * Vprod z₀ m :=
      mul_nonneg (div_nonneg zero_le_one hm_pos.le) (Vprod_pos z₀ m).le
    linarith
  · have hG_eq : rosserG z₀ (3 + c) true D m = Vprod z₀ m + deltaPlus z₀ (3 + c) D m := by
      simp only [deltaPlus]; ring
    rw [hG_eq]
    have hnn : 0 ≤ (2 / (z₀ : ℝ)) * Vprod z₀ m :=
      mul_nonneg (div_nonneg (by norm_num) hz0_pos.le) (Vprod_pos z₀ m).le
    linarith

/-- Tiny arithmetic helpers for `deltaPlus_small_s_le`. -/
private lemma log_succ_le_one_add_inv {z₀ m : ℕ} (hz₀ : 4 ≤ z₀) (hm : z₀ ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) ≤ (1 + 1 / (z₀ : ℝ)) * Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
  have hz0_pos : (0 : ℝ) < z₀ := by exact_mod_cast (show 0 < z₀ by omega)
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hdiff : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    have h1' := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
    rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at h1'
    have hrew : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
      rw [hcast]; field_simp [hm_pos.ne']; ring
    linarith
  have hinv : 1 / (m : ℝ) ≤ 1 / (z₀ : ℝ) := one_div_le_one_div_of_le hz0_pos (by exact_mod_cast hm)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at this; linarith
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    exact h4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ m by omega)))
  have hstep1 : 1 / (z₀ : ℝ) ≤ (1 / (z₀ : ℝ)) * Real.log (m : ℝ) :=
    le_mul_of_one_le_right (div_nonneg zero_le_one hz0_pos.le) hlog_ge1
  linarith

private lemma eta_prod_le_one_add {η_M x : ℝ} (hη0 : 0 < η_M) (hη_tiny : η_M ≤ 1 / 100)
    (hx0 : 0 ≤ x) (hx : x ≤ η_M / 16) :
    (1 + η_M / 8) * (1 + η_M / 4) * (1 + x) ≤ 1 + η_M := by
  have hη_sq : η_M * η_M ≤ (1 / 100) * η_M := mul_le_mul_of_nonneg_right hη_tiny hη0.le
  have hstep1 : (1 + η_M / 8) * (1 + η_M / 4) ≤ 1 + η_M / 2 := by
    have : (1 + η_M / 8) * (1 + η_M / 4) = 1 + (3 / 8) * η_M + (1 / 32) * (η_M * η_M) := by ring
    linarith
  have hstep3 : (1 + η_M / 8) * (1 + η_M / 4) * (1 + x) ≤ (1 + η_M / 2) * (1 + η_M / 16) :=
    mul_le_mul hstep1 (by linarith) (by linarith) (by linarith)
  have hstep4 : (1 + η_M / 2) * (1 + η_M / 16) ≤ 1 + η_M := by
    have : (1 + η_M / 2) * (1 + η_M / 16) = 1 + (9 / 16) * η_M + (1 / 32) * (η_M * η_M) := by ring
    linarith
  linarith

/-- Helper for small-`s` cutoff case (`1 ≤ log D / log z < 3 + c`) of `delta_le_PQ_mul_Vprod`. -/
private lemma deltaPlus_small_s_le {c ε_t η_M : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε0 : 0 < ε_t) (hε1 : ε_t ≤ c / 400) (hη0 : 0 < η_M) (hη1 : η_M ≤ ε_t / 10 ^ 8)
    {z₀ z : ℕ} (hz₀ : 4 ≤ z₀) (hz : z₀ ≤ z)
    (hlog_z₀ : 720 / η_M ≤ Real.log (z₀ : ℝ)) (hz₀_large : 16 / η_M ≤ (z₀ : ℝ))
    {D : ℝ} (hzD : (z : ℝ) ≤ D) (hsB : ¬ (3 + c ≤ Real.log D / Real.log (z : ℝ)))
    (ih : ∀ m < z, z₀ ≤ m → ∀ (D' : ℝ),
      ((m : ℝ) ≤ D' → deltaPlus z₀ (3 + c) D' m ≤ P_shift c ε_t η_M (Real.log D' / Real.log (m : ℝ)) * Vprod z₀ m) ∧
      ((m : ℝ) ^ (2 + c) ≤ D' → deltaMinus z₀ (3 + c) D' m ≤ Q_shift c ε_t (Real.log D' / Real.log (m : ℝ)) * Vprod z₀ m)) :
    deltaPlus z₀ (3 + c) D z ≤ P_shift c ε_t η_M (Real.log D / Real.log (z : ℝ)) * Vprod z₀ z := by
  have hη_half : η_M ≤ 1 / 2 := by linarith
  have hη4_pos : 0 < η_M / 4 := by linarith
  have hη4_half : η_M / 4 ≤ 1 / 2 := by linarith
  have hlog_z₀_4 : 180 / (η_M / 4) ≤ Real.log (z₀ : ℝ) := by
    have : 180 / (η_M / 4) = 720 / η_M := by ring
    linarith
  have hlog_z₀_1 : 180 / η_M ≤ Real.log (z₀ : ℝ) := by
    have : 180 / η_M ≤ 720 / η_M := div_le_div_of_nonneg_right (by norm_num) hη0.le
    linarith
  have hz_pos : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hz0_pos : (0 : ℝ) < z₀ := by exact_mod_cast (show 0 < z₀ by omega)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hVpos : 0 < Vprod z₀ z := Vprod_pos z₀ z
  have hD1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast (show 1 < z by omega)) hzD
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  have hs_pos : 0 < s := div_pos hlogD hlogz
  have hs_lt : s < 3 + c := lt_of_not_ge hsB
  have hD_lt : D < (z : ℝ) ^ (3 + c) := by
    have h1' : Real.log D < (3 + c) * Real.log (z : ℝ) := (div_lt_iff₀ hlogz).mp hs_lt
    rw [← Real.log_rpow hz_pos] at h1'
    exact (Real.log_lt_log_iff (by linarith) (Real.rpow_pos_of_pos hz_pos _)).mp h1'
  have hex : ∃ w : ℕ, z₀ ≤ w ∧ D ≤ (w : ℝ) ^ (3 + c) := ⟨z, hz, hD_lt.le⟩
  obtain ⟨w, hw_spec, hw_min⟩ :
      ∃ w : ℕ, (z₀ ≤ w ∧ D ≤ (w : ℝ) ^ (3 + c)) ∧ ∀ m, z₀ ≤ m → D ≤ (m : ℝ) ^ (3 + c) → w ≤ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
  have hw_le_z : w ≤ z := hw_min z hz hD_lt.le
  have hcut : rosserG z₀ (3 + c) true D z = rosserG z₀ (3 + c) true D w := by
    refine rosserG_true_eq_of_cutoff z₀ (3 + c) D hw_le_z fun p hp1 _ _ => ?_
    exact hw_spec.2.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp1) (by linarith))
  have hP3c_def : P_shift c ε_t η_M (3 + c) = P₀ 3 + ε_t * Real.exp (-(3 / 4) * (3 + c)) := by
    simp only [P_shift, if_pos (le_rfl : 3 + c ≤ 3 + c)]
    have : 3 + c - c = 3 := by ring
    rw [this]
  have hPs_def : 1 + P_shift c ε_t η_M s =
      (1 + η_M) * ((3 + c) / s) * (1 + P_shift c ε_t η_M (3 + c)) := by
    rw [hP3c_def]; simp only [P_shift, if_neg hsB]; ring
  have hP3c_nn : 0 ≤ P_shift c ε_t η_M (3 + c) := P_shift_nonneg hc0 hε0 hη0 (by linarith)
  have hG_le : rosserG z₀ (3 + c) true D w ≤ (1 + P_shift c ε_t η_M s) * Vprod z₀ z := by
    by_cases hwz0 : w = z₀
    · rw [hwz0, rosserG_eq_one_of_le z₀ (3 + c) true D le_rfl]
      have hmert := (Vprod_ratio_bounds hη0 hη_half hz₀ le_rfl hz hlog_z₀_1).1
      rw [Vprod_eq_one_of_le le_rfl] at hmert
      have hlogz0 : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z₀ by omega))
      have hlogD_le : Real.log D ≤ (3 + c) * Real.log (z₀ : ℝ) := by
        rw [← Real.log_rpow hz0_pos]
        exact Real.log_le_log (by linarith) (hwz0 ▸ hw_spec.2)
      have hratio : Real.log (z : ℝ) / Real.log (z₀ : ℝ) ≤ (3 + c) / s := by
        simp only [s]
        rw [div_div_eq_mul_div, div_le_div_iff₀ hlogz0 hlogD]
        nlinarith
      have h1V : 1 ≤ (1 + η_M) * ((3 + c) / s) * Vprod z₀ z := by
        have h1' := (div_le_iff₀ hVpos).mp hmert
        have h2' : (1 + η_M) * (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) ≤ (1 + η_M) * ((3 + c) / s) :=
          mul_le_mul_of_nonneg_left hratio (by linarith)
        nlinarith
      rw [hPs_def]
      have h3s_nn : 0 ≤ (1 + η_M) * ((3 + c) / s) * Vprod z₀ z := by positivity
      nlinarith
    · have hwm : z₀ ≤ w - 1 := by omega
      have hwm_lt : w - 1 < z := by omega
      have hwm_pos : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < w - 1 by omega)
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
      have hwm_D : ((w - 1 : ℕ) : ℝ) ^ (3 + c) < D := by
        by_contra h
        push Not at h
        have := hw_min (w - 1) hwm h
        omega
      have hw_eq : w = (w - 1) + 1 := by omega
      have hwm_le_D : ((w - 1 : ℕ) : ℝ) ≤ D := by
        have h1' : ((w - 1 : ℕ) : ℝ) ≤ ((w - 1 : ℕ) : ℝ) ^ (3 + c) := by
          calc ((w - 1 : ℕ) : ℝ) = ((w - 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((w - 1 : ℕ) : ℝ) ^ (3 + c) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ w - 1 by omega)) (by linarith)
        linarith
      have hlog_wm : 0 < Real.log ((w - 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < w - 1 by omega))
      have hGw_le : rosserG z₀ (3 + c) true D w ≤
          (1 + P_shift c ε_t η_M (3 + c) + 2 / (z₀ : ℝ)) * Vprod z₀ (w - 1) := by
        rw [hw_eq]
        exact deltaPlus_small_s_step_le hc0 hc1 hε0 hε1 hη0 hz₀ hwm hwm_D
          ((ih (w - 1) hwm_lt hwm D).1 hwm_le_D)
          ((ih (w - 1) hwm_lt hwm (D / ((w - 1 : ℕ) : ℝ))).2)
      have hmert := (Vprod_ratio_bounds hη4_pos hη4_half hz₀ hwm (le_of_lt hwm_lt) hlog_z₀_4).1
      have hV_le : Vprod z₀ (w - 1) ≤ (1 + η_M / 4) * (Real.log (z : ℝ) / Real.log ((w - 1 : ℕ) : ℝ)) * Vprod z₀ z :=
        (div_le_iff₀ hVpos).mp hmert
      have hlog_step : Real.log (w : ℝ) ≤ (1 + 1 / (z₀ : ℝ)) * Real.log ((w - 1 : ℕ) : ℝ) := by
        rw [hw_eq]; exact log_succ_le_one_add_inv hz₀ hwm
      have hlogD_le : Real.log D ≤ (3 + c) * Real.log (w : ℝ) := by
        rw [← Real.log_rpow hw_pos]
        exact Real.log_le_log (by linarith) hw_spec.2
      have hlog_ratio : Real.log (z : ℝ) / Real.log ((w - 1 : ℕ) : ℝ) ≤
          (1 + 1 / (z₀ : ℝ)) * ((3 + c) / s) := by
        simp only [s]
        rw [div_div_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ hlog_wm hlogD]
        have hlogD_le2 : Real.log D ≤ (3 + c) * ((1 + 1 / (z₀ : ℝ)) * Real.log ((w - 1 : ℕ) : ℝ)) :=
          hlogD_le.trans (mul_le_mul_of_nonneg_left hlog_step (by linarith))
        have hmulz := mul_le_mul_of_nonneg_left hlogD_le2 hlogz.le
        linarith
      have h1z0 : 1 / (z₀ : ℝ) ≤ η_M / 16 := by
        rw [div_le_div_iff₀ hz0_pos (by norm_num)]
        have := (div_le_iff₀ hη0).mp hz₀_large
        linarith
      have h2z0 : 1 + P_shift c ε_t η_M (3 + c) + 2 / (z₀ : ℝ) ≤
          (1 + η_M / 8) * (1 + P_shift c ε_t η_M (3 + c)) := by
        have h2eq : 2 / (z₀ : ℝ) = 2 * (1 / (z₀ : ℝ)) := by ring
        have h2le : 2 / (z₀ : ℝ) ≤ η_M / 8 := by linarith
        have hmulP : η_M / 8 ≤ (η_M / 8) * (1 + P_shift c ε_t η_M (3 + c)) :=
          le_mul_of_one_le_right (by linarith) (by linarith)
        have hexp : (1 + η_M / 8) * (1 + P_shift c ε_t η_M (3 + c)) =
            1 + P_shift c ε_t η_M (3 + c) + (η_M / 8) * (1 + P_shift c ε_t η_M (3 + c)) := by ring
        linarith
      have hprod_coef : (1 + η_M / 8) * (1 + η_M / 4) * (1 + 1 / (z₀ : ℝ)) ≤ 1 + η_M :=
        eta_prod_le_one_add hη0 (by linarith) (div_nonneg zero_le_one hz0_pos.le) h1z0
      rw [hPs_def]
      calc rosserG z₀ (3 + c) true D w
          ≤ (1 + P_shift c ε_t η_M (3 + c) + 2 / (z₀ : ℝ)) * Vprod z₀ (w - 1) := hGw_le
        _ ≤ ((1 + η_M / 8) * (1 + P_shift c ε_t η_M (3 + c))) *
            ((1 + η_M / 4) * ((1 + 1 / (z₀ : ℝ)) * ((3 + c) / s)) * Vprod z₀ z) := by
              refine mul_le_mul h2z0 ?_ (Vprod_pos z₀ (w - 1)).le (by positivity)
              exact hV_le.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_ratio (by positivity)) hVpos.le)
        _ = ((1 + η_M / 8) * (1 + η_M / 4) * (1 + 1 / (z₀ : ℝ))) *
            ((3 + c) / s * (1 + P_shift c ε_t η_M (3 + c)) * Vprod z₀ z) := by ring
        _ ≤ (1 + η_M) * ((3 + c) / s * (1 + P_shift c ε_t η_M (3 + c)) * Vprod z₀ z) :=
              mul_le_mul_of_nonneg_right hprod_coef (by positivity)
        _ = (1 + η_M) * ((3 + c) / s) * (1 + P_shift c ε_t η_M (3 + c)) * Vprod z₀ z := by ring
  simp only [deltaPlus]
  linarith

/-- **Main Rosser Sieve Mutual Strong Induction:**
for `0 < c ≤ 1/4`, `0 < ε_t ≤ c / 400`, `0 < η_M ≤ ε_t / 10^8`, `4 ≤ z₀`,
`720 / η_M ≤ log z₀`, and `16 / η_M ≤ z₀`:
for ALL `z ≥ z₀` and ALL `D`:
- if `z ≤ D`, then `deltaPlus z₀ (3 + c) D z ≤ P_shift c ε_t η_M (log D / log z) * Vprod z₀ z`,
- if `z ^ (2 + c) ≤ D`, then `deltaMinus z₀ (3 + c) D z ≤ Q_shift c ε_t (log D / log z) * Vprod z₀ z`. -/
private lemma delta_le_PQ_mul_Vprod {c ε_t η_M : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε0 : 0 < ε_t) (hε1 : ε_t ≤ c / 400) (hη0 : 0 < η_M) (hη1 : η_M ≤ ε_t / 10 ^ 8)
    {z₀ : ℕ} (hz₀ : 4 ≤ z₀) (hlog_z₀ : 720 / η_M ≤ Real.log (z₀ : ℝ))
    (hz₀_large : 16 / η_M ≤ (z₀ : ℝ)) :
    ∀ (z : ℕ), z₀ ≤ z → ∀ (D : ℝ),
      ((z : ℝ) ≤ D →
        deltaPlus z₀ (3 + c) D z ≤ P_shift c ε_t η_M (Real.log D / Real.log (z : ℝ)) * Vprod z₀ z) ∧
      ((z : ℝ) ^ (2 + c) ≤ D →
        deltaMinus z₀ (3 + c) D z ≤ Q_shift c ε_t (Real.log D / Real.log (z : ℝ)) * Vprod z₀ z) := by
  have hη_half : η_M ≤ 1 / 2 := by linarith
  have hlog_z₀_1 : 180 / η_M ≤ Real.log (z₀ : ℝ) := by
    have : 180 / η_M ≤ 720 / η_M := div_le_div_of_nonneg_right (by norm_num) hη0.le
    linarith
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz D
    have hz_pos : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
    have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hVpos : 0 < Vprod z₀ z := Vprod_pos z₀ z
    constructor
    · -- Part 1: `deltaPlus` bound for `z ≤ D`
      intro hzD
      have hD1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast (show 1 < z by omega)) hzD
      set s : ℝ := Real.log D / Real.log (z : ℝ)
      by_cases hsB : 3 + c ≤ s
      · rw [deltaPlus_eq_sum z₀ (3 + c) D hz]
        have hsum_le : ∑ p ∈ (Finset.Ico z₀ z).filter Nat.Prime,
            (1 : ℝ) / (p : ℝ) *
              (if (p : ℝ) ^ (3 + c) < D then deltaMinus z₀ (3 + c) (D / (p : ℝ)) p else Vprod z₀ p) ≤
            ∑ p ∈ (Finset.Ico z₀ z).filter Nat.Prime,
              (1 : ℝ) / (p : ℝ) * Vprod z₀ p * Q_shift c ε_t (Real.log D / Real.log (p : ℝ) - 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpm := Finset.mem_filter.mp hp
          have hp1 := (Finset.mem_Ico.mp hpm.1).1
          have hp2 := (Finset.mem_Ico.mp hpm.1).2
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
          have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
          have hlog_lt : Real.log (p : ℝ) < Real.log (z : ℝ) :=
            Real.log_lt_log hp_pos (by exact_mod_cast hp2)
          have hltB : (p : ℝ) ^ (3 + c) < D := by
            have hlog_le : (3 + c) * Real.log (z : ℝ) ≤ Real.log D := (le_div_iff₀ hlogz).mp hsB
            have h1' : (3 + c) * Real.log (p : ℝ) < Real.log D := by nlinarith
            have h2' : Real.log ((p : ℝ) ^ (3 + c)) < Real.log D := by
              rw [Real.log_rpow hp_pos]; exact h1'
            exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hp_pos _) (by linarith)).mp h2'
          rw [if_pos hltB]
          have hDp : (p : ℝ) ^ (2 + c) ≤ D / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]
            have hpow : (p : ℝ) ^ (2 + c) * (p : ℝ) = (p : ℝ) ^ (3 + c) := by
              rw [← Real.rpow_add_one hp_pos.ne']; congr 1; ring
            linarith
          have hih := (ih p hp2 hp1 (D / (p : ℝ))).2 hDp
          have hlog_div : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) =
              Real.log D / Real.log (p : ℝ) - 1 := by
            rw [Real.log_div (by linarith) hp_pos.ne']
            field_simp [hlogp.ne']
          rw [hlog_div] at hih
          calc (1 : ℝ) / (p : ℝ) * deltaMinus z₀ (3 + c) (D / (p : ℝ)) p
              ≤ (1 : ℝ) / (p : ℝ) * (Q_shift c ε_t (Real.log D / Real.log (p : ℝ) - 1) * Vprod z₀ p) :=
                mul_le_mul_of_nonneg_left hih (div_nonneg zero_le_one hp_pos.le)
            _ = (1 : ℝ) / (p : ℝ) * Vprod z₀ p * Q_shift c ε_t (Real.log D / Real.log (p : ℝ) - 1) := by ring
        have hdisc := sum_prime_div_Vprod_mul_le hη0 hη_half hD1 hz₀ le_rfl hz hlog_z₀_1
          (g := Q_shift c ε_t)
          (fun t ht => Q_shift_nonneg hε0 (by linarith))
          ((Q_shift_antitone hε0).mono (fun t ht => by show 2 + c ≤ t; linarith [ht.out]))
          (integrableOn_Q_shift_sub_one hε0 hsB)
        have hsup := P_shift_supersol hc0 hc1 hε0 hε1 hη0 hη1 hsB
        have hspos : 0 < s := by linarith
        have hdiv_sup : ((1 + η_M) / s) * (∫ u in Set.Ioi s, Q_shift c ε_t (u - 1)) +
            η_M * Q_shift c ε_t (s - 1) ≤ P_shift c ε_t η_M s := by
          have := div_le_div_of_nonneg_right hsup hspos.le
          have hL : ((1 + η_M) * (∫ u in Set.Ioi s, Q_shift c ε_t (u - 1)) +
              s * η_M * Q_shift c ε_t (s - 1)) / s =
              ((1 + η_M) / s) * (∫ u in Set.Ioi s, Q_shift c ε_t (u - 1)) +
              η_M * Q_shift c ε_t (s - 1) := by field_simp [hspos.ne']
          have hR : s * P_shift c ε_t η_M s / s = P_shift c ε_t η_M s := by field_simp [hspos.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiv_sup hVpos.le
        change _ ≤ Vprod z₀ z * (((1 + η_M) / s) * (∫ u in Set.Ioi s, Q_shift c ε_t (u - 1)) +
          η_M * Q_shift c ε_t (s - 1)) at hdisc
        linarith
      · exact deltaPlus_small_s_le hc0 hc1 hε0 hε1 hη0 hη1 hz₀ hz hlog_z₀ hz₀_large hzD hsB ih
    · -- Part 2: `deltaMinus` bound for `z ^ (2 + c) ≤ D`
      intro hzD
      have hD1 : 1 < D := by
        have h1' : (1 : ℝ) < (z : ℝ) ^ (2 + c) := by
          calc (1 : ℝ) = (1 : ℝ) ^ (2 + c) := (Real.one_rpow _).symm
            _ < (z : ℝ) ^ (2 + c) := Real.rpow_lt_rpow (by norm_num) (by exact_mod_cast (show 1 < z by omega)) (by linarith)
        linarith
      set s : ℝ := Real.log D / Real.log (z : ℝ)
      have hs2c : 2 + c ≤ s := by
        rw [le_div_iff₀ hlogz, ← Real.log_rpow hz_pos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) hzD
      have hD_primes : ∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → (p : ℝ) < D := by
        intro p _ hp2 _
        have h1' : (p : ℝ) < (z : ℝ) := by exact_mod_cast hp2
        have h2' : (z : ℝ) ≤ (z : ℝ) ^ (2 + c) := by
          calc (z : ℝ) = (z : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (z : ℝ) ^ (2 + c) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ z by omega)) (by linarith)
        linarith
      rw [deltaMinus_eq_sum z₀ (3 + c) D hz hD_primes]
      have hsum_le : ∑ p ∈ (Finset.Ico z₀ z).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) * deltaPlus z₀ (3 + c) (D / (p : ℝ)) p ≤
          ∑ p ∈ (Finset.Ico z₀ z).filter Nat.Prime,
            (1 : ℝ) / (p : ℝ) * Vprod z₀ p * P_shift c ε_t η_M (Real.log D / Real.log (p : ℝ) - 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpm := Finset.mem_filter.mp hp
        have hp1 := (Finset.mem_Ico.mp hpm.1).1
        have hp2 := (Finset.mem_Ico.mp hpm.1).2
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
        have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
        have hDp : (p : ℝ) ≤ D / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]
          have hpz : (p : ℝ) ≤ (z : ℝ) := by exact_mod_cast (le_of_lt hp2)
          have h1' : (p : ℝ) * (p : ℝ) ≤ (z : ℝ) ^ (2 + c) := by
            calc (p : ℝ) * (p : ℝ) ≤ (z : ℝ) * (z : ℝ) := mul_le_mul hpz hpz hp_pos.le hz_pos.le
              _ = (z : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
              _ ≤ (z : ℝ) ^ (2 + c) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ z by omega)) (by linarith)
          linarith
        have hih := (ih p hp2 hp1 (D / (p : ℝ))).1 hDp
        have hlog_div : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) =
            Real.log D / Real.log (p : ℝ) - 1 := by
          rw [Real.log_div (by linarith) hp_pos.ne']
          field_simp [hlogp.ne']
        rw [hlog_div] at hih
        calc (1 : ℝ) / (p : ℝ) * deltaPlus z₀ (3 + c) (D / (p : ℝ)) p
            ≤ (1 : ℝ) / (p : ℝ) * (P_shift c ε_t η_M (Real.log D / Real.log (p : ℝ) - 1) * Vprod z₀ p) :=
              mul_le_mul_of_nonneg_left hih (div_nonneg zero_le_one hp_pos.le)
          _ = (1 : ℝ) / (p : ℝ) * Vprod z₀ p * P_shift c ε_t η_M (Real.log D / Real.log (p : ℝ) - 1) := by ring
      have hdisc := sum_prime_div_Vprod_mul_le hη0 hη_half hD1 hz₀ le_rfl hz hlog_z₀_1
        (g := P_shift c ε_t η_M)
        (fun t ht => P_shift_nonneg hc0 hε0 hη0 (by linarith))
        ((P_shift_antitone hc0 hε0 hη0).mono (fun t ht => by show 1 ≤ t; linarith [ht.out]))
        (integrableOn_P_shift_sub_one hc0 hε0 hη0 hs2c)
      have hsup := Q_shift_supersol hc0 hc1 hε0 hε1 hη0 hη1 hs2c
      have hspos : 0 < s := by linarith
      have hdiv_sup : ((1 + η_M) / s) * (∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1)) +
          η_M * P_shift c ε_t η_M (s - 1) ≤ Q_shift c ε_t s := by
        have := div_le_div_of_nonneg_right hsup hspos.le
        have hL : ((1 + η_M) * (∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1)) +
            s * η_M * P_shift c ε_t η_M (s - 1)) / s =
            ((1 + η_M) / s) * (∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1)) +
            η_M * P_shift c ε_t η_M (s - 1) := by field_simp [hspos.ne']
        have hR : s * Q_shift c ε_t s / s = Q_shift c ε_t s := by field_simp [hspos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv_sup hVpos.le
      change _ ≤ Vprod z₀ z * (((1 + η_M) / s) * (∫ u in Set.Ioi s, P_shift c ε_t η_M (u - 1)) +
        η_M * P_shift c ε_t η_M (s - 1)) at hdisc
      linarith

/-- Exact count of a single congruence class `m ≡ r [MOD M]` inside `Icc (n + 1) (n + k)`:
`|count - k / M| ≤ 1`. -/
private lemma card_Icc_modEq_error (n k M r : ℕ) (hM : 0 < M) :
    |(((Finset.Icc (n + 1) (n + k)).filter (fun m => m ≡ r [MOD M])).card : ℝ) -
      (k : ℝ) / (M : ℝ)| ≤ 1 := by
  let r₀ : ℕ := (r + (M - (n + 1) % M)) % M
  have hr0_lt : r₀ < M := Nat.mod_lt _ hM
  have hr0_add : (n + 1) + r₀ ≡ r [MOD M] := by
    have hlt1 : (n + 1) % M < M := Nat.mod_lt _ hM
    have hsum : (n + 1) % M + (r + (M - (n + 1) % M)) = r + M := by omega
    change ((n + 1) + r₀) % M = r % M
    calc ((n + 1) + r₀) % M
        = ((n + 1) % M + r₀ % M) % M := Nat.add_mod _ _ _
      _ = (((n + 1) % M) % M + (r + (M - (n + 1) % M)) % M) % M := by
          simp only [r₀, Nat.mod_mod]
      _ = ((n + 1) % M + (r + (M - (n + 1) % M))) % M := (Nat.add_mod _ _ _).symm
      _ = (r + M) % M := by rw [hsum]
      _ = r % M := Nat.add_mod_right r M
  have hbij : ((Finset.Icc (n + 1) (n + k)).filter (fun m => m ≡ r [MOD M])).card =
      ((Finset.range k).filter (fun j => j % M = r₀)).card := by
    refine Finset.card_bij (fun m _ => m - (n + 1)) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hadd : (n + 1) + (m - (n + 1)) = m := by omega
      have hcong : (n + 1) + (m - (n + 1)) ≡ (n + 1) + r₀ [MOD M] :=
        (hadd.symm ▸ hm.2).trans hr0_add.symm
      have hcancel : m - (n + 1) ≡ r₀ [MOD M] := Nat.ModEq.add_left_cancel' (n + 1) hcong
      exact hcancel.trans (Nat.mod_eq_of_lt hr0_lt)
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨n + 1 + j, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hjmod : j ≡ r₀ [MOD M] := hj.2.trans (Nat.mod_eq_of_lt hr0_lt).symm
      exact (Nat.ModEq.add_left (n + 1) hjmod).trans hr0_add
  rw [hbij]
  have hmul_card : ∀ q : ℕ, ((Finset.range (q * M)).filter (fun j => j % M = r₀)).card = q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hunion : Finset.range ((q + 1) * M) =
          Finset.range (q * M) ∪ (Finset.range M).image (fun t => q * M + t) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx
          by_cases hlt : x < q * M
          · exact Or.inl hlt
          · exact Or.inr ⟨x - q * M, by rw [Nat.succ_mul] at hx; omega, by omega⟩
        · rintro (h | ⟨t, ht, rfl⟩)
          · rw [Nat.succ_mul]; omega
          · rw [Nat.succ_mul]; omega
      have hdisj : Disjoint (Finset.range (q * M)) ((Finset.range M).image (fun t => q * M + t)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2; rw [Finset.mem_range] at h1
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2; omega
      have hsing : ((Finset.range M).image (fun t => q * M + t)).filter (fun j => j % M = r₀) =
          {q * M + r₀} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hmod⟩
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)] at hmod
          rw [hmod]
        · rintro rfl
          refine ⟨⟨r₀, Finset.mem_range.mpr hr0_lt, rfl⟩, ?_⟩
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr0_lt]
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih, hsing, Finset.card_singleton]
  have hlo_c : k / M ≤ ((Finset.range k).filter (fun j => j % M = r₀)).card := by
    rw [← hmul_card (k / M)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.div_mul_le_self k M)))
  have hk_le : k ≤ (k / M + 1) * M := by
    have h1 := Nat.div_add_mod k M
    have h2 := Nat.mod_lt k hM
    rw [Nat.add_mul, one_mul, mul_comm (k / M) M]; omega
  have hhi_c : ((Finset.range k).filter (fun j => j % M = r₀)).card ≤ k / M + 1 := by
    rw [← hmul_card (k / M + 1)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hk_le))
  have hM_pos : (0 : ℝ) < M := by positivity
  have hq_le_div : ((k / M : ℕ) : ℝ) ≤ (k : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]; exact_mod_cast Nat.div_mul_le_self k M
  have hdiv_le_q1 : (k : ℝ) / (M : ℝ) ≤ ((k / M : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hM_pos]
    exact_mod_cast hk_le
  have hlo_r : ((k / M : ℕ) : ℝ) ≤ (((Finset.range k).filter (fun j => j % M = r₀)).card : ℝ) := by
    exact_mod_cast hlo_c
  have hhi_r : (((Finset.range k).filter (fun j => j % M = r₀)).card : ℝ) ≤ ((k / M : ℕ) : ℝ) + 1 := by
    exact_mod_cast hhi_c
  rw [abs_le]
  constructor <;> linarith


/-- **Pre-Sifted Rosser Sieve Cardinality Lower Bound:**
Under the analytic parameters `(c, ε_t, η_M, z₀)` and `δ > c` with `Q_shift c ε_t (2 + δ) < 1`,
for every `x' ≥ z₀` and every interval `(n, n + k]`, the number of integers in `(n, n + k]`
coprime to all primes `p ≤ x'` satisfies the explicit linear-sieve lower bound. -/
private lemma card_sieved_in_Icc {c ε_t η_M δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε0 : 0 < ε_t) (hε1 : ε_t ≤ c / 400) (hη0 : 0 < η_M) (hη1 : η_M ≤ ε_t / 10 ^ 8)
    (hcδ : c < δ) (hQlt : Q_shift c ε_t (2 + δ) < 1)
    {z₀ x' k n : ℕ} (hz₀ : 4 ≤ z₀) (hx' : z₀ ≤ x')
    (hlog_z₀ : 720 / η_M ≤ Real.log (z₀ : ℝ)) (hz₀_large : 16 / η_M ≤ (z₀ : ℝ)) :
    ((k : ℝ) / ((∏ p ∈ (Finset.range z₀).filter Nat.Prime, p : ℕ) : ℝ)) *
        (1 - Q_shift c ε_t (2 + δ)) *
        (Real.log (z₀ : ℝ) / (2 * Real.log ((x' + 1 : ℕ) : ℝ))) -
        ((x' + 1 : ℕ) : ℝ) ^ (2 + δ) ≤
      (((Finset.Icc (n + 1) (n + k)).filter
        (fun m => ∀ p : ℕ, p.Prime → p ≤ x' → ¬ p ∣ m)).card : ℝ) := by
  let Q₀_nat : ℕ := ∏ p ∈ (Finset.range z₀).filter Nat.Prime, p
  have hQ₀_pos : 0 < Q₀_nat := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  set z : ℕ := x' + 1
  set D : ℝ := (z : ℝ) ^ (2 + δ)
  have hz_ge : z₀ ≤ z := by omega
  have hz_pos : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hD1 : 1 < D := by
    calc (1 : ℝ) = (1 : ℝ) ^ (2 + δ) := (Real.one_rpow _).symm
      _ < (z : ℝ) ^ (2 + δ) := Real.rpow_lt_rpow zero_le_one (by exact_mod_cast (show 1 < z by omega)) (by linarith)
  have hB2 : 2 ≤ 3 + c := by linarith
  have hzD : (z : ℝ) ^ (2 + c) ≤ D :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ z by omega)) (by linarith)
  have hdm := (delta_le_PQ_mul_Vprod hc0 hc1 hε0 hε1 hη0 hη1 hz₀ hlog_z₀ hz₀_large z hz_ge D).2 hzD
  have hlogD_div : Real.log D / Real.log (z : ℝ) = 2 + δ := by
    simp only [D]
    rw [Real.log_rpow hz_pos]; field_simp [hlogz.ne']
  rw [hlogD_div] at hdm
  have hG_lb : (1 - Q_shift c ε_t (2 + δ)) * (Real.log (z₀ : ℝ) / (2 * Real.log (z : ℝ))) ≤
      rosserG z₀ (3 + c) false D z := by
    have h1 : (1 - Q_shift c ε_t (2 + δ)) * Vprod z₀ z ≤ rosserG z₀ (3 + c) false D z := by
      simp only [deltaMinus] at hdm; linarith
    have hη_half : η_M ≤ 1 / 2 := by linarith
    have hlog_180 : 180 / η_M ≤ Real.log (z₀ : ℝ) := by
      have : 180 / η_M ≤ 720 / η_M := div_le_div_of_nonneg_right (by norm_num) hη0.le
      linarith
    have hV_lb := (Vprod_ratio_bounds hη0 hη_half hz₀ le_rfl hz_ge hlog_180).2
    exact (mul_le_mul_of_nonneg_left hV_lb (by linarith)).trans h1
  let A : Finset ℕ := (Finset.Icc (n + 1) (n + k)).filter (fun m => m ≡ 1 [MOD Q₀_nat])
  let surv : Finset ℕ := A.filter (fun m => ∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → ¬ p ∣ m)
  have hS_upper : ∑ m ∈ A, (rosserS z₀ (3 + c) false D z m : ℝ) ≤ (surv.card : ℝ) := by
    have hle_sum : ∑ m ∈ A, (rosserS z₀ (3 + c) false D z m : ℝ) ≤
        ∑ m ∈ A, (if ∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → ¬ p ∣ m then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with hcop
      · rw [rosserS_bounds z₀ hB2 z false D m hcop]; norm_num
      · push Not at hcop
        have hltD : ∀ p : ℕ, z₀ ≤ p → p < z → p.Prime → (p : ℝ) < D := by
          intro p _ hp2 _
          have h1' : (p : ℝ) < (z : ℝ) := by exact_mod_cast hp2
          have h2' : (z : ℝ) ≤ D := by
            calc (z : ℝ) = (z : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (z : ℝ) ^ (2 + δ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ z by omega)) (by linarith)
          linarith
        have hle0 := rosserS_sign z₀ hB2 z false D m hcop
        simp only [Bool.false_eq_true, ite_false] at hle0
        exact_mod_cast hle0 hltD
    simpa [surv, Finset.sum_boole] using hle_sum
  have hS_swap : ∑ m ∈ A, (rosserS z₀ (3 + c) false D z m : ℝ) =
      ∑ ds ∈ rosserSupport z₀ (3 + c) false D z,
        (ds.2 : ℝ) * ((A.filter (fun m => ds.1 ∣ m)).card : ℝ) := by
    have h1 : ∑ m ∈ A, (rosserS z₀ (3 + c) false D z m : ℝ) =
        ∑ m ∈ A, ∑ ds ∈ rosserSupport z₀ (3 + c) false D z,
          if ds.1 ∣ m then (ds.2 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [rosserS, Int.cast_sum, Finset.sum_filter, apply_ite Int.cast, Int.cast_zero]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ds _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS_lower : ((k : ℝ) / (Q₀_nat : ℝ)) * rosserG z₀ (3 + c) false D z -
      ((rosserSupport z₀ (3 + c) false D z).card : ℝ) ≤
      ∑ m ∈ A, (rosserS z₀ (3 + c) false D z m : ℝ) := by
    rw [hS_swap]
    have hG_rew : ((k : ℝ) / (Q₀_nat : ℝ)) * rosserG z₀ (3 + c) false D z =
        ∑ ds ∈ rosserSupport z₀ (3 + c) false D z,
          (ds.2 : ℝ) * ((k : ℝ) / ((Q₀_nat * ds.1 : ℕ) : ℝ)) := by
      simp only [rosserG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ds _ => ?_
      push_cast; ring
    have hcard_rew : ((rosserSupport z₀ (3 + c) false D z).card : ℝ) =
        ∑ _ds ∈ rosserSupport z₀ (3 + c) false D z, (1 : ℝ) := by simp
    rw [hG_rew, hcard_rew, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ds hds => ?_
    obtain ⟨hd_pos, hsgn, hpf⟩ := rosserSupport_props z₀ (3 + c) false D z ds hds
    have hcop : Nat.Coprime ds.1 Q₀_nat := by
      refine Nat.coprime_of_dvd fun p hp hd1 hq1 => ?_
      have hge := (hpf p hp hd1).1
      have hmem : ∃ q ∈ (Finset.range z₀).filter Nat.Prime, p ∣ q :=
        (Prime.dvd_finsetProd_iff hp.prime _).mp hq1
      obtain ⟨q, hq, hpq⟩ := hmem
      have hq' := Finset.mem_filter.mp hq
      have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.2).mp hpq
      have hlt : q < z₀ := Finset.mem_range.mp hq'.1
      omega
    obtain ⟨r₀, hr₀_d, hr₀_Q⟩ := Nat.chineseRemainder hcop 0 1
    have hfilt_eq : A.filter (fun m => ds.1 ∣ m) =
        (Finset.Icc (n + 1) (n + k)).filter (fun m => m ≡ r₀ [MOD Q₀_nat * ds.1]) := by
      ext m
      simp only [A, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, hm1⟩, hdm⟩
        refine ⟨hm, ?_⟩
        have hm0 : m ≡ 0 [MOD ds.1] := Nat.modEq_zero_iff_dvd.mpr hdm
        have h1' : m ≡ r₀ [MOD ds.1] := hm0.trans hr₀_d.symm
        have h2' : m ≡ r₀ [MOD Q₀_nat] := hm1.trans hr₀_Q.symm
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mp ⟨h2', h1'⟩
      · rintro ⟨hm, hmr⟩
        have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mpr hmr
        refine ⟨⟨hm, hboth.1.trans hr₀_Q⟩, ?_⟩
        exact Nat.modEq_zero_iff_dvd.mp (hboth.2.trans hr₀_d)
    rw [hfilt_eq]
    have herr := card_Icc_modEq_error n k (Q₀_nat * ds.1) r₀ (Nat.mul_pos hQ₀_pos hd_pos)
    rw [abs_le] at herr
    push_cast at herr
    rcases hsgn with h1 | hm1
    · rw [h1]; push_cast; linarith
    · rw [hm1]; push_cast; linarith
  have hcard_D : ((rosserSupport z₀ (3 + c) false D z).card : ℝ) ≤ D := by
    have h1 : (rosserSupport z₀ (3 + c) false D z).card ≤ ⌊D⌋₊ :=
      card_rosserSupport_le z₀ hB2 false hD1 z
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
  have hsub : surv ⊆ (Finset.Icc (n + 1) (n + k)).filter
      (fun m => ∀ p : ℕ, p.Prime → p ≤ x' → ¬ p ∣ m) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmA, hm_big⟩ := hm
    rw [Finset.mem_filter] at hmA
    obtain ⟨hm_icc, hm_mod⟩ := hmA
    rw [Finset.mem_filter]
    refine ⟨hm_icc, fun p hp hpx hpm => ?_⟩
    by_cases hpz0 : z₀ ≤ p
    · exact hm_big p hpz0 (by omega) hp hpm
    · have hpQ : p ∣ Q₀_nat :=
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
      have hmod_p : m ≡ 1 [MOD p] := hm_mod.of_dvd hpQ
      have h1_dvd : p ∣ 1 := by
        have : 1 % p = 0 := by
          rw [← hmod_p]
          exact Nat.mod_eq_zero_of_dvd hpm
        exact Nat.dvd_of_mod_eq_zero this
      exact absurd (Nat.le_of_dvd Nat.one_pos h1_dvd) (not_le_of_gt hp.one_lt)
  have hcard_mono : (surv.card : ℝ) ≤
      (((Finset.Icc (n + 1) (n + k)).filter
        (fun m => ∀ p : ℕ, p.Prime → p ≤ x' → ¬ p ∣ m)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmain_le : ((k : ℝ) / (Q₀_nat : ℝ)) *
      ((1 - Q_shift c ε_t (2 + δ)) * (Real.log (z₀ : ℝ) / (2 * Real.log (z : ℝ)))) ≤
      ((k : ℝ) / (Q₀_nat : ℝ)) * rosserG z₀ (3 + c) false D z :=
    mul_le_mul_of_nonneg_left hG_lb (by positivity)
  have hrew : ((k : ℝ) / (Q₀_nat : ℝ)) * (1 - Q_shift c ε_t (2 + δ)) *
      (Real.log (z₀ : ℝ) / (2 * Real.log (z : ℝ))) =
      ((k : ℝ) / (Q₀_nat : ℝ)) *
      ((1 - Q_shift c ε_t (2 + δ)) * (Real.log (z₀ : ℝ) / (2 * Real.log (z : ℝ)))) := by ring
  linarith

/-- Concrete square-root version of the Rosser linear sieve lower bound (eliminating `log` and
`rpow` from downstream algebra). -/
private theorem rosser_sqrt_lower :
    ∃ (z₀ : ℕ) (C₀ : ℝ), 4 ≤ z₀ ∧ 0 < C₀ ∧
      ∀ (x' k n : ℕ), z₀ ≤ x' →
        C₀ * (k : ℝ) / Real.sqrt ((x' + 1 : ℕ) : ℝ) - ((x' + 1 : ℕ) : ℝ) ^ 3 ≤
          (((Finset.Icc (n + 1) (n + k)).filter
            (fun m => ∀ p : ℕ, p.Prime → p ≤ x' → ¬ p ∣ m)).card : ℝ) := by
  set δ : ℝ := 1 / 4
  set c : ℝ := 1 / 16
  have hc0 : 0 < c := by norm_num [c]
  have hc1 : c ≤ 1 / 4 := by norm_num [c]
  have hcδ : c < δ := by norm_num [c, δ]
  have hQ0_lt1 : Q₀ (2 + δ - c) < 1 := Q₀_lt_one (by norm_num [c, δ]) (by norm_num [c, δ])
  set ε_t : ℝ := min (c / 400) ((1 - Q₀ (2 + δ - c)) / 2)
  have hεt0 : 0 < ε_t := lt_min (by positivity) (div_pos (sub_pos.mpr hQ0_lt1) two_pos)
  have hεt1 : ε_t ≤ c / 400 := min_le_left _ _
  have hQlt : Q_shift c ε_t (2 + δ) < 1 := by
    simp only [Q_shift]
    have hexp : Real.exp (-(3 / 4) * (2 + δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [δ])
    have hεt_half : ε_t ≤ (1 - Q₀ (2 + δ - c)) / 2 := min_le_right _ _
    have : ε_t * Real.exp (-(3 / 4) * (2 + δ)) ≤ ε_t := by nlinarith [hexp, hεt0]
    linarith
  set η_M : ℝ := ε_t / 10 ^ 8
  have hη0 : 0 < η_M := by positivity
  have hη1 : η_M ≤ ε_t / 10 ^ 8 := le_rfl
  let z₀ : ℕ := max 4 (max ⌈Real.exp (720 / η_M)⌉₊ ⌈16 / η_M⌉₊)
  have hz₀4 : 4 ≤ z₀ := le_max_left _ _
  have hlog_z₀ : 720 / η_M ≤ Real.log (z₀ : ℝ) := by
    have h1 : Real.exp (720 / η_M) ≤ (z₀ : ℝ) := by
      have ha : (⌈Real.exp (720 / η_M)⌉₊ : ℝ) ≤ (z₀ : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right 4 _)
      exact (Nat.le_ceil _).trans ha
    rw [← Real.log_exp (720 / η_M)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hz₀_large : 16 / η_M ≤ (z₀ : ℝ) := by
    have ha : (⌈16 / η_M⌉₊ : ℝ) ≤ (z₀ : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right 4 _)
    exact (Nat.le_ceil _).trans ha
  let Q₀_nat : ℕ := ∏ p ∈ (Finset.range z₀).filter Nat.Prime, p
  have hQ₀_pos : 0 < Q₀_nat := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hlogz0_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z₀ by omega))
  set C₀ : ℝ := (1 - Q_shift c ε_t (2 + δ)) * Real.log (z₀ : ℝ) / (4 * (Q₀_nat : ℝ))
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨z₀, C₀, hz₀4, hC₀_pos, fun x' k n hx' => ?_⟩
  have hbase := card_sieved_in_Icc hc0 hc1 hεt0 hεt1 hη0 hη1 hcδ hQlt hz₀4 hx' hlog_z₀ hz₀_large (k := k) (n := n)
  set y : ℝ := ((x' + 1 : ℕ) : ℝ)
  have hy1 : 1 ≤ y := by dsimp only [y]; exact_mod_cast (show 1 ≤ x' + 1 by omega)
  have hy_gt1 : 1 < y := by dsimp only [y]; exact_mod_cast (show 1 < x' + 1 by omega)
  have hy_pos : 0 < y := by linarith
  have hlog_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hlog_le_sqrt : Real.log y ≤ 2 * Real.sqrt y := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)
    rw [Real.log_sqrt hy_pos.le] at h1
    linarith
  have hpow_le : y ^ (2 + δ) ≤ y ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast y 3]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num [δ])
  have hmain_le : C₀ * (k : ℝ) / Real.sqrt y ≤
      ((k : ℝ) / (Q₀_nat : ℝ)) * (1 - Q_shift c ε_t (2 + δ)) *
        (Real.log (z₀ : ℝ) / (2 * Real.log y)) := by
    have hrew : ((k : ℝ) / (Q₀_nat : ℝ)) * (1 - Q_shift c ε_t (2 + δ)) *
        (Real.log (z₀ : ℝ) / (2 * Real.log y)) =
        C₀ * (k : ℝ) * (2 / Real.log y) := by
      simp only [C₀]; field_simp [hlog_pos.ne', (show (Q₀_nat : ℝ) ≠ 0 by positivity)]
      ring
    rw [hrew, div_eq_mul_inv]
    have hinv : (Real.sqrt y)⁻¹ ≤ 2 / Real.log y := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hy_pos) hlog_pos]
      linarith
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  exact (sub_le_sub hmain_le hpow_le).trans hbase

/-! ### Elementary CRT, Prime Extraction, and Polynomial Bound for `mo-507389` -/

/-- Chinese Remainder Theorem over a finite set of distinct primes. -/
private lemma exists_crt_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℕ) :
    ∃ N : ℕ, ∀ p ∈ S, N ≡ a p [MOD p] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp_not_mem ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨N₀, hN₀⟩ := ih hs
    let M : ℕ := ∏ q ∈ s, q
    have hcop : Nat.Coprime p M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' : q.Prime := hs q hq
      have hne : p ≠ q := fun heq => hp_not_mem (heq ▸ hq)
      exact (Nat.coprime_primes hp hq').mpr hne
    obtain ⟨N, hNp, hNM⟩ := Nat.chineseRemainder hcop (a p) N₀
    refine ⟨N, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hNp
    · exact (hNM.of_dvd (Finset.dvd_prod_of_mem _ hqs)).trans (hN₀ q hqs)

/-- Upper bound on the count of a single residue class modulo `p > 0` in `Finset.range m`. -/
private lemma card_range_modEq_le (m p r : ℕ) (hp : 0 < p) :
    (((Finset.range m).filter (fun i => i ≡ r [MOD p])).card : ℝ) ≤ (m : ℝ) / (p : ℝ) + 1 := by
  have hbij : ((Finset.range m).filter (fun i => i ≡ r [MOD p])).card =
      ((Finset.Icc (0 + 1) (0 + m)).filter (fun j => j ≡ r + 1 [MOD p])).card := by
    refine Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hi.2.add_right 1⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      have hsub : (j - 1) + 1 = j := by omega
      have hmod := hj.2
      rw [← hsub] at hmod
      exact Nat.ModEq.add_right_cancel' 1 hmod
  rw [hbij]
  have herr := card_Icc_modEq_error 0 m p (r + 1) hp
  rw [abs_le] at herr
  linarith

/-- Prime witnessing `¬ (x : ℤ) ∣ d` for `x ≠ 0`: minimal prime factor of `x / gcd(x, |d|)`. -/
private def primeOf (d : ℤ) (x : ℕ) : ℕ :=
  (x / Nat.gcd x d.natAbs).minFac

private lemma primeOf_prime {d : ℤ} {x : ℕ} (hx0 : x ≠ 0) (hndvd : ¬ (x : ℤ) ∣ d) :
    (primeOf d x).Prime := by
  have hnd : ¬ x ∣ d.natAbs := fun h => hndvd (Int.natCast_dvd.mpr h)
  have hg_dvd : Nat.gcd x d.natAbs ∣ x := Nat.gcd_dvd_left x d.natAbs
  have hg_pos : 0 < Nat.gcd x d.natAbs := Nat.gcd_pos_of_pos_left d.natAbs (Nat.pos_of_ne_zero hx0)
  have hg_lt : Nat.gcd x d.natAbs < x := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hg_dvd) fun heq => ?_
    exact hnd (heq ▸ Nat.gcd_dvd_right x d.natAbs)
  have hq_gt1 : 1 < x / Nat.gcd x d.natAbs := by
    have hmul : Nat.gcd x d.natAbs * (x / Nat.gcd x d.natAbs) = x := Nat.mul_div_cancel' hg_dvd
    nlinarith
  exact Nat.minFac_prime (by omega)

private lemma primeOf_factorization_gt {d : ℤ} {x : ℕ} (hd : d ≠ 0) (hx0 : x ≠ 0)
    (hndvd : ¬ (x : ℤ) ∣ d) :
    d.natAbs.factorization (primeOf d x) < x.factorization (primeOf d x) := by
  set g := Nat.gcd x d.natAbs
  set q := x / g
  set p := q.minFac
  have hp : p.Prime := primeOf_prime hx0 hndvd
  have hg_dvd : g ∣ x := Nat.gcd_dvd_left x d.natAbs
  have hg_ne : g ≠ 0 := Nat.gcd_ne_zero_left hx0
  have hd_ne : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hmul : g * q = x := Nat.mul_div_cancel' hg_dvd
  have hq_ne : q ≠ 0 := fun hq0 => hx0 (by rw [← hmul, hq0, mul_zero])
  have hfac_mul : x.factorization p = g.factorization p + q.factorization p := by
    rw [← hmul, Nat.factorization_mul hg_ne hq_ne, Finsupp.add_apply]
  have hq_ge1 : 1 ≤ q.factorization p :=
    (hp.dvd_iff_one_le_factorization hq_ne).mp (Nat.minFac_dvd q)
  have hfac_gcd : g.factorization p = min (x.factorization p) (d.natAbs.factorization p) := by
    have := Nat.factorization_gcd hx0 hd_ne
    simpa [g] using congrFun (congrArg DFunLike.coe this) p
  change d.natAbs.factorization p < x.factorization p
  omega

/-- Any two indices `i, j` hit by divisors `x₁, x₂` whose `p`-adic valuation exceeds `v_p(|d|)`
must be congruent modulo `p`. -/
private lemma same_mod_of_prime_witness {n d : ℤ} {p x₁ x₂ i j : ℕ}
    (hd : d ≠ 0) (hp : p.Prime)
    (hx1 : x₁ ≠ 0) (hx2 : x₂ ≠ 0)
    (hv1 : d.natAbs.factorization p < x₁.factorization p)
    (hv2 : d.natAbs.factorization p < x₂.factorization p)
    (hd1 : (x₁ : ℤ) ∣ n + (i : ℤ) * d)
    (hd2 : (x₂ : ℤ) ∣ n + (j : ℤ) * d) :
    i ≡ j [MOD p] := by
  set e := d.natAbs.factorization p
  have hd_ne : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hp1_x1 : p ^ (e + 1) ∣ x₁ := (hp.pow_dvd_iff_le_factorization hx1).mpr (by omega)
  have hp1_x2 : p ^ (e + 1) ∣ x₂ := (hp.pow_dvd_iff_le_factorization hx2).mpr (by omega)
  have hdiv1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ n + (i : ℤ) * d :=
    (Int.natCast_dvd_natCast.mpr hp1_x1).trans hd1
  have hdiv2 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ n + (j : ℤ) * d :=
    (Int.natCast_dvd_natCast.mpr hp1_x2).trans hd2
  have hsub : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((i : ℤ) - (j : ℤ)) * d := by
    have h := dvd_sub hdiv1 hdiv2
    have heq : (n + (i : ℤ) * d) - (n + (j : ℤ) * d) = ((i : ℤ) - (j : ℤ)) * d := by ring
    rwa [heq] at h
  have hnat : p ^ (e + 1) ∣ ((i : ℤ) - (j : ℤ)).natAbs * d.natAbs := by
    have h1 := Int.natCast_dvd.mp hsub
    rwa [Int.natAbs_mul] at h1
  have hpe_dvd : p ^ e ∣ d.natAbs := (hp.pow_dvd_iff_le_factorization hd_ne).mpr le_rfl
  set u := d.natAbs / p ^ e
  have hu_mul : p ^ e * u = d.natAbs := Nat.mul_div_cancel' hpe_dvd
  have hpu_ndvd : ¬ p ∣ u := by
    intro hpu
    have : p ^ (e + 1) ∣ d.natAbs := by
      rw [← hu_mul, pow_succ]
      exact mul_dvd_mul_left (p ^ e) hpu
    have hle := (hp.pow_dvd_iff_le_factorization hd_ne).mp this
    omega
  have hp_dvd_prod : p ∣ ((i : ℤ) - (j : ℤ)).natAbs * u := by
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    rw [← hu_mul, pow_succ, ← mul_assoc] at hnat
    have hnat' : p ^ e * p ∣ p ^ e * (((i : ℤ) - (j : ℤ)).natAbs * u) := by
      have : ((i : ℤ) - (j : ℤ)).natAbs * p ^ e * u = p ^ e * (((i : ℤ) - (j : ℤ)).natAbs * u) := by ring
      rwa [this] at hnat
    exact (Nat.mul_dvd_mul_iff_left hpe_pos).mp hnat'
  have hp_cop : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hpu_ndvd
  have hp_dvd_abs : p ∣ ((i : ℤ) - (j : ℤ)).natAbs := hp_cop.dvd_of_dvd_mul_right hp_dvd_prod
  have hp_dvd_int : (p : ℤ) ∣ (i : ℤ) - (j : ℤ) := Int.natCast_dvd.mpr hp_dvd_abs
  have hmod_int : (i : ℤ) ≡ (j : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr (by
    have := dvd_neg.mpr hp_dvd_int
    simpa [neg_sub] using this)
  exact Int.natCast_modEq_iff.mp hmod_int

/-- **Main Proof of `OMA.S_mo_507389.main`:** -/
private theorem mo_507389_proof :
    ∃ P : Polynomial ℕ, ∀ (X : Finset ℕ) (n d : ℤ) (m : ℕ),
      (∀ i : Fin m, ∃ x ∈ X, (x : ℤ) ∣ n + (i.val : ℤ) * d) →
      (∀ (i : Fin m) (x : ℕ), x ∈ X → (x : ℤ) ∣ n + (i.val : ℤ) * d → ¬ (x : ℤ) ∣ d) →
      m ≤ P.eval X.card := by
  obtain ⟨z₀, C₀, hz₀4, hC₀_pos, hrosser⟩ := rosser_sqrt_lower
  let K_z : ℕ := ⌈4 / C₀ ^ 2⌉₊ + 1
  have hKz_gt : 4 / C₀ ^ 2 < (K_z : ℝ) := by
    have h1 : 4 / C₀ ^ 2 ≤ (⌈4 / C₀ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (K_z : ℝ) = (⌈4 / C₀ ^ 2⌉₊ : ℝ) + 1 := by simp [K_z]
    linarith
  let B : ℕ := z₀ + K_z + 1
  let C_inv : ℕ := ⌈2 / C₀⌉₊ + 1
  have hCinv_ge : 2 / C₀ ≤ (C_inv : ℝ) := by
    have h1 : 2 / C₀ ≤ (⌈2 / C₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (C_inv : ℝ) = (⌈2 / C₀⌉₊ : ℝ) + 1 := by simp [C_inv]
    linarith
  let C_final : ℕ := C_inv * B * (B ^ 3 + 1)
  refine ⟨Polynomial.C C_final * (Polynomial.X + 1) ^ 8, fun X n d m hcov hndvd => ?_⟩
  have hPeval : (Polynomial.C C_final * (Polynomial.X + 1) ^ 8).eval X.card =
      C_final * (X.card + 1) ^ 8 := by
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
  rw [hPeval]
  by_cases hm0 : m = 0
  · subst hm0; exact Nat.zero_le _
  by_cases hd0 : d = 0
  · exfalso
    obtain ⟨x, hxX, hxd⟩ := hcov ⟨0, Nat.pos_of_ne_zero hm0⟩
    have hnd := hndvd ⟨0, Nat.pos_of_ne_zero hm0⟩ x hxX hxd
    rw [hd0] at hnd
    exact hnd (dvd_zero _)
  set r : ℕ := X.card
  let X_nz : Finset ℕ := X.filter (fun x => x ≠ 0 ∧ ¬ (x : ℤ) ∣ d)
  let S : Finset ℕ := X_nz.image (primeOf d)
  have hS_card : S.card ≤ r :=
    (Finset.card_image_le).trans (Finset.card_filter_le _ _)
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    have hx' := (Finset.mem_filter.mp hx).2
    exact primeOf_prime hx'.1 hx'.2
  -- For each prime `p ∈ S`, pick a canonical witness residue `a p` if `p` hits any index in `range m`
  let hitBy (p : ℕ) (i : ℕ) : Prop :=
    ∃ x ∈ X_nz, primeOf d x = p ∧ (x : ℤ) ∣ n + (i : ℤ) * d
  let a : ℕ → ℕ := fun p =>
    if h : ∃ i ∈ Finset.range m, hitBy p i then Classical.choose h else 0
  have hhit_mod : ∀ p ∈ S, ∀ i ∈ Finset.range m, hitBy p i → i ≡ a p [MOD p] := by
    intro p hp i hi hhit
    have hex : ∃ j ∈ Finset.range m, hitBy p j := ⟨i, hi, hhit⟩
    have ha_def : a p = Classical.choose hex := dif_pos hex
    have hspec := Classical.choose_spec hex
    obtain ⟨x₁, hx1_mem, hx1_p, hx1_dvd⟩ := hhit
    obtain ⟨x₂, hx2_mem, hx2_p, hx2_dvd⟩ := hspec.2
    have hx1' := (Finset.mem_filter.mp hx1_mem).2
    have hx2' := (Finset.mem_filter.mp hx2_mem).2
    have hv1 : d.natAbs.factorization p < x₁.factorization p := by
      rw [← hx1_p]; exact primeOf_factorization_gt hd0 hx1'.1 hx1'.2
    have hv2 : d.natAbs.factorization p < x₂.factorization p := by
      rw [← hx2_p]; exact primeOf_factorization_gt hd0 hx2'.1 hx2'.2
    rw [ha_def]
    exact same_mod_of_prime_witness hd0 (hS_prime p hp) hx1'.1 hx2'.1 hv1 hv2 hx1_dvd hx2_dvd
  -- Threshold split at `x' = max z₀ (K_z * (r + 1)^2)`
  let x' : ℕ := max z₀ (K_z * (r + 1) ^ 2)
  have hx'_ge : z₀ ≤ x' := le_max_left _ _
  let S_small : Finset ℕ := S.filter (fun p => p ≤ x')
  let S_large : Finset ℕ := S.filter (fun p => x' < p)
  have hSsmall_prime : ∀ p ∈ S_small, p.Prime := fun p hp => hS_prime p (Finset.mem_filter.mp hp).1
  -- CRT: find `N` such that `N + 1 + a p ≡ 0 [MOD p]` for all `p ∈ S_small`
  let targetRes : ℕ → ℕ := fun p => (p - (1 + a p) % p) % p
  obtain ⟨N, hN_crt⟩ := exists_crt_primes S_small hSsmall_prime targetRes
  have hN_zero : ∀ p ∈ S_small, p ∣ N + 1 + a p := by
    intro p hp
    have hp_pos : 0 < p := (hSsmall_prime p hp).pos
    have hmod := hN_crt p hp
    have hlt : (1 + a p) % p < p := Nat.mod_lt _ hp_pos
    apply Nat.dvd_of_mod_eq_zero
    calc (N + 1 + a p) % p
        = (N + (1 + a p)) % p := by rw [add_assoc]
      _ = (N % p + (1 + a p) % p) % p := Nat.add_mod _ _ _
      _ = (targetRes p % p + (1 + a p) % p) % p := by rw [hmod]
      _ = ((p - (1 + a p) % p) % p + ((1 + a p) % p) % p) % p := by simp [targetRes]
      _ = ((p - (1 + a p) % p) + (1 + a p) % p) % p := (Nat.add_mod _ _ _).symm
      _ = p % p := by rw [Nat.sub_add_cancel hlt.le]
      _ = 0 := Nat.mod_self p
  -- Every survivor `j ∈ Icc (N + 1) (N + m)` coprime to all primes `≤ x'` maps to an index
  -- `i = j - (N + 1) ∈ range m` that is either a root of `n + i * d = 0` or hit by `S_large`!
  let surv : Finset ℕ := (Finset.Icc (N + 1) (N + m)).filter
    (fun j => ∀ p : ℕ, p.Prime → p ≤ x' → ¬ p ∣ j)
  let zeroSet : Finset ℕ := (Finset.range m).filter (fun (i : ℕ) => n + (i : ℤ) * d = 0)
  let largeSet : Finset ℕ := S_large.biUnion (fun p => (Finset.range m).filter (fun i => i ≡ a p [MOD p]))
  have hsurv_map : surv.card ≤ (zeroSet ∪ largeSet).card := by
    have hinj : ∀ j ∈ surv, j - (N + 1) ∈ zeroSet ∪ largeSet := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      obtain ⟨⟨hj1, hjm⟩, hj_cop⟩ := hj
      set i := j - (N + 1)
      have hi_lt : i < m := by omega
      have hj_eq : j = N + 1 + i := by omega
      obtain ⟨x, hxX, hxd⟩ := hcov ⟨i, hi_lt⟩
      have hnd := hndvd ⟨i, hi_lt⟩ x hxX hxd
      by_cases hx0 : x = 0
      · rw [Finset.mem_union]
        left
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hi_lt, ?_⟩
        rw [hx0, Nat.cast_zero, zero_dvd_iff] at hxd
        exact hxd
      · have hx_nz : x ∈ X_nz := Finset.mem_filter.mpr ⟨hxX, hx0, hnd⟩
        set p := primeOf d x
        have hpS : p ∈ S := Finset.mem_image.mpr ⟨x, hx_nz, rfl⟩
        have hhit : hitBy p i := ⟨x, hx_nz, rfl, hxd⟩
        have hmod : i ≡ a p [MOD p] := hhit_mod p hpS i (Finset.mem_range.mpr hi_lt) hhit
        by_cases hple : p ≤ x'
        · exfalso
          have hp_sm : p ∈ S_small := Finset.mem_filter.mpr ⟨hpS, hple⟩
          have hdvd_a : p ∣ N + 1 + a p := hN_zero p hp_sm
          have hcong : N + 1 + i ≡ N + 1 + a p [MOD p] := hmod.add_left (N + 1)
          have hdvd_j : p ∣ j := by
            rw [hj_eq]
            exact (Nat.modEq_zero_iff_dvd.mp (hcong.trans (Nat.modEq_zero_iff_dvd.mpr hdvd_a)))
          exact hj_cop p (hS_prime p hpS) hple hdvd_j
        · rw [Finset.mem_union]
          right
          rw [Finset.mem_biUnion]
          exact ⟨p, Finset.mem_filter.mpr ⟨hpS, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hmod⟩⟩
    have hsub : surv.image (fun j => j - (N + 1)) ⊆ zeroSet ∪ largeSet := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact hinj j hj
    have hcard_eq : (surv.image (fun j => j - (N + 1))).card = surv.card := by
      refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq => ?_
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).1
      omega
    rw [← hcard_eq]
    exact Finset.card_le_card hsub
  -- Bound `zeroSet.card ≤ 1`
  have hzero_le : zeroSet.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    have hmul : ((i₁ : ℤ) - (i₂ : ℤ)) * d = 0 := by linarith
    have hsub : (i₁ : ℤ) - (i₂ : ℤ) = 0 := (mul_eq_zero.mp hmul).resolve_right hd0
    omega
  -- Bound `(largeSet.card : ℝ) ≤ r * (m / (x' + 1) + 1)`
  have hlarge_le : (largeSet.card : ℝ) ≤ (r : ℝ) * ((m : ℝ) / ((x' + 1 : ℕ) : ℝ) + 1) := by
    have h1 : largeSet.card ≤ ∑ p ∈ S_large, ((Finset.range m).filter (fun i => i ≡ a p [MOD p])).card :=
      Finset.card_biUnion_le
    have h1r : (largeSet.card : ℝ) ≤
        ∑ p ∈ S_large, (((Finset.range m).filter (fun i => i ≡ a p [MOD p])).card : ℝ) := by
      exact_mod_cast h1
    have h2r : ∑ p ∈ S_large, (((Finset.range m).filter (fun i => i ≡ a p [MOD p])).card : ℝ) ≤
        ∑ _p ∈ S_large, ((m : ℝ) / ((x' + 1 : ℕ) : ℝ) + 1) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpS := (Finset.mem_filter.mp hp).1
      have hpx := (Finset.mem_filter.mp hp).2
      have hp_pos : 0 < p := (hS_prime p hpS).pos
      have hle := card_range_modEq_le m p (a p) hp_pos
      have hdiv : (m : ℝ) / (p : ℝ) ≤ (m : ℝ) / ((x' + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) (by exact_mod_cast hpx)
      linarith
    have hSl_card : (S_large.card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hS_card
    have h3r : ∑ _p ∈ S_large, ((m : ℝ) / ((x' + 1 : ℕ) : ℝ) + 1) =
        (S_large.card : ℝ) * ((m : ℝ) / ((x' + 1 : ℕ) : ℝ) + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    have h4r : (S_large.card : ℝ) * ((m : ℝ) / ((x' + 1 : ℕ) : ℝ) + 1) ≤
        (r : ℝ) * ((m : ℝ) / ((x' + 1 : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hSl_card (by positivity)
    linarith
  -- Combine lower bound (`hrosser`) and upper bound (`hsurv_map`)!
  have hcomb : C₀ * (m : ℝ) / Real.sqrt ((x' + 1 : ℕ) : ℝ) - ((x' + 1 : ℕ) : ℝ) ^ 3 ≤
      1 + (r : ℝ) * ((m : ℝ) / ((x' + 1 : ℕ) : ℝ) + 1) := by
    have hlb := hrosser x' m N hx'_ge
    have hub_nat : surv.card ≤ zeroSet.card + largeSet.card :=
      hsurv_map.trans (Finset.card_union_le zeroSet largeSet)
    have hub : (surv.card : ℝ) ≤ (zeroSet.card : ℝ) + (largeSet.card : ℝ) := by exact_mod_cast hub_nat
    have hz_r : (zeroSet.card : ℝ) ≤ 1 := by exact_mod_cast hzero_le
    linarith
  -- Show `(r : ℝ) * ((m : ℝ) / (x' + 1)) ≤ C₀ * (m : ℝ) / (2 * √(x' + 1))`
  set y : ℝ := ((x' + 1 : ℕ) : ℝ)
  have hy_pos : 0 < y := by positivity
  have hy_ge1 : 1 ≤ y := by dsimp only [y]; exact_mod_cast (show 1 ≤ x' + 1 by omega)
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hrm_le : (r : ℝ) * ((m : ℝ) / y) ≤ C₀ * (m : ℝ) / (2 * Real.sqrt y) := by
    have hstep : (r : ℝ) / y ≤ C₀ / (2 * Real.sqrt y) := by
      rw [div_le_div_iff₀ hy_pos (by positivity)]
      have hsq : (2 * (r : ℝ) * Real.sqrt y) ^ 2 ≤ (C₀ * y) ^ 2 := by
        have h1 : (2 * (r : ℝ) * Real.sqrt y) ^ 2 = 4 * (r : ℝ) ^ 2 * y := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hy_pos.le]; ring
        have h2 : (C₀ * y) ^ 2 = C₀ ^ 2 * y * y := by ring
        rw [h1, h2]
        have hKz_le_y : (K_z : ℝ) * (r : ℝ) ^ 2 ≤ y := by
          have hnat_le : K_z * r ^ 2 ≤ x' + 1 := by
            have h1' : K_z * r ^ 2 ≤ K_z * (r + 1) ^ 2 :=
              Nat.mul_le_mul_left K_z (Nat.pow_le_pow_left (Nat.le_succ r) 2)
            exact h1'.trans ((le_max_right z₀ _).trans (Nat.le_succ x'))
          dsimp only [y]; exact_mod_cast hnat_le
        have hC2_Kz : 4 ≤ C₀ ^ 2 * (K_z : ℝ) := by
          have := (div_lt_iff₀ (by positivity : 0 < C₀ ^ 2)).mp hKz_gt
          linarith
        have h4r2 : 4 * (r : ℝ) ^ 2 ≤ C₀ ^ 2 * y := by
          calc 4 * (r : ℝ) ^ 2
              ≤ (C₀ ^ 2 * (K_z : ℝ)) * (r : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hC2_Kz (sq_nonneg _)
            _ = C₀ ^ 2 * ((K_z : ℝ) * (r : ℝ) ^ 2) := by ring
            _ ≤ C₀ ^ 2 * y := mul_le_mul_of_nonneg_left hKz_le_y (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right h4r2 hy_pos.le
      by_contra hlt
      push Not at hlt
      have hdiff : 0 < 2 * (r : ℝ) * Real.sqrt y - C₀ * y := by linarith
      have hsum : 0 < 2 * (r : ℝ) * Real.sqrt y + C₀ * y := by positivity
      have hprod : 0 < (2 * (r : ℝ) * Real.sqrt y - C₀ * y) * (2 * (r : ℝ) * Real.sqrt y + C₀ * y) :=
        mul_pos hdiff hsum
      nlinarith [hsq, hprod]
    have hmul := mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg m)
    have hL : (r : ℝ) / y * (m : ℝ) = (r : ℝ) * ((m : ℝ) / y) := by ring
    have hR : C₀ / (2 * Real.sqrt y) * (m : ℝ) = C₀ * (m : ℝ) / (2 * Real.sqrt y) := by ring
    linarith
  have hhalf_m : C₀ * (m : ℝ) / (2 * Real.sqrt y) ≤ y ^ 3 + (r : ℝ) + 1 := by
    have hsplit : C₀ * (m : ℝ) / Real.sqrt y - C₀ * (m : ℝ) / (2 * Real.sqrt y) =
        C₀ * (m : ℝ) / (2 * Real.sqrt y) := by ring
    linarith
  -- Multiply by `2 * √y / C₀ ≤ C_inv * y`
  have hm_real : (m : ℝ) ≤ (C_inv : ℝ) * y * (y ^ 3 + (r : ℝ) + 1) := by
    have h1 : (m : ℝ) ≤ (2 / C₀) * Real.sqrt y * (y ^ 3 + (r : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hhalf_m (by positivity : 0 ≤ 2 * Real.sqrt y / C₀)
      have hL : 2 * Real.sqrt y / C₀ * (C₀ * (m : ℝ) / (2 * Real.sqrt y)) = (m : ℝ) := by
        field_simp [hC₀_pos.ne', hsqrt_pos.ne']
      have hR : 2 * Real.sqrt y / C₀ * (y ^ 3 + (r : ℝ) + 1) =
          (2 / C₀) * Real.sqrt y * (y ^ 3 + (r : ℝ) + 1) := by ring
      linarith
    have hsqrt_le : Real.sqrt y ≤ y := by
      calc Real.sqrt y ≤ Real.sqrt (y * y) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_mul_self hy_pos.le
    have h2 : (2 / C₀) * Real.sqrt y ≤ (C_inv : ℝ) * y :=
      mul_le_mul hCinv_ge hsqrt_le (Real.sqrt_nonneg y) (Nat.cast_nonneg C_inv)
    have h3 : (2 / C₀) * Real.sqrt y * (y ^ 3 + (r : ℝ) + 1) ≤
        (C_inv : ℝ) * y * (y ^ 3 + (r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  -- Bound `y = x' + 1 ≤ B * (r + 1)^2` and finish!
  have hy_nat : x' + 1 ≤ B * (r + 1) ^ 2 := by
    have h1 : x' ≤ z₀ + K_z * (r + 1) ^ 2 := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hr1 : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow 2 (r + 1) (Nat.succ_pos r)
    have h2 : z₀ ≤ z₀ * (r + 1) ^ 2 := Nat.le_mul_of_pos_right z₀ hr1
    have h3 : 1 ≤ 1 * (r + 1) ^ 2 := by simpa using hr1
    calc x' + 1
        ≤ z₀ + K_z * (r + 1) ^ 2 + 1 := by omega
      _ ≤ z₀ * (r + 1) ^ 2 + K_z * (r + 1) ^ 2 + 1 * (r + 1) ^ 2 := by omega
      _ = (z₀ + K_z + 1) * (r + 1) ^ 2 := by ring
  have hm_bound_nat : (m : ℝ) ≤ ((C_final * (r + 1) ^ 8 : ℕ) : ℝ) := by
    have hy_r : y ≤ (B : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 := by dsimp only [y]; exact_mod_cast hy_nat
    have hr1_ge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
    have hr1_le6 : (r : ℝ) + 1 ≤ ((r + 1 : ℕ) : ℝ) ^ 6 := by
      have h1 : (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1]
      exact le_self_pow₀ hr1_ge1 (by norm_num)
    have hy3_le : y ^ 3 ≤ ((B : ℝ) ^ 3) * ((r + 1 : ℕ) : ℝ) ^ 6 := by
      calc y ^ 3
          ≤ ((B : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hy_pos.le hy_r 3
        _ = (B : ℝ) ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 6 := by ring
    have hsum_le : y ^ 3 + (r : ℝ) + 1 ≤ ((B : ℝ) ^ 3 + 1) * ((r + 1 : ℕ) : ℝ) ^ 6 := by
      linarith
    have hprod : (C_inv : ℝ) * y * (y ^ 3 + (r : ℝ) + 1) ≤
        (C_inv : ℝ) * ((B : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) *
          (((B : ℝ) ^ 3 + 1) * ((r + 1 : ℕ) : ℝ) ^ 6) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hy_r (Nat.cast_nonneg C_inv)) hsum_le (by positivity) (by positivity)
    have hrew : (C_inv : ℝ) * ((B : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) *
          (((B : ℝ) ^ 3 + 1) * ((r + 1 : ℕ) : ℝ) ^ 6) =
        ((C_final * (r + 1) ^ 8 : ℕ) : ℝ) := by
      simp only [C_final]; push_cast; ring
    linarith
  exact_mod_cast hm_bound_nat

end MO507389Proof

theorem OMA.solution : type_of% @OMA.S_mo_507389.main :=
  MO507389Proof.mo_507389_proof
