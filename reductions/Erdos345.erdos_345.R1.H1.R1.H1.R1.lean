import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1

/-! Fan and Pollack, The maximal order of the shifted-prime divisor function,
arXiv:2510.14167, Theorem 1.1, equation (1.4), supplies the analytic input.
The finite step groups the primes with p - 1 dividing k by the size of p - 1.
The divisor estimate and the strict slack in (1.4) absorb both the multiplier
and the loss from selecting a single dyadic interval. -/

namespace OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1

open Finset Filter
open scoped Topology

/-- Finite conversion from a count of shifted primes to weighted progression witnesses. -/
def H1 : Prop :=
  ∀ k m : ℕ, 0 < k →
    let L := Nat.log 2 k + 1
    let T := 4 * L * k.divisors.card
    let P := (Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k)
    4 * L ^ 2 * m < P.card →
      ∃ x : ℕ, ∃ D : Finset ℕ, ∃ A : ℕ → ℕ,
        (∀ d ∈ D, 0 < d ∧ d ∣ k ∧ A d * x ≤ T * d) ∧
        T * m < ∑ d ∈ D, (A d * d.totient / d - d.divisors.card) *
          ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card

/-- A consequence of Fan–Pollack (1.4), whose coefficient is 0.6736 times log 2. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k ≥ B,
    Real.exp ((23 / 50 : ℝ) * Real.log k / Real.log (Real.log k)) <
      (((Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k)).card : ℝ)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos345_erdos_345_R1_H1_R1.H1 := by
  intro finite analytic B
  let bins (k : ℕ) : ℕ := Nat.log 2 k + 1

  let shiftedPrimes (k : ℕ) : Finset ℕ :=
    (Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k)

  let scale (k : ℕ) : ℕ := 4 * bins k * k.divisors.card
  have bins_pos (n : ℕ) : 0 < bins n := Nat.succ_pos _

  have scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
    have hc := card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩⟩
    exact Nat.mul_pos (Nat.mul_pos (by decide) (bins_pos n)) hc

  have divisors_pow_le (n r : ℕ) (hn : 0 < n) :
      n.divisors.card ^ r ≤ n * bins n ^ (2 ^ r * r) := by
    let s := n.primeFactors
    let small := s.filter (fun p => p < 2 ^ r)
    let large := s.filter (fun p => ¬p < 2 ^ r)
    let e := n.factorization
    have hsmall : small.card ≤ 2 ^ r :=
      (card_le_card (show small ⊆ range (2 ^ r) from
        fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
    have hpart : small ∪ large = s := filter_union_filter_not_eq _ _
    have hdisj : Disjoint small large := disjoint_filter_filter_not _ _ _
    have hexp (p : ℕ) (hp : p ∈ s) : e p ≤ Nat.log 2 n := by
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hd : p ^ e p ∣ n := (hp'.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
      exact Nat.le_log_of_pow_le (by decide)
        ((Nat.pow_le_pow_left hp'.two_le _).trans (Nat.le_of_dvd hn hd))
    have hlarge (p : ℕ) (hp : p ∈ large) : (e p + 1) ^ r ≤ p ^ e p := by
      have htwo (j : ℕ) : j + 1 ≤ (2 : ℕ) ^ j :=
        Nat.lt_two_pow_self (n := j)
      calc
        (e p + 1) ^ r ≤ (2 ^ e p) ^ r := Nat.pow_le_pow_left (htwo _) _
        _ = (2 ^ r) ^ e p := by rw [← pow_mul, ← pow_mul, mul_comm (e p)]
        _ ≤ p ^ e p := Nat.pow_le_pow_left (Nat.le_of_not_gt (mem_filter.mp hp).2) _
    have hprod (t : Finset ℕ) (ht : t ⊆ s) : (∏ p ∈ t, p ^ e p) ≤ n := by
      calc
        (∏ p ∈ t, p ^ e p) ≤ ∏ p ∈ s, p ^ e p :=
          prod_le_prod_of_subset_of_one_le' ht fun p hp _ =>
            Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
        _ = n := by
          dsimp [s, e]
          rw [← Nat.prod_factorization_eq_prod_primeFactors (· ^ ·), Nat.prod_factorization_pow_eq_self hn.ne']
    rw [Nat.card_divisors hn.ne', ← Finset.prod_pow]
    change (∏ p ∈ s, (e p + 1) ^ r) ≤ _
    rw [← hpart, prod_union hdisj]
    calc
      _ ≤ (∏ _p ∈ small, bins n ^ r) * (∏ p ∈ large, p ^ e p) :=
        Nat.mul_le_mul
          (prod_le_prod' fun p hp =>
            Nat.pow_le_pow_left (Nat.add_le_add_right (hexp p (mem_filter.mp hp).1) 1) _)
          (prod_le_prod' hlarge)
      _ ≤ bins n ^ (2 ^ r * r) * n := by
        rw [prod_const, ← pow_mul, mul_comm r]
        exact Nat.mul_le_mul
          (Nat.pow_le_pow_right (bins_pos n) (Nat.mul_le_mul_right _ hsmall))
          (hprod _ (filter_subset _ _))
      _ = _ := mul_comm _ _


  have eventually_log_bins :
      ∀ᶠ k : ℕ in atTop, 4 ≤ Real.log k ∧ Real.log (bins k : ℝ) ≤ 2 * Real.log (Real.log k) := by
    have hLog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hLog.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℕ)] with k hx hk
    refine ⟨hx, ?_⟩
    have hp : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
    have h := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at h
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdouble : (Nat.log 2 k : ℝ) ≤ 2 * Real.log k := by
      have hh := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ Nat.log 2 k)
      linarith
    have hL : (bins k : ℝ) ≤ 3 * Real.log k := by
      simp only [bins, Nat.cast_add, Nat.cast_one]
      linarith
    have hh := Real.log_le_log (show (0 : ℝ) < bins k by exact_mod_cast bins_pos k) hL
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by linarith)] at hh
    have hthree := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      (show 3 ≤ Real.log k by linarith)
    linarith

  have eventually_log_scale :
      ∀ᶠ k : ℕ in atTop, Real.log (scale k : ℝ) ≤ (1 / 100 : ℝ) * Real.log k := by
    let r : ℕ := 200
    let E : ℕ := 2 ^ r * r
    let C : ℝ := 3 * (r : ℝ) + 2 * (E : ℝ)
    have hC : 0 < C := by dsimp [C]; positivity
    have hLog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsmall := hLog.eventually
      (Real.isLittleO_log_id_atTop.bound (show 0 < (1 : ℝ) / C by positivity))
    filter_upwards [eventually_log_bins, hsmall, eventually_ge_atTop (1 : ℕ)] with k hk hsmall hpos
    obtain ⟨hx, hL⟩ := hk
    let l := Real.log (Real.log k)
    have hl : 0 < l := Real.log_pos (by linarith)
    change ‖l‖ ≤ (1 / C) * ‖Real.log k‖ at hsmall
    rw [Real.norm_eq_abs, abs_of_pos hl, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hsmall
    have hsmall' : C * l ≤ Real.log k := by
      rwa [one_div, ← div_eq_inv_mul, le_div_iff₀ hC, mul_comm] at hsmall
    have hτ : 0 < k.divisors.card := card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
    have hτ' : (0 : ℝ) < k.divisors.card := by exact_mod_cast hτ
    have hL' : (0 : ℝ) < bins k := by exact_mod_cast bins_pos k
    have hk' : (0 : ℝ) < k := by exact_mod_cast hpos
    have hpow : (k.divisors.card : ℝ) ^ r ≤ (k : ℝ) * (bins k : ℝ) ^ E := by
      exact_mod_cast divisors_pow_le k r (show 0 < k from hpos)
    have hd := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_mul hk'.ne' (pow_ne_zero _ hL'.ne'), Real.log_pow] at hd
    have h4 : Real.log 4 ≤ l := Real.log_le_log (by norm_num) hx
    have hlog : Real.log (scale k : ℝ) =
        Real.log 4 + Real.log (bins k : ℝ) + Real.log (k.divisors.card : ℝ) := by
      simp only [scale, Nat.cast_mul, Nat.cast_ofNat]
      rw [Real.log_mul (by positivity : (4 : ℝ) * bins k ≠ 0) hτ'.ne',
        Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hL'.ne']
    have htotal : (r : ℝ) * Real.log (scale k : ℝ) ≤ 2 * Real.log k := by
      calc
        _ = (r : ℝ) * Real.log 4 + (r : ℝ) * Real.log (bins k : ℝ) +
            (r : ℝ) * Real.log (k.divisors.card : ℝ) := by rw [hlog]; ring
        _ ≤ (r : ℝ) * l + (r : ℝ) * (2 * l) + (Real.log k + (E : ℝ) * (2 * l)) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
              (mul_le_mul_of_nonneg_left hL (by positivity)))
            (hd.trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (E : ℝ)))))
        _ = Real.log k + C * l := by dsimp [C]; ring
        _ ≤ 2 * Real.log k := by linarith
    norm_num [r] at htotal
    linarith

  have eventually_log_loss :
      ∀ᶠ k : ℕ in atTop,
        Real.log (8 * (bins k : ℝ) ^ 2) ≤ (1 / 200 : ℝ) * Real.log k / Real.log (Real.log k) := by
    have hLog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hs := hLog.eventually
      ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound (by norm_num : (0 : ℝ) < 1 / 1400))
    filter_upwards [eventually_log_bins, hs] with k hk hsmall
    obtain ⟨hx, hL⟩ := hk
    have hl : 0 < Real.log (Real.log k) := Real.log_pos (by linarith)
    change ‖Real.log (Real.log k) ^ 2‖ ≤ (1 / 1400 : ℝ) * ‖Real.log k‖ at hsmall
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at hsmall
    have h2 : Real.log 2 ≤ Real.log (Real.log k) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0)
        (pow_ne_zero _ (show (bins k : ℝ) ≠ 0 by exact_mod_cast (bins_pos k).ne')),
      Real.log_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    apply (le_div_iff₀ hl).2
    calc
      _ ≤ (7 * Real.log (Real.log k)) * Real.log (Real.log k) :=
        mul_le_mul_of_nonneg_right (by norm_num; linarith) hl.le
      _ ≤ _ := by nlinarith
  let targetExponent (k : ℕ) : ℝ :=
    (9 / 20 : ℝ) * Real.log (k * scale k : ℕ) / Real.log (Real.log k)

  have eventually_rounding :
      ∀ᶠ k : ℕ in atTop,
        ((4 * bins k ^ 2 * ⌈Real.exp (targetExponent k)⌉₊ : ℕ) : ℝ) ≤
          Real.exp ((23 / 50 : ℝ) * Real.log k / Real.log (Real.log k)) := by
    filter_upwards [eventually_log_bins, eventually_log_scale, eventually_log_loss,
      eventually_ge_atTop (1 : ℕ)] with k hk hscale hloss hpos
    have hx := hk.1
    have hl : 0 < Real.log (Real.log k) := Real.log_pos (by linarith)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hpos
    have hT' : (0 : ℝ) < scale k := by exact_mod_cast scale_pos (show 0 < k from hpos)
    have hUpper : targetExponent k ≤ (909 / 2000 : ℝ) * Real.log k / Real.log (Real.log k) := by
      unfold targetExponent
      push_cast
      rw [Real.log_mul hk'.ne' hT'.ne']
      apply div_le_div_of_nonneg_right _ hl.le
      linarith
    have hTarget : 0 ≤ targetExponent k := by
      have hkt : 1 ≤ k * scale k := Nat.mul_pos hpos (scale_pos hpos)
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hkt))) hl.le
    have hUpper' :
        Real.log (8 * (bins k : ℝ) ^ 2) + targetExponent k ≤
          (23 / 50 : ℝ) * Real.log k / Real.log (Real.log k) := by
      have hlog : 0 ≤ Real.log k := by linarith
      calc
        _ ≤ (1 / 200 : ℝ) * Real.log k / Real.log (Real.log k) +
            (909 / 2000 : ℝ) * Real.log k / Real.log (Real.log k) :=
          add_le_add hloss hUpper
        _ = (919 / 2000 : ℝ) * Real.log k / Real.log (Real.log k) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (919 / 2000 : ℝ) ≤ 23 / 50) hlog) hl.le
    have hweight : 0 < 8 * (bins k : ℝ) ^ 2 := by
      have : (0 : ℝ) < bins k := by exact_mod_cast bins_pos k
      positivity
    have hm : (⌈Real.exp (targetExponent k)⌉₊ : ℝ) ≤ 2 * Real.exp (targetExponent k) := by
      have hround := Nat.ceil_lt_add_one (Real.exp_pos (targetExponent k)).le
      have hone := Real.one_le_exp hTarget
      linarith
    push_cast
    calc
      _ ≤ (4 * (bins k : ℝ) ^ 2) * (2 * Real.exp (targetExponent k)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = Real.exp (Real.log (8 * (bins k : ℝ) ^ 2) + targetExponent k) := by
        rw [Real.exp_add, Real.exp_log hweight]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hUpper'
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_rounding
  obtain ⟨k, hk, hmass⟩ := analytic (max 1 (max B N))
  have hk1 : 0 < k := (le_max_left 1 (max B N)).trans hk
  have hkB : B ≤ k := (le_max_left B N).trans ((le_max_right 1 (max B N)).trans hk)
  have hkN : N ≤ k := (le_max_right B N).trans ((le_max_right 1 (max B N)).trans hk)
  let m := ⌈Real.exp (targetExponent k)⌉₊
  change Real.exp ((23 / 50 : ℝ) * Real.log k / Real.log (Real.log k)) < ((shiftedPrimes k).card : ℝ) at hmass
  have hm : 4 * bins k ^ 2 * m < (shiftedPrimes k).card := by
    exact_mod_cast (hN k hkN).trans_lt hmass
  obtain ⟨x, D, A, hD, hsum⟩ := finite k m hk1 hm
  exact ⟨k, x, scale k, m, D, A, hkB, hD, Nat.le_ceil _, hsum⟩

end OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1
