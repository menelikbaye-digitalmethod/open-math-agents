import FormalConjectures.Books.UniformDistributionOfSequences.Equidistribution
import Mathlib

-- Reduction Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1 of Equidistributed Sequences — isEquidistributedModuloOne three halves pow
-- Credit: @Saschadss

/-!
# Weyl's Equidistribution Criterion and (2, 3)-shift reduction for `(3/2)^n mod 1`

Reduces `Equidistribution.isEquidistributedModuloOne_three_halves_pow` (uniform distribution
modulo 1 of `(3/2)^n`) to vanishing of Weyl exponential sums on two disjoint odd-frequency classes:

* `H1`: primitive frequencies `h ≥ 1` coprime to `6` (`¬ 2 ∣ h ∧ ¬ 3 ∣ h`),
* `H2`: odd multiples of `3` (`Odd h ∧ 3 ∣ h`).

Inside `main`, we prove completely in Lean 4:
1. `(2, 3)`-shift invariance of Cesàro exponential sums: writing `h = 2^v * u` with `Odd u`,
   for `v ≥ 1` the identity `h * (3/2)^m = (3^v * u) * (3/2)^(m - v)` (`m ≥ v`) reduces every
   even frequency to the odd multiple of `3`, `k = 3^v * u`, up to an `O(v / N)` boundary error.
2. Conjugate symmetry handling all negative integer frequencies `n < 0`.
3. Full Weyl Equidistribution Criterion via density of trigonometric polynomials
   (`AddCircle.span_fourier_closure_eq_top`), continuous periodic trapezoid lifts
   (`AddCircle.liftIco_zero_continuous`), and interior-to-boundary interval approximation.
-/

namespace OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1

open Filter Finset Real Complex AddCircle MeasureTheory
open scoped Topology BigOperators ComplexConjugate

/-- Vanishing of Weyl exponential sums for `(3/2)^m` at positive frequencies coprime to `6`. -/
def H1 : Prop :=
  ∀ h : ℕ, 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h →
    Tendsto
      (fun N : ℕ =>
        (∑ m ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) /
          (N : ℂ))
      atTop (𝓝 0)

/-- Vanishing of Weyl exponential sums for `(3/2)^m` at odd positive multiples of `3`. -/
def H2 : Prop :=
  ∀ h : ℕ, 0 < h → Odd h → 3 ∣ h →
    Tendsto
      (fun N : ℕ =>
        (∑ m ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) /
          (N : ℂ))
      atTop (𝓝 0)

lemma cesaro_shift {a b : ℕ → ℂ} {v : ℕ}
    (ha_bd : ∀ m, ‖a m‖ ≤ 1) (hb_bd : ∀ m, ‖b m‖ ≤ 1)
    (hshift : ∀ m, v ≤ m → b m = a (m - v))
    (ha_lim : Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, a m) / (N : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, b m) / (N : ℂ)) atTop (𝓝 0) := by
  have hdiff : Tendsto
      (fun N : ℕ => (∑ m ∈ Finset.range N, b m) / (N : ℂ) - (∑ m ∈ Finset.range N, a m) / (N : ℂ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (v : ℝ)) / ε)
    refine ⟨max (v + 1) N₀, fun N hN => ?_⟩
    have hvN : v ≤ N := by have := le_trans (le_max_left _ _) hN; omega
    have hNpos : 0 < N := by have := le_trans (le_max_left _ _) hN; omega
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hsplit_b : ∑ m ∈ Finset.range N, b m =
        (∑ m ∈ Finset.range v, b m) + ∑ m ∈ Finset.range (N - v), a m := by
      rw [← Finset.sum_range_add_sum_Ico _ hvN]
      congr 1
      refine Finset.sum_bij (fun m _ => m - v) ?_ ?_ ?_ ?_
      · intro m hm
        have := Finset.mem_Ico.mp hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h
        have h1 := Finset.mem_Ico.mp hm₁
        have h2 := Finset.mem_Ico.mp hm₂
        omega
      · intro j hj
        have hjlt := Finset.mem_range.mp hj
        exact ⟨j + v, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        exact hshift m (Finset.mem_Ico.mp hm).1
    have hsplit_a : ∑ m ∈ Finset.range N, a m =
        (∑ m ∈ Finset.range (N - v), a m) + ∑ m ∈ Finset.Ico (N - v) N, a m :=
      (Finset.sum_range_add_sum_Ico a (Nat.sub_le N v)).symm
    have hsub : (∑ m ∈ Finset.range N, b m) - (∑ m ∈ Finset.range N, a m) =
        (∑ m ∈ Finset.range v, b m) - (∑ m ∈ Finset.Ico (N - v) N, a m) := by
      rw [hsplit_b, hsplit_a]
      ring
    have hnorm_b : ‖∑ m ∈ Finset.range v, b m‖ ≤ (v : ℝ) := by
      calc
        ‖∑ m ∈ Finset.range v, b m‖ ≤ ∑ m ∈ Finset.range v, ‖b m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.range v, (1 : ℝ) := Finset.sum_le_sum fun m _ => hb_bd m
        _ = (v : ℝ) := by simp
    have hnorm_a : ‖∑ m ∈ Finset.Ico (N - v) N, a m‖ ≤ (v : ℝ) := by
      calc
        ‖∑ m ∈ Finset.Ico (N - v) N, a m‖ ≤ ∑ m ∈ Finset.Ico (N - v) N, ‖a m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Ico (N - v) N, (1 : ℝ) := Finset.sum_le_sum fun m _ => ha_bd m
        _ = ((N - (N - v) : ℕ) : ℝ) := by simp [Nat.card_Ico]
        _ = (v : ℝ) := by exact_mod_cast (show N - (N - v) = v by omega)
    rw [dist_zero_right, ← sub_div, hsub, norm_div, Complex.norm_natCast]
    have hnum : ‖(∑ m ∈ Finset.range v, b m) - (∑ m ∈ Finset.Ico (N - v) N, a m)‖ ≤ 2 * (v : ℝ) := by
      calc
        ‖(∑ m ∈ Finset.range v, b m) - (∑ m ∈ Finset.Ico (N - v) N, a m)‖
            ≤ ‖∑ m ∈ Finset.range v, b m‖ + ‖∑ m ∈ Finset.Ico (N - v) N, a m‖ := norm_sub_le _ _
        _ ≤ (v : ℝ) + (v : ℝ) := add_le_add hnorm_b hnorm_a
        _ = 2 * (v : ℝ) := by ring
    have hNgt : (2 * (v : ℝ)) / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right _ _) hN)
    have hlt : 2 * (v : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hNgt
    rw [div_lt_iff₀ hNR]
    linarith
  have hsum := hdiff.add ha_lim
  simpa only [sub_add_cancel, add_zero] using hsum

lemma weyl_pos_nat (h1 : H1) (h2 : H2) (h : ℕ) (hh : 0 < h) :
    Tendsto
      (fun N : ℕ =>
        (∑ m ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) /
          (N : ℂ))
      atTop (𝓝 0) := by
  let v : ℕ := h.factorization 2
  let u : ℕ := ordCompl[2] h
  have hdecomp : 2 ^ v * u = h := Nat.ordProj_mul_ordCompl_eq_self h 2
  have hu_pos : 0 < u := by
    by_contra hu0
    have hu_eq : u = 0 := Nat.eq_zero_of_not_pos hu0
    rw [hu_eq, mul_zero] at hdecomp
    omega
  have hu_not2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl (by decide : Nat.Prime 2) hh.ne'
  have hu_odd : Odd u := Nat.not_even_iff_odd.mp (fun ⟨r, hr⟩ => hu_not2 ⟨r, by omega⟩)
  by_cases hv : v = 0
  · have huh : u = h := by rw [← hdecomp, hv, pow_zero, one_mul]
    by_cases h3 : 3 ∣ h
    · exact h2 h hh (huh ▸ hu_odd) h3
    · exact h1 h hh (huh ▸ hu_not2) h3
  · have hvpos : 0 < v := Nat.pos_of_ne_zero hv
    let k : ℕ := 3 ^ v * u
    have hk_pos : 0 < k := Nat.mul_pos (by positivity) hu_pos
    have hk_odd : Odd k := (Odd.pow (by decide : Odd 3)).mul hu_odd
    have hk_3 : 3 ∣ k := dvd_mul_of_dvd_left (dvd_pow_self 3 hv) u
    have hlim_k := h2 k hk_pos hk_odd hk_3
    refine cesaro_shift (v := v) ?_ ?_ ?_ hlim_k
    · intro m
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ) =
          (((2 * Real.pi * (k : ℝ) * (3 / 2 : ℝ) ^ m : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    · intro m
      have harg : 2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ) =
          (((2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    · intro m hvm
      congr 1
      have hreal : (h : ℝ) * (3 / 2 : ℝ) ^ m = (k : ℝ) * (3 / 2 : ℝ) ^ (m - v) := by
        have hm : m = v + (m - v) := by omega
        have hhR : (h : ℝ) = (2 : ℝ) ^ v * (u : ℝ) := by exact_mod_cast hdecomp.symm
        have hkR : (k : ℝ) = (3 : ℝ) ^ v * (u : ℝ) := by dsimp [k]; push_cast; ring
        rw [hhR, hkR]
        conv_lhs => rw [hm]
        rw [pow_add, div_pow]
        have h2ne : (2 : ℝ) ^ v ≠ 0 := by positivity
        field_simp [h2ne]
      have hC : (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ) =
          (k : ℂ) * (((3 / 2 : ℝ) ^ (m - v) : ℝ) : ℂ) := by
        exact_mod_cast hreal
      calc
        2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)
            = 2 * Real.pi * Complex.I * ((h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)) := by ring
        _ = 2 * Real.pi * Complex.I * ((k : ℂ) * (((3 / 2 : ℝ) ^ (m - v) : ℝ) : ℂ)) := by rw [hC]
        _ = 2 * Real.pi * Complex.I * (k : ℂ) * (((3 / 2 : ℝ) ^ (m - v) : ℝ) : ℂ) := by ring

lemma weyl_nonzero_int (h1 : H1) (h2 : H2) (n : ℤ) (hn : n ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        (∑ m ∈ Finset.range N, fourier (T := (1 : ℝ)) n (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) /
          (N : ℂ))
      atTop (𝓝 0) := by
  have hpos_step : ∀ k : ℕ, 0 < k →
      Tendsto
        (fun N : ℕ =>
          (∑ m ∈ Finset.range N,
            fourier (T := (1 : ℝ)) (k : ℤ) (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) /
            (N : ℂ))
        atTop (𝓝 0) := by
    intro k hk
    have hEq : (fun N : ℕ =>
        (∑ m ∈ Finset.range N,
          fourier (T := (1 : ℝ)) (k : ℤ) (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) /
          (N : ℂ)) =
      (fun N : ℕ =>
        (∑ m ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) /
          (N : ℂ)) := by
      funext N
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [fourier_coe_apply]
      simp
    rw [hEq]
    exact weyl_pos_nat h1 h2 k hk
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hkn : 0 < (-n).toNat := by omega
    have hkeq : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hlim := hpos_step (-n).toNat hkn
    rw [hkeq] at hlim
    have hconj := (Complex.continuous_conj.tendsto 0).comp hlim
    simp only [Function.comp_def, map_zero] at hconj
    have hEq : (fun N : ℕ =>
        (∑ m ∈ Finset.range N, fourier (T := (1 : ℝ)) n (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) /
          (N : ℂ)) =
      (fun N : ℕ =>
        conj ((∑ m ∈ Finset.range N,
          fourier (T := (1 : ℝ)) (-n) (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))) := by
      funext N
      rw [map_div₀, map_sum, Complex.conj_natCast]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [fourier_neg, starRingEnd_self_apply]
    rwa [hEq]
  · have hkn : 0 < n.toNat := by omega
    have hkeq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    simpa only [hkeq] using hpos_step n.toNat hkn

lemma integral_fourier_unit (n : ℤ) :
    (∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) n (t : AddCircle (1 : ℝ))) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, fourier_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  · simp only [hn, ↓reduceIte]
    have hEq : (fun t : ℝ => fourier (T := (1 : ℝ)) n (t : AddCircle (1 : ℝ))) =
        (fun t : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (t : ℂ))) := by
      funext t
      rw [fourier_coe_apply]
      simp
    rw [hEq]
    have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hn
    rw [integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (1 : ℝ)) = 1 := by
      have hring : 2 * Real.pi * Complex.I * (n : ℂ) * ((1 : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [hexp1]
    simp

lemma weyl_continuous (h1 : H1) (h2 : H2) (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto
      (fun N : ℕ =>
        (∑ m ∈ Finset.range N, f (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
      Tendsto
        (fun N : ℕ =>
          (∑ m ∈ Finset.range N, P (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
        atTop (𝓝 (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ)))) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      rw [integral_fourier_unit]
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte, fourier_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [div_self hNne]
      · simp only [hn, ↓reduceIte]
        exact weyl_nonzero_int h1 h2 n hn
    | zero =>
      simp only [ContinuousMap.zero_apply, Finset.sum_const_zero, zero_div,
        intervalIntegral.integral_zero]
      exact tendsto_const_nhds
    | add x y _ _ ihx ihy =>
      have hcont_x : Continuous (fun t : ℝ => x (t : AddCircle (1 : ℝ))) :=
        x.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
      have hcont_y : Continuous (fun t : ℝ => y (t : AddCircle (1 : ℝ))) :=
        y.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
      have hint_add : (∫ t in (0 : ℝ)..1, (x + y) (t : AddCircle (1 : ℝ))) =
          (∫ t in (0 : ℝ)..1, x (t : AddCircle (1 : ℝ))) +
          (∫ t in (0 : ℝ)..1, y (t : AddCircle (1 : ℝ))) := by
        simpa only [ContinuousMap.add_apply] using
          intervalIntegral.integral_add (hcont_x.intervalIntegrable 0 1) (hcont_y.intervalIntegrable 0 1)
      rw [hint_add]
      have hfun : (fun N : ℕ =>
          (∑ m ∈ Finset.range N, (x + y) (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)) =
        (fun N : ℕ =>
          (∑ m ∈ Finset.range N, x (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ) +
          (∑ m ∈ Finset.range N, y (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)) := by
        funext N
        simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, add_div]
      rw [hfun]
      exact ihx.add ihy
    | smul c x _ ihx =>
      have hint_smul : (∫ t in (0 : ℝ)..1, (c • x) (t : AddCircle (1 : ℝ))) =
          c * (∫ t in (0 : ℝ)..1, x (t : AddCircle (1 : ℝ))) := by
        simpa only [ContinuousMap.smul_apply, smul_eq_mul] using
          intervalIntegral.integral_const_mul c (fun t : ℝ => x (t : AddCircle (1 : ℝ)))
      rw [hint_smul]
      have hfun : (fun N : ℕ =>
          (∑ m ∈ Finset.range N, (c • x) (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)) =
        (fun N : ℕ =>
          c * ((∑ m ∈ Finset.range N, x (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))) := by
        funext N
        simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
      rw [hfun]
      exact ihx.const_mul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : f ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨P, hP_mem, hPf⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by linarith)
  have hnorm_fP : ‖f - P‖ < ε / 3 := by rwa [← dist_eq_norm]
  have hP_lim := Metric.tendsto_atTop.mp (hspan P hP_mem) (ε / 3) (by linarith)
  obtain ⟨N₀, hN₀⟩ := hP_lim
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : dist ((∑ m ∈ Finset.range N, f (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
      ((∑ m ∈ Finset.range N, P (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)) ≤ ε / 3 := by
    rw [dist_eq_norm, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    have hsum_le : ‖∑ m ∈ Finset.range N,
        (f (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ)) - P (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ)))‖ ≤
        (N : ℝ) * (ε / 3) := by
      calc
        ‖∑ m ∈ Finset.range N,
            (f (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ)) - P (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ)))‖
            ≤ ∑ m ∈ Finset.range N,
                ‖f (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ)) - P (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.range N, (ε / 3) := by
              apply Finset.sum_le_sum
              intro m _
              have := ContinuousMap.norm_coe_le_norm (f - P) (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))
              simpa only [ContinuousMap.sub_apply] using this.trans hnorm_fP.le
        _ = (N : ℝ) * (ε / 3) := by simp
    rw [div_le_iff₀ hNpos]
    linarith
  have h2 : dist ((∑ m ∈ Finset.range N, P (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
      (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ))) < ε / 3 :=
    hN₀ N (le_trans (le_max_right _ _) hN)
  have h3 : dist (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ)))
      (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))) ≤ ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    have hcont_f : Continuous (fun t : ℝ => f (t : AddCircle (1 : ℝ))) :=
      f.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
    have hcont_P : Continuous (fun t : ℝ => P (t : AddCircle (1 : ℝ))) :=
      P.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
    rw [← intervalIntegral.integral_sub (hcont_f.intervalIntegrable 0 1) (hcont_P.intervalIntegrable 0 1)]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 3) (f := fun t : ℝ => f (t : AddCircle (1 : ℝ)) - P (t : AddCircle (1 : ℝ)))
      (fun t _ => by
        have := ContinuousMap.norm_coe_le_norm (f - P) (t : AddCircle (1 : ℝ))
        simpa only [ContinuousMap.sub_apply] using this.trans hnorm_fP.le)
    simpa only [sub_zero, abs_one, mul_one] using hbound
  calc
    dist ((∑ m ∈ Finset.range N, f (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
        (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)))
        ≤ dist ((∑ m ∈ Finset.range N, f (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
            ((∑ m ∈ Finset.range N, P (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)) +
          dist ((∑ m ∈ Finset.range N, P (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
            (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))) := dist_triangle _ _ _
    _ ≤ ε / 3 + (dist ((∑ m ∈ Finset.range N, P (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
            (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ))) +
          dist (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ)))
            (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)))) :=
          add_le_add h1 (dist_triangle _ _ _)
    _ < ε := by linarith

lemma weyl_continuous_real (h1 : H1) (h2 : H2) (g : ℝ → ℝ)
    (hg_cont : Continuous g) (hg_per : g 0 = g 1) :
    Tendsto
      (fun N : ℕ =>
        (∑ m ∈ Finset.range N, g (Int.fract ((3 / 2 : ℝ) ^ m))) / (N : ℝ))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ => (g t : ℂ)),
      AddCircle.liftIco_zero_continuous (by simp [hg_per])
        (Complex.continuous_ofReal.comp hg_cont).continuousOn⟩
  have hlimC := weyl_continuous h1 h2 f
  have hlimR := (Complex.continuous_re.tendsto _).comp hlimC
  have hfract_coe (x : ℝ) : ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq]
    exact ⟨⌊x⌋, by simp [← Int.self_sub_floor]⟩
  have hf_at (x : ℝ) : f (x : AddCircle (1 : ℝ)) = (g (Int.fract x) : ℂ) := by
    rw [← hfract_coe x]
    change AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ => (g t : ℂ)) ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = _
    exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hLHS : (fun N : ℕ =>
      ((∑ m ∈ Finset.range N, f (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)).re) =
      (fun N : ℕ => (∑ m ∈ Finset.range N, g (Int.fract ((3 / 2 : ℝ) ^ m))) / (N : ℝ)) := by
    funext N
    have hsum : ∑ m ∈ Finset.range N, f (((3 / 2 : ℝ) ^ m : ℝ) : AddCircle (1 : ℝ)) =
        ((∑ m ∈ Finset.range N, g (Int.fract ((3 / 2 : ℝ) ^ m)) : ℝ) : ℂ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro m _
      exact hf_at _
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hRHS : (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))).re = ∫ t in (0 : ℝ)..1, g t := by
    have hEq_int : (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))) =
        ∫ t in (0 : ℝ)..1, (g t : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      by_cases ht1 : t = 1
      · subst ht1
        dsimp only
        have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
          rw [QuotientAddGroup.eq]
          exact ⟨-1, by simp⟩
        rw [h10]
        change AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ => (g t : ℂ)) ((0 : ℝ) : AddCircle (1 : ℝ)) = (g 1 : ℂ)
        rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, one_pos⟩, hg_per]
      · dsimp only
        have hlt : t < 1 := lt_of_le_of_ne ht.2 ht1
        change AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ => (g t : ℂ)) (t : AddCircle (1 : ℝ)) = (g t : ℂ)
        exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, hlt⟩
    rw [hEq_int, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  simpa only [Function.comp_def, hLHS, hRHS] using hlimR

lemma weyl_interior_Icc (h1 : H1) (h2 : H2) {c d : ℝ} (hc0 : 0 < c) (hcd : c ≤ d) (hd1 : d < 1) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) /
          (N : ℝ))
      atTop (𝓝 (d - c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper trapezoid approximation
  let δ₁ : ℝ := min (ε / 4) (min c (1 - d))
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (lt_min hc0 (by linarith))
  have hδ₁_c : δ₁ ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₁_d : δ₁ ≤ 1 - d := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ₁_e : δ₁ ≤ ε / 4 := min_le_left _ _
  let gHi : ℝ → ℝ := fun t => max 0 (min 1 (min ((t - (c - δ₁)) / δ₁) (((d + δ₁) - t) / δ₁)))
  have hgHi_cont : Continuous gHi := by
    dsimp [gHi]
    fun_prop
  have hgHi_0 : gHi 0 = 0 := by
    dsimp [gHi]
    apply max_eq_left
    refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₁_pos.le
  have hgHi_1 : gHi 1 = 0 := by
    dsimp [gHi]
    apply max_eq_left
    refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₁_pos.le
  have hgHi_nn : ∀ t, 0 ≤ gHi t := fun t => le_max_left _ _
  have hgHi_le1 : ∀ t, gHi t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hgHi_one : ∀ t ∈ Set.Icc c d, gHi t = 1 := by
    intro t ht
    dsimp [gHi]
    have h1' : 1 ≤ (t - (c - δ₁)) / δ₁ := (one_le_div hδ₁_pos).mpr (by linarith [ht.1])
    have h2' : 1 ≤ ((d + δ₁) - t) / δ₁ := (one_le_div hδ₁_pos).mpr (by linarith [ht.2])
    rw [min_eq_left (le_min h1' h2'), max_eq_right zero_le_one]
  have hgHi_zero_left : ∀ t ≤ c - δ₁, gHi t = 0 := by
    intro t ht
    dsimp [gHi]
    apply max_eq_left
    refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₁_pos.le
  have hgHi_zero_right : ∀ t, d + δ₁ ≤ t → gHi t = 0 := by
    intro t ht
    dsimp [gHi]
    apply max_eq_left
    refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₁_pos.le
  have hint_hi : ∫ t in (0 : ℝ)..1, gHi t ≤ d - c + 2 * δ₁ := by
    have h1' := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := c - δ₁) (c := d + δ₁)
      (hgHi_cont.intervalIntegrable 0 (c - δ₁)) (hgHi_cont.intervalIntegrable (c - δ₁) (d + δ₁))
    have h2' := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := d + δ₁) (c := 1)
      (hgHi_cont.intervalIntegrable 0 (d + δ₁)) (hgHi_cont.intervalIntegrable (d + δ₁) 1)
    have hzero1 : ∫ t in (0 : ℝ)..(c - δ₁), gHi t = 0 := by
      have : ∫ t in (0 : ℝ)..(c - δ₁), gHi t = ∫ _t in (0 : ℝ)..(c - δ₁), (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ c - δ₁)] at ht
          exact hgHi_zero_left t ht.2
      rw [this, intervalIntegral.integral_zero]
    have hzero2 : ∫ t in (d + δ₁)..1, gHi t = 0 := by
      have : ∫ t in (d + δ₁)..1, gHi t = ∫ _t in (d + δ₁)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by linarith : d + δ₁ ≤ 1)] at ht
          exact hgHi_zero_right t ht.1
      rw [this, intervalIntegral.integral_zero]
    have hmid : ∫ t in (c - δ₁)..(d + δ₁), gHi t ≤ d - c + 2 * δ₁ := by
      have hle := intervalIntegral.integral_mono_on (μ := volume) (by linarith : c - δ₁ ≤ d + δ₁)
        (hgHi_cont.intervalIntegrable (c - δ₁) (d + δ₁)) intervalIntegrable_const (fun t _ => hgHi_le1 t)
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
      linarith
    linarith
  have hlim_hi := Metric.tendsto_atTop.mp (weyl_continuous_real h1 h2 gHi hgHi_cont (by rw [hgHi_0, hgHi_1]))
    (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := hlim_hi
  have hupper : ∀ N ≥ max 1 N₁,
      (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) / (N : ℝ) <
        (d - c) + ε := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have := le_trans (le_max_left _ _) hN
      exact_mod_cast (show 0 < N by omega)
    have hcard_le : (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) ≤
        ∑ m ∈ Finset.range N, gHi (Int.fract ((3 / 2 : ℝ) ^ m)) := by
      have h1' : (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) =
          ∑ m ∈ (Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d,
            gHi (Int.fract ((3 / 2 : ℝ) ^ m)) := by
        rw [Finset.sum_congr rfl (fun m hm => hgHi_one _ (Finset.mem_filter.mp hm).2)]
        simp
      rw [h1']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hgHi_nn _)
    have hdiv_le : (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) / (N : ℝ) ≤
        (∑ m ∈ Finset.range N, gHi (Int.fract ((3 / 2 : ℝ) ^ m))) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcard_le hNpos.le
    have hclose := hN₁ N (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  -- Lower bound: trivial when c = d, lower trapezoid when c < d
  by_cases hceq : c = d
  · subst hceq
    refine ⟨max 1 N₁, fun N hN => ?_⟩
    have hup := hupper N hN
    have hnn : 0 ≤ (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c c).card : ℝ) / (N : ℝ) := by
      positivity
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hclt : c < d := lt_of_le_of_ne hcd hceq
    let δ₂ : ℝ := min (ε / 4) ((d - c) / 2)
    have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (by linarith)
    have hδ₂_cd : 2 * δ₂ ≤ d - c := by have := min_le_right (ε / 4) ((d - c) / 2); linarith
    have hδ₂_e : δ₂ ≤ ε / 4 := min_le_left _ _
    let gLo : ℝ → ℝ := fun t => max 0 (min 1 (min ((t - c) / δ₂) ((d - t) / δ₂)))
    have hgLo_cont : Continuous gLo := by
      dsimp [gLo]
      fun_prop
    have hgLo_0 : gLo 0 = 0 := by
      dsimp [gLo]
      apply max_eq_left
      refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₂_pos.le
    have hgLo_1 : gLo 1 = 0 := by
      dsimp [gLo]
      apply max_eq_left
      refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₂_pos.le
    have hgLo_nn : ∀ t, 0 ≤ gLo t := fun t => le_max_left _ _
    have hgLo_le1 : ∀ t, gLo t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
    have hgLo_zero_out : ∀ t, t ∉ Set.Icc c d → gLo t = 0 := by
      intro t ht
      dsimp [gLo]
      apply max_eq_left
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₂_pos.le
      · refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₂_pos.le
    have hgLo_one_in : ∀ t ∈ Set.Icc (c + δ₂) (d - δ₂), gLo t = 1 := by
      intro t ht
      dsimp [gLo]
      have h1' : 1 ≤ (t - c) / δ₂ := (one_le_div hδ₂_pos).mpr (by linarith [ht.1])
      have h2' : 1 ≤ (d - t) / δ₂ := (one_le_div hδ₂_pos).mpr (by linarith [ht.2])
      rw [min_eq_left (le_min h1' h2'), max_eq_right zero_le_one]
    have hint_lo : d - c - 2 * δ₂ ≤ ∫ t in (0 : ℝ)..1, gLo t := by
      have h1' := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (a := (0 : ℝ)) (b := c + δ₂) (c := d - δ₂)
        (hgLo_cont.intervalIntegrable 0 (c + δ₂)) (hgLo_cont.intervalIntegrable (c + δ₂) (d - δ₂))
      have h2' := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (a := (0 : ℝ)) (b := d - δ₂) (c := 1)
        (hgLo_cont.intervalIntegrable 0 (d - δ₂)) (hgLo_cont.intervalIntegrable (d - δ₂) 1)
      have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(c + δ₂), gLo t :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => hgLo_nn t)
      have hnn2 : 0 ≤ ∫ t in (d - δ₂)..1, gLo t :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => hgLo_nn t)
      have hmid : ∫ t in (c + δ₂)..(d - δ₂), gLo t = d - c - 2 * δ₂ := by
        have : ∫ t in (c + δ₂)..(d - δ₂), gLo t = ∫ _t in (c + δ₂)..(d - δ₂), (1 : ℝ) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le (by linarith : c + δ₂ ≤ d - δ₂)] at ht
            exact hgLo_one_in t ht
        rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        ring
      linarith
    have hlim_lo := Metric.tendsto_atTop.mp (weyl_continuous_real h1 h2 gLo hgLo_cont (by rw [hgLo_0, hgLo_1]))
      (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := hlim_lo
    refine ⟨max (max 1 N₁) N₂, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have := le_trans (le_max_left 1 N₁) (le_trans (le_max_left _ _) hN)
      exact_mod_cast (show 0 < N by omega)
    have hup := hupper N (le_trans (le_max_left _ _) hN)
    have hsum_le : ∑ m ∈ Finset.range N, gLo (Int.fract ((3 / 2 : ℝ) ^ m)) ≤
        (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) := by
      have h1' : ∑ m ∈ Finset.range N, gLo (Int.fract ((3 / 2 : ℝ) ^ m)) =
          ∑ m ∈ (Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d,
            gLo (Int.fract ((3 / 2 : ℝ) ^ m)) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro m hm hnot
        have : Int.fract ((3 / 2 : ℝ) ^ m) ∉ Set.Icc c d := by
          intro hmem
          exact hnot (Finset.mem_filter.mpr ⟨hm, hmem⟩)
        exact hgLo_zero_out _ this
      rw [h1']
      calc
        ∑ m ∈ (Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d,
            gLo (Int.fract ((3 / 2 : ℝ) ^ m))
            ≤ ∑ _m ∈ (Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d, (1 : ℝ) :=
              Finset.sum_le_sum fun m _ => hgLo_le1 _
        _ = _ := by simp
    have hdiv_ge : (∑ m ∈ Finset.range N, gLo (Int.fract ((3 / 2 : ℝ) ^ m))) / (N : ℝ) ≤
        (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hsum_le hNpos.le
    have hclose := hN₂ N (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq, abs_lt] at hclose
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

theorem main : H1 → H2 → type_of% @Equidistribution.isEquidistributedModuloOne_three_halves_pow := by
  intro h1 h2 c d hcd hsub
  have hc0 : 0 ≤ c := (hsub (Set.left_mem_Icc.mpr hcd)).1
  have hd1 : d ≤ 1 := (hsub (Set.right_mem_Icc.mpr hcd)).2
  rw [sub_zero, div_one]
  -- Handle c = 0 ∧ d = 1 directly
  by_cases hfull : c = 0 ∧ d = 1
  · rcases hfull with ⟨rfl, rfl⟩
    rw [sub_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hfilt : (Finset.range N).filter (fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) 1) =
        Finset.range N := by
      apply Finset.filter_eq_self.mpr
      intro m _
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [hfilt, Finset.card_range]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hNne).symm
  -- Interior case
  by_cases hint : 0 < c ∧ d < 1
  · exact weyl_interior_Icc h1 h2 hint.1 hcd hint.2
  -- Remaining boundary cases via interior approximation
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Lower bound: either c = d (trivial 0) or interior subinterval [c + η, d - η]
  have hlower : ∃ N₁ : ℕ, ∀ N ≥ N₁,
      (d - c) - ε <
        (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) / (N : ℝ) := by
    by_cases hceq : c = d
    · subst hceq
      refine ⟨1, fun N _ => ?_⟩
      have hnn : 0 ≤ (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c c).card : ℝ) / (N : ℝ) := by
        positivity
      linarith
    · have hclt : c < d := lt_of_le_of_ne hcd hceq
      let η : ℝ := min (ε / 4) ((d - c) / 4)
      have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
      have hη_e : η ≤ ε / 4 := min_le_left _ _
      have hη_cd : η ≤ (d - c) / 4 := min_le_right _ _
      have hlim := Metric.tendsto_atTop.mp
        (weyl_interior_Icc h1 h2 (c := c + η) (d := d - η) (by linarith) (by linarith) (by linarith))
        (ε / 2) (by linarith)
      obtain ⟨N₁, hN₁⟩ := hlim
      refine ⟨max 1 N₁, fun N hN => ?_⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        have := le_trans (le_max_left _ _) hN
        exact_mod_cast (show 0 < N by omega)
      have hsub_f : (Finset.range N).filter (fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc (c + η) (d - η)) ⊆
          (Finset.range N).filter (fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d) := by
        intro m hm
        obtain ⟨hmr, hmi⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hmr, ⟨by linarith [hmi.1], by linarith [hmi.2]⟩⟩
      have hcard : (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc (c + η) (d - η)).card : ℝ) ≤
          (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_f
      have hdiv := div_le_div_of_nonneg_right hcard hNpos.le
      have hclose := hN₁ N (le_trans (le_max_right _ _) hN)
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
  -- Upper bound: complement of a disjoint interior interval
  have hupper : ∃ N₂ : ℕ, ∀ N ≥ N₂,
      (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) / (N : ℝ) <
        (d - c) + ε := by
    have hdisj_bound : ∀ (a b : ℝ), 0 < a → a ≤ b → b < 1 →
        (∀ x, x ∈ Set.Icc c d → x ∉ Set.Icc a b) → (1 - (b - a)) ≤ (d - c) + ε / 2 →
        ∃ N₂ : ℕ, ∀ N ≥ N₂,
          (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) / (N : ℝ) <
            (d - c) + ε := by
      intro a b ha hab hb hdisj hgap
      have hlim := Metric.tendsto_atTop.mp (weyl_interior_Icc h1 h2 ha hab hb) (ε / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := hlim
      refine ⟨max 1 N₂, fun N hN => ?_⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        have := le_trans (le_max_left _ _) hN
        exact_mod_cast (show 0 < N by omega)
      have hdisjF : Disjoint
          ((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d)
          ((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc a b) := by
        refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
        exact hdisj _ (Finset.mem_filter.mp hm1).2 (Finset.mem_filter.mp hm2).2
      have hunion : ((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d) ∪
          ((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc a b) ⊆ Finset.range N :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard_sum : (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) +
          (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc a b).card : ℝ) ≤ (N : ℝ) := by
        have hnat : ((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card +
            ((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc a b).card ≤ N := by
          rw [← Finset.card_union_of_disjoint hdisjF]
          exact (Finset.card_le_card hunion).trans_eq (Finset.card_range N)
        exact_mod_cast hnat
      have hdiv_sum :
          (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc c d).card : ℝ) / (N : ℝ) +
          (((Finset.range N).filter fun m => Int.fract ((3 / 2 : ℝ) ^ m) ∈ Set.Icc a b).card : ℝ) / (N : ℝ) ≤ 1 := by
        rw [← add_div, div_le_one hNpos]
        exact hcard_sum
      have hclose := hN₂ N (le_trans (le_max_right _ _) hN)
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    rcases eq_or_lt_of_le hc0 with rfl | hcpos
    · have hdlt : d < 1 := lt_of_le_of_ne hd1 (fun h => hfull ⟨rfl, h⟩)
      let η : ℝ := min (ε / 4) ((1 - d) / 4)
      have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
      have hη_e : η ≤ ε / 4 := min_le_left _ _
      have hη_d : η ≤ (1 - d) / 4 := min_le_right _ _
      exact hdisj_bound (d + η) (1 - η) (by linarith) (by linarith) (by linarith)
        (fun x hx1 hx2 => by linarith [hx1.2, hx2.1]) (by linarith)
    · have hd_eq : d = 1 := by
        by_contra hne
        exact hint ⟨hcpos, lt_of_le_of_ne hd1 hne⟩
      subst hd_eq
      let η : ℝ := min (ε / 4) (c / 4)
      have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
      have hη_e : η ≤ ε / 4 := min_le_left _ _
      have hη_c : η ≤ c / 4 := min_le_right _ _
      exact hdisj_bound η (c - η) hη_pos (by linarith) (by linarith)
        (fun x hx1 hx2 => by linarith [hx1.1, hx2.2]) (by linarith)
  obtain ⟨N₁, hN₁⟩ := hlower
  obtain ⟨N₂, hN₂⟩ := hupper
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1' := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2' := hN₂ N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1
