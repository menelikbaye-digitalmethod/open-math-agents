import OMAStatements.S_oeis_a266736
import Mathlib

/-!
# Proof of Irwin's formulas for OEIS A266736

We prove both identities for all n : ℕ:
1. moment n = (catalan (3 * n) : ℝ) * gauss n
   via the trigonometric substitution t = sin^2 θ, Wallis integrals, and a direct
   term-by-term Catalan-Pochhammer ratio identity.
2. (wordCount n : ℝ) = moment n
   via an elementary 2-row Schensted bijection between 123-avoiding words (after
   complementing the alphabet to 321-avoidance) and pairs (SSYT, SYT) of the same
   2-row shape, counted via SU(2) Clebsch-Gordan convolution operators in
   AddMonoidAlgebra ℤ ℤ.
-/

namespace OMA.A266736Proof

open OMA.S_oeis_a266736
open Finset

/-! ## Part 1: Moment integral via Wallis integrals -/

private lemma wallis_even (m : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m) =
      ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
  induction m with
  | zero =>
      simp [Real.pi_pos.ne']
  | succ m ih =>
      have hint := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * m)
      have hsin0 : Real.sin 0 = 0 := Real.sin_zero
      have hcospi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
      rw [hsin0, zero_pow (by positivity), zero_mul, hcospi2, mul_zero, sub_self, zero_div, zero_add] at hint
      have heq_exp : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [heq_exp, hint]
      have hmul : (2 / Real.pi) * (((2 * m : ℕ) + 1 : ℝ) / ((2 * m : ℕ) + 2 : ℝ) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m)) =
          ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
            ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m)) := by
        push_cast; ring
      rw [hmul, ih]
      have hcb : (m + 1) * (2 * (m + 1)).choose (m + 1) =
          2 * (2 * m + 1) * (2 * m).choose m := by
        have h := Nat.succ_mul_centralBinom_succ m
        rwa [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
      have hcbR : ((m : ℝ) + 1) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
        exact_mod_cast hcb
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ]
      rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hcbR
      field_simp
      linarith [hcbR]

private lemma integral_two_cos_sq_sin_even (m : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * Real.cos θ ^ 2 * Real.sin θ ^ (2 * m) =
      (catalan m : ℝ) / (4 : ℝ) ^ m := by
  have hfun : (fun θ : ℝ => 2 * Real.cos θ ^ 2 * Real.sin θ ^ (2 * m)) =
      (fun θ : ℝ => 2 * Real.sin θ ^ (2 * m) - 2 * Real.sin θ ^ (2 * (m + 1))) := by
    ext θ
    have hpy := Real.sin_sq_add_cos_sq θ
    have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    rw [hcos2, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    ring
  rw [hfun]
  have hint1 : IntervalIntegrable (fun θ : ℝ => 2 * Real.sin θ ^ (2 * m))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (Continuous.mul continuous_const ((Real.continuous_sin).pow (2 * m))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ => 2 * Real.sin θ ^ (2 * (m + 1)))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (Continuous.mul continuous_const ((Real.continuous_sin).pow (2 * (m + 1)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hw1 := wallis_even m
  have hw2 := wallis_even (m + 1)
  have hcb : (m + 1) * (2 * (m + 1)).choose (m + 1) =
      2 * (2 * m + 1) * (2 * m).choose m := by
    have h := Nat.succ_mul_centralBinom_succ m
    rwa [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have hcat : catalan m * (m + 1) = (2 * m).choose m := by
    have h := catalan_eq_centralBinom_div m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have hd : m + 1 ∣ (2 * m).choose m := by
      have h' := Nat.succ_dvd_centralBinom m
      rwa [Nat.centralBinom_eq_two_mul_choose] at h'
    rw [h]
    exact Nat.div_mul_cancel hd
  have hcbR : ((m : ℝ) + 1) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast hcb
  have hcatR : (catalan m : ℝ) * ((m : ℝ) + 1) = ((2 * m).choose m : ℝ) := by
    exact_mod_cast hcat
  have hsplit : (2 / Real.pi) * (2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m)) -
      2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * (m + 1)))) =
      2 * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m)) -
      2 * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * (m + 1))) := by ring
  rw [hsplit, hw1, hw2, pow_succ]
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  nlinarith

private lemma sin_sq_image_Ioo :
    (fun θ : ℝ => Real.sin θ ^ 2) '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨θ, ⟨h0, hpi2⟩, rfl⟩
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
    have hsin_lt : Real.sin θ < 1 := by
      have hsm := Real.strictMonoOn_sin
      have h1 : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], by linarith⟩
      have h2 : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], le_rfl⟩
      have hlt := hsm h1 h2 hpi2
      rwa [Real.sin_pi_div_two] at hlt
    refine ⟨sq_pos_of_pos hsin_pos, ?_⟩
    nlinarith
  · rintro ⟨ht0, ht1⟩
    have hst : Real.sqrt t ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨by linarith [Real.sqrt_nonneg t], ?_⟩
      rw [Real.sqrt_le_one]
      exact le_of_lt ht1
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := Real.surjOn_sin hst
    have hsin_pos : 0 < Real.sin θ := by
      rw [hθ_eq]
      exact Real.sqrt_pos.mpr ht0
    have hsin_lt : Real.sin θ < 1 := by
      rw [hθ_eq, Real.sqrt_lt' (by norm_num)]
      linarith
    have hθ0 : 0 < θ := by
      by_contra hle
      rw [not_lt] at hle
      have hle_sin : Real.sin θ ≤ 0 := by
        have hsm := Real.strictMonoOn_sin.monotoneOn
        have hmem0 : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], by positivity⟩
        have := hsm hθ_mem hmem0 hle
        rwa [Real.sin_zero] at this
      linarith
    have hθpi2 : θ < Real.pi / 2 := by
      by_contra hge
      rw [not_lt] at hge
      have hle : θ = Real.pi / 2 := le_antisymm hθ_mem.2 hge
      rw [hle, Real.sin_pi_div_two] at hsin_lt
      linarith
    refine ⟨θ, ⟨hθ0, hθpi2⟩, ?_⟩
    dsimp only
    rw [hθ_eq, Real.sq_sqrt (le_of_lt ht0)]

private lemma moment_eq_alt_sum (n : ℕ) :
    moment n =
      ∑ j ∈ range (n + 1),
        (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (2 : ℝ) ^ (n - j) * (catalan (2 * n + j) : ℝ) := by
  dsimp [moment]
  have hint_eq :
      (∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * (64 * t ^ 3 - 32 * t ^ 2) ^ n) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          2 * Real.cos θ ^ 2 * (64 * Real.sin θ ^ 6 - 32 * Real.sin θ ^ 4) ^ n := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    rw [← sin_sq_image_Ioo]
    have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) (Real.pi / 2)) := measurableSet_Ioo
    have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivWithinAt (fun x => Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ)
          (Set.Ioo 0 (Real.pi / 2)) θ := by
      intro θ _
      have hd : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin θ ^ 1 * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).pow 2
      have heq : 2 * Real.sin θ ^ 1 * Real.cos θ = 2 * Real.sin θ * Real.cos θ := by ring
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    have hinj : Set.InjOn (fun x : ℝ => Real.sin x ^ 2) (Set.Ioo 0 (Real.pi / 2)) := by
      intro x hx y hy hxy
      have hx_mem : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, hx.1], le_of_lt hx.2⟩
      have hy_mem : y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, hy.1], le_of_lt hy.2⟩
      have hx_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])
      have hy_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [Real.pi_pos, hy.2])
      have hsin_eq : Real.sin x = Real.sin y := by nlinarith
      exact Real.strictMonoOn_sin.injOn hx_mem hy_mem hsin_eq
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul hmeas hderiv hinj]
    refine MeasureTheory.setIntegral_congr_fun hmeas ?_
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have hpy : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hsqrt : Real.sqrt ((1 - Real.sin θ ^ 2) / Real.sin θ ^ 2) = Real.cos θ / Real.sin θ := by
      rw [hpy, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (le_of_lt hcos_pos),
        Real.sqrt_sq (le_of_lt hsin_pos)]
    have habs : |2 * Real.sin θ * Real.cos θ| = 2 * Real.sin θ * Real.cos θ :=
      abs_of_pos (by positivity)
    dsimp only
    rw [smul_eq_mul, habs, hsqrt]
    have hpow6 : (Real.sin θ ^ 2) ^ 3 = Real.sin θ ^ 6 := by ring
    have hpow4 : (Real.sin θ ^ 2) ^ 2 = Real.sin θ ^ 4 := by ring
    rw [hpow6, hpow4]
    have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
    field_simp
  rw [hint_eq]
  have hexp : ∀ θ : ℝ,
      2 * Real.cos θ ^ 2 * (64 * Real.sin θ ^ 6 - 32 * Real.sin θ ^ 4) ^ n =
        ∑ j ∈ range (n + 1),
          (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (64 : ℝ) ^ j * (32 : ℝ) ^ (n - j) *
            (2 * Real.cos θ ^ 2 * Real.sin θ ^ (2 * (2 * n + j))) := by
    intro θ
    have hsub : (64 * Real.sin θ ^ 6 - 32 * Real.sin θ ^ 4) ^ n =
        ∑ j ∈ range (n + 1),
          (-1 : ℝ) ^ (j + n) * (64 * Real.sin θ ^ 6) ^ j * (32 * Real.sin θ ^ 4) ^ (n - j) *
            (n.choose j : ℝ) :=
      sub_pow (64 * Real.sin θ ^ 6) (32 * Real.sin θ ^ 4) n
    rw [hsub, mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsign : (-1 : ℝ) ^ (j + n) = (-1 : ℝ) ^ (n - j) := by
      rw [show j + n = (n - j) + 2 * j by omega, pow_add, Even.neg_one_pow (even_two_mul j), mul_one]
    rw [hsign, mul_pow, mul_pow]
    have hpow_sin : (Real.sin θ ^ 6) ^ j * (Real.sin θ ^ 4) ^ (n - j) =
        Real.sin θ ^ (2 * (2 * n + j)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    calc
      2 * Real.cos θ ^ 2 *
          ((-1 : ℝ) ^ (n - j) * ((64 : ℝ) ^ j * (Real.sin θ ^ 6) ^ j) *
            ((32 : ℝ) ^ (n - j) * (Real.sin θ ^ 4) ^ (n - j)) * (n.choose j : ℝ))
          = (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (64 : ℝ) ^ j * (32 : ℝ) ^ (n - j) *
              (2 * Real.cos θ ^ 2 * ((Real.sin θ ^ 6) ^ j * (Real.sin θ ^ 4) ^ (n - j))) := by ring
      _ = (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (64 : ℝ) ^ j * (32 : ℝ) ^ (n - j) *
            (2 * Real.cos θ ^ 2 * Real.sin θ ^ (2 * (2 * n + j))) := by rw [hpow_sin]
  have hfun_eq : (fun θ : ℝ => 2 * Real.cos θ ^ 2 * (64 * Real.sin θ ^ 6 - 32 * Real.sin θ ^ 4) ^ n) =
      fun θ : ℝ => ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (64 : ℝ) ^ j * (32 : ℝ) ^ (n - j) *
          (2 * Real.cos θ ^ 2 * Real.sin θ ^ (2 * (2 * n + j))) := by
    ext θ; exact hexp θ
  rw [hfun_eq, intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [intervalIntegral.integral_const_mul]
    have hassoc :
        (2 / Real.pi) *
            ((n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (64 : ℝ) ^ j * (32 : ℝ) ^ (n - j) *
              ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * Real.cos θ ^ 2 * Real.sin θ ^ (2 * (2 * n + j))) =
          (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (64 : ℝ) ^ j * (32 : ℝ) ^ (n - j) *
            ((2 / Real.pi) *
              ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * Real.cos θ ^ 2 * Real.sin θ ^ (2 * (2 * n + j))) := by
      ring
    rw [hassoc, integral_two_cos_sq_sin_even (2 * n + j)]
    have hpow2 : (64 : ℝ) ^ j * (32 : ℝ) ^ (n - j) / (4 : ℝ) ^ (2 * n + j) = (2 : ℝ) ^ (n - j) := by
      have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h64, h32, h4, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      rw [div_eq_iff (by positivity), ← pow_add]
      congr 1
      omega
    calc
      (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (64 : ℝ) ^ j * (32 : ℝ) ^ (n - j) *
          ((catalan (2 * n + j) : ℝ) / (4 : ℝ) ^ (2 * n + j))
          = (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
              ((64 : ℝ) ^ j * (32 : ℝ) ^ (n - j) / (4 : ℝ) ^ (2 * n + j)) *
              (catalan (2 * n + j) : ℝ) := by ring
      _ = (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (2 : ℝ) ^ (n - j) * (catalan (2 * n + j) : ℝ) := by
          rw [hpow2]
  · intro j _
    exact (Continuous.mul continuous_const
      (Continuous.mul (Continuous.mul continuous_const ((Real.continuous_cos).pow 2))
        ((Real.continuous_sin).pow (2 * (2 * n + j))))).intervalIntegrable _ _

/-! ## Part 2: Equality of moment(n) and catalan(3*n) * gauss(n) -/

private lemma catalan_pochhammer_ratio (m k : ℕ) (hk : k ≤ m) :
    (catalan m : ℝ) * pochhammer (-1 - (m : ℝ)) k =
      (catalan (m - k) : ℝ) * pochhammer (1 / 2 - (m : ℝ)) k * (4 : ℝ) ^ k := by
  induction k with
  | zero => simp [pochhammer]
  | succ k ih =>
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      have hp1 : pochhammer (-1 - (m : ℝ)) (k + 1) =
          pochhammer (-1 - (m : ℝ)) k * (-1 - (m : ℝ) + (k : ℝ)) := by
        rw [pochhammer, prod_range_succ]; rfl
      have hp2 : pochhammer (1 / 2 - (m : ℝ)) (k + 1) =
          pochhammer (1 / 2 - (m : ℝ)) k * (1 / 2 - (m : ℝ) + (k : ℝ)) := by
        rw [pochhammer, prod_range_succ]; rfl
      rw [hp1, hp2]
      have ih_k := ih hk'
      set r := m - (k + 1)
      have hmk : m - k = r + 1 := by omega
      have hcat : (r + 2) * catalan (r + 1) = 2 * (2 * r + 1) * catalan r := by
        have h1 : catalan r * (r + 1) = (2 * r).choose r := by
          have h := catalan_eq_centralBinom_div r
          rw [Nat.centralBinom_eq_two_mul_choose] at h
          have hd : r + 1 ∣ (2 * r).choose r := by
            have h' := Nat.succ_dvd_centralBinom r
            rwa [Nat.centralBinom_eq_two_mul_choose] at h'
          rw [h]
          exact Nat.div_mul_cancel hd
        have h2 : catalan (r + 1) * (r + 2) = (2 * (r + 1)).choose (r + 1) := by
          have h := catalan_eq_centralBinom_div (r + 1)
          rw [Nat.centralBinom_eq_two_mul_choose] at h
          have hd : r + 2 ∣ (2 * (r + 1)).choose (r + 1) := by
            have h' := Nat.succ_dvd_centralBinom (r + 1)
            rwa [Nat.centralBinom_eq_two_mul_choose] at h'
          rw [h]
          exact Nat.div_mul_cancel hd
        have hcb : (r + 1) * (2 * (r + 1)).choose (r + 1) =
            2 * (2 * r + 1) * (2 * r).choose r := by
          have h := Nat.succ_mul_centralBinom_succ r
          rwa [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
        have hmul : (r + 1) * ((r + 2) * catalan (r + 1)) =
            (r + 1) * (2 * (2 * r + 1) * catalan r) := by
          calc
            (r + 1) * ((r + 2) * catalan (r + 1))
                = (r + 1) * (catalan (r + 1) * (r + 2)) := by ring
            _ = (r + 1) * (2 * (r + 1)).choose (r + 1) := by rw [h2]
            _ = 2 * (2 * r + 1) * (2 * r).choose r := hcb
            _ = 2 * (2 * r + 1) * (catalan r * (r + 1)) := by rw [h1]
            _ = (r + 1) * (2 * (2 * r + 1) * catalan r) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) hmul
      have hcatR : ((r : ℝ) + 2) * (catalan (r + 1) : ℝ) =
          2 * (2 * (r : ℝ) + 1) * (catalan r : ℝ) := by
        exact_mod_cast hcat
      have hm_cast1 : -1 - (m : ℝ) + (k : ℝ) = -((r : ℝ) + 2) := by
        have : (m : ℝ) = (r : ℝ) + (k : ℝ) + 1 := by exact_mod_cast (by omega : m = r + k + 1)
        rw [this]; ring
      have hm_cast2 : 1 / 2 - (m : ℝ) + (k : ℝ) = -(2 * (r : ℝ) + 1) / 2 := by
        have : (m : ℝ) = (r : ℝ) + (k : ℝ) + 1 := by exact_mod_cast (by omega : m = r + k + 1)
        rw [this]; ring
      calc
        (catalan m : ℝ) * (pochhammer (-1 - (m : ℝ)) k * (-1 - (m : ℝ) + (k : ℝ)))
            = ((catalan m : ℝ) * pochhammer (-1 - (m : ℝ)) k) * (-1 - (m : ℝ) + (k : ℝ)) := by ring
        _ = ((catalan (m - k) : ℝ) * pochhammer (1 / 2 - (m : ℝ)) k * (4 : ℝ) ^ k) *
              (-((r : ℝ) + 2)) := by rw [ih_k, hm_cast1]
        _ = -(((r : ℝ) + 2) * (catalan (r + 1) : ℝ)) * pochhammer (1 / 2 - (m : ℝ)) k * (4 : ℝ) ^ k := by
              rw [hmk]; ring
        _ = -(2 * (2 * (r : ℝ) + 1) * (catalan r : ℝ)) * pochhammer (1 / 2 - (m : ℝ)) k * (4 : ℝ) ^ k := by
              rw [hcatR]
        _ = (catalan (m - (k + 1)) : ℝ) *
              (pochhammer (1 / 2 - (m : ℝ)) k * (-(2 * (r : ℝ) + 1) / 2)) *
              (4 : ℝ) ^ (k + 1) := by
              change -(2 * (2 * (r : ℝ) + 1) * (catalan r : ℝ)) *
                  pochhammer (1 / 2 - (m : ℝ)) k * (4 : ℝ) ^ k =
                (catalan r : ℝ) * (pochhammer (1 / 2 - (m : ℝ)) k * (-(2 * (r : ℝ) + 1) / 2)) *
                  (4 : ℝ) ^ (k + 1)
              rw [pow_succ]; ring
        _ = (catalan (m - (k + 1)) : ℝ) *
              (pochhammer (1 / 2 - (m : ℝ)) k * (1 / 2 - (m : ℝ) + (k : ℝ))) * (4 : ℝ) ^ (k + 1) := by
              rw [hm_cast2]

private lemma pochhammer_neg_nat (n k : ℕ) (hk : k ≤ n) :
    pochhammer (-(n : ℝ)) k = (-1 : ℝ) ^ k * (n.choose k : ℝ) * (k.factorial : ℝ) := by
  have hprod : pochhammer (-(n : ℝ)) k * ((n - k).factorial : ℝ) =
      (-1 : ℝ) ^ k * (n.factorial : ℝ) := by
    induction k with
    | zero => simp [pochhammer]
    | succ k ih =>
        have hk' : k ≤ n := Nat.le_of_succ_le hk
        rw [pochhammer, prod_range_succ, ← pochhammer]
        have hfac : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
          rw [show n - (k + 1) = (n - k) - 1 by omega]
          exact Nat.mul_factorial_pred (by omega)
        have hcast : -(n : ℝ) + (k : ℝ) = -((n - k : ℕ) : ℝ) := by
          have : (n - k : ℕ) + k = n := by omega
          exact_mod_cast (by omega : -((n : ℤ)) + (k : ℤ) = -((n - k : ℕ) : ℤ))
        calc
          pochhammer (-(n : ℝ)) k * (-(n : ℝ) + (k : ℝ)) * ((n - (k + 1)).factorial : ℝ)
              = -(pochhammer (-(n : ℝ)) k * (((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ))) := by
                  rw [hcast]; ring
          _ = -(pochhammer (-(n : ℝ)) k * ((n - k).factorial : ℝ)) := by
                  exact_mod_cast (by rw [hfac])
          _ = -((-1 : ℝ) ^ k * (n.factorial : ℝ)) := by rw [ih hk']
          _ = (-1 : ℝ) ^ (k + 1) * (n.factorial : ℝ) := by rw [pow_succ]; ring
  have hch : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hk
    rwa [mul_assoc] at this
  have hchR : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) = (n.factorial : ℝ) := by
    exact_mod_cast hch
  have hne : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  refine mul_right_cancel₀ hne ?_
  rw [hprod, ← hchR]
  ring

private lemma pochhammer_half_sub_ne_zero (m k : ℕ) :
    pochhammer (1 / 2 - (m : ℝ)) k ≠ 0 := by
  dsimp [pochhammer]
  intro hzero
  rw [prod_eq_zero_iff] at hzero
  rcases hzero with ⟨j, _, hj⟩
  have hz2 : (1 : ℝ) - 2 * (m : ℝ) + 2 * (j : ℝ) = 0 := by linarith
  have hzZ : (1 : ℤ) - 2 * (m : ℤ) + 2 * (j : ℤ) = 0 := by exact_mod_cast hz2
  omega

private lemma moment_eq_catalan_mul_gauss (n : ℕ) :
    moment n = (catalan (3 * n) : ℝ) * gauss n := by
  rw [moment_eq_alt_sum]
  have href :
      (∑ j ∈ range (n + 1),
          (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (2 : ℝ) ^ (n - j) * (catalan (2 * n + j) : ℝ)) =
        ∑ k ∈ range (n + 1),
          (-1 : ℝ) ^ k * (n.choose k : ℝ) * (2 : ℝ) ^ k * (catalan (3 * n - k) : ℝ) := by
    rw [← sum_range_reflect (fun k =>
      (-1 : ℝ) ^ k * (n.choose k : ℝ) * (2 : ℝ) ^ k * (catalan (3 * n - k) : ℝ)) (n + 1)]
    refine sum_congr rfl ?_
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsub : n + 1 - 1 - j = n - j := by omega
    have h3 : 3 * n - (n - j) = 2 * n + j := by omega
    rw [hsub, h3, Nat.choose_symm hjn]
  rw [href]
  dsimp [gauss]
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 := catalan_pochhammer_ratio (3 * n) k (by omega)
  have h2 := pochhammer_neg_nat n k hkn
  have hden1 : pochhammer (1 / 2 - 3 * (n : ℝ)) k ≠ 0 := by
    have h := pochhammer_half_sub_ne_zero (3 * n) k
    push_cast at h
    exact h
  have hden1' : pochhammer ((1 - 2 * 3 * (n : ℝ)) / 2) k ≠ 0 := by
    convert hden1 using 2; ring
  have hden2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h1' : (catalan (3 * n) : ℝ) * pochhammer (-1 - 3 * (n : ℝ)) k =
      (catalan (3 * n - k) : ℝ) * pochhammer (1 / 2 - 3 * (n : ℝ)) k * (4 : ℝ) ^ k := by
    push_cast at h1
    exact h1
  have h1'' : (catalan (3 * n) : ℝ) * pochhammer (-1 - 3 * (n : ℝ)) k =
      (catalan (3 * n - k) : ℝ) * pochhammer ((1 - 2 * 3 * (n : ℝ)) / 2) k * (4 : ℝ) ^ k := by
    convert h1' using 2
    ring_nf
  rw [eq_comm]
  calc
    (catalan (3 * n) : ℝ) *
        (pochhammer (-1 - 3 * (n : ℝ)) k * pochhammer (-(n : ℝ)) k /
          (pochhammer (1 / 2 - 3 * (n : ℝ)) k * (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k)
        = ((catalan (3 * n) : ℝ) * pochhammer (-1 - 3 * (n : ℝ)) k) * pochhammer (-(n : ℝ)) k /
            (pochhammer (1 / 2 - 3 * (n : ℝ)) k * (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by ring
    _ = ((catalan (3 * n - k) : ℝ) * pochhammer ((1 - 2 * 3 * (n : ℝ)) / 2) k * (4 : ℝ) ^ k) *
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (k.factorial : ℝ)) /
            (pochhammer (1 / 2 - 3 * (n : ℝ)) k * (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
          rw [h1'', h2]
    _ = (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((4 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) *
          (catalan (3 * n - k) : ℝ) := by
          have hsub : 1 / 2 - 3 * (n : ℝ) = (1 - 2 * 3 * (n : ℝ)) / 2 := by ring
          rw [hsub]
          field_simp
    _ = (-1 : ℝ) ^ k * (n.choose k : ℝ) * (2 : ℝ) ^ k * (catalan (3 * n - k) : ℝ) := by
          rw [← mul_pow]
          norm_num

/-! ## Part 3: SU(2) Clebsch-Gordan identity via AddMonoidAlgebra ℤ ℤ -/

private def fCount : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => fCount m 1
  | m + 1, d + 1 => fCount m d + fCount m (d + 2)

private def kCount : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, 0 => kCount r 3
  | r + 1, 1 => kCount r 2 + kCount r 4
  | r + 1, 2 => kCount r 1 + kCount r 3 + kCount r 5
  | r + 1, d + 3 => kCount r d + kCount r (d + 2) + kCount r (d + 4) + kCount r (d + 6)

private abbrev LaurentZ := AddMonoidAlgebra ℤ ℤ

private noncomputable def LZ : LaurentZ := AddMonoidAlgebra.single 1 1
private noncomputable def LZinv : LaurentZ := AddMonoidAlgebra.single (-1) 1
private noncomputable def Dpoly : LaurentZ := LZ - LZinv
private noncomputable def E1poly : LaurentZ := LZ + LZinv
private noncomputable def E3poly : LaurentZ :=
  AddMonoidAlgebra.single 3 1 + LZ + LZinv + AddMonoidAlgebra.single (-3) 1

private lemma coeff_add_eq (P Q : LaurentZ) (m : ℤ) : (P + Q).coeff m = P.coeff m + Q.coeff m := rfl
private lemma coeff_sub_eq (P Q : LaurentZ) (m : ℤ) : (P - Q).coeff m = P.coeff m - Q.coeff m := rfl

private lemma lz_mul_lzinv : LZ * LZinv = 1 := by
  dsimp [LZ, LZinv]
  rw [AddMonoidAlgebra.single_mul_single]
  simp only [add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]

private lemma e3_eq_poly : E3poly = E1poly ^ 3 - 2 * E1poly := by
  dsimp [E3poly, E1poly, LZ, LZinv]
  have h1 : AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) * AddMonoidAlgebra.single (-1) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single]
    simp only [add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
  have h2 : AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) ^ 3 = AddMonoidAlgebra.single 3 1 := by
    rw [pow_succ, pow_succ, pow_one, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    norm_num
  have h3 : AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ) ^ 3 = AddMonoidAlgebra.single (-3) 1 := by
    rw [pow_succ, pow_succ, pow_one, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    norm_num
  have h4 : (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) + AddMonoidAlgebra.single (-1) 1) ^ 3 -
      (2 : LaurentZ) * (AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single (-1) 1) =
      AddMonoidAlgebra.single (1 : ℤ) 1 ^ 3 +
      (3 : LaurentZ) * AddMonoidAlgebra.single 1 1 *
        (AddMonoidAlgebra.single 1 1 * AddMonoidAlgebra.single (-1) 1) +
      (3 : LaurentZ) * (AddMonoidAlgebra.single 1 1 * AddMonoidAlgebra.single (-1) 1) *
        AddMonoidAlgebra.single (-1) 1 +
      AddMonoidAlgebra.single (-1) 1 ^ 3 -
      (2 : LaurentZ) * AddMonoidAlgebra.single 1 1 - (2 : LaurentZ) * AddMonoidAlgebra.single (-1) 1 := by ring
  rw [h4, h1, h2, h3]
  simp only [mul_one]
  have hsm : (3 : LaurentZ) * AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) -
      (2 : LaurentZ) * AddMonoidAlgebra.single 1 1 = AddMonoidAlgebra.single 1 1 := by
    rw [← sub_mul]; norm_num
  have hsm2 : (3 : LaurentZ) * AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ) -
      (2 : LaurentZ) * AddMonoidAlgebra.single (-1) 1 = AddMonoidAlgebra.single (-1) 1 := by
    rw [← sub_mul]; norm_num
  symm
  calc
    AddMonoidAlgebra.single (3 : ℤ) 1 + (3 : LaurentZ) * AddMonoidAlgebra.single 1 1 +
        (3 : LaurentZ) * AddMonoidAlgebra.single (-1) 1 + AddMonoidAlgebra.single (-3) 1 -
        (2 : LaurentZ) * AddMonoidAlgebra.single 1 1 - (2 : LaurentZ) * AddMonoidAlgebra.single (-1) 1
        = AddMonoidAlgebra.single 3 1 +
            ((3 : LaurentZ) * AddMonoidAlgebra.single 1 1 - (2 : LaurentZ) * AddMonoidAlgebra.single 1 1) +
            ((3 : LaurentZ) * AddMonoidAlgebra.single (-1) 1 - (2 : LaurentZ) * AddMonoidAlgebra.single (-1) 1) +
            AddMonoidAlgebra.single (-3) 1 := by abel
    _ = AddMonoidAlgebra.single 3 1 + AddMonoidAlgebra.single 1 1 +
          AddMonoidAlgebra.single (-1) 1 + AddMonoidAlgebra.single (-3) 1 := by
          rw [hsm, hsm2]

private lemma mul_single_one_coeff (P : LaurentZ) (a m : ℤ) :
    (P * AddMonoidAlgebra.single a 1).coeff m = P.coeff (m - a) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single]
  have hinner : ∀ m₁ r₁, (Finsupp.single a (1 : ℤ)).sum
      (fun m₂ r₂ => if m₁ + m₂ = m then r₁ * r₂ else 0) = if m₁ + a = m then r₁ else 0 := by
    intro m₁ r₁
    rw [Finsupp.sum_single_index (by simp)]
    simp
  simp_rw [hinner]
  dsimp [Finsupp.sum]
  have heq : ∀ m₁ : ℤ, (if m₁ + a = m then P.coeff m₁ else 0) =
      if m₁ = m - a then P.coeff m₁ else 0 := by
    intro m₁
    by_cases h : m₁ + a = m
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  simp_rw [heq]
  rw [Finset.sum_ite_eq']
  by_cases hm : m - a ∈ P.coeff.support
  · rw [if_pos hm]
  · rw [if_neg hm, Finsupp.notMem_support_iff.mp hm]

private lemma coeff_mul_e1 (P : LaurentZ) (m : ℤ) :
    (P * E1poly).coeff m = P.coeff (m - 1) + P.coeff (m + 1) := by
  dsimp [E1poly, LZ, LZinv]
  rw [mul_add, coeff_add_eq, mul_single_one_coeff, mul_single_one_coeff]
  ring_nf

private lemma coeff_mul_e3 (P : LaurentZ) (m : ℤ) :
    (P * E3poly).coeff m =
      P.coeff (m - 3) + P.coeff (m - 1) + P.coeff (m + 1) + P.coeff (m + 3) := by
  dsimp [E3poly, LZ, LZinv]
  rw [mul_add, mul_add, mul_add, coeff_add_eq, coeff_add_eq, coeff_add_eq,
    mul_single_one_coeff, mul_single_one_coeff, mul_single_one_coeff, mul_single_one_coeff]
  ring_nf

private def isOddCoeff (P : LaurentZ) : Prop := ∀ m : ℤ, P.coeff (-m) = - P.coeff m

private lemma isOddCoeff_zero (P : LaurentZ) (hP : isOddCoeff P) : P.coeff 0 = 0 := by
  have h := hP 0
  simp only [neg_zero] at h
  omega

private lemma isOdd_dpoly : isOddCoeff Dpoly := by
  intro m
  dsimp [Dpoly, LZ, LZinv]
  rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  omega

private lemma isOdd_mul_e1 {P : LaurentZ} (hP : isOddCoeff P) : isOddCoeff (P * E1poly) := by
  intro m
  rw [coeff_mul_e1, coeff_mul_e1, show -m - 1 = -(m + 1) by omega,
    show -m + 1 = -(m - 1) by omega, hP (m + 1), hP (m - 1)]
  ring

private lemma isOdd_mul_e3 {P : LaurentZ} (hP : isOddCoeff P) : isOddCoeff (P * E3poly) := by
  intro m
  rw [coeff_mul_e3, coeff_mul_e3,
    show -m - 3 = -(m + 3) by omega, show -m - 1 = -(m + 1) by omega,
    show -m + 1 = -(m - 1) by omega, show -m + 3 = -(m - 3) by omega,
    hP (m + 3), hP (m + 1), hP (m - 1), hP (m - 3)]
  ring

private lemma isOdd_dpoly_e1_pow (m : ℕ) : isOddCoeff (Dpoly * E1poly ^ m) := by
  induction m with
  | zero => simpa using isOdd_dpoly
  | succ m ih =>
      rw [pow_succ, ← mul_assoc]
      exact isOdd_mul_e1 ih

private lemma isOdd_dpoly_e3_pow (r : ℕ) : isOddCoeff (Dpoly * E3poly ^ r) := by
  induction r with
  | zero => simpa using isOdd_dpoly
  | succ r ih =>
      rw [pow_succ, ← mul_assoc]
      exact isOdd_mul_e3 ih

private lemma dpoly_e1_pow_coeff (m d : ℕ) :
    (Dpoly * E1poly ^ m).coeff ((d : ℤ) + 1) = (fCount m d : ℤ) := by
  induction m generalizing d with
  | zero =>
      simp only [pow_zero, mul_one]
      dsimp [Dpoly, LZ, LZinv]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      cases d with
      | zero => simp [fCount]
      | succ d => simp [fCount]; omega
  | succ m ih =>
      rw [pow_succ, ← mul_assoc, coeff_mul_e1]
      cases d with
      | zero =>
          simp only [CharP.cast_eq_zero, zero_add, sub_self]
          rw [isOddCoeff_zero _ (isOdd_dpoly_e1_pow m), zero_add]
          simpa [fCount] using ih 1
      | succ d =>
          have h1 : ((d + 1 : ℕ) : ℤ) + 1 - 1 = (d : ℤ) + 1 := by push_cast; omega
          have h2 : ((d + 1 : ℕ) : ℤ) + 1 + 1 = ((d + 2 : ℕ) : ℤ) + 1 := by push_cast; omega
          rw [h1, h2, ih d, ih (d + 2)]
          simp [fCount]

private lemma dpoly_e3_pow_coeff (r d : ℕ) :
    (Dpoly * E3poly ^ r).coeff ((d : ℤ) + 1) = (kCount r d : ℤ) := by
  induction r generalizing d with
  | zero =>
      simp only [pow_zero, mul_one]
      dsimp [Dpoly, LZ, LZinv]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      cases d with
      | zero => simp [kCount]
      | succ d => simp [kCount]; omega
  | succ r ih =>
      rw [pow_succ, ← mul_assoc, coeff_mul_e3]
      have hodd := isOdd_dpoly_e3_pow r
      rcases d with _ | _ | _ | d
      · have hz := isOddCoeff_zero _ hodd
        rw [show ((0 : ℕ) : ℤ) + 1 - 3 = -(((1 : ℕ) : ℤ) + 1) by omega,
          show ((0 : ℕ) : ℤ) + 1 - 1 = 0 by omega,
          show ((0 : ℕ) : ℤ) + 1 + 1 = ((1 : ℕ) : ℤ) + 1 by omega,
          show ((0 : ℕ) : ℤ) + 1 + 3 = ((3 : ℕ) : ℤ) + 1 by omega,
          hodd, hz, ih 1, ih 3]
        simp [kCount]
      · rw [show ((1 : ℕ) : ℤ) + 1 - 3 = -(((0 : ℕ) : ℤ) + 1) by omega,
          show ((1 : ℕ) : ℤ) + 1 - 1 = ((0 : ℕ) : ℤ) + 1 by omega,
          show ((1 : ℕ) : ℤ) + 1 + 1 = ((2 : ℕ) : ℤ) + 1 by omega,
          show ((1 : ℕ) : ℤ) + 1 + 3 = ((4 : ℕ) : ℤ) + 1 by omega,
          hodd, ih 0, ih 2, ih 4]
        simp [kCount]
      · have hz := isOddCoeff_zero _ hodd
        rw [show ((2 : ℕ) : ℤ) + 1 - 3 = 0 by omega,
          show ((2 : ℕ) : ℤ) + 1 - 1 = ((1 : ℕ) : ℤ) + 1 by omega,
          show ((2 : ℕ) : ℤ) + 1 + 1 = ((3 : ℕ) : ℤ) + 1 by omega,
          show ((2 : ℕ) : ℤ) + 1 + 3 = ((5 : ℕ) : ℤ) + 1 by omega,
          hz, ih 1, ih 3, ih 5]
        simp [kCount]
      · rw [show ((d + 3 : ℕ) : ℤ) + 1 - 3 = (d : ℤ) + 1 by push_cast; omega,
          show ((d + 3 : ℕ) : ℤ) + 1 - 1 = ((d + 2 : ℕ) : ℤ) + 1 by push_cast; omega,
          show ((d + 3 : ℕ) : ℤ) + 1 + 1 = ((d + 4 : ℕ) : ℤ) + 1 by push_cast; omega,
          show ((d + 3 : ℕ) : ℤ) + 1 + 3 = ((d + 6 : ℕ) : ℤ) + 1 by push_cast; omega,
          ih d, ih (d + 2), ih (d + 4), ih (d + 6)]
        simp [kCount]

private lemma dpoly_e1_pow_support (m : ℕ) :
    ∀ x : ℤ, (Dpoly * E1poly ^ m).coeff x ≠ 0 → x ∈ Icc (-(m : ℤ) - 1) ((m : ℤ) + 1) := by
  induction m with
  | zero =>
      intro x hx
      simp only [pow_zero, mul_one, CharP.cast_eq_zero, neg_zero, zero_sub, zero_add] at hx ⊢
      dsimp [Dpoly, LZ, LZinv] at hx
      rw [Finsupp.single_apply, Finsupp.single_apply] at hx
      rw [mem_Icc]
      by_cases h1 : x = 1 <;> by_cases h2 : x = -1 <;> simp_all; omega
  | succ m ih =>
      intro x hx
      rw [pow_succ, ← mul_assoc, coeff_mul_e1] at hx
      rw [mem_Icc]
      by_cases h1 : (Dpoly * E1poly ^ m).coeff (x - 1) ≠ 0
      · have hmem := mem_Icc.mp (ih (x - 1) h1)
        push_cast; omega
      · have h2 : (Dpoly * E1poly ^ m).coeff (x + 1) ≠ 0 := by
          intro hzero
          simp_all
        have hmem := mem_Icc.mp (ih (x + 1) h2)
        push_cast; omega

private lemma neg_mul_coeff_zero_eq_sum (P Q : LaurentZ) (hQ : isOddCoeff Q) (M : ℕ)
    (hP : isOddCoeff P) (hsupp : ∀ x : ℤ, P.coeff x ≠ 0 → x ∈ Icc (-(M : ℤ)) (M : ℤ)) :
    -(P * Q).coeff 0 = 2 * ∑ d ∈ range M, P.coeff ((d : ℤ) + 1) * Q.coeff ((d : ℤ) + 1) := by
  have hmul : (P * Q).coeff 0 =
      ∑ m ∈ Icc (-(M : ℤ)) (M : ℤ), P.coeff m * Q.coeff (-m) := by
    rw [AddMonoidAlgebra.coeff_mul]
    have hinner : ∀ m₁ r₁, Q.coeff.sum (fun m₂ r₂ => if m₁ + m₂ = 0 then r₁ * r₂ else 0) =
        r₁ * Q.coeff (-m₁) := by
      intro m₁ r₁
      dsimp [Finsupp.sum]
      have heq : ∀ m₂ : ℤ, (if m₁ + m₂ = 0 then r₁ * Q.coeff m₂ else 0) =
          if m₂ = -m₁ then r₁ * Q.coeff m₂ else 0 := by
        intro m₂
        by_cases h : m₁ + m₂ = 0
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      simp_rw [heq]
      rw [Finset.sum_ite_eq']
      by_cases hm : -m₁ ∈ Q.coeff.support
      · rw [if_pos hm]
      · rw [if_neg hm, Finsupp.notMem_support_iff.mp hm, mul_zero]
    have hcongr : (∑ m₁ ∈ P.coeff.support, Q.coeff.sum fun m₂ r₂ => if m₁ + m₂ = 0 then P.coeff m₁ * r₂ else 0) =
        ∑ m₁ ∈ P.coeff.support, P.coeff m₁ * Q.coeff (-m₁) :=
      Finset.sum_congr rfl (fun m₁ _ => hinner m₁ (P.coeff m₁))
    have hsub : (∑ m₁ ∈ P.coeff.support, P.coeff m₁ * Q.coeff (-m₁)) =
        ∑ m₁ ∈ Icc (-(M : ℤ)) (M : ℤ), P.coeff m₁ * Q.coeff (-m₁) := by
      refine Finset.sum_subset (fun x hx => hsupp x (Finsupp.mem_support_iff.mp hx)) ?_
      intro x _ hx_not
      rw [Finsupp.mem_support_iff, not_not] at hx_not
      rw [hx_not, zero_mul]
    exact hcongr.trans hsub
  rw [hmul]
  have hodd_sum : (∑ m ∈ Icc (-(M : ℤ)) (M : ℤ), P.coeff m * Q.coeff (-m)) =
      - ∑ m ∈ Icc (-(M : ℤ)) (M : ℤ), P.coeff m * Q.coeff m := by
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl ?_
    intro m _
    rw [hQ m]
    ring
  rw [hodd_sum, neg_neg]
  let g : ℤ → ℤ := fun m => P.coeff m * Q.coeff m
  have hg_even : ∀ m : ℤ, g (-m) = g m := by
    intro m
    dsimp [g]
    rw [hP m, hQ m]
    ring
  have hg0 : g 0 = 0 := by
    change P.coeff 0 * Q.coeff 0 = 0
    rw [isOddCoeff_zero _ hP, zero_mul]
  have hsplit : (∑ m ∈ Icc (-(M : ℤ)) (M : ℤ), g m) =
      (∑ d ∈ range M, g (-((d : ℤ) + 1))) + g 0 + ∑ d ∈ range M, g ((d : ℤ) + 1) := by
    have hpos : (∑ d ∈ range M, g ((d : ℤ) + 1)) =
        ∑ m ∈ Icc (1 : ℤ) (M : ℤ), g m := by
      refine sum_nbij' (fun d => (d : ℤ) + 1) (fun m => (m - 1).toNat) ?_ ?_ ?_ ?_ ?_
      · intro d hd; rw [mem_range] at hd; rw [mem_Icc]; omega
      · intro m hm; rw [mem_Icc] at hm; rw [mem_range]; omega
      · intro d _; omega
      · intro m hm; rw [mem_Icc] at hm; omega
      · intro _ _; rfl
    have hneg : (∑ d ∈ range M, g (-((d : ℤ) + 1))) =
        ∑ m ∈ Icc (-(M : ℤ)) (-1 : ℤ), g m := by
      refine sum_nbij' (fun d => -((d : ℤ) + 1)) (fun m => (-m - 1).toNat) ?_ ?_ ?_ ?_ ?_
      · intro d hd; rw [mem_range] at hd; rw [mem_Icc]; omega
      · intro m hm; rw [mem_Icc] at hm; rw [mem_range]; omega
      · intro d _; omega
      · intro m hm; rw [mem_Icc] at hm; omega
      · intro _ _; rfl
    rw [hpos, hneg]
    have hsplit1 : Icc (-(M : ℤ)) (M : ℤ) =
        disjUnion (Icc (-(M : ℤ)) (-1 : ℤ)) (Icc (0 : ℤ) (M : ℤ)) (by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [mem_Icc] at hx1 hx2
          omega) := by
      ext x; simp only [mem_disjUnion, mem_Icc]; omega
    have hsplit2 : Icc (0 : ℤ) (M : ℤ) =
        insert 0 (Icc (1 : ℤ) (M : ℤ)) := by
      ext x; simp only [mem_insert, mem_Icc]; omega
    have h0_not : (0 : ℤ) ∉ Icc (1 : ℤ) (M : ℤ) := by simp
    rw [hsplit1, sum_disjUnion, hsplit2, sum_insert h0_not]
    ring
  rw [hsplit, hg0, add_zero]
  have hneg_eq : (∑ d ∈ range M, g (-((d : ℤ) + 1))) = ∑ d ∈ range M, g ((d : ℤ) + 1) := by
    refine sum_congr rfl ?_
    intro d _
    exact hg_even _
  rw [hneg_eq]
  ring

private lemma neg_dpoly_mul_odd_coeff_zero (F : LaurentZ) (hF : isOddCoeff F) :
    -(Dpoly * F).coeff 0 = 2 * F.coeff 1 := by
  have h1 : -(Dpoly * F).coeff 0 =
      2 * ∑ d ∈ range 1, Dpoly.coeff ((d : ℤ) + 1) * F.coeff ((d : ℤ) + 1) := by
    refine neg_mul_coeff_zero_eq_sum Dpoly F hF 1 isOdd_dpoly ?_
    have h := dpoly_e1_pow_support 0
    simpa using h
  rw [h1]
  simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_add]
  have hc : Dpoly.coeff 1 = 1 := by
    have h := dpoly_e1_pow_coeff 0 0
    simpa [fCount] using h
  rw [hc, one_mul]

private lemma e1_pow_coeff_expansion (P : LaurentZ) (k : ℕ) (x : ℤ) :
    (P * E1poly ^ k).coeff x =
      ∑ i ∈ range (k + 1), (k.choose i : ℤ) * P.coeff (x + (k : ℤ) - 2 * (i : ℤ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ← mul_assoc, coeff_mul_e1, ih (x - 1), ih (x + 1)]
      have h1 :
          (∑ i ∈ range (k + 1), (k.choose i : ℤ) * P.coeff (x + 1 + (k : ℤ) - 2 * (i : ℤ))) =
            ∑ i ∈ range (k + 2),
              (if i ≤ k then (k.choose i : ℤ) else 0) * P.coeff (x + ((k + 1 : ℕ) : ℤ) - 2 * (i : ℤ)) := by
        rw [sum_range_succ (f := fun i => (if i ≤ k then (k.choose i : ℤ) else 0) *
          P.coeff (x + ((k + 1 : ℕ) : ℤ) - 2 * (i : ℤ)))]
        simp only [Nat.not_succ_le_self, ↓reduceIte, zero_mul, add_zero]
        refine sum_congr rfl ?_
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [if_pos hik]
        congr 2
        push_cast; omega
      have h2 :
          (∑ i ∈ range (k + 1), (k.choose i : ℤ) * P.coeff (x - 1 + (k : ℤ) - 2 * (i : ℤ))) =
            ∑ i ∈ range (k + 2),
              (if i = 0 then 0 else (k.choose (i - 1) : ℤ)) *
                P.coeff (x + ((k + 1 : ℕ) : ℤ) - 2 * (i : ℤ)) := by
        rw [sum_range_succ' (f := fun i => (if i = 0 then 0 else (k.choose (i - 1) : ℤ)) *
          P.coeff (x + ((k + 1 : ℕ) : ℤ) - 2 * (i : ℤ)))]
        simp only [↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel]
        refine sum_congr rfl ?_
        intro i _
        rw [if_neg (Nat.succ_ne_zero i)]
        congr 2
        push_cast; omega
      rw [h2, h1, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i hi
      have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
      cases i with
      | zero => simp
      | succ i =>
          by_cases him : i + 1 ≤ k
          · have hc : (((k + 1).choose (i + 1) : ℕ) : ℤ) =
                (k.choose i : ℤ) + (k.choose (i + 1) : ℤ) := by
              exact_mod_cast (by rw [Nat.choose_succ_succ, add_comm])
            simp [him, hc]
            ring
          · have heq : i = k := by omega
            subst heq
            simp

private lemma dpoly_e1_even_coeff_one (m : ℕ) :
    (Dpoly * E1poly ^ (2 * m)).coeff 1 = (catalan m : ℤ) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [mul_zero, pow_zero, mul_one, catalan_zero]
    dsimp [Dpoly, LZ, LZinv]
    rw [Finsupp.single_apply, Finsupp.single_apply]
    norm_num
  rw [e1_pow_coeff_expansion]
  have hsplit : ∀ i ∈ range (2 * m + 1),
      ((2 * m).choose i : ℤ) * Dpoly.coeff (1 + ((2 * m : ℕ) : ℤ) - 2 * (i : ℤ)) =
        (if i = m then ((2 * m).choose m : ℤ) else 0) +
          (if i = m + 1 then -((2 * m).choose (m + 1) : ℤ) else 0) := by
    intro i _
    dsimp [Dpoly, LZ, LZinv]
    rw [Finsupp.single_apply, Finsupp.single_apply]
    by_cases hm : i = m
    · subst hm
      have h1 : (1 : ℤ) + 2 * (i : ℤ) - 2 * (i : ℤ) = 1 := by omega
      have h2 : (-1 : ℤ) ≠ 1 := by omega
      rw [h1, if_pos rfl, if_neg h2, sub_zero, mul_one, if_pos rfl, if_neg (by omega : i ≠ i + 1),
        add_zero]
    · by_cases hm1 : i = m + 1
      · subst hm1
        have h1 : (1 : ℤ) + 2 * (m : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) = -1 := by push_cast; omega
        have h2 : (1 : ℤ) ≠ -1 := by omega
        rw [h1, if_neg h2, if_pos rfl, zero_sub, mul_neg_one, if_neg (by omega : m + 1 ≠ m),
          if_pos rfl, zero_add]
      · have ha : (1 : ℤ) ≠ 1 + 2 * (m : ℤ) - 2 * (i : ℤ) := by omega
        have hb : (-1 : ℤ) ≠ 1 + 2 * (m : ℤ) - 2 * (i : ℤ) := by omega
        rw [if_neg ha, if_neg hb, sub_self, mul_zero, if_neg hm, if_neg hm1, add_zero]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have hm_mem : m ∈ range (2 * m + 1) := mem_range.mpr (by omega)
  have hm1_mem : m + 1 ∈ range (2 * m + 1) := mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq' _ m, Finset.sum_ite_eq' _ (m + 1), if_pos hm_mem, if_pos hm1_mem]
  have h1 : catalan m * (m + 1) = (2 * m).choose m := by
    have h := catalan_eq_centralBinom_div m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have hd : m + 1 ∣ (2 * m).choose m := by
      have h' := Nat.succ_dvd_centralBinom m
      rwa [Nat.centralBinom_eq_two_mul_choose] at h'
    rw [h]
    exact Nat.div_mul_cancel hd
  have h2 : (m + 1) * (2 * m).choose (m + 1) = m * (2 * m).choose m := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have ha : (2 * m).choose (m + 1) * ((m + 1).factorial * (2 * m - (m + 1)).factorial) =
          (2 * m).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m)
        rwa [mul_assoc] at this
      have hb : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
        rwa [show 2 * m - m = m by omega, mul_assoc] at this
      have hpos : 0 < m.factorial * (2 * m - (m + 1)).factorial := by positivity
      have h' : (2 * m).choose (m + 1) * (m + 1) = (2 * m).choose m * m := by
        refine Nat.eq_of_mul_eq_mul_right hpos ?_
        have hfac1 : (m + 1) * m.factorial = (m + 1).factorial := Nat.factorial_succ m
        have hfac2 : m * (2 * m - (m + 1)).factorial = m.factorial := by
          rw [show 2 * m - (m + 1) = m - 1 by omega]
          exact Nat.mul_factorial_pred (by omega)
        calc
          (2 * m).choose (m + 1) * (m + 1) * (m.factorial * (2 * m - (m + 1)).factorial)
              = (2 * m).choose (m + 1) * ((m + 1) * m.factorial * (2 * m - (m + 1)).factorial) := by ring
          _ = (2 * m).choose (m + 1) * ((m + 1).factorial * (2 * m - (m + 1)).factorial) := by rw [hfac1]
          _ = (2 * m).factorial := ha
          _ = (2 * m).choose m * (m.factorial * m.factorial) := hb.symm
          _ = (2 * m).choose m * (m.factorial * (m * (2 * m - (m + 1)).factorial)) := by rw [hfac2]
          _ = (2 * m).choose m * m * (m.factorial * (2 * m - (m + 1)).factorial) := by ring
      linarith
  have hle : (2 * m).choose (m + 1) ≤ (2 * m).choose m := by
    have : (m + 1) * (2 * m).choose (m + 1) ≤ (m + 1) * (2 * m).choose m := by
      rw [h2]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos m)
  have hcat_nat : (2 * m).choose m - (2 * m).choose (m + 1) = catalan m := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) ?_
    rw [Nat.mul_sub_left_distrib, h2, show (m + 1) * (2 * m).choose m =
      m * (2 * m).choose m + (2 * m).choose m by ring, Nat.add_sub_cancel_left, ← h1, mul_comm]
  have hcast : ((2 * m).choose m : ℤ) + -((2 * m).choose (m + 1) : ℤ) =
      (((2 * m).choose m - (2 * m).choose (m + 1) : ℕ) : ℤ) := by
    omega
  rw [hcast, hcat_nat]

private lemma su2_sum_eq_moment_sum (n : ℕ) :
    (∑ d ∈ range (3 * n + 1), (fCount (3 * n) d * kCount n d : ℤ) : ℝ) = moment n := by
  have hLHS :
      2 * ∑ d ∈ range (3 * n + 1), (fCount (3 * n) d * kCount n d : ℤ) =
        -((Dpoly * E1poly ^ (3 * n)) * (Dpoly * E3poly ^ n)).coeff 0 := by
    symm
    have heq := neg_mul_coeff_zero_eq_sum (Dpoly * E1poly ^ (3 * n)) (Dpoly * E3poly ^ n)
      (isOdd_dpoly_e3_pow n) (3 * n + 1) (isOdd_dpoly_e1_pow (3 * n)) (by
        intro x hx
        have h := dpoly_e1_pow_support (3 * n) x hx
        rw [mem_Icc] at h ⊢
        push_cast at h ⊢
        omega)
    rw [heq]
    congr 1
    refine sum_congr rfl ?_
    intro d _
    rw [dpoly_e1_pow_coeff, dpoly_e3_pow_coeff]
  have hpoly :
      (Dpoly * E1poly ^ (3 * n)) * (Dpoly * E3poly ^ n) =
        ∑ j ∈ range (n + 1),
          ((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ (n - j)) •
            (Dpoly * (Dpoly * E1poly ^ (2 * (2 * n + j)))) := by
    rw [e3_eq_poly, sub_pow, mul_sum, mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow_e1 : E1poly ^ (3 * n) * (E1poly ^ (3 * j) * E1poly ^ (n - j)) =
        E1poly ^ (2 * (2 * n + j)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hsign : (-1 : LaurentZ) ^ (j + n) = ((-1 : ℤ) ^ (n - j) : LaurentZ) := by
      rw [show j + n = (n - j) + 2 * j by omega, pow_add, Even.neg_one_pow (even_two_mul j), mul_one]
      push_cast; rfl
    rw [← pow_mul, mul_pow, zsmul_eq_mul, hsign]
    calc
      (Dpoly * E1poly ^ (3 * n)) *
          (Dpoly * (((-1 : ℤ) ^ (n - j) : LaurentZ) * E1poly ^ (3 * j) *
            ((2 : LaurentZ) ^ (n - j) * E1poly ^ (n - j)) * ((n.choose j : ℕ) : LaurentZ)))
          = (((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ (n - j) : ℤ) : LaurentZ) *
              (Dpoly * (Dpoly * (E1poly ^ (3 * n) * (E1poly ^ (3 * j) * E1poly ^ (n - j))))) := by
            push_cast; ring
      _ = (((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ (n - j) : ℤ) : LaurentZ) *
            (Dpoly * (Dpoly * E1poly ^ (2 * (2 * n + j)))) := by rw [hpow_e1]
  have hcoeff_sum : ∀ s : Finset ℕ, ∀ F : ℕ → LaurentZ,
      (∑ j ∈ s, F j).coeff 0 = ∑ j ∈ s, (F j).coeff 0 := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, coeff_add_eq, ih, Finset.sum_insert ha]
  have hcoeff_smul : ∀ (c : ℤ) (P : LaurentZ), (c • P).coeff 0 = c * P.coeff 0 := by
    intro c P
    rfl
  have hRHS :
      -((Dpoly * E1poly ^ (3 * n)) * (Dpoly * E3poly ^ n)).coeff 0 =
        2 * ∑ j ∈ range (n + 1),
          (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ (n - j) * (catalan (2 * n + j) : ℤ) := by
    rw [hpoly, hcoeff_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine sum_congr rfl ?_
    intro j _
    rw [hcoeff_smul]
    have heven := neg_dpoly_mul_odd_coeff_zero (Dpoly * E1poly ^ (2 * (2 * n + j)))
      (isOdd_dpoly_e1_pow (2 * (2 * n + j)))
    rw [dpoly_e1_even_coeff_one] at heven
    have hneg : -(((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ (n - j)) *
        (Dpoly * (Dpoly * E1poly ^ (2 * (2 * n + j)))).coeff 0) =
        ((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ (n - j)) *
          (-(Dpoly * (Dpoly * E1poly ^ (2 * (2 * n + j)))).coeff 0) := by ring
    rw [hneg, heven]
    ring
  have hZ :
      (∑ d ∈ range (3 * n + 1), (fCount (3 * n) d * kCount n d : ℤ)) =
        ∑ j ∈ range (n + 1),
          (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ (n - j) * (catalan (2 * n + j) : ℤ) := by
    omega
  rw [moment_eq_alt_sum]
  exact_mod_cast hZ

/-! ## Part 4: 2-row Schensted bijection and wordCount(n) = moment(n) -/

private noncomputable def words321 (n : ℕ) : Finset (Fin (3 * n) → Fin n) :=
  Finset.univ.filter (fun u : Fin (3 * n) → Fin n =>
    (∀ a : Fin n, (Finset.univ.filter (fun i => u i = a)).card = 3) ∧
    ¬ ∃ i j k : Fin (3 * n), i < j ∧ j < k ∧ u k < u j ∧ u j < u i)

private lemma wordCount_eq_words321_card (n : ℕ) : wordCount n = (words321 n).card := by
  dsimp [wordCount, words321]
  refine Finset.card_bij (fun w _ i => (w i).rev) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    rcases hw with ⟨_, ⟨hmult, hav⟩⟩
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro a
      have heq : Finset.univ.filter (fun i => (w i).rev = a) =
          Finset.univ.filter (fun i => w i = a.rev) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; rw [← h, Fin.rev_rev]
        · intro h; rw [h, Fin.rev_rev]
      rw [heq]
      exact hmult a.rev
    · rintro ⟨i, j, k, hij, hjk, hkj, hji⟩
      apply hav
      exact ⟨i, j, k, hij, hjk, Fin.rev_lt_rev.mp hji, Fin.rev_lt_rev.mp hkj⟩
  · intro w₁ _ w₂ _ h
    funext i
    have hi : (w₁ i).rev = (w₂ i).rev := congrFun h i
    have hi' := congrArg Fin.rev hi
    simpa [Fin.rev_rev] using hi'
  · intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu with ⟨_, ⟨hmult, hav⟩⟩
    refine ⟨fun i => (u i).rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro a
      have heq : Finset.univ.filter (fun i => (u i).rev = a) =
          Finset.univ.filter (fun i => u i = a.rev) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; rw [← h, Fin.rev_rev]
        · intro h; rw [h, Fin.rev_rev]
      rw [heq]
      exact hmult a.rev
    · rintro ⟨i, j, k, hij, hjk, hij_lt, hjk_lt⟩
      apply hav
      exact ⟨i, j, k, hij, hjk, Fin.rev_lt_rev.mp hjk_lt, Fin.rev_lt_rev.mp hij_lt⟩
    · ext i
      simp [Fin.rev_rev]

private noncomputable def sytSet (m d : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun s =>
    (∀ t : ℕ, t ≤ m →
      (∑ i : Fin m, if i.1 < t ∧ s i = false then 1 else 0) ≤
        (∑ i : Fin m, if i.1 < t ∧ s i = true then 1 else 0)) ∧
    (∑ i : Fin m, if s i = true then 1 else 0) =
      (∑ i : Fin m, if s i = false then 1 else 0) + d)

private noncomputable def ssytSet (r d : ℕ) : Finset (Fin r → Fin 4) :=
  Finset.univ.filter (fun c =>
    (∀ a : Fin r,
      (∑ b : Fin r, if b ≤ a then 3 - (c b).1 else 0) ≤
        (∑ b : Fin r, if b < a then (c b).1 else 0)) ∧
    (∑ b : Fin r, (c b).1) = (∑ b : Fin r, (3 - (c b).1)) + d)

private lemma sytSet_card (m d : ℕ) : (sytSet m d).card = fCount m d := by
  induction m generalizing d with
  | zero =>
      cases d with
      | zero =>
          have h1 : sytSet 0 0 = Finset.univ := by
            ext s
            simp only [sytSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            refine ⟨fun t ht => by simp, by simp⟩
          rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
          simp [fCount]
      | succ d =>
          have h1 : sytSet 0 (d + 1) = ∅ := by
            ext s
            simp [sytSet]
          rw [h1, Finset.card_empty]
          simp [fCount]
  | succ m ih =>
      let A := (sytSet (m + 1) d).filter (fun s => s (Fin.last m) = true)
      let B := (sytSet (m + 1) d).filter (fun s => s (Fin.last m) = false)
      have hpart : (sytSet (m + 1) d).card = A.card + B.card := by
        have hB : B = (sytSet (m + 1) d).filter (fun s => ¬ (s (Fin.last m) = true)) := by
          ext s
          simp only [B, Finset.mem_filter, Bool.not_eq_true]
        rw [hB, Finset.card_filter_add_card_filter_not]
      have hsplit_s : ∀ (s : Fin (m + 1) → Bool),
          (∀ t ≤ m,
            (∑ i : Fin (m + 1), if i.1 < t ∧ s i = false then 1 else 0) =
              ∑ i : Fin m, if i.1 < t ∧ s i.castSucc = false then 1 else 0) ∧
          (∀ t ≤ m,
            (∑ i : Fin (m + 1), if i.1 < t ∧ s i = true then 1 else 0) =
              ∑ i : Fin m, if i.1 < t ∧ s i.castSucc = true then 1 else 0) ∧
          ((∑ i : Fin (m + 1), if s i = true then 1 else 0) =
            (∑ i : Fin m, if s i.castSucc = true then 1 else 0) +
              (if s (Fin.last m) = true then 1 else 0)) ∧
          ((∑ i : Fin (m + 1), if s i = false then 1 else 0) =
            (∑ i : Fin m, if s i.castSucc = false then 1 else 0) +
              (if s (Fin.last m) = false then 1 else 0)) := by
        intro s
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro t ht
          rw [Fin.sum_univ_castSucc]
          have hlast : ¬ ((Fin.last m).1 < t ∧ s (Fin.last m) = false) := by
            simp only [Fin.val_last]; omega
          rw [if_neg hlast, add_zero]
          rfl
        · intro t ht
          rw [Fin.sum_univ_castSucc]
          have hlast : ¬ ((Fin.last m).1 < t ∧ s (Fin.last m) = true) := by
            simp only [Fin.val_last]; omega
          rw [if_neg hlast, add_zero]
          rfl
        · rw [Fin.sum_univ_castSucc]
        · rw [Fin.sum_univ_castSucc]
      have hB_card : B.card = (sytSet m (d + 1)).card := by
        refine Finset.card_bij (fun s _ i => s i.castSucc) ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_filter] at hs
          rcases hs with ⟨hs_mem, hlast⟩
          rw [sytSet, Finset.mem_filter] at hs_mem ⊢
          rcases hs_mem with ⟨_, hpre, htot⟩
          obtain ⟨hF, hT, hTtot, hFtot⟩ := hsplit_s s
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro t ht
            rw [← hF t ht, ← hT t ht]
            exact hpre t (by omega)
          · rw [hTtot, hFtot, hlast] at htot
            have hft : (if false = true then (1 : ℕ) else 0) = 0 := rfl
            have hff : (if false = false then (1 : ℕ) else 0) = 1 := rfl
            rw [hft, hff, add_zero] at htot
            dsimp only
            omega
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_filter] at hs₁ hs₂
          funext i
          cases i using Fin.lastCases with
          | last => rw [hs₁.2, hs₂.2]
          | cast j => exact congrFun heq j
        · intro s' hs'
          rw [sytSet, Finset.mem_filter] at hs'
          rcases hs' with ⟨_, hpre', htot'⟩
          let s : Fin (m + 1) → Bool := Fin.snoc s' false
          have hcast : ∀ j : Fin m, s j.castSucc = s' j := fun j => by
            dsimp [s]; simp
          have hlast : s (Fin.last m) = false := by dsimp [s]; simp
          obtain ⟨hF, hT, hTtot, hFtot⟩ := hsplit_s s
          refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hlast⟩, ?_⟩
          · intro t ht
            by_cases htm : t ≤ m
            · rw [hF t htm, hT t htm]
              simp only [hcast]
              exact hpre' t htm
            · have hteq : t = m + 1 := by omega
              subst hteq
              have hlt : ∀ i : Fin (m + 1), i.1 < m + 1 := fun i => i.isLt
              simp only [hlt, true_and]
              have hft : (if false = true then (1 : ℕ) else 0) = 0 := rfl
              have hff : (if false = false then (1 : ℕ) else 0) = 1 := rfl
              rw [hTtot, hFtot, hlast, hft, hff, add_zero]
              simp_rw [hcast]
              omega
          · have hft : (if false = true then (1 : ℕ) else 0) = 0 := rfl
            have hff : (if false = false then (1 : ℕ) else 0) = 1 := rfl
            rw [hTtot, hFtot, hlast, hft, hff, add_zero]
            simp_rw [hcast]
            omega
          · funext j; exact hcast j
      cases d with
      | zero =>
          have hA_empty : A = ∅ := by
            ext s
            simp only [A, Finset.mem_filter, sytSet, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro ⟨hpre, htot⟩ hlast
            obtain ⟨hF, hT, hTtot, hFtot⟩ := hsplit_s s
            have hm := hpre m (Nat.le_succ m)
            rw [hF m le_rfl, hT m le_rfl] at hm
            have hlt_m : ∀ i : Fin m, i.1 < m := fun i => i.isLt
            simp only [hlt_m, true_and] at hm
            rw [hTtot, hFtot, hlast] at htot
            have htt : (if true = true then (1 : ℕ) else 0) = 1 := rfl
            have htf : (if true = false then (1 : ℕ) else 0) = 0 := rfl
            rw [htt, htf, add_zero] at htot
            omega
          rw [hpart, hA_empty, Finset.card_empty, zero_add, hB_card, ih 1]
          rfl
      | succ d =>
          have hA_card : A.card = (sytSet m d).card := by
            refine Finset.card_bij (fun s _ i => s i.castSucc) ?_ ?_ ?_
            · intro s hs
              rw [Finset.mem_filter] at hs
              rcases hs with ⟨hs_mem, hlast⟩
              rw [sytSet, Finset.mem_filter] at hs_mem ⊢
              rcases hs_mem with ⟨_, hpre, htot⟩
              obtain ⟨hF, hT, hTtot, hFtot⟩ := hsplit_s s
              refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · intro t ht
                rw [← hF t ht, ← hT t ht]
                exact hpre t (by omega)
              · rw [hTtot, hFtot, hlast] at htot
                have htt : (if true = true then (1 : ℕ) else 0) = 1 := rfl
                have htf : (if true = false then (1 : ℕ) else 0) = 0 := rfl
                rw [htt, htf, add_zero] at htot
                dsimp only
                omega
            · intro s₁ hs₁ s₂ hs₂ heq
              rw [Finset.mem_filter] at hs₁ hs₂
              funext i
              cases i using Fin.lastCases with
              | last => rw [hs₁.2, hs₂.2]
              | cast j => exact congrFun heq j
            · intro s' hs'
              rw [sytSet, Finset.mem_filter] at hs'
              rcases hs' with ⟨_, hpre', htot'⟩
              let s : Fin (m + 1) → Bool := Fin.snoc s' true
              have hcast : ∀ j : Fin m, s j.castSucc = s' j := fun j => by
                dsimp [s]; simp
              have hlast : s (Fin.last m) = true := by dsimp [s]; simp
              obtain ⟨hF, hT, hTtot, hFtot⟩ := hsplit_s s
              refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hlast⟩, ?_⟩
              · intro t ht
                by_cases htm : t ≤ m
                · rw [hF t htm, hT t htm]
                  simp only [hcast]
                  exact hpre' t htm
                · have hteq : t = m + 1 := by omega
                  subst hteq
                  have hlt : ∀ i : Fin (m + 1), i.1 < m + 1 := fun i => i.isLt
                  simp only [hlt, true_and]
                  have htt : (if true = true then (1 : ℕ) else 0) = 1 := rfl
                  have htf : (if true = false then (1 : ℕ) else 0) = 0 := rfl
                  rw [hTtot, hFtot, hlast, htt, htf, add_zero]
                  simp_rw [hcast]
                  omega
              · have htt : (if true = true then (1 : ℕ) else 0) = 1 := rfl
                have htf : (if true = false then (1 : ℕ) else 0) = 0 := rfl
                rw [hTtot, hFtot, hlast, htt, htf, add_zero]
                simp_rw [hcast]
                omega
              · funext j; exact hcast j
          rw [hpart, hA_card, hB_card, ih d, ih (d + 2)]
          rfl

private lemma ssytSet_card (r d : ℕ) : (ssytSet r d).card = kCount r d := by
  induction r generalizing d with
  | zero =>
      cases d with
      | zero =>
          have h1 : ssytSet 0 0 = Finset.univ := by
            ext c
            simp only [ssytSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact ⟨fun a => Fin.elim0 a, by simp⟩
          rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
          simp [kCount]
      | succ d =>
          have h1 : ssytSet 0 (d + 1) = ∅ := by
            ext c
            simp [ssytSet]
          rw [h1, Finset.card_empty]
          simp [kCount]
  | succ r ih =>
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := ssytSet (r + 1) d) (t := (Finset.univ : Finset (Fin 4)))
        (f := fun c => c (Fin.last r)) (fun _ _ => Finset.mem_univ _)
      rw [hfib, Fin.sum_univ_four]
      have hsplit_c : ∀ (c : Fin (r + 1) → Fin 4),
          (∀ a : Fin r,
            (∑ b : Fin (r + 1), if b ≤ a.castSucc then 3 - (c b).1 else 0) =
              (∑ b : Fin r, if b ≤ a then 3 - (c b.castSucc).1 else 0)) ∧
          (∀ a : Fin r,
            (∑ b : Fin (r + 1), if b < a.castSucc then (c b).1 else 0) =
              (∑ b : Fin r, if b < a then (c b.castSucc).1 else 0)) ∧
          ((∑ b : Fin (r + 1), if b ≤ Fin.last r then 3 - (c b).1 else 0) =
            (∑ b : Fin r, (3 - (c b.castSucc).1)) + (3 - (c (Fin.last r)).1)) ∧
          ((∑ b : Fin (r + 1), if b < Fin.last r then (c b).1 else 0) =
            ∑ b : Fin r, (c b.castSucc).1) ∧
          ((∑ b : Fin (r + 1), (c b).1) = (∑ b : Fin r, (c b.castSucc).1) + (c (Fin.last r)).1) ∧
          ((∑ b : Fin (r + 1), (3 - (c b).1)) =
            (∑ b : Fin r, (3 - (c b.castSucc).1)) + (3 - (c (Fin.last r)).1)) := by
        intro c
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro a
          rw [Fin.sum_univ_castSucc]
          have hnot : ¬ (Fin.last r ≤ a.castSucc) := not_le.mpr (Fin.castSucc_lt_last a)
          rw [if_neg hnot, add_zero]
          refine Finset.sum_congr rfl ?_
          intro b _
          simp [Fin.castSucc_le_castSucc_iff]
        · intro a
          rw [Fin.sum_univ_castSucc]
          have hnot : ¬ (Fin.last r < a.castSucc) := not_lt.mpr (Fin.le_last a.castSucc)
          rw [if_neg hnot, add_zero]
          refine Finset.sum_congr rfl ?_
          intro b _
          simp [Fin.castSucc_lt_castSucc_iff]
        · rw [Fin.sum_univ_castSucc]
          have hle : Fin.last r ≤ Fin.last r := le_rfl
          rw [if_pos hle]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro b _
          rw [if_pos (Fin.le_last b.castSucc)]
        · rw [Fin.sum_univ_castSucc]
          have hnot : ¬ (Fin.last r < Fin.last r) := lt_irrefl _
          rw [if_neg hnot, add_zero]
          refine Finset.sum_congr rfl ?_
          intro b _
          rw [if_pos (Fin.castSucc_lt_last b)]
        · rw [Fin.sum_univ_castSucc]
        · rw [Fin.sum_univ_castSucc]
      have hslice_eq : ∀ k : Fin 4, ∀ d' : ℕ,
          3 - k.1 ≤ d' → d' + 2 * k.1 = d + 3 →
          ((ssytSet (r + 1) d).filter (fun c => c (Fin.last r) = k)).card = (ssytSet r d').card := by
        intro k d' hcond hdiff
        refine Finset.card_bij (fun c _ b => c b.castSucc) ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter] at hc
          rcases hc with ⟨hc_mem, hlast⟩
          rw [ssytSet, Finset.mem_filter] at hc_mem ⊢
          rcases hc_mem with ⟨_, hpre, htot⟩
          obtain ⟨h1, h2, _, _, h5, h6⟩ := hsplit_c c
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro a
            rw [← h1 a, ← h2 a]
            exact hpre a.castSucc
          · rw [h5, h6, hlast] at htot
            have hk4 : k.1 ≤ 3 := Nat.lt_succ_iff.mp k.isLt
            dsimp only
            omega
        · intro c₁ hc₁ c₂ hc₂ heq
          rw [Finset.mem_filter] at hc₁ hc₂
          funext b
          cases b using Fin.lastCases with
          | last => rw [hc₁.2, hc₂.2]
          | cast j => exact congrFun heq j
        · intro c' hc'
          rw [ssytSet, Finset.mem_filter] at hc'
          rcases hc' with ⟨_, hpre', htot'⟩
          let c : Fin (r + 1) → Fin 4 := Fin.snoc c' k
          have hcast : ∀ b : Fin r, c b.castSucc = c' b := fun b => by
            dsimp [c]; simp
          have hlast : c (Fin.last r) = k := by dsimp [c]; simp
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsplit_c c
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hlast⟩, ?_⟩
          · intro a
            cases a using Fin.lastCases with
            | last =>
                rw [h3, h4, hlast]
                simp only [hcast]
                omega
            | cast b =>
                rw [h1 b, h2 b]
                simp only [hcast]
                exact hpre' b
          · rw [h5, h6, hlast]
            simp only [hcast]
            have hk4 : k.1 ≤ 3 := Nat.lt_succ_iff.mp k.isLt
            omega
          · funext b; exact hcast b
      have hslice_empty : ∀ k : Fin 4,
          (∀ d' : ℕ, ¬ (3 - k.1 ≤ d' ∧ d' + 2 * k.1 = d + 3)) →
          ((ssytSet (r + 1) d).filter (fun c => c (Fin.last r) = k)).card = 0 := by
        intro k hno
        have hem : (ssytSet (r + 1) d).filter (fun c => c (Fin.last r) = k) = ∅ := by
          ext c
          simp only [Finset.mem_filter, ssytSet, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro ⟨hpre, htot⟩ hlast
          obtain ⟨_, _, h3, h4, h5, h6⟩ := hsplit_c c
          have hlast_pre := hpre (Fin.last r)
          rw [h3, h4, hlast] at hlast_pre
          rw [h5, h6, hlast] at htot
          have hk4 : k.1 ≤ 3 := Nat.lt_succ_iff.mp k.isLt
          exact hno ((∑ b : Fin r, (c b.castSucc).1) - (∑ b : Fin r, (3 - (c b.castSucc).1)))
            ⟨by omega, by omega⟩
        rw [hem, Finset.card_empty]
      rcases d with _ | _ | _ | d₀
      · rw [hslice_eq 0 3 (by omega) (by omega),
          hslice_empty 1 (by rintro d' ⟨h1, h2⟩; omega),
          hslice_empty 2 (by rintro d' ⟨h1, h2⟩; omega),
          hslice_empty 3 (by rintro d' ⟨h1, h2⟩; omega), ih 3]
        simp [kCount]
      · rw [hslice_eq 0 4 (by omega) (by omega),
          hslice_eq 1 2 (by omega) (by omega),
          hslice_empty 2 (by rintro d' ⟨h1, h2⟩; omega),
          hslice_empty 3 (by rintro d' ⟨h1, h2⟩; omega), ih 4, ih 2]
        simp [kCount]; ring
      · rw [hslice_eq 0 5 (by omega) (by omega),
          hslice_eq 1 3 (by omega) (by omega),
          hslice_eq 2 1 (by omega) (by omega),
          hslice_empty 3 (by rintro d' ⟨h1, h2⟩; omega), ih 5, ih 3, ih 1]
        simp [kCount]; ring
      · rw [hslice_eq 0 (d₀ + 6) (by omega) (by omega),
          hslice_eq 1 (d₀ + 4) (by omega) (by omega),
          hslice_eq 2 (d₀ + 2) (by omega) (by omega),
          hslice_eq 3 d₀ (by omega) (by omega),
          ih (d₀ + 6), ih (d₀ + 4), ih (d₀ + 2), ih d₀]
        simp [kCount]; ring

/-! ### 2-row Schensted insertion and extraction on List ℕ -/

private def bumpRow1 : List ℕ → ℕ → List ℕ × Option ℕ
  | [], x => ([x], none)
  | y :: ys, x =>
      if x < y then (x :: ys, some y)
      else
        let res := bumpRow1 ys x
        (y :: res.1, res.2)

private def unbumpRow1 : List ℕ → ℕ → List ℕ × ℕ
  | [], y => ([], y)
  | a :: as, y =>
      if ∃ b ∈ as, b < y then
        let res := unbumpRow1 as y
        (a :: res.1, res.2)
      else
        (y :: as, a)

private lemma bumpRow1_none_iff (r1 : List ℕ) (x : ℕ) :
    (bumpRow1 r1 x).2 = none ↔ ∀ y ∈ r1, y ≤ x := by
  induction r1 with
  | nil => simp [bumpRow1]
  | cons y ys ih =>
      simp only [bumpRow1, List.mem_cons, forall_eq_or_imp]
      split_ifs with hxy
      · constructor
        · intro h; simp at h
        · intro ⟨hyx, _⟩; omega
      · exact ⟨fun h => ⟨by omega, ih.mp h⟩, fun ⟨_, hys⟩ => ih.mpr hys⟩

private lemma bumpRow1_none_fst (r1 : List ℕ) (x : ℕ) (h : (bumpRow1 r1 x).2 = none) :
    (bumpRow1 r1 x).1 = r1 ++ [x] := by
  induction r1 with
  | nil => simp [bumpRow1]
  | cons y ys ih =>
      have hall := (bumpRow1_none_iff (y :: ys) x).mp h
      have hy : y ≤ x := hall y List.mem_cons_self
      have hys : (bumpRow1 ys x).2 = none :=
        (bumpRow1_none_iff ys x).mpr (fun z hz => hall z (List.mem_cons_of_mem _ hz))
      simp [bumpRow1, not_lt.mpr hy, ih hys]

private lemma bumpRow1_some_len (r1 : List ℕ) (x y : ℕ) (h : (bumpRow1 r1 x).2 = some y) :
    (bumpRow1 r1 x).1.length = r1.length ∧ x < y ∧ y ∈ r1 := by
  induction r1 with
  | nil => simp [bumpRow1] at h
  | cons a as ih =>
      simp only [bumpRow1] at h ⊢
      split_ifs at h ⊢ with hxa
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, hxa, List.mem_cons_self⟩
      · obtain ⟨hlen, hxy, hym⟩ := ih h
        exact ⟨by simp [hlen], hxy, List.mem_cons_of_mem _ hym⟩

private lemma bumpRow1_perm (r1 : List ℕ) (x y : ℕ) (h : (bumpRow1 r1 x).2 = some y) :
    (y :: (bumpRow1 r1 x).1).Perm (x :: r1) := by
  induction r1 with
  | nil => simp [bumpRow1] at h
  | cons a as ih =>
      simp only [bumpRow1] at h ⊢
      split_ifs at h ⊢ with hxa
      · simp only [Option.some.injEq] at h
        subst h
        exact List.Perm.swap x a as
      · have ih' := ih h
        exact (List.Perm.swap a y _).trans ((ih'.cons a).trans (List.Perm.swap x a as))

private lemma bumpRow1_pairwise (r1 : List ℕ) (x : ℕ) (hp : r1.Pairwise (· ≤ ·)) :
    (bumpRow1 r1 x).1.Pairwise (· ≤ ·) := by
  induction r1 with
  | nil => simp [bumpRow1]
  | cons a as ih =>
      rw [List.pairwise_cons] at hp
      simp only [bumpRow1]
      split_ifs with hxa
      · rw [List.pairwise_cons]
        exact ⟨fun z hz => le_of_lt (lt_of_lt_of_le hxa (hp.1 z hz)), hp.2⟩
      · have ih' := ih hp.2
        rw [List.pairwise_cons]
        refine ⟨?_, ih'⟩
        intro z hz
        cases hb : (bumpRow1 as x).2 with
        | none =>
            rw [bumpRow1_none_fst as x hb] at hz
            rw [List.mem_append, List.mem_singleton] at hz
            rcases hz with hzas | rfl
            · exact hp.1 z hzas
            · omega
        | some y =>
            have hp_perm := bumpRow1_perm as x y hb
            have hmem : z ∈ x :: as := hp_perm.mem_iff.mp (List.mem_cons_of_mem _ hz)
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hzas
            · omega
            · exact hp.1 z hzas

private lemma bumpRow1_mem_or (r1 : List ℕ) (x z : ℕ) (hz : z ∈ (bumpRow1 r1 x).1) :
    z = x ∨ z ∈ r1 := by
  cases hb : (bumpRow1 r1 x).2 with
  | none =>
      rw [bumpRow1_none_fst r1 x hb, List.mem_append, List.mem_singleton] at hz
      tauto
  | some y =>
      have hp := bumpRow1_perm r1 x y hb
      have hm : z ∈ x :: r1 := hp.mem_iff.mp (List.mem_cons_of_mem _ hz)
      rwa [List.mem_cons] at hm

private lemma bumpRow1_some_mem_or (r1 : List ℕ) (x y z : ℕ)
    (hy : (bumpRow1 r1 x).2 = some y) (hz : z ∈ r1) (hzy : z < y) :
    z ∈ (bumpRow1 r1 x).1 := by
  induction r1 with
  | nil => simp at hz
  | cons a as ih =>
      simp only [bumpRow1] at hy ⊢
      split_ifs at hy ⊢ with hxa
      · simp only [Option.some.injEq] at hy
        subst hy
        rw [List.mem_cons] at hz
        rcases hz with rfl | hzas
        · exact absurd hzy (lt_irrefl _)
        · exact List.mem_cons_of_mem _ hzas
      · rw [List.mem_cons] at hz
        rcases hz with rfl | hzas
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hy hzas)

private lemma bumpRow1_prefix_eq (r1 : List ℕ) (x y m : ℕ) (hp : r1.Pairwise (· ≤ ·))
    (hm : m ≤ r1.length) (hy : (bumpRow1 r1 x).2 = some y)
    (hpref : ∀ (k : ℕ) (hk : k < m), r1[k]'(lt_of_lt_of_le hk hm) < y) :
    (∀ (k : ℕ) (hk : k < m),
      (bumpRow1 r1 x).1[k]'(by rw [(bumpRow1_some_len r1 x y hy).1]; exact lt_of_lt_of_le hk hm) =
        r1[k]'(lt_of_lt_of_le hk hm)) ∧
    (∀ (hm_lt : m < r1.length),
      (bumpRow1 r1 x).1[m]'(by rw [(bumpRow1_some_len r1 x y hy).1]; exact hm_lt) < y) := by
  induction m generalizing r1 with
  | zero =>
      refine ⟨fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
      intro hm_lt
      cases r1 with
      | nil => simp at hm_lt
      | cons a as =>
          simp only [bumpRow1] at hy ⊢
          split_ifs at hy ⊢ with hxa
          · simp only [Option.some.injEq] at hy
            subst hy
            simpa using hxa
          · obtain ⟨_, hxy, _⟩ := bumpRow1_some_len as x y hy
            simp only [List.getElem_cons_zero]
            omega
  | succ m ih =>
      cases r1 with
      | nil => simp at hm
      | cons a as =>
          rw [List.pairwise_cons] at hp
          have ha_lt : a < y := hpref 0 (Nat.succ_pos m)
          have hnot_lt : ¬ (x < a) := by
            intro hxa
            simp [bumpRow1, hxa] at hy
            subst hy
            exact lt_irrefl a ha_lt
          simp only [bumpRow1, hnot_lt, ↓reduceIte] at hy ⊢
          have ih' := ih as hp.2 (Nat.le_of_succ_le_succ hm) hy (fun k hk =>
            hpref (k + 1) (Nat.succ_lt_succ hk))
          refine ⟨?_, ?_⟩
          · intro k hk
            cases k with
            | zero => rfl
            | succ k => exact ih'.1 k (Nat.lt_of_succ_lt_succ hk)
          · intro hm_lt
            exact ih'.2 (Nat.lt_of_succ_lt_succ hm_lt)

private lemma unbumpRow1_spec (r1 : List ℕ) (y : ℕ) (hp : r1.Pairwise (· ≤ ·))
    (hex : ∃ a ∈ r1, a < y) :
    (unbumpRow1 r1 y).1.length = r1.length ∧
    (unbumpRow1 r1 y).2 < y ∧
    ((unbumpRow1 r1 y).2 :: (unbumpRow1 r1 y).1).Perm (y :: r1) ∧
    (unbumpRow1 r1 y).1.Pairwise (· ≤ ·) := by
  induction r1 with
  | nil => rcases hex with ⟨_, hmem, _⟩; simp at hmem
  | cons a as ih =>
      rw [List.pairwise_cons] at hp
      simp only [unbumpRow1]
      split_ifs with htail
      · obtain ⟨hlen, hxy, hperm, hpair⟩ := ih hp.2 htail
        dsimp only
        refine ⟨by simp [hlen], hxy, ?_, ?_⟩
        · exact (List.Perm.swap a _ _).trans ((hperm.cons a).trans (List.Perm.swap y a as))
        · rw [List.pairwise_cons]
          refine ⟨?_, hpair⟩
          intro z hz
          have hm : z ∈ y :: as := hperm.mem_iff.mp (List.mem_cons_of_mem _ hz)
          rw [List.mem_cons] at hm
          rcases hm with rfl | hzas
          · rcases htail with ⟨b, hb, hby⟩
            exact le_of_lt (lt_of_le_of_lt (hp.1 b hb) hby)
          · exact hp.1 z hzas
      · have hay : a < y := by
          rcases hex with ⟨b, hb, hby⟩
          rw [List.mem_cons] at hb
          rcases hb with rfl | hbas
          · exact hby
          · exact absurd ⟨b, hbas, hby⟩ htail
        dsimp only
        refine ⟨rfl, hay, (List.Perm.swap a y as).symm, ?_⟩
        rw [List.pairwise_cons]
        refine ⟨?_, hp.2⟩
        intro b hb
        by_contra hlt
        exact htail ⟨b, hb, not_le.mp hlt⟩

private lemma bumpRow1_mem_x (r1 : List ℕ) (x : ℕ) : x ∈ (bumpRow1 r1 x).1 := by
  induction r1 with
  | nil => simp [bumpRow1]
  | cons a as ih =>
      simp only [bumpRow1]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ih

private lemma unbumpRow1_len (r1 : List ℕ) (y : ℕ) (hex : ∃ a ∈ r1, a < y) :
    (unbumpRow1 r1 y).1.length = r1.length := by
  induction r1 with
  | nil => rcases hex with ⟨_, hm, _⟩; simp at hm
  | cons a as ih =>
      simp only [unbumpRow1]
      split_ifs with ht
      · simp [ih ht]
      · rfl

private lemma unbumpRow1_prefix_eq (r1 : List ℕ) (y m : ℕ)
    (hm : m < r1.length) (hmy : r1[m] < y) :
    ∀ (k : ℕ) (hk : k < m),
      (unbumpRow1 r1 y).1[k]'(by
        have hlen := unbumpRow1_len r1 y ⟨r1[m], List.getElem_mem hm, hmy⟩
        exact hlen ▸ lt_trans hk hm) = r1[k]'(lt_trans hk hm) := by
  induction m generalizing r1 with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
      cases r1 with
      | nil => simp at hm
      | cons a as =>
          have hmas : m < as.length := Nat.lt_of_succ_lt_succ hm
          have htail : ∃ b ∈ as, b < y := ⟨as[m], List.getElem_mem hmas, by simpa using hmy⟩
          simp only [unbumpRow1, htail, ↓reduceIte]
          intro k hk
          cases k with
          | zero => rfl
          | succ k =>
              exact ih as hmas (by simpa using hmy) k (Nat.lt_of_succ_lt_succ hk)

private lemma unbump_bump (r1 : List ℕ) (x y : ℕ) (hp : r1.Pairwise (· ≤ ·))
    (hy : (bumpRow1 r1 x).2 = some y) :
    unbumpRow1 (bumpRow1 r1 x).1 y = (r1, x) := by
  induction r1 with
  | nil => simp [bumpRow1] at hy
  | cons a as ih =>
      rw [List.pairwise_cons] at hp
      simp only [bumpRow1] at hy ⊢
      split_ifs at hy ⊢ with hxa
      · simp only [Option.some.injEq] at hy
        subst hy
        simp only [unbumpRow1]
        have hno : ¬ ∃ b ∈ as, b < a := by
          rintro ⟨b, hb, hba⟩
          exact absurd (hp.1 b hb) (not_le.mpr hba)
        simp [hno]
      · have ih' := ih hp.2 hy
        obtain ⟨_, hxy, _⟩ := bumpRow1_some_len as x y hy
        simp only [unbumpRow1]
        have hyes : ∃ b ∈ (bumpRow1 as x).1, b < y :=
          ⟨x, bumpRow1_mem_x as x, hxy⟩
        rw [if_pos hyes]
        simp [ih']

private lemma bump_unbump (r1 : List ℕ) (y : ℕ) (hp : r1.Pairwise (· ≤ ·))
    (hex : ∃ a ∈ r1, a < y) :
    bumpRow1 (unbumpRow1 r1 y).1 (unbumpRow1 r1 y).2 = (r1, some y) := by
  induction r1 with
  | nil => rcases hex with ⟨_, hm, _⟩; simp at hm
  | cons a as ih =>
      rw [List.pairwise_cons] at hp
      simp only [unbumpRow1]
      split_ifs with htail
      · have ih' := ih hp.2 htail
        obtain ⟨_, hxy, hperm, _⟩ := unbumpRow1_spec as y hp.2 htail
        have hax : a ≤ (unbumpRow1 as y).2 := by
          rcases htail with ⟨b, hb, hby⟩
          by_cases hmem : (unbumpRow1 as y).2 ∈ as
          · exact hp.1 _ hmem
          · have hperm2 : (unbumpRow1 as y).2 ∈ y :: as :=
              hperm.mem_iff.mp List.mem_cons_self
            rw [List.mem_cons] at hperm2
            rcases hperm2 with heqy | hmem'
            · omega
            · exact hp.1 _ hmem'
        simp only [bumpRow1, not_lt.mpr hax, ↓reduceIte]
        rw [ih']
      · have hay : a < y := by
          rcases hex with ⟨b, hb, hby⟩
          rw [List.mem_cons] at hb
          rcases hb with rfl | hbas
          · exact hby
          · exact absurd ⟨b, hbas, hby⟩ htail
        simp [bumpRow1, hay]

private def stepIns (st : (List ℕ × List ℕ) × (List ℕ × List ℕ)) (t x : ℕ) :
    (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  let res := bumpRow1 st.1.1 x
  match res.2 with
  | none => ((res.1, st.1.2), (st.2.1 ++ [t], st.2.2))
  | some y => ((res.1, st.1.2 ++ [y]), (st.2.1, st.2.2 ++ [t]))

private def stepPop (st : (List ℕ × List ℕ) × (List ℕ × List ℕ)) (t : ℕ) :
    ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ :=
  if st.2.2.getLast? = some t then
    let y := st.1.2.getLast!
    let res := unbumpRow1 st.1.1 y
    (((res.1, st.1.2.dropLast), (st.2.1, st.2.2.dropLast)), res.2)
  else
    let x := st.1.1.getLast!
    (((st.1.1.dropLast, st.1.2), (st.2.1.dropLast, st.2.2)), x)

private def schenstedPrefix (u : ℕ → ℕ) : ℕ → (List ℕ × List ℕ) × (List ℕ × List ℕ)
  | 0 => (([], []), ([], []))
  | t + 1 => stepIns (schenstedPrefix u t) t (u t)

private def unschensted : ℕ → (List ℕ × List ℕ) × (List ℕ × List ℕ) → (ℕ → ℕ)
  | 0, _ => fun _ => 0
  | t + 1, st =>
      let res := stepPop st t
      Function.update (unschensted t res.1) t res.2

private def isTab (t : ℕ) (st : (List ℕ × List ℕ) × (List ℕ × List ℕ)) : Prop :=
  st.1.1.Pairwise (· ≤ ·) ∧
  st.1.2.Pairwise (· ≤ ·) ∧
  st.1.2.length ≤ st.1.1.length ∧
  (∀ (j : ℕ) (h1 : j < st.1.1.length) (h2 : j < st.1.2.length), st.1.1[j] < st.1.2[j]) ∧
  st.2.1.Pairwise (· < ·) ∧
  st.2.2.Pairwise (· < ·) ∧
  st.2.1.length = st.1.1.length ∧
  st.2.2.length = st.1.2.length ∧
  (∀ (j : ℕ) (h1 : j < st.2.1.length) (h2 : j < st.2.2.length), st.2.1[j] < st.2.2[j]) ∧
  (st.2.1 ++ st.2.2).Perm (List.range t)

private def isWord321Inv (u : ℕ → ℕ) (t : ℕ) (st : (List ℕ × List ℕ) × (List ℕ × List ℕ)) : Prop :=
  isTab t st ∧
  (st.1.1 ++ st.1.2).Perm ((List.range t).map u) ∧
  (∀ z ∈ st.1.2, ∀ y ∈ st.1.1, y < z → ∃ a b : ℕ, a < b ∧ b < t ∧ u a = z ∧ y ≤ u b ∧ u b < z)

private lemma list_pairwise_append_last {l : List ℕ} {x : ℕ} (hp : l.Pairwise (· ≤ ·))
    (hx : ∀ a ∈ l, a ≤ x) : (l ++ [x]).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton] at hb
  subst hb
  exact hx a ha

private lemma list_pairwise_lt_append_last {l : List ℕ} {x : ℕ} (hp : l.Pairwise (· < ·))
    (hx : ∀ a ∈ l, a < x) : (l ++ [x]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton] at hb
  subst hb
  exact hx a ha

private lemma list_last_mem {l : List ℕ} (hle : 0 < l.length) :
    l[l.length - 1] ∈ l := List.getElem_mem _

private lemma bumpRow1_mem_lt_imp_le (r1 : List ℕ) (x y w : ℕ) (hp : r1.Pairwise (· ≤ ·))
    (hy : (bumpRow1 r1 x).2 = some y) (hw : w ∈ (bumpRow1 r1 x).1) (hxw : x < w) : y ≤ w := by
  induction r1 with
  | nil => simp [bumpRow1] at hy
  | cons a as ih =>
      rw [List.pairwise_cons] at hp
      simp only [bumpRow1] at hy hw
      split_ifs at hy hw with hxa
      · simp only [Option.some.injEq] at hy
        subst hy
        rw [List.mem_cons] at hw
        rcases hw with rfl | hwas
        · exact absurd hxw (lt_irrefl _)
        · exact hp.1 w hwas
      · rw [List.mem_cons] at hw
        rcases hw with rfl | hwas
        · omega
        · exact ih hp.2 hy hwas

private lemma schensted_step (u : ℕ → ℕ) (t : ℕ) (st : (List ℕ × List ℕ) × (List ℕ × List ℕ))
    (hinv : isWord321Inv u t st)
    (hno321 : ¬ ∃ a b : ℕ, a < b ∧ b < t ∧ u t < u b ∧ u b < u a) :
    isWord321Inv u (t + 1) (stepIns st t (u t)) := by
  rcases hinv with ⟨⟨hr1, hr2, hrlen, hrcol, hq1, hq2, hq1len, hq2len, hqcol, hqperm⟩, hperm, hwitness⟩
  have hmem_u : ∀ w ∈ st.1.1 ++ st.1.2, ∃ a < t, u a = w := by
    intro w hw
    have hw' := hperm.mem_iff.mp hw
    rw [List.mem_map] at hw'
    rcases hw' with ⟨a, ha, rfl⟩
    exact ⟨a, List.mem_range.mp ha, rfl⟩
  have hq_lt : ∀ m ∈ st.2.1 ++ st.2.2, m < t := by
    intro m hm
    exact List.mem_range.mp (hqperm.mem_iff.mp hm)
  cases hb : (bumpRow1 st.1.1 (u t)).2 with
  | none =>
      have hfst := bumpRow1_none_fst st.1.1 (u t) hb
      have hall := (bumpRow1_none_iff st.1.1 (u t)).mp hb
      have hstep : stepIns st t (u t) = ((st.1.1 ++ [u t], st.1.2), (st.2.1 ++ [t], st.2.2)) := by
        simp [stepIns, hb, hfst]
      rw [hstep]
      refine ⟨⟨list_pairwise_append_last hr1 hall, hr2, by simp; omega, ?_,
        list_pairwise_lt_append_last hq1 (fun m hm => hq_lt m (List.mem_append_left _ hm)), hq2,
        by simp [hq1len], hq2len, ?_, ?_⟩, ?_, ?_⟩
      · intro j h1 h2
        dsimp only at h1 h2 ⊢
        rw [List.getElem_append_left (by omega)]
        exact hrcol j (by omega) h2
      · intro j h1 h2
        dsimp only at h1 h2 ⊢
        rw [List.getElem_append_left (by omega)]
        exact hqcol j (by omega) h2
      · rw [List.range_succ, List.append_assoc]
        exact (List.Perm.append_left st.2.1 (List.perm_append_comm (l₁ := [t]) (l₂ := st.2.2))).trans
          (by simpa [List.append_assoc] using hqperm.append_right [t])
      · rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
        exact (List.Perm.append_left st.1.1 (List.perm_append_comm (l₁ := [u t]) (l₂ := st.1.2))).trans
          (by simpa [List.append_assoc] using hperm.append_right [u t])
      · intro z hz y hy hyz
        rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy1 | rfl
        · obtain ⟨a, b, hab, hbt, hua, hyb, hbz⟩ := hwitness z hz y hy1 hyz
          exact ⟨a, b, hab, Nat.lt_succ_of_lt hbt, hua, hyb, hbz⟩
        · obtain ⟨a, hat, hua⟩ := hmem_u z (List.mem_append_right _ hz)
          exact ⟨a, t, hat, Nat.lt_succ_self t, hua, le_rfl, hyz⟩
  | some y =>
      obtain ⟨hlen1, hxy, hym⟩ := bumpRow1_some_len st.1.1 (u t) y hb
      have hstep : stepIns st t (u t) =
          (((bumpRow1 st.1.1 (u t)).1, st.1.2 ++ [y]), (st.2.1, st.2.2 ++ [t])) := by
        simp [stepIns, hb]
      rw [hstep]
      have hy_ge_z : ∀ z ∈ st.1.2, z ≤ y := by
        intro z hz
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨a, b, hab, hbt, hua, hyb, hbz⟩ := hwitness z hz y hym hlt
        exact hno321 ⟨a, b, hab, hbt, lt_of_lt_of_le hxy hyb, hua ▸ hbz⟩
      have hr2_lt : st.1.2.length < st.1.1.length := by
        by_contra hge
        have heq : st.1.2.length = st.1.1.length := Nat.le_antisymm hrlen (not_lt.mp hge)
        have hlen_pos : 0 < st.1.1.length := List.length_pos_of_mem hym
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen_pos)
        have h1k : k < st.1.1.length := by omega
        have h2k : k < st.1.2.length := by omega
        have hz : st.1.2[k] ∈ st.1.2 := List.getElem_mem h2k
        have hlast : st.1.1[k] < st.1.2[k] := hrcol k h1k h2k
        have hy_le : y ≤ st.1.1[k] := by
          rw [List.pairwise_iff_getElem] at hr1
          obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hym
          subst hval
          by_cases hidxk : idx = k
          · subst hidxk; exact le_rfl
          · exact hr1 idx k hidx h1k (by omega)
        have h1 := hy_ge_z _ hz
        omega
      have hpref : ∀ (j : ℕ) (hj : j < st.1.2.length),
          st.1.1[j]'(lt_trans hj hr2_lt) < y := by
        intro j hj
        have hz : st.1.2[j] ∈ st.1.2 := List.getElem_mem hj
        have hc := hrcol j (lt_trans hj hr2_lt) hj
        exact lt_of_lt_of_le hc (hy_ge_z _ hz)
      have hpref_res := bumpRow1_prefix_eq st.1.1 (u t) y st.1.2.length hr1 (le_of_lt hr2_lt) hb hpref
      refine ⟨⟨bumpRow1_pairwise st.1.1 (u t) hr1, list_pairwise_append_last hr2 hy_ge_z,
        by simp [hlen1]; omega, ?_, hq1,
        list_pairwise_lt_append_last hq2 (fun m hm => hq_lt m (List.mem_append_right _ hm)),
        by simp [hq1len, hlen1], by simp [hq2len], ?_, ?_⟩, ?_, ?_⟩
      · intro j h1 h2
        dsimp only at h1 h2 ⊢
        simp only [List.length_append, List.length_singleton] at h2
        by_cases hj : j < st.1.2.length
        · rw [List.getElem_append_left hj, hpref_res.1 j hj]
          exact hrcol j (lt_trans hj hr2_lt) hj
        · have hjeq : j = st.1.2.length := by omega
          subst hjeq
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          exact hpref_res.2 hr2_lt
      · intro j h1 h2
        dsimp only at h1 h2 ⊢
        simp only [List.length_append, List.length_singleton] at h2
        by_cases hj : j < st.2.2.length
        · rw [List.getElem_append_left hj]
          exact hqcol j h1 hj
        · have hjeq : j = st.2.2.length := by omega
          subst hjeq
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          exact hq_lt _ (List.mem_append_left _ (List.getElem_mem h1))
      · rw [List.range_succ, ← List.append_assoc]
        exact hqperm.append_right _
      · rw [List.range_succ, List.map_append, List.map_singleton]
        have hp := bumpRow1_perm st.1.1 (u t) y hb
        have hstep1 : ((bumpRow1 st.1.1 (u t)).1 ++ (st.1.2 ++ [y])).Perm
            ((y :: (bumpRow1 st.1.1 (u t)).1) ++ st.1.2) := by
          rw [← List.append_assoc]
          exact List.perm_append_comm (l₁ := (bumpRow1 st.1.1 (u t)).1 ++ st.1.2) (l₂ := [y])
        have hstep2 : ((u t :: st.1.1) ++ st.1.2).Perm ((st.1.1 ++ st.1.2) ++ [u t]) :=
          List.perm_append_comm (l₁ := [u t]) (l₂ := st.1.1 ++ st.1.2)
        exact hstep1.trans ((hp.append_right st.1.2).trans (hstep2.trans (hperm.append_right [u t])))
      · intro z hz w hw hwz
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz2 | rfl
        · rcases bumpRow1_mem_or st.1.1 (u t) w hw with rfl | hw1
          · obtain ⟨a, hat, hua⟩ := hmem_u z (List.mem_append_right _ hz2)
            exact ⟨a, t, hat, Nat.lt_succ_self t, hua, le_rfl, hwz⟩
          · obtain ⟨a, b, hab, hbt, hua, hwb, hbz⟩ := hwitness z hz2 w hw1 hwz
            exact ⟨a, b, hab, Nat.lt_succ_of_lt hbt, hua, hwb, hbz⟩
        · obtain ⟨a, hat, hua⟩ := hmem_u z (List.mem_append_left _ hym)
          rcases bumpRow1_mem_or st.1.1 (u t) w hw with rfl | hw1
          · exact ⟨a, t, hat, Nat.lt_succ_self t, hua, le_rfl, hxy⟩
          · by_cases hwx : w ≤ u t
            · exact ⟨a, t, hat, Nat.lt_succ_self t, hua, hwx, hxy⟩
            · have hxw : u t < w := not_le.mp hwx
              exact absurd (bumpRow1_mem_lt_imp_le st.1.1 (u t) z w hr1 hb hw hxw) (not_le.mpr hwz)

private lemma list_getLast?_append_singleton (l : List ℕ) (x : ℕ) :
    (l ++ [x]).getLast? = some x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs => simpa using ih

private lemma list_dropLast_append_singleton (l : List ℕ) (x : ℕ) :
    (l ++ [x]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs => simpa using ih

private lemma list_getLast!_append_singleton (l : List ℕ) (x : ℕ) :
    (l ++ [x]).getLast! = x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs => simpa using ih

private lemma list_getLast!_eq_last (l : List ℕ) (h : 0 < l.length) :
    l.getLast! = l[l.length - 1] := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs => simpa using ih (by simp)

private lemma list_dropLast_append_getLast! (l : List ℕ) (h : l ≠ []) :
    l.dropLast ++ [l.getLast!] = l := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs => simpa using ih (by simp)

private lemma list_getLast?_eq_some_imp (l : List ℕ) (t : ℕ) (h : l.getLast? = some t) :
    l ≠ [] ∧ l.getLast! = t := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
      cases as with
      | nil => simp at h; subst h; exact ⟨by simp, rfl⟩
      | cons b bs =>
          obtain ⟨hne, hlast⟩ := ih (by simpa using h)
          exact ⟨by simp, by simpa using hlast⟩

private lemma schensted_inv (u : ℕ → ℕ) (t : ℕ)
    (hav : ∀ a b c : ℕ, a < b → b < c → c < t → ¬ (u c < u b ∧ u b < u a)) :
    isWord321Inv u t (schenstedPrefix u t) := by
  induction t with
  | zero =>
      refine ⟨⟨List.Pairwise.nil, List.Pairwise.nil, le_rfl,
        fun j h1 => absurd h1 (by dsimp [schenstedPrefix]; simp),
        List.Pairwise.nil, List.Pairwise.nil, rfl, rfl,
        fun j h1 => absurd h1 (by dsimp [schenstedPrefix]; simp),
        List.Perm.refl _⟩, List.Perm.refl _, fun z hz => by simp [schenstedPrefix] at hz⟩
  | succ t ih =>
      have ih' := ih (fun a b c hab hbc hct => hav a b c hab hbc (Nat.lt_succ_of_lt hct))
      exact schensted_step u t (schenstedPrefix u t) ih'
        (fun ⟨a, b, hab, hbt, htb, hba⟩ => hav a b t hab hbt (Nat.lt_succ_self t) ⟨htb, hba⟩)

private lemma schenstedPrefix_congr (u₁ u₂ : ℕ → ℕ) (t : ℕ) (h : ∀ i < t, u₁ i = u₂ i) :
    schenstedPrefix u₁ t = schenstedPrefix u₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [schenstedPrefix]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self t)]

private lemma stepPop_stepIns (st : (List ℕ × List ℕ) × (List ℕ × List ℕ)) (t x : ℕ)
    (htab : isTab t st) : stepPop (stepIns st t x) t = (st, x) := by
  rcases htab with ⟨hr1, _, _, _, _, _, _, _, _, hqperm⟩
  have hq_lt : ∀ m ∈ st.2.2, m < t := fun m hm =>
    List.mem_range.mp (hqperm.mem_iff.mp (List.mem_append_right _ hm))
  cases hb : (bumpRow1 st.1.1 x).2 with
  | none =>
      have hfst := bumpRow1_none_fst st.1.1 x hb
      have hnot : st.2.2.getLast? ≠ some t := by
        intro hlast
        have hmem : t ∈ st.2.2 := List.mem_of_getLast? hlast
        exact lt_irrefl t (hq_lt t hmem)
      simp only [stepIns, hb, hfst, stepPop, hnot, ↓reduceIte,
        list_getLast!_append_singleton, list_dropLast_append_singleton]
  | some y =>
      simp only [stepIns, hb, stepPop, list_getLast?_append_singleton, ↓reduceIte,
        list_getLast!_append_singleton, list_dropLast_append_singleton]
      rw [unbump_bump st.1.1 x y hr1 hb]

private lemma unschensted_schensted (u : ℕ → ℕ) (t : ℕ)
    (hav : ∀ a b c : ℕ, a < b → b < c → c < t → ¬ (u c < u b ∧ u b < u a)) :
    ∀ i < t, unschensted t (schenstedPrefix u t) i = u i := by
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
      have hinv := schensted_inv u t (fun a b c hab hbc hct =>
        hav a b c hab hbc (Nat.lt_succ_of_lt hct))
      have hpop := stepPop_stepIns (schenstedPrefix u t) t (u t) hinv.1
      intro i hi
      simp only [unschensted, schenstedPrefix, hpop]
      by_cases hit : i = t
      · subst hit; simp
      · have hit' : i ≠ t := by omega
        rw [Function.update_of_ne hit']
        exact ih (fun a b c hab hbc hct => hav a b c hab hbc (Nat.lt_succ_of_lt hct)) i (by omega)

private lemma not_in_r1_imp_lt_after (u : ℕ → ℕ) (t b : ℕ) (hb : b < t)
    (hnot : u b ∉ (schenstedPrefix u t).1.1) : ∃ c, b < c ∧ c < t ∧ u c < u b := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases hbt : b = t
      · subst hbt
        exfalso
        apply hnot
        simp only [schenstedPrefix, stepIns]
        cases hb2 : (bumpRow1 (schenstedPrefix u b).1.1 (u b)).2 with
        | none =>
            rw [bumpRow1_none_fst _ _ hb2]
            exact List.mem_append_right _ List.mem_cons_self
        | some y =>
            exact bumpRow1_mem_x _ _
      · have hb' : b < t := by omega
        by_cases hmem : u b ∈ (schenstedPrefix u t).1.1
        · simp only [schenstedPrefix, stepIns] at hnot
          cases hb2 : (bumpRow1 (schenstedPrefix u t).1.1 (u t)).2 with
          | none =>
              rw [hb2, bumpRow1_none_fst _ _ hb2] at hnot
              exact absurd (List.mem_append_left _ hmem) hnot
          | some y =>
              rw [hb2] at hnot
              have hle : y ≤ u b := by
                by_contra hlt
                exact hnot (bumpRow1_some_mem_or _ _ y (u b) hb2 hmem (not_le.mp hlt))
              obtain ⟨_, hty, _⟩ := bumpRow1_some_len (schenstedPrefix u t).1.1 (u t) y hb2
              exact ⟨t, hb', Nat.lt_succ_self t, lt_of_lt_of_le hty hle⟩
        · obtain ⟨c, hbc, hct, huc⟩ := ih hb' hmem
          exact ⟨c, hbc, Nat.lt_succ_of_lt hct, huc⟩

private lemma unbumpRow1_mem_lt_le (r1 : List ℕ) (y w : ℕ) (hp : r1.Pairwise (· ≤ ·))
    (hw : w ∈ (unbumpRow1 r1 y).1) (hwy : w < y) : w ≤ (unbumpRow1 r1 y).2 := by
  induction r1 with
  | nil => simp [unbumpRow1] at hw
  | cons a as ih =>
      rw [List.pairwise_cons] at hp
      simp only [unbumpRow1] at hw ⊢
      split_ifs at hw ⊢ with htail
      · obtain ⟨_, hxy, hperm, _⟩ := unbumpRow1_spec as y hp.2 htail
        rw [List.mem_cons] at hw
        rcases hw with rfl | hwas
        · have hxmem : (unbumpRow1 as y).2 ∈ y :: as :=
            hperm.mem_iff.mp List.mem_cons_self
          rw [List.mem_cons] at hxmem
          rcases hxmem with heqy | hxas
          · omega
          · exact hp.1 _ hxas
        · exact ih hp.2 hwas
      · rw [List.mem_cons] at hw
        rcases hw with rfl | hwas
        · exact absurd hwy (lt_irrefl _)
        · exact absurd ⟨w, hwas, hwy⟩ htail

private lemma list_pairwise_dropLast {l : List ℕ} (hp : l.Pairwise (· ≤ ·)) :
    l.dropLast.Pairwise (· ≤ ·) :=
  hp.sublist (List.dropLast_sublist _)

private lemma list_pairwise_lt_dropLast {l : List ℕ} (hp : l.Pairwise (· < ·)) :
    l.dropLast.Pairwise (· < ·) :=
  hp.sublist (List.dropLast_sublist _)

private lemma list_pairwise_lt_getLast_of_mem_le {l : List ℕ} {t : ℕ}
    (hp : l.Pairwise (· < ·)) (hne : l ≠ []) (hle : ∀ m ∈ l, m ≤ t)
    (ht : t ∈ l) : l.getLast? = some t := by
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  have hlast_eq : l[l.length - 1]'(by omega) = t := by
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp ht
    by_cases hkeq : k = l.length - 1
    · subst hkeq; exact hkv
    · have hlt : k < l.length - 1 := by omega
      rw [List.pairwise_iff_getElem] at hp
      have hstrict := hp k (l.length - 1) hk (by omega) hlt
      have hlast_le := hle _ (List.getElem_mem (by omega : l.length - 1 < l.length))
      omega
  have hdrop := list_dropLast_append_getLast! l hne
  have hgl : l.getLast! = t := by
    rw [list_getLast!_eq_last l hlen, hlast_eq]
  rw [← hdrop, hgl, list_getLast?_append_singleton]

private lemma unschensted_inv (t : ℕ) :
    ∀ st : (List ℕ × List ℕ) × (List ℕ × List ℕ), isTab t st →
      let u := unschensted t st
      (∀ a b c : ℕ, a < b → b < c → c < t → ¬ (u c < u b ∧ u b < u a)) ∧
      schenstedPrefix u t = st ∧
      (st.1.1 ++ st.1.2).Perm ((List.range t).map u) := by
  induction t with
  | zero =>
      intro st htab
      rcases htab with ⟨_, _, _, _, _, _, hq1len, hq2len, _, hqperm⟩
      have hlen0 : st.2.1.length + st.2.2.length = 0 := by
        simpa [List.length_append] using hqperm.length_eq
      have hr1_nil : st.1.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hr2_nil : st.1.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq1_nil : st.2.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq2_nil : st.2.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rcases st with ⟨⟨r1, r2⟩, ⟨q1, q2⟩⟩
      dsimp at hr1_nil hr2_nil hq1_nil hq2_nil
      subst hr1_nil; subst hr2_nil; subst hq1_nil; subst hq2_nil
      refine ⟨fun a b c hab hbc hct => by omega, rfl, List.Perm.refl _⟩
  | succ t ih =>
      intro st htab
      rcases htab with ⟨hr1, hr2, hrlen, hrcol, hq1, hq2, hq1len, hq2len, hqcol, hqperm⟩
      have hq_mem_t : t ∈ st.2.1 ++ st.2.2 :=
        hqperm.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self t))
      have hq_le_t : ∀ m ∈ st.2.1 ++ st.2.2, m ≤ t := fun m hm =>
        Nat.le_of_lt_succ (List.mem_range.mp (hqperm.mem_iff.mp hm))
      by_cases hq2t : st.2.2.getLast? = some t
      · have hq2_ne : st.2.2 ≠ [] := by intro hnil; simp [hnil] at hq2t
        have hr2_ne : st.1.2 ≠ [] :=
          List.ne_nil_of_length_pos (by rw [← hq2len]; exact List.length_pos_of_ne_nil hq2_ne)
        have hr2_pos : 0 < st.1.2.length := List.length_pos_of_ne_nil hr2_ne
        have hr1_pos : 0 < st.1.1.length := by omega
        let y := st.1.2.getLast!
        have hy_eq : y = st.1.2[st.1.2.length - 1]'(by omega) :=
          list_getLast!_eq_last st.1.2 hr2_pos
        have hex : ∃ a ∈ st.1.1, a < y := by
          refine ⟨st.1.1[st.1.2.length - 1], List.getElem_mem (by omega), ?_⟩
          rw [hy_eq]
          exact hrcol (st.1.2.length - 1) (by omega) (by omega)
        obtain ⟨hlen_u, hxy, hperm_u, hpair_u⟩ := unbumpRow1_spec st.1.1 y hr1 hex
        have hpop_eq : stepPop st t =
            ((((unbumpRow1 st.1.1 y).1, st.1.2.dropLast), (st.2.1, st.2.2.dropLast)),
              (unbumpRow1 st.1.1 y).2) := by
          simp [stepPop, hq2t, y]
        let st' := (stepPop st t).1
        let x := (stepPop st t).2
        have hst' : st' = (((unbumpRow1 st.1.1 y).1, st.1.2.dropLast), (st.2.1, st.2.2.dropLast)) := by
          dsimp [st']; rw [hpop_eq]
        have hx_eq : x = (unbumpRow1 st.1.1 y).2 := by
          dsimp [x]; rw [hpop_eq]
        have hq2_split : st.2.2 = st.2.2.dropLast ++ [t] := by
          have hget := (list_getLast?_eq_some_imp st.2.2 t hq2t).2
          have hdrop := list_dropLast_append_getLast! st.2.2 hq2_ne
          rw [hget] at hdrop
          exact hdrop.symm
        have hr2_split : st.1.2 = st.1.2.dropLast ++ [y] :=
          (list_dropLast_append_getLast! st.1.2 hr2_ne).symm
        have hqperm' : (st.2.1 ++ st.2.2.dropLast).Perm (List.range t) := by
          rw [List.perm_iff_count]
          intro a
          have hc := hqperm.count_eq a
          rw [hq2_split, ← List.append_assoc, List.range_succ] at hc
          simp only [List.count_append] at hc
          rw [List.count_append]
          omega
        have htab' : isTab t st' := by
          rw [hst']
          refine ⟨hpair_u, list_pairwise_dropLast hr2, by simp [hlen_u]; omega, ?_,
            hq1, list_pairwise_lt_dropLast hq2, by simp [hlen_u, hq1len], by simp [hq2len], ?_, hqperm'⟩
          · intro j h1 h2
            dsimp only at h1 h2 ⊢
            simp only [List.length_dropLast] at h2
            rw [List.getElem_dropLast]
            have hpref := unbumpRow1_prefix_eq st.1.1 y (st.1.2.length - 1) (by omega)
              (by rw [hy_eq]; exact hrcol (st.1.2.length - 1) (by omega) (by omega)) j h2
            rw [hpref]
            exact hrcol j (by omega) (by omega)
          · intro j h1 h2
            dsimp only at h1 h2 ⊢
            simp only [List.length_dropLast] at h2
            rw [List.getElem_dropLast]
            exact hqcol j h1 (by omega)
        obtain ⟨hav', hpre', hperm'⟩ := ih st' htab'
        let u' := unschensted t st'
        let u := Function.update u' t x
        have hu_lt : ∀ i < t, u i = u' i := fun i hi =>
          Function.update_of_ne (by omega : i ≠ t) x u'
        have hu_t : u t = x := Function.update_self t x u'
        have hpre_t : schenstedPrefix u t = st' := by
          rw [schenstedPrefix_congr u u' t hu_lt]
          exact hpre'
        have hstep_ins : stepIns st' t x = st := by
          have hb := bump_unbump st.1.1 y hr1 hex
          rw [hst', hx_eq]
          simp only [stepIns, hb, ← hr2_split, ← hq2_split]
        have hhav : ∀ a b c : ℕ, a < b → b < c → c < t + 1 → ¬ (u c < u b ∧ u b < u a) := by
          intro a b c hab hbc hct
          by_cases hct' : c < t
          · rw [hu_lt a (by omega), hu_lt b (by omega), hu_lt c hct']
            exact hav' a b c hab hbc hct'
          · have hceq : c = t := by omega
            rw [hu_lt a (by omega), hu_lt b (by omega), hceq, hu_t]
            rintro ⟨hxb, hba⟩
            have hinv' := schensted_inv u' t hav'
            rw [hpre'] at hinv'
            have hb_in_r1 : u' b ∈ st'.1.1 := by
              by_contra hnot
              obtain ⟨d, hbd, hdt, hdb⟩ := not_in_r1_imp_lt_after u' t b (by omega)
                (by rwa [hpre'])
              exact hav' a b d hab hbd hdt ⟨hdb, hba⟩
            have hzw : ∃ z ∈ st'.1.2, u' b < z := by
              have hsub_r2 : ∀ w ∈ (schenstedPrefix u' (b + 1)).1.2, w ∈ st'.1.2 := by
                have hbt : b + 1 ≤ t := by omega
                have : ∀ m, b + 1 ≤ m → m ≤ t →
                    ∀ w ∈ (schenstedPrefix u' (b + 1)).1.2, w ∈ (schenstedPrefix u' m).1.2 := by
                  intro m hm1 hmt
                  induction m with
                  | zero => omega
                  | succ m ihm =>
                      intro w hw
                      by_cases heq : b + 1 = m + 1
                      · have heq' : b = m := Nat.succ.inj heq
                        subst heq'
                        exact hw
                      · have hm' : b + 1 ≤ m := by omega
                        have hw' := ihm hm' (Nat.le_of_succ_le hmt) w hw
                        simp only [schenstedPrefix, stepIns]
                        cases (bumpRow1 (schenstedPrefix u' m).1.1 (u' m)).2 with
                        | none => exact hw'
                        | some y0 => exact List.mem_append_left _ hw'
                intro w hw
                rw [← hpre']
                exact this t hbt le_rfl w hw
              have hstep_prev := schensted_inv u' b
                (fun x1 x2 x3 h12 h23 h3b => hav' x1 x2 x3 h12 h23 (by omega))
              have ha_in_prev : u' a ∈ (schenstedPrefix u' b).1.1 ++ (schenstedPrefix u' b).1.2 :=
                hstep_prev.2.1.mem_iff.mpr (List.mem_map.mpr ⟨a, List.mem_range.mpr hab, rfl⟩)
              rw [List.mem_append] at ha_in_prev
              rcases ha_in_prev with ha1 | ha2
              · have hnb : (bumpRow1 (schenstedPrefix u' b).1.1 (u' b)).2 ≠ none := by
                  intro hnone
                  have hall := (bumpRow1_none_iff _ _).mp hnone
                  have := hall (u' a) ha1
                  omega
                cases hb_opt : (bumpRow1 (schenstedPrefix u' b).1.1 (u' b)).2 with
                | none => exact absurd hb_opt hnb
                | some y0 =>
                    obtain ⟨_, hby0, _⟩ := bumpRow1_some_len _ (u' b) y0 hb_opt
                    have hy0_mem : y0 ∈ (schenstedPrefix u' (b + 1)).1.2 := by
                      simp [schenstedPrefix, stepIns, hb_opt]
                    exact ⟨y0, hsub_r2 y0 hy0_mem, hby0⟩
              · have ha_sub : u' a ∈ (schenstedPrefix u' (b + 1)).1.2 := by
                  simp only [schenstedPrefix, stepIns]
                  cases (bumpRow1 (schenstedPrefix u' b).1.1 (u' b)).2 with
                  | none => exact ha2
                  | some _ => exact List.mem_append_left _ ha2
                exact ⟨u' a, hsub_r2 (u' a) ha_sub, hba⟩
            rcases hzw with ⟨z, hz2, hbz⟩
            have hzy : z ≤ y := by
              rw [hr2_split, List.pairwise_append] at hr2
              exact hr2.2.2 z (by simpa [hst'] using hz2) y List.mem_cons_self
            have hby : u' b < y := lt_of_lt_of_le hbz hzy
            have hle_x := unbumpRow1_mem_lt_le st.1.1 y (u' b) hr1
              (by simpa [hst'] using hb_in_r1) hby
            rw [← hx_eq] at hle_x
            omega
        refine ⟨hhav, ?_, ?_⟩
        · change schenstedPrefix u (t + 1) = st
          simp only [schenstedPrefix, hpre_t, hu_t, hstep_ins]
        · change (st.1.1 ++ st.1.2).Perm ((List.range (t + 1)).map u)
          rw [List.range_succ, List.map_append, List.map_singleton, hu_t]
          have hu_map : (List.range t).map u = (List.range t).map u' :=
            List.map_congr_left (fun i hi => hu_lt i (List.mem_range.mp hi))
          rw [hu_map, hr2_split, hx_eq]
          have hs1 : (st.1.1 ++ (st.1.2.dropLast ++ [y])).Perm (y :: (st.1.1 ++ st.1.2.dropLast)) := by
            have h1 := List.perm_append_comm (l₁ := st.1.1 ++ st.1.2.dropLast) (l₂ := [y])
            simpa [List.append_assoc] using h1
          have hs2 : ((y :: st.1.1) ++ st.1.2.dropLast).Perm
              (((unbumpRow1 st.1.1 y).2 :: (unbumpRow1 st.1.1 y).1) ++ st.1.2.dropLast) :=
            hperm_u.symm.append_right st.1.2.dropLast
          have hs3_pre : ((unbumpRow1 st.1.1 y).1 ++ st.1.2.dropLast).Perm ((List.range t).map u') := by
            have hperm_u' : (st'.1.1 ++ st'.1.2).Perm ((List.range t).map u') := hperm'
            have hst11 : st'.1.1 = (unbumpRow1 st.1.1 y).1 := by rw [hst']
            have hst12 : st'.1.2 = st.1.2.dropLast := by rw [hst']
            rw [← hst11, ← hst12]
            exact hperm_u'
          have hs3 : ((unbumpRow1 st.1.1 y).2 :: ((unbumpRow1 st.1.1 y).1 ++ st.1.2.dropLast)).Perm
              ((unbumpRow1 st.1.1 y).2 :: (List.range t).map u') :=
            hs3_pre.cons _
          have hs4 : ((unbumpRow1 st.1.1 y).2 :: (List.range t).map u').Perm
              ((List.range t).map u' ++ [(unbumpRow1 st.1.1 y).2]) :=
            List.perm_append_comm (l₁ := [(unbumpRow1 st.1.1 y).2]) (l₂ := (List.range t).map u')
          exact hs1.trans (hs2.trans (hs3.trans hs4))
      · have hnot_q2 : t ∉ st.2.2 := by
          intro ht2
          have hq2_ne : st.2.2 ≠ [] := List.ne_nil_of_mem ht2
          have hget := list_pairwise_lt_getLast_of_mem_le hq2 hq2_ne
            (fun m hm => hq_le_t m (List.mem_append_right _ hm)) ht2
          exact hq2t hget
        have hq1_t : t ∈ st.2.1 := by
          rw [List.mem_append] at hq_mem_t
          exact hq_mem_t.resolve_right hnot_q2
        have hq1_ne : st.2.1 ≠ [] := List.ne_nil_of_mem hq1_t
        have hq1_last := list_pairwise_lt_getLast_of_mem_le hq1 hq1_ne
          (fun m hm => hq_le_t m (List.mem_append_left _ hm)) hq1_t
        have hr1_ne : st.1.1 ≠ [] :=
          List.ne_nil_of_length_pos (by rw [← hq1len]; exact List.length_pos_of_ne_nil hq1_ne)
        have hlen_lt : st.2.2.length < st.2.1.length := by
          by_contra hge
          have heq : st.2.2.length = st.2.1.length := Nat.le_antisymm (by omega) (not_lt.mp hge)
          have hpos : 0 < st.2.1.length := List.length_pos_of_ne_nil hq1_ne
          have hc := hqcol (st.2.1.length - 1) (by omega) (by omega)
          have h1 := (list_getLast?_eq_some_imp st.2.1 t hq1_last).2
          rw [list_getLast!_eq_last st.2.1 hpos] at h1
          have h2 := hq_le_t _ (List.mem_append_right _
            (List.getElem_mem (by omega : st.2.1.length - 1 < st.2.2.length)))
          omega
        have hpop_eq : stepPop st t =
            (((st.1.1.dropLast, st.1.2), (st.2.1.dropLast, st.2.2)), st.1.1.getLast!) := by
          simp [stepPop, hq2t]
        let st' := (stepPop st t).1
        let x := (stepPop st t).2
        have hst' : st' = ((st.1.1.dropLast, st.1.2), (st.2.1.dropLast, st.2.2)) := by
          dsimp [st']; rw [hpop_eq]
        have hx_eq : x = st.1.1.getLast! := by
          dsimp [x]; rw [hpop_eq]
        have hq1_split : st.2.1 = st.2.1.dropLast ++ [t] := by
          have hget := (list_getLast?_eq_some_imp st.2.1 t hq1_last).2
          have hdrop := list_dropLast_append_getLast! st.2.1 hq1_ne
          rw [hget] at hdrop
          exact hdrop.symm
        have hr1_split : st.1.1 = st.1.1.dropLast ++ [x] := by
          rw [hx_eq]
          exact (list_dropLast_append_getLast! st.1.1 hr1_ne).symm
        have hqperm' : (st.2.1.dropLast ++ st.2.2).Perm (List.range t) := by
          rw [List.perm_iff_count]
          intro a
          have hc := hqperm.count_eq a
          rw [hq1_split, List.append_assoc, List.range_succ] at hc
          simp only [List.count_append] at hc
          rw [List.count_append]
          omega
        have htab' : isTab t st' := by
          rw [hst']
          refine ⟨list_pairwise_dropLast hr1, hr2, by simp; omega, ?_,
            list_pairwise_lt_dropLast hq1, hq2, by simp [hq1len], hq2len, ?_, hqperm'⟩
          · intro j h1 h2
            dsimp only at h1 h2 ⊢
            rw [List.getElem_dropLast]
            exact hrcol j (by omega) h2
          · intro j h1 h2
            dsimp only at h1 h2 ⊢
            rw [List.getElem_dropLast]
            exact hqcol j (by omega) h2
        obtain ⟨hav', hpre', hperm'⟩ := ih st' htab'
        let u' := unschensted t st'
        let u := Function.update u' t x
        have hu_lt : ∀ i < t, u i = u' i := fun i hi =>
          Function.update_of_ne (by omega : i ≠ t) x u'
        have hu_t : u t = x := Function.update_self t x u'
        have hpre_t : schenstedPrefix u t = st' := by
          rw [schenstedPrefix_congr u u' t hu_lt]
          exact hpre'
        have hx_ge : ∀ w ∈ st.1.1.dropLast, w ≤ x := by
          intro w hw
          rw [hr1_split, List.pairwise_append] at hr1
          exact hr1.2.2 w hw x List.mem_cons_self
        have hstep_ins : stepIns st' t x = st := by
          have hb_none : (bumpRow1 st.1.1.dropLast x).2 = none :=
            (bumpRow1_none_iff _ _).mpr hx_ge
          have hfst := bumpRow1_none_fst _ _ hb_none
          rw [hst']
          simp only [stepIns, hb_none, hfst, ← hr1_split, ← hq1_split]
        have hhav : ∀ a b c : ℕ, a < b → b < c → c < t + 1 → ¬ (u c < u b ∧ u b < u a) := by
          intro a b c hab hbc hct
          by_cases hct' : c < t
          · rw [hu_lt a (by omega), hu_lt b (by omega), hu_lt c hct']
            exact hav' a b c hab hbc hct'
          · have hceq : c = t := by omega
            rw [hu_lt a (by omega), hu_lt b (by omega), hceq, hu_t]
            rintro ⟨hxb, hba⟩
            have hb_in_r1 : u' b ∈ st'.1.1 := by
              by_contra hnot
              obtain ⟨d, hbd, hdt, hdb⟩ := not_in_r1_imp_lt_after u' t b (by omega)
                (by rwa [hpre'])
              exact hav' a b d hab hbd hdt ⟨hdb, hba⟩
            have hle_x := hx_ge (u' b) (by simpa [hst'] using hb_in_r1)
            omega
        refine ⟨hhav, ?_, ?_⟩
        · change schenstedPrefix u (t + 1) = st
          simp only [schenstedPrefix, hpre_t, hu_t, hstep_ins]
        · change (st.1.1 ++ st.1.2).Perm ((List.range (t + 1)).map u)
          rw [List.range_succ, List.map_append, List.map_singleton, hu_t]
          have hu_map : (List.range t).map u = (List.range t).map u' :=
            List.map_congr_left (fun i hi => hu_lt i (List.mem_range.mp hi))
          rw [hu_map, hr1_split]
          have hs1 : ((st.1.1.dropLast ++ [x]) ++ st.1.2).Perm ((st.1.1.dropLast ++ st.1.2) ++ [x]) := by
            have h1 := List.Perm.append_left st.1.1.dropLast
              (List.perm_append_comm (l₁ := [x]) (l₂ := st.1.2))
            simpa [List.append_assoc] using h1
          have hs2 : (st.1.1.dropLast ++ st.1.2).Perm ((List.range t).map u') := by
            have hperm_u' : (st'.1.1 ++ st'.1.2).Perm ((List.range t).map u') := hperm'
            have hst11 : st'.1.1 = st.1.1.dropLast := by rw [hst']
            have hst12 : st'.1.2 = st.1.2 := by rw [hst']
            rw [← hst11, ← hst12]
            exact hperm_u'
          exact hs1.trans (hs2.append_right [x])

private lemma pairwise_le_getElem_iff_lt_countP (l : List ℕ) (hp : l.Pairwise (· ≤ ·))
    (P : ℕ → Bool) (hdown : ∀ a b : ℕ, a ≤ b → P b = true → P a = true)
    (j : ℕ) (hj : j < l.length) :
    P l[j] = true ↔ j < l.countP (fun x => P x) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a as ih =>
      rw [List.pairwise_cons] at hp
      by_cases hpa : P a = true
      · simp only [List.countP_cons, hpa, ↓reduceIte]
        cases j with
        | zero => simp [hpa]
        | succ j =>
            simp only [List.getElem_cons_succ, Nat.succ_lt_succ_iff]
            exact ih hp.2 j (Nat.lt_of_succ_lt_succ hj)
      · have hzero : as.countP (fun x => P x) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz htrue
          exact hpa (hdown a z (hp.1 z hz) htrue)
        simp only [List.countP_cons, hpa, Bool.false_eq_true, ↓reduceIte, hzero, Nat.add_zero]
        constructor
        · intro hpj
          exact absurd (hdown a (a :: as)[j] (by
            cases j with
            | zero => exact le_rfl
            | succ j => exact hp.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))) hpj) hpa
        · intro hlt; omega

private lemma list_range_filter_bool_len (m : ℕ) (s : Fin m → Bool) (b : Bool) :
    ((List.range m).filter (fun t => if h : t < m then decide (s ⟨t, h⟩ = b) else false)).length =
      ∑ i : Fin m, if s i = b then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
      have hlast : ([m].filter (fun t => if h : t < m + 1 then decide (s ⟨t, h⟩ = b) else false)).length =
          if s (Fin.last m) = b then 1 else 0 := by
        simp only [List.filter_cons, List.filter_nil]
        have hm : m < m + 1 := Nat.lt_succ_self m
        have hfl : (⟨m, hm⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
        by_cases hsb : s (Fin.last m) = b
        · have heq : (if h : m < m + 1 then decide (s ⟨m, h⟩ = b) else false) = true := by
            rw [dif_pos hm, hfl]; exact decide_eq_true hsb
          rw [if_pos heq, if_pos hsb]
          rfl
        · have heq : (if h : m < m + 1 then decide (s ⟨m, h⟩ = b) else false) = false := by
            rw [dif_pos hm, hfl]; exact decide_eq_false hsb
          rw [if_neg (by rw [heq]; simp), if_neg hsb]
          rfl
      have hpre :
          ((List.range m).filter (fun t => if h : t < m + 1 then decide (s ⟨t, h⟩ = b) else false)) =
            (List.range m).filter (fun t => if h : t < m then decide (s (Fin.castSucc ⟨t, h⟩) = b) else false) := by
        refine List.filter_congr ?_
        intro t ht
        have htm : t < m := List.mem_range.mp ht
        rw [dif_pos (Nat.lt_succ_of_lt htm), dif_pos htm]
        rfl
      rw [hpre, ih (fun i => s i.castSucc), hlast]

private lemma list_range_filter_bool_countP (m t : ℕ) (s : Fin m → Bool) (b : Bool) :
    ((List.range m).filter (fun i => if h : i < m then decide (s ⟨i, h⟩ = b) else false)).countP
        (fun i => decide (i < t)) =
      ∑ i : Fin m, if i.1 < t ∧ s i = b then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.filter_append, List.countP_append, Fin.sum_univ_castSucc]
      have hpre :
          ((List.range m).filter (fun i => if h : i < m + 1 then decide (s ⟨i, h⟩ = b) else false)) =
            (List.range m).filter (fun i => if h : i < m then decide (s (Fin.castSucc ⟨i, h⟩) = b) else false) := by
        refine List.filter_congr ?_
        intro i hi
        have him : i < m := List.mem_range.mp hi
        rw [dif_pos (Nat.lt_succ_of_lt him), dif_pos him]
        rfl
      rw [hpre, ih (fun i => s i.castSucc)]
      congr 1
      simp only [List.filter_cons, List.filter_nil]
      have hm : m < m + 1 := Nat.lt_succ_self m
      have hfl : (⟨m, hm⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
      by_cases hsb : s (Fin.last m) = b
      · have heq : (if h : m < m + 1 then decide (s ⟨m, h⟩ = b) else false) = true := by
          rw [dif_pos hm, hfl]; exact decide_eq_true hsb
        rw [if_pos heq]
        by_cases hmt : m < t
        · simp [hmt, hsb]
        · simp [hmt, hsb]
      · have heq : (if h : m < m + 1 then decide (s ⟨m, h⟩ = b) else false) = false := by
          rw [dif_pos hm, hfl]; exact decide_eq_false hsb
        rw [if_neg (by rw [heq]; simp)]
        simp [hsb]

private lemma list_flatMap_replicate_pairwise (n : ℕ) (f : Fin n → ℕ) :
    ((List.range n).flatMap (fun a => if h : a < n then List.replicate (f ⟨a, h⟩) a else [])).Pairwise
      (· ≤ ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, dif_pos (Nat.lt_succ_self n)]
      have hpre :
          ((List.range n).flatMap (fun a => if h : a < n + 1 then List.replicate (f ⟨a, h⟩) a else [])) =
            (List.range n).flatMap (fun a => if h : a < n then List.replicate (f (Fin.castSucc ⟨a, h⟩)) a else []) := by
        refine List.flatMap_congr ?_
        intro a ha
        have han : a < n := List.mem_range.mp ha
        rw [dif_pos (Nat.lt_succ_of_lt han), dif_pos han]
        rfl
      rw [hpre, List.pairwise_append]
      refine ⟨ih (fun a => f a.castSucc), List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro x hx y hy
      rw [List.mem_replicate] at hy
      rcases hy with ⟨_, rfl⟩
      rw [List.mem_flatMap] at hx
      rcases hx with ⟨a, ha, hxa⟩
      have han : a < y := List.mem_range.mp ha
      rw [dif_pos han, List.mem_replicate] at hxa
      omega

private lemma list_flatMap_replicate_count (n : ℕ) (f : Fin n → ℕ) (b : ℕ) :
    ((List.range n).flatMap (fun a => if h : a < n then List.replicate (f ⟨a, h⟩) a else [])).count b =
      if hb : b < n then f ⟨b, hb⟩ else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, dif_pos (Nat.lt_succ_self n),
        List.count_append]
      have hpre :
          ((List.range n).flatMap (fun a => if h : a < n + 1 then List.replicate (f ⟨a, h⟩) a else [])) =
            (List.range n).flatMap (fun a => if h : a < n then List.replicate (f (Fin.castSucc ⟨a, h⟩)) a else []) := by
        refine List.flatMap_congr ?_
        intro a ha
        have han : a < n := List.mem_range.mp ha
        rw [dif_pos (Nat.lt_succ_of_lt han), dif_pos han]
        rfl
      rw [hpre, ih (fun a => f a.castSucc)]
      by_cases hbn : b < n
      · rw [dif_pos hbn, dif_pos (Nat.lt_succ_of_lt hbn)]
        have hne : n ≠ b := by omega
        simp [List.count_replicate, hne]
      · by_cases hbeq : b = n
        · subst hbeq
          rw [dif_pos (Nat.lt_succ_self b), List.count_replicate]
          simp
        · rw [dif_neg hbn, dif_neg (by omega), zero_add, List.count_replicate]
          simp [show n ≠ b by omega]

private lemma list_flatMap_replicate_len (n : ℕ) (f : Fin n → ℕ) :
    ((List.range n).flatMap (fun a => if h : a < n then List.replicate (f ⟨a, h⟩) a else [])).length =
      ∑ a : Fin n, f a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, dif_pos (Nat.lt_succ_self n),
        List.length_append, List.length_replicate, Fin.sum_univ_castSucc]
      have hpre :
          ((List.range n).flatMap (fun a => if h : a < n + 1 then List.replicate (f ⟨a, h⟩) a else [])) =
            (List.range n).flatMap (fun a => if h : a < n then List.replicate (f (Fin.castSucc ⟨a, h⟩)) a else []) := by
        refine List.flatMap_congr ?_
        intro a ha
        have han : a < n := List.mem_range.mp ha
        rw [dif_pos (Nat.lt_succ_of_lt han), dif_pos han]
        rfl
      rw [hpre, ih (fun a => f a.castSucc)]
      rfl

private lemma list_flatMap_replicate_countP (n : ℕ) (f : Fin n → ℕ) (P : ℕ → Bool) :
    ((List.range n).flatMap (fun a => if h : a < n then List.replicate (f ⟨a, h⟩) a else [])).countP P =
      ∑ a : Fin n, if P a.1 = true then f a else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, dif_pos (Nat.lt_succ_self n),
        List.countP_append, Fin.sum_univ_castSucc]
      have hpre :
          ((List.range n).flatMap (fun a => if h : a < n + 1 then List.replicate (f ⟨a, h⟩) a else [])) =
            (List.range n).flatMap (fun a => if h : a < n then List.replicate (f (Fin.castSucc ⟨a, h⟩)) a else []) := by
        refine List.flatMap_congr ?_
        intro a ha
        have han : a < n := List.mem_range.mp ha
        rw [dif_pos (Nat.lt_succ_of_lt han), dif_pos han]
        rfl
      rw [hpre, ih (fun a => f a.castSucc)]
      congr 1
      rw [List.countP_replicate, Fin.val_last]
      by_cases hpn : P n = true
      · rw [if_pos hpn, if_pos hpn]
        rfl
      · rw [if_neg hpn, if_neg hpn]

private lemma list_map_count_eq_card_filter (n : ℕ) (u : Fin (3 * n) → Fin n) (a : Fin n) :
    ((List.range (3 * n)).map (fun i => if h : i < 3 * n then (u ⟨i, h⟩).1 else 0)).count a.1 =
      (Finset.univ.filter (fun i : Fin (3 * n) => u i = a)).card := by
  let uN : ℕ → ℕ := fun i => if h : i < 3 * n then (u ⟨i, h⟩).1 else 0
  have hsum_cnt : ∀ m (f : ℕ → ℕ),
      ((List.range m).map f).count a.1 = ∑ i ∈ range m, if f i = a.1 then 1 else 0 := by
    intro m f
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.count_append, ihm,
          Finset.sum_range_succ, List.count_singleton]
        by_cases hfm : f m = a.1
        · simp [hfm]
        · simp [hfm]
  rw [hsum_cnt, Finset.card_filter]
  refine Finset.sum_bij (fun i hi => ⟨i, mem_range.mp hi⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
  · intro i _; exact ⟨i.1, mem_range.mpr i.isLt, Fin.ext rfl⟩
  · intro i hi
    have hi' : i < 3 * n := mem_range.mp hi
    rw [dif_pos hi']
    by_cases heq : u ⟨i, hi'⟩ = a
    · simp [heq]
    · have hne : (u ⟨i, hi'⟩).1 ≠ a.1 := fun h => heq (Fin.ext h)
      simp [heq, hne]

private def stOfSC (n : ℕ) (s : Fin (3 * n) → Bool) (c : Fin n → Fin 4) :
    (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  let r1 := (List.range n).flatMap (fun a => if h : a < n then List.replicate (c ⟨a, h⟩).1 a else [])
  let r2 := (List.range n).flatMap (fun a => if h : a < n then List.replicate (3 - (c ⟨a, h⟩).1) a else [])
  let q1 := (List.range (3 * n)).filter (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = true) else false)
  let q2 := (List.range (3 * n)).filter (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = false) else false)
  ((r1, r2), (q1, q2))

private lemma words321_card_eq (n : ℕ) :
    (words321 n).card = ∑ d ∈ range (3 * n + 1), fCount (3 * n) d * kCount n d := by
  have hsum : (∑ d ∈ range (3 * n + 1), fCount (3 * n) d * kCount n d) =
      ((range (3 * n + 1)).sigma (fun d => sytSet (3 * n) d ×ˢ ssytSet n d)).card := by
    rw [Finset.card_sigma]
    refine sum_congr rfl ?_
    intro d _
    rw [Finset.card_product, sytSet_card, ssytSet_card]
  rw [hsum]
  let toTab : (Fin (3 * n) → Fin n) → Σ d : ℕ, (Fin (3 * n) → Bool) × (Fin n → Fin 4) :=
    fun u =>
      let st := schenstedPrefix (fun i => if h : i < 3 * n then (u ⟨i, h⟩).1 else 0) (3 * n)
      let d := st.1.1.length - st.1.2.length
      let s : Fin (3 * n) → Bool := fun i => decide (i.1 ∈ st.2.1)
      let c : Fin n → Fin 4 := fun a => ⟨min 3 (st.1.1.count a.1), by omega⟩
      ⟨d, (s, c)⟩
  have hst_recover : ∀ u ∈ words321 n,
      let st := schenstedPrefix (fun i => if h : i < 3 * n then (u ⟨i, h⟩).1 else 0) (3 * n)
      stOfSC n (toTab u).2.1 (toTab u).2.2 = st ∧
      (toTab u).1 ∈ range (3 * n + 1) ∧
      (toTab u).2.1 ∈ sytSet (3 * n) (toTab u).1 ∧
      (toTab u).2.2 ∈ ssytSet n (toTab u).1 := by
    intro u hu
    rw [words321, Finset.mem_filter] at hu
    rcases hu with ⟨_, hmult, hav⟩
    let uN : ℕ → ℕ := fun i => if h : i < 3 * n then (u ⟨i, h⟩).1 else 0
    have havN : ∀ a b c : ℕ, a < b → b < c → c < 3 * n → ¬ (uN c < uN b ∧ uN b < uN a) := by
      intro a b c hab hbc hct
      simp only [uN, dif_pos hct, dif_pos (Nat.lt_trans hbc hct),
        dif_pos (Nat.lt_trans hab (Nat.lt_trans hbc hct))]
      rintro ⟨hcb, hba⟩
      exact hav ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hct⟩, hab, hbc, hcb, hba⟩
    have hinv := schensted_inv uN (3 * n) havN
    rcases hinv with ⟨⟨hr1, hr2, hrlen, hrcol, hq1, hq2, hq1len, hq2len, hqcol, hqperm⟩, hperm, _⟩
    set st := schenstedPrefix uN (3 * n)
    have hcount_tot : ∀ a : Fin n, (st.1.1 ++ st.1.2).count a.1 = 3 := by
      intro a
      rw [hperm.count_eq, list_map_count_eq_card_filter, hmult a]
    have hlt_n : ∀ x ∈ st.1.1 ++ st.1.2, x < n := by
      intro x hx
      have hm := hperm.mem_iff.mp hx
      rw [List.mem_map] at hm
      rcases hm with ⟨i, hi, rfl⟩
      dsimp [uN]
      rw [dif_pos (List.mem_range.mp hi)]
      exact (u _).isLt
    have hd_mem : st.1.1.length - st.1.2.length ∈ range (3 * n + 1) := by
      rw [mem_range]
      have hlen_tot : st.1.1.length + st.1.2.length = 3 * n := by
        simpa [List.length_append, List.length_map, List.length_range] using hperm.length_eq
      omega
    let s : Fin (3 * n) → Bool := fun i => decide (i.1 ∈ st.2.1)
    let c : Fin n → Fin 4 := fun a => ⟨min 3 (st.1.1.count a.1), by omega⟩
    have hq1_eq : st.2.1 =
        (List.range (3 * n)).filter (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = true) else false) := by
      refine List.Perm.eq_of_pairwise ?_ hq1 ?_ ?_
      · intro a b _ _ hab hba; exact le_antisymm (le_of_lt hab) (le_of_lt hba)
      · exact (List.pairwise_lt_range).filter _
      · rw [List.perm_iff_count]
        intro a
        have hnd : (st.2.1 ++ st.2.2).Nodup := hqperm.nodup_iff.mpr List.nodup_range
        by_cases ha : a ∈ st.2.1
        · have ha_lt : a < 3 * n := List.mem_range.mp (hqperm.mem_iff.mp (List.mem_append_left _ ha))
          have ha_cnt1 : st.2.1.count a = 1 :=
            le_antisymm (List.nodup_iff_count_le_one.mp (List.nodup_append.mp hnd).1 a)
              (List.count_pos_iff.mpr ha)
          have ha_s : s ⟨a, ha_lt⟩ = true := decide_eq_true ha
          have hnd2 : ((List.range (3 * n)).filter
              (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = true) else false)).Nodup :=
            List.nodup_range.filter _
          have hmem2 : a ∈ (List.range (3 * n)).filter
              (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = true) else false) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr ha_lt, by simp [ha_lt, ha_s]⟩
          have ha_cnt2 : ((List.range (3 * n)).filter
              (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = true) else false)).count a = 1 :=
            le_antisymm (List.nodup_iff_count_le_one.mp hnd2 a) (List.count_pos_iff.mpr hmem2)
          rw [ha_cnt1, ha_cnt2]
        · have ha_cnt1 : st.2.1.count a = 0 := List.count_eq_zero.mpr ha
          have ha_not2 : a ∉ (List.range (3 * n)).filter
              (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = true) else false) := by
            intro hmem
            rw [List.mem_filter, List.mem_range] at hmem
            rcases hmem with ⟨ha_lt, hcond⟩
            rw [dif_pos ha_lt] at hcond
            have : s ⟨a, ha_lt⟩ = true := of_decide_eq_true hcond
            exact ha (of_decide_eq_true this)
          rw [ha_cnt1, List.count_eq_zero.mpr ha_not2]
    have hq2_eq : st.2.2 =
        (List.range (3 * n)).filter (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = false) else false) := by
      refine List.Perm.eq_of_pairwise ?_ hq2 ?_ ?_
      · intro a b _ _ hab hba; exact le_antisymm (le_of_lt hab) (le_of_lt hba)
      · exact (List.pairwise_lt_range).filter _
      · rw [List.perm_iff_count]
        intro a
        have hnd : (st.2.1 ++ st.2.2).Nodup := hqperm.nodup_iff.mpr List.nodup_range
        have hdisj := (List.nodup_append.mp hnd).2.2
        by_cases ha : a ∈ st.2.2
        · have ha_lt : a < 3 * n := List.mem_range.mp (hqperm.mem_iff.mp (List.mem_append_right _ ha))
          have ha_not1 : a ∉ st.2.1 := fun h1 => hdisj a h1 a ha rfl
          have ha_s : s ⟨a, ha_lt⟩ = false := decide_eq_false ha_not1
          have ha_cnt1 : st.2.2.count a = 1 :=
            le_antisymm (List.nodup_iff_count_le_one.mp (List.nodup_append.mp hnd).2.1 a)
              (List.count_pos_iff.mpr ha)
          have hnd2 : ((List.range (3 * n)).filter
              (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = false) else false)).Nodup :=
            List.nodup_range.filter _
          have hmem2 : a ∈ (List.range (3 * n)).filter
              (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = false) else false) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr ha_lt, by simp [ha_lt, ha_s]⟩
          have ha_cnt2 : ((List.range (3 * n)).filter
              (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = false) else false)).count a = 1 :=
            le_antisymm (List.nodup_iff_count_le_one.mp hnd2 a) (List.count_pos_iff.mpr hmem2)
          rw [ha_cnt1, ha_cnt2]
        · have ha_cnt1 : st.2.2.count a = 0 := List.count_eq_zero.mpr ha
          have ha_not2 : a ∉ (List.range (3 * n)).filter
              (fun t => if h : t < 3 * n then decide (s ⟨t, h⟩ = false) else false) := by
            intro hmem
            rw [List.mem_filter, List.mem_range] at hmem
            rcases hmem with ⟨ha_lt, hcond⟩
            rw [dif_pos ha_lt] at hcond
            have hsf : s ⟨a, ha_lt⟩ = false := of_decide_eq_true hcond
            have ha_not1 : a ∉ st.2.1 := of_decide_eq_false hsf
            have ha_mem : a ∈ st.2.1 ++ st.2.2 := hqperm.mem_iff.mpr (List.mem_range.mpr ha_lt)
            rw [List.mem_append] at ha_mem
            exact ha (ha_mem.resolve_left ha_not1)
          rw [ha_cnt1, List.count_eq_zero.mpr ha_not2]
    have hc_val : ∀ a : Fin n, (c a).1 = st.1.1.count a.1 := by
      intro a
      have hle : st.1.1.count a.1 ≤ 3 := by
        have := hcount_tot a
        rw [List.count_append] at this
        omega
      exact min_eq_right hle
    have hc_comp : ∀ a : Fin n, 3 - (c a).1 = st.1.2.count a.1 := by
      intro a
      have := hcount_tot a
      rw [List.count_append, ← hc_val a] at this
      omega
    have hr1_eq : st.1.1 =
        (List.range n).flatMap (fun a => if h : a < n then List.replicate (c ⟨a, h⟩).1 a else []) := by
      refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hab hba) hr1
        (list_flatMap_replicate_pairwise n (fun a => (c a).1)) ?_
      rw [List.perm_iff_count]
      intro b
      rw [list_flatMap_replicate_count n (fun a => (c a).1)]
      by_cases hbn : b < n
      · rw [dif_pos hbn, hc_val ⟨b, hbn⟩]
      · rw [dif_neg hbn]
        exact List.count_eq_zero.mpr (fun hm => hbn (hlt_n b (List.mem_append_left _ hm)))
    have hr2_eq : st.1.2 =
        (List.range n).flatMap (fun a => if h : a < n then List.replicate (3 - (c ⟨a, h⟩).1) a else []) := by
      refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hab hba) hr2
        (list_flatMap_replicate_pairwise n (fun a => 3 - (c a).1)) ?_
      rw [List.perm_iff_count]
      intro b
      rw [list_flatMap_replicate_count n (fun a => 3 - (c a).1)]
      by_cases hbn : b < n
      · rw [dif_pos hbn, hc_comp ⟨b, hbn⟩]
      · rw [dif_neg hbn]
        exact List.count_eq_zero.mpr (fun hm => hbn (hlt_n b (List.mem_append_right _ hm)))
    have hs_mem : s ∈ sytSet (3 * n) (st.1.1.length - st.1.2.length) := by
      rw [sytSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro t _
        rw [← list_range_filter_bool_countP (3 * n) t s true,
          ← list_range_filter_bool_countP (3 * n) t s false, ← hq1_eq, ← hq2_eq]
        by_contra hlt
        rw [not_le] at hlt
        let k := st.2.1.countP (fun i => decide (i < t))
        have hk_lt : k < st.2.2.length := lt_of_lt_of_le hlt List.countP_le_length
        have hq2k_lt : st.2.2[k] < t :=
          of_decide_eq_true ((pairwise_le_getElem_iff_lt_countP st.2.2 (hq2.imp (fun h => le_of_lt h))
            (fun i => decide (i < t)) (fun a b hab hb => decide_eq_true (lt_of_le_of_lt hab (of_decide_eq_true hb)))
            k hk_lt).mpr hlt)
        have hk_lt1 : k < st.2.1.length := lt_of_lt_of_le hk_lt (by omega)
        have hq1k_lt : st.2.1[k] < t := lt_trans (hqcol k hk_lt1 hk_lt) hq2k_lt
        have hlt_k : k < k :=
          (pairwise_le_getElem_iff_lt_countP st.2.1 (hq1.imp (fun h => le_of_lt h))
            (fun i => decide (i < t)) (fun a b hab hb => decide_eq_true (lt_of_le_of_lt hab (of_decide_eq_true hb)))
            k hk_lt1).mp (decide_eq_true hq1k_lt)
        exact lt_irrefl k hlt_k
      · rw [← list_range_filter_bool_len (3 * n) s true,
          ← list_range_filter_bool_len (3 * n) s false, ← hq1_eq, ← hq2_eq]
        omega
    have hc_mem : c ∈ ssytSet n (st.1.1.length - st.1.2.length) := by
      rw [ssytSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro a
        have h1 : (∑ b : Fin n, if b ≤ a then 3 - (c b).1 else 0) =
            st.1.2.countP (fun x => decide (x ≤ a.1)) := by
          rw [hr2_eq, list_flatMap_replicate_countP n (fun b => 3 - (c b).1)]
          refine Finset.sum_congr rfl ?_
          intro b _
          simp only [decide_eq_true_iff]
          rfl
        have h2 : (∑ b : Fin n, if b < a then (c b).1 else 0) =
            st.1.1.countP (fun x => decide (x < a.1)) := by
          rw [hr1_eq, list_flatMap_replicate_countP n (fun b => (c b).1)]
          refine Finset.sum_congr rfl ?_
          intro b _
          simp only [decide_eq_true_iff]
          rfl
        rw [h1, h2]
        by_contra hlt
        rw [not_le] at hlt
        let k := st.1.1.countP (fun x => decide (x < a.1))
        have hk_lt : k < st.1.2.length := lt_of_lt_of_le hlt List.countP_le_length
        have hr2k_le : st.1.2[k] ≤ a.1 :=
          of_decide_eq_true ((pairwise_le_getElem_iff_lt_countP st.1.2 hr2
            (fun x => decide (x ≤ a.1))
            (fun x y hxy hy => decide_eq_true (le_trans hxy (of_decide_eq_true hy)))
            k hk_lt).mpr hlt)
        have hk_lt1 : k < st.1.1.length := lt_of_lt_of_le hk_lt hrlen
        have hr1k_lt : st.1.1[k] < a.1 := lt_of_lt_of_le (hrcol k hk_lt1 hk_lt) hr2k_le
        have hlt_k : k < k :=
          (pairwise_le_getElem_iff_lt_countP st.1.1 hr1
            (fun x => decide (x < a.1))
            (fun x y hxy hy => decide_eq_true (lt_of_le_of_lt hxy (of_decide_eq_true hy)))
            k hk_lt1).mp (decide_eq_true hr1k_lt)
        exact lt_irrefl k hlt_k
      · have hlen1 : st.1.1.length = ∑ b : Fin n, (c b).1 := by
          rw [hr1_eq, list_flatMap_replicate_len n (fun b => (c b).1)]
        have hlen2 : st.1.2.length = ∑ b : Fin n, (3 - (c b).1) := by
          rw [hr2_eq, list_flatMap_replicate_len n (fun b => 3 - (c b).1)]
        rw [← hlen1, ← hlen2]
        omega
    have hst_eq : stOfSC n s c = st := by
      dsimp [stOfSC]
      ext1
      · ext1; exact hr1_eq.symm; exact hr2_eq.symm
      · ext1; exact hq1_eq.symm; exact hq2_eq.symm
    exact ⟨hst_eq, hd_mem, hs_mem, hc_mem⟩
  refine Finset.card_bij (fun u _ => toTab u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, hd_mem, hs_mem, hc_mem⟩ := hst_recover u hu
    exact Finset.mem_sigma.mpr ⟨hd_mem, Finset.mem_product.mpr ⟨hs_mem, hc_mem⟩⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have hsnd : (toTab u₁).2 = (toTab u₂).2 :=
      congrArg (fun p : Σ _ : ℕ, (Fin (3 * n) → Bool) × (Fin n → Fin 4) => p.2) heq
    have hsc1 := (hst_recover u₁ hu₁).1
    have hsc2 := (hst_recover u₂ hu₂).1
    have hst_eq :
        schenstedPrefix (fun i => if h : i < 3 * n then (u₁ ⟨i, h⟩).1 else 0) (3 * n) =
          schenstedPrefix (fun i => if h : i < 3 * n then (u₂ ⟨i, h⟩).1 else 0) (3 * n) := by
      rw [← hsc1, hsnd, hsc2]
    rw [words321, Finset.mem_filter] at hu₁ hu₂
    have hav1 : ∀ a b c : ℕ, a < b → b < c → c < 3 * n →
        ¬ ((if h : c < 3 * n then (u₁ ⟨c, h⟩).1 else 0) <
            (if h : b < 3 * n then (u₁ ⟨b, h⟩).1 else 0) ∧
          (if h : b < 3 * n then (u₁ ⟨b, h⟩).1 else 0) <
            (if h : a < 3 * n then (u₁ ⟨a, h⟩).1 else 0)) := by
      intro a b c hab hbc hct
      rw [dif_pos hct, dif_pos (by omega), dif_pos (by omega)]
      rintro ⟨hcb, hba⟩
      exact hu₁.2.2 ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hct⟩, hab, hbc, hcb, hba⟩
    have hav2 : ∀ a b c : ℕ, a < b → b < c → c < 3 * n →
        ¬ ((if h : c < 3 * n then (u₂ ⟨c, h⟩).1 else 0) <
            (if h : b < 3 * n then (u₂ ⟨b, h⟩).1 else 0) ∧
          (if h : b < 3 * n then (u₂ ⟨b, h⟩).1 else 0) <
            (if h : a < 3 * n then (u₂ ⟨a, h⟩).1 else 0)) := by
      intro a b c hab hbc hct
      rw [dif_pos hct, dif_pos (by omega), dif_pos (by omega)]
      rintro ⟨hcb, hba⟩
      exact hu₂.2.2 ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hct⟩, hab, hbc, hcb, hba⟩
    ext i
    have hi1 := unschensted_schensted _ (3 * n) hav1 i.1 i.isLt
    have hi2 := unschensted_schensted _ (3 * n) hav2 i.1 i.isLt
    rw [hst_eq, hi2] at hi1
    simpa [i.isLt] using hi1.symm
  · intro p hp
    rcases p with ⟨d, ⟨s, c⟩⟩
    rw [Finset.mem_sigma, Finset.mem_product, mem_range, sytSet, Finset.mem_filter,
      ssytSet, Finset.mem_filter] at hp
    rcases hp with ⟨hd, ⟨_, hpre_s, htot_s⟩, ⟨_, hpre_c, htot_c⟩⟩
    dsimp only at hd hpre_s htot_s hpre_c htot_c
    let st := stOfSC n s c
    have hq1_len : st.2.1.length = ∑ i : Fin (3 * n), if s i = true then 1 else 0 :=
      list_range_filter_bool_len (3 * n) s true
    have hq2_len : st.2.2.length = ∑ i : Fin (3 * n), if s i = false then 1 else 0 :=
      list_range_filter_bool_len (3 * n) s false
    have hq_sum : st.2.1.length + st.2.2.length = 3 * n := by
      rw [hq1_len, hq2_len, ← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin (3 * n), (if s i = true then 1 else 0) + (if s i = false then 1 else 0) = 1 := by
        intro i; cases s i <;> simp
      simp [h1]
    have hr1_len : st.1.1.length = ∑ b : Fin n, (c b).1 :=
      list_flatMap_replicate_len n (fun b => (c b).1)
    have hr2_len : st.1.2.length = ∑ b : Fin n, (3 - (c b).1) :=
      list_flatMap_replicate_len n (fun b => 3 - (c b).1)
    have hr_sum : st.1.1.length + st.1.2.length = 3 * n := by
      rw [hr1_len, hr2_len, ← Finset.sum_add_distrib]
      have h1 : ∀ b : Fin n, (c b).1 + (3 - (c b).1) = 3 := fun b => by omega
      simp [h1]
      ring
    have hlen_eq : st.2.1.length = st.1.1.length ∧ st.2.2.length = st.1.2.length := by
      omega
    have hq1_pw : st.2.1.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have hq2_pw : st.2.2.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have hr1_pw : st.1.1.Pairwise (· ≤ ·) := list_flatMap_replicate_pairwise n (fun a => (c a).1)
    have hr2_pw : st.1.2.Pairwise (· ≤ ·) := list_flatMap_replicate_pairwise n (fun a => 3 - (c a).1)
    have hq_perm : (st.2.1 ++ st.2.2).Perm (List.range (3 * n)) := by
      rw [List.perm_iff_count]
      intro a
      rw [List.count_append]
      by_cases ha : a < 3 * n
      · have ha_cnt : (List.range (3 * n)).count a = 1 :=
          le_antisymm (List.nodup_iff_count_le_one.mp List.nodup_range a)
            (List.count_pos_iff.mpr (List.mem_range.mpr ha))
        rw [ha_cnt]
        have hnd1 : st.2.1.Nodup := List.nodup_range.filter _
        have hnd2 : st.2.2.Nodup := List.nodup_range.filter _
        cases hs : s ⟨a, ha⟩
        · have hm1 : a ∉ st.2.1 := by
            intro hm; dsimp [st, stOfSC] at hm; rw [List.mem_filter, List.mem_range] at hm
            rw [dif_pos ha] at hm; simp [hs] at hm
          have hm2 : a ∈ st.2.2 := by
            dsimp [st, stOfSC]; rw [List.mem_filter, List.mem_range]
            exact ⟨ha, by simp [ha, hs]⟩
          rw [List.count_eq_zero.mpr hm1, zero_add]
          exact le_antisymm (List.nodup_iff_count_le_one.mp hnd2 a) (List.count_pos_iff.mpr hm2)
        · have hm2 : a ∉ st.2.2 := by
            intro hm; dsimp [st, stOfSC] at hm; rw [List.mem_filter, List.mem_range] at hm
            rw [dif_pos ha] at hm; simp [hs] at hm
          have hm1 : a ∈ st.2.1 := by
            dsimp [st, stOfSC]; rw [List.mem_filter, List.mem_range]
            exact ⟨ha, by simp [ha, hs]⟩
          rw [List.count_eq_zero.mpr hm2, add_zero]
          exact le_antisymm (List.nodup_iff_count_le_one.mp hnd1 a) (List.count_pos_iff.mpr hm1)
      · have hm1 : a ∉ st.2.1 := fun hm => ha (List.mem_range.mp (List.mem_filter.mp hm).1)
        have hm2 : a ∉ st.2.2 := fun hm => ha (List.mem_range.mp (List.mem_filter.mp hm).1)
        have hm0 : a ∉ List.range (3 * n) := fun hm => ha (List.mem_range.mp hm)
        rw [List.count_eq_zero.mpr hm1, List.count_eq_zero.mpr hm2, List.count_eq_zero.mpr hm0]
    have htab : isTab (3 * n) st := by
      refine ⟨hr1_pw, hr2_pw, by omega, ?_, hq1_pw, hq2_pw, hlen_eq.1, hlen_eq.2, ?_, hq_perm⟩
      · intro j h1 h2
        let a_val := st.1.2[j]
        have ha_mem : a_val ∈ st.1.2 := List.getElem_mem h2
        have ha_lt : a_val < n := by
          have ha_mem' : a_val ∈ (stOfSC n s c).1.2 := ha_mem
          dsimp [stOfSC] at ha_mem'
          rw [List.mem_flatMap] at ha_mem'
          rcases ha_mem' with ⟨a, ha, hmem⟩
          have han : a < n := List.mem_range.mp ha
          rw [dif_pos han, List.mem_replicate] at hmem
          rcases hmem with ⟨_, rfl⟩
          exact han
        let a : Fin n := ⟨a_val, ha_lt⟩
        have hj_lt2 : j < st.1.2.countP (fun x => decide (x ≤ a.1)) :=
          (pairwise_le_getElem_iff_lt_countP st.1.2 hr2_pw (fun x => decide (x ≤ a.1))
            (fun x y hxy hy => decide_eq_true (le_trans hxy (of_decide_eq_true hy))) j h2).mp
            (decide_eq_true le_rfl)
        have hcount_le : st.1.2.countP (fun x => decide (x ≤ a.1)) ≤
            st.1.1.countP (fun x => decide (x < a.1)) := by
          have h1' : st.1.2.countP (fun x => decide (x ≤ a.1)) =
              ∑ b : Fin n, if b ≤ a then 3 - (c b).1 else 0 := by
            dsimp [st, stOfSC]
            rw [list_flatMap_replicate_countP n (fun b => 3 - (c b).1)]
            refine Finset.sum_congr rfl ?_
            intro b _; simp only [decide_eq_true_iff]; rfl
          have h2' : st.1.1.countP (fun x => decide (x < a.1)) =
              ∑ b : Fin n, if b < a then (c b).1 else 0 := by
            dsimp [st, stOfSC]
            rw [list_flatMap_replicate_countP n (fun b => (c b).1)]
            refine Finset.sum_congr rfl ?_
            intro b _; simp only [decide_eq_true_iff]; rfl
          rw [h1', h2']
          exact hpre_c a
        have hj_lt1 : j < st.1.1.countP (fun x => decide (x < a.1)) := lt_of_lt_of_le hj_lt2 hcount_le
        exact of_decide_eq_true ((pairwise_le_getElem_iff_lt_countP st.1.1 hr1_pw
          (fun x => decide (x < a.1))
          (fun x y hxy hy => decide_eq_true (lt_of_le_of_lt hxy (of_decide_eq_true hy))) j h1).mpr hj_lt1)
      · intro j h1 h2
        let t_val := st.2.2[j]
        have ht_mem : t_val ∈ st.2.2 := List.getElem_mem h2
        have ht_lt : t_val < 3 * n := by
          have ht_mem' : t_val ∈ (stOfSC n s c).2.2 := ht_mem
          dsimp [stOfSC] at ht_mem'
          exact List.mem_range.mp (List.mem_filter.mp ht_mem').1
        have hj_lt2 : j < st.2.2.countP (fun i => decide (i < t_val + 1)) :=
          (pairwise_le_getElem_iff_lt_countP st.2.2 (hq2_pw.imp (fun h => le_of_lt h))
            (fun i => decide (i < t_val + 1))
            (fun x y hxy hy => decide_eq_true (lt_of_le_of_lt hxy (of_decide_eq_true hy))) j h2).mp
            (decide_eq_true (Nat.lt_succ_self _))
        have hcount_le : st.2.2.countP (fun i => decide (i < t_val + 1)) ≤
            st.2.1.countP (fun i => decide (i < t_val + 1)) := by
          dsimp [st, stOfSC]
          rw [list_range_filter_bool_countP (3 * n) (t_val + 1) s false,
            list_range_filter_bool_countP (3 * n) (t_val + 1) s true]
          exact hpre_s (t_val + 1) ht_lt
        have hj_lt1 : j < st.2.1.countP (fun i => decide (i < t_val + 1)) := lt_of_lt_of_le hj_lt2 hcount_le
        have hlt_succ : st.2.1[j] < t_val + 1 :=
          of_decide_eq_true ((pairwise_le_getElem_iff_lt_countP st.2.1 (hq1_pw.imp (fun h => le_of_lt h))
            (fun i => decide (i < t_val + 1))
            (fun x y hxy hy => decide_eq_true (lt_of_le_of_lt hxy (of_decide_eq_true hy))) j h1).mpr hj_lt1)
        have hne : st.2.1[j] ≠ t_val := by
          intro heq
          have hm1 : st.2.1[j] ∈ st.2.1 := List.getElem_mem h1
          have hnd : (st.2.1 ++ st.2.2).Nodup := hq_perm.nodup_iff.mpr List.nodup_range
          exact (List.nodup_append.mp hnd).2.2 _ hm1 _ ht_mem heq
        omega
    obtain ⟨hav_u, hpre_u, hperm_u⟩ := unschensted_inv (3 * n) st htab
    let uN := unschensted (3 * n) st
    have huN_lt : ∀ i : Fin (3 * n), uN i.1 < n := by
      intro i
      have hmem : uN i.1 ∈ st.1.1 ++ st.1.2 :=
        hperm_u.mem_iff.mpr (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.isLt, rfl⟩)
      rw [List.mem_append] at hmem
      rcases hmem with h1 | h2
      · dsimp [st, stOfSC] at h1
        rw [List.mem_flatMap] at h1
        rcases h1 with ⟨a, ha, hrep⟩
        have han : a < n := List.mem_range.mp ha
        rw [dif_pos han, List.mem_replicate] at hrep
        omega
      · dsimp [st, stOfSC] at h2
        rw [List.mem_flatMap] at h2
        rcases h2 with ⟨a, ha, hrep⟩
        have han : a < n := List.mem_range.mp ha
        rw [dif_pos han, List.mem_replicate] at hrep
        omega
    let u : Fin (3 * n) → Fin n := fun i => ⟨uN i.1, huN_lt i⟩
    have hu_eq : ∀ i < 3 * n, (if h : i < 3 * n then (u ⟨i, h⟩).1 else 0) = uN i := by
      intro i hi
      rw [dif_pos hi]
    have hpre_eq : schenstedPrefix (fun i => if h : i < 3 * n then (u ⟨i, h⟩).1 else 0) (3 * n) = st := by
      rw [schenstedPrefix_congr _ uN (3 * n) hu_eq]
      exact hpre_u
    have hu_mem : u ∈ words321 n := by
      rw [words321, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro a
        rw [← list_map_count_eq_card_filter n u a]
        have hmap_eq : ((List.range (3 * n)).map (fun i => if h : i < 3 * n then (u ⟨i, h⟩).1 else 0)) =
            (List.range (3 * n)).map uN :=
          List.map_congr_left (fun i hi => hu_eq i (List.mem_range.mp hi))
        rw [hmap_eq, ← hperm_u.count_eq, List.count_append]
        dsimp [st, stOfSC]
        rw [list_flatMap_replicate_count n (fun x => (c x).1),
          list_flatMap_replicate_count n (fun x => 3 - (c x).1), dif_pos a.isLt, dif_pos a.isLt]
        omega
      · rintro ⟨i, j, k, hij, hjk, hkj, hji⟩
        exact hav_u i.1 j.1 k.1 hij hjk k.isLt ⟨hkj, hji⟩
    refine ⟨u, hu_mem, ?_⟩
    have hd_eq : (toTab u).1 = d := by
      dsimp [toTab]
      rw [hpre_eq]
      omega
    have hs_eq : (toTab u).2.1 = s := by
      ext i
      dsimp [toTab]
      rw [hpre_eq]
      by_cases hsi : s i = true
      · rw [hsi]
        refine decide_eq_true ?_
        dsimp [st, stOfSC]
        rw [List.mem_filter, List.mem_range]
        exact ⟨i.isLt, by simp [i.isLt, hsi]⟩
      · have hsf : s i = false := Bool.eq_false_iff.mpr hsi
        rw [hsf]
        refine decide_eq_false ?_
        dsimp [st, stOfSC]
        rw [List.mem_filter, List.mem_range]
        simp [i.isLt, hsf]
    have hc_eq : (toTab u).2.2 = c := by
      ext a
      dsimp [toTab]
      rw [hpre_eq]
      dsimp [st, stOfSC]
      rw [list_flatMap_replicate_count n (fun x => (c x).1), dif_pos a.isLt]
      have hca : (c a).1 ≤ 3 := by omega
      exact min_eq_right hca
    refine Sigma.ext hd_eq ?_
    exact heq_iff_eq.mpr (Prod.ext hs_eq hc_eq)

private lemma wordCount_eq_moment (n : ℕ) : (wordCount n : ℝ) = moment n := by
  rw [wordCount_eq_words321_card, words321_card_eq, ← su2_sum_eq_moment_sum n]
  push_cast
  rfl

end OMA.A266736Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a266736.main := by
  intro n
  exact ⟨OMA.A266736Proof.wordCount_eq_moment n,
    OMA.A266736Proof.moment_eq_catalan_mul_gauss n⟩
