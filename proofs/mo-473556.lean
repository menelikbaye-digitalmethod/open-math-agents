import OMAStatements.S_mo_473556

open MeasureTheory Filter intervalIntegral Real
open scoped Topology

namespace MO473556Proof

private lemma integral_sin_pow_half_pi (m : ℕ) :
    ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) =
      (4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m + 1) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hred := integral_sin_pow (a := 0) (b := Real.pi / 2) (n := 2 * m + 1)
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, hred]
    simp only [Real.sin_zero, Real.cos_pi_div_two, mul_zero, sub_zero]
    rw [ih]
    have hfact : (Nat.factorial (2 * (m + 1) + 1) : ℝ) = (2 * m + 3 : ℝ) * (2 * m + 2 : ℝ) * (Nat.factorial (2 * m + 1) : ℝ) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ]
      push_cast; ring
    have hfacm : ((Nat.factorial (m + 1) : ℝ)) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, hfact, hfacm, pow_succ]
    push_cast
    field_simp
    ring

private lemma integral_cos_pow_zero_pi_odd (m : ℕ) :
    ∫ β in (0 : ℝ)..Real.pi, Real.cos β ^ (2 * m + 1) = 0 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun β => Real.cos β ^ (2 * m + 1)) Real.pi (a := 0) (b := Real.pi)
  have h_eq : ∫ β in (0 : ℝ)..Real.pi, Real.cos (Real.pi - β) ^ (2 * m + 1) =
      -∫ β in (0 : ℝ)..Real.pi, Real.cos β ^ (2 * m + 1) := by
    simp_rw [Real.cos_pi_sub, Odd.neg_pow ⟨m, rfl⟩, intervalIntegral.integral_neg]
  rw [sub_zero, sub_self] at hcomp
  linarith

private lemma integral_cos_pow_neg_pi_pi_odd (m : ℕ) :
    ∫ β in -Real.pi..Real.pi, Real.cos β ^ (2 * m + 1) = 0 := by
  have h_even : ∫ β in -Real.pi..0, Real.cos β ^ (2 * m + 1) =
      ∫ β in (0 : ℝ)..Real.pi, Real.cos β ^ (2 * m + 1) := by
    have hs := intervalIntegral.integral_comp_neg (fun β => Real.cos β ^ (2 * m + 1))
      (a := 0) (b := Real.pi)
    simpa [Real.cos_neg, neg_zero] using hs.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) 0)
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
    h_even, integral_cos_pow_zero_pi_odd m, add_zero]

private lemma integral_cos_pow_neg_pi_pi_even (m : ℕ) :
    ∫ β in -Real.pi..Real.pi, Real.cos β ^ (2 * m) =
      2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2) := by
  have h_symm : ∫ β in -Real.pi..Real.pi, Real.cos β ^ (2 * m) =
      2 * ∫ β in (0 : ℝ)..Real.pi, Real.cos β ^ (2 * m) := by
    have h_even : ∫ β in -Real.pi..0, Real.cos β ^ (2 * m) =
        ∫ β in (0 : ℝ)..Real.pi, Real.cos β ^ (2 * m) := by
      have hs := intervalIntegral.integral_comp_neg (fun β => Real.cos β ^ (2 * m))
        (a := 0) (b := Real.pi)
      simpa [Real.cos_neg, neg_zero] using hs.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) 0)
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi), h_even, ← two_mul]
  rw [h_symm]
  have h_half : ∀ n : ℕ, ∫ β in (0 : ℝ)..Real.pi, Real.cos β ^ (2 * n) =
      Real.pi * (Nat.factorial (2 * n) : ℝ) / ((4 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hred := integral_cos_pow (a := 0) (b := Real.pi) (n := 2 * n)
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, hred]
      simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_self, zero_div, zero_add]
      rw [ih]
      have hfact : (Nat.factorial (2 * (n + 1)) : ℝ) = (2 * n + 2 : ℝ) * (2 * n + 1 : ℝ) * (Nat.factorial (2 * n) : ℝ) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hfacm : ((Nat.factorial (n + 1) : ℝ)) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [show 2 * n + 2 = 2 * (n + 1) by ring, hfact, hfacm, pow_succ]
      push_cast
      field_simp
      ring
  rw [h_half m]
  ring

private lemma sphere_avg_cos_eq_sinc (z : ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi / 2, ∫ β in -Real.pi..Real.pi,
      Real.sin φ * Real.cos (z * Real.sin φ * Real.cos β) = 2 * Real.pi * Real.sinc z := by
  have h_term : ∀ φ : ℝ,
      ∫ β in -Real.pi..Real.pi, Real.sin φ * Real.cos (z * Real.sin φ * Real.cos β) =
        ∑' m : ℕ, (-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) *
          Real.sin φ * (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
    intro φ
    rw [intervalIntegral.integral_const_mul]
    have h_hasSum : ∀ β : ℝ, HasSum (fun m : ℕ =>
        (-1 : ℝ) ^ m * (z * Real.sin φ * Real.cos β) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ))
        (Real.cos (z * Real.sin φ * Real.cos β)) :=
      fun β => Real.hasSum_cos _
    have h_tsum : ∀ β : ℝ, Real.cos (z * Real.sin φ * Real.cos β) =
        ∑' m : ℕ, (-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) *
          Real.cos β ^ (2 * m) := by
      intro β
      rw [(h_hasSum β).tsum_eq.symm]
      congr 1; ext m; rw [mul_pow]; ring
    have h_swap : ∫ β in -Real.pi..Real.pi, Real.cos (z * Real.sin φ * Real.cos β) =
        ∑' m : ℕ, ∫ β in -Real.pi..Real.pi,
          (-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.cos β ^ (2 * m) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      simp_rw [h_tsum, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      refine (integral_tsum_of_summable_integral_norm ?_ ?_).symm
      · intro m
        exact (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi).1
      · have h_bd : ∀ m : ℕ, ∫ β in Set.Ioc (-Real.pi) Real.pi,
            ‖(-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.cos β ^ (2 * m)‖ ≤
            (2 * Real.pi) * (|z * Real.sin φ| ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
          intro m
          have h_pt : ∀ β ∈ Set.Ioc (-Real.pi) Real.pi,
              ‖(-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.cos β ^ (2 * m)‖ ≤
                |z * Real.sin φ| ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
            intro β _
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
              one_mul, Nat.abs_cast, abs_pow, abs_pow]
            refine mul_le_of_le_one_right (by positivity) ?_
            exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one β)
          calc ∫ β in Set.Ioc (-Real.pi) Real.pi,
                ‖(-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.cos β ^ (2 * m)‖
              ≤ ∫ _ in Set.Ioc (-Real.pi) Real.pi, |z * Real.sin φ| ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
                refine setIntegral_mono_on ?_ (integrableOn_const (hs := by simp [Real.volume_Ioc]))
                  measurableSet_Ioc h_pt
                exact ((Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi).1).norm
            _ = (2 * Real.pi) * (|z * Real.sin φ| ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
                simp only [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
                  Real.volume_Ioc]
                rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
                ring
        have h_sum_bd : Summable fun m : ℕ =>
            (2 * Real.pi) * (|z * Real.sin φ| ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
          refine Summable.mul_left _ ?_
          have hexp := Real.summable_pow_div_factorial |z * Real.sin φ|
          exact hexp.comp_injective (fun a b h => by omega)
        exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) h_bd h_sum_bd
    rw [h_swap]
    have h_term_m : ∀ m : ℕ,
        Real.sin φ * ∫ β in -Real.pi..Real.pi,
          (-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.cos β ^ (2 * m) =
        (-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.sin φ *
          (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
      intro m
      rw [intervalIntegral.integral_const_mul, integral_cos_pow_neg_pi_pi_even m]
      ring
    rw [← tsum_mul_left]
    congr 1; ext m; exact h_term_m m
  simp_rw [h_term]
  have h_swap_phi : ∫ φ in (0 : ℝ)..Real.pi / 2,
      ∑' m : ℕ, (-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.sin φ *
        (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) =
      ∑' m : ℕ, ∫ φ in (0 : ℝ)..Real.pi / 2,
        (-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.sin φ *
          (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    refine (integral_tsum_of_summable_integral_norm ?_ ?_).symm
    · intro m
      exact (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)).1
    · have h_bd : ∀ m : ℕ, ∫ φ in Set.Ioc (0 : ℝ) (Real.pi / 2),
          ‖(-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.sin φ *
            (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2))‖ ≤
          (Real.pi / 2) * (2 * Real.pi) * (|z| ^ (2 * m) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
        intro m
        have h_pt : ∀ φ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
            ‖(-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.sin φ *
              (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2))‖ ≤
              (2 * Real.pi) * (|z| ^ (2 * m) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
          intro φ _
          have hfact_pos : (0 : ℝ) < (Nat.factorial (2 * m) : ℝ) := by positivity
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul, Nat.abs_cast, abs_pow, abs_mul]
          have hs1 : |Real.sin φ| ^ (2 * m) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one φ)
          have hs2 : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
          have h_simp : |z| ^ (2 * m) * |Real.sin φ| ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * |Real.sin φ| *
              |(2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2))| ≤
              |z| ^ (2 * m) * 1 / (Nat.factorial (2 * m) : ℝ) * 1 *
                (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
            rw [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (Nat.factorial (2 * m) : ℝ) /
              ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2))]
            gcongr
          rw [mul_pow]
          refine h_simp.trans_eq ?_
          field_simp [hfact_pos.ne']
        calc ∫ φ in Set.Ioc (0 : ℝ) (Real.pi / 2),
              ‖(-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.sin φ *
                (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2))‖
            ≤ ∫ _ in Set.Ioc (0 : ℝ) (Real.pi / 2),
                (2 * Real.pi) * (|z| ^ (2 * m) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
              refine setIntegral_mono_on ?_ (integrableOn_const (hs := by simp [Real.volume_Ioc]))
                measurableSet_Ioc h_pt
              exact ((Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)).1).norm
          _ = (Real.pi / 2) * (2 * Real.pi) * (|z| ^ (2 * m) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
              simp only [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
                Real.volume_Ioc]
              rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
              ring
      have h_sum_bd : Summable fun m : ℕ =>
          (Real.pi / 2) * (2 * Real.pi) * (|z| ^ (2 * m) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
        refine Summable.mul_left _ ?_
        have h_le : ∀ m : ℕ, |z| ^ (2 * m) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2) ≤
            (|z| ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) := by
          intro m
          have hm1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
          rw [pow_mul, div_pow]
          have : (|z| ^ 2) ^ m / (4 : ℝ) ^ m / (Nat.factorial m : ℝ) = (|z| ^ 2) ^ m / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ)) := by
            ring
          rw [this]
          gcongr
          exact le_self_pow₀ hm1 two_ne_zero
        exact Summable.of_nonneg_of_le (fun _ => by positivity) h_le
          (Real.summable_pow_div_factorial _)
      exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) h_bd h_sum_bd
  rw [h_swap_phi]
  have h_eval : ∀ m : ℕ,
      ∫ φ in (0 : ℝ)..Real.pi / 2,
        (-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.sin φ *
          (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) =
      (2 * Real.pi) * ((-1 : ℝ) ^ m * z ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) := by
    intro m
    have h_rew : (fun φ : ℝ =>
        (-1 : ℝ) ^ m * (z * Real.sin φ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * Real.sin φ *
          (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2))) =
        (fun φ : ℝ =>
          ((-1 : ℝ) ^ m * z ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) *
            (2 * Real.pi * (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2))) *
            Real.sin φ ^ (2 * m + 1)) := by
      ext φ; rw [mul_pow, pow_succ]; ring
    rw [h_rew, intervalIntegral.integral_const_mul, integral_sin_pow_half_pi m]
    have h2m_ne : (Nat.factorial (2 * m) : ℝ) ≠ 0 := by positivity
    have h4m_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hmf_ne : (Nat.factorial m : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [h2m_ne, h4m_ne, hmf_ne]
  simp_rw [h_eval, tsum_mul_left]
  congr 1
  by_cases hz : z = 0
  · subst hz
    have : (fun m : ℕ => (-1 : ℝ) ^ m * (0 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) =
        fun m => if m = 0 then 1 else 0 := by
      ext m; rcases m with _ | m <;> simp
    rw [this, tsum_ite_eq, Real.sinc_zero]
  · rw [Real.sinc_of_ne_zero hz, Real.sin_eq_tsum]
    have h_mul : (∑' m : ℕ, (-1 : ℝ) ^ m * z ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * z =
        ∑' m : ℕ, (-1 : ℝ) ^ m * z ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
      rw [← tsum_mul_right]
      congr 1; ext m; rw [pow_succ]; ring
    exact (eq_div_iff hz).mpr h_mul

private lemma integral_sin_cos_neg_pi_pi (c : ℝ) :
    ∫ β in -Real.pi..Real.pi, Real.sin (c * Real.cos β) = 0 := by
  have h0 : ∫ β in (0 : ℝ)..Real.pi, Real.sin (c * Real.cos β) = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun β => Real.sin (c * Real.cos β)) Real.pi (a := 0) (b := Real.pi)
    have h_eq : ∫ β in (0 : ℝ)..Real.pi, Real.sin (c * Real.cos (Real.pi - β)) =
        -∫ β in (0 : ℝ)..Real.pi, Real.sin (c * Real.cos β) := by
      simp_rw [Real.cos_pi_sub, mul_neg, Real.sin_neg, intervalIntegral.integral_neg]
    rw [sub_zero, sub_self] at hcomp
    linarith
  have h_even : ∫ β in -Real.pi..0, Real.sin (c * Real.cos β) =
      ∫ β in (0 : ℝ)..Real.pi, Real.sin (c * Real.cos β) := by
    have hs := intervalIntegral.integral_comp_neg (fun β => Real.sin (c * Real.cos β))
      (a := 0) (b := Real.pi)
    simpa [Real.cos_neg, neg_zero] using hs.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) 0)
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi), h_even, h0, add_zero]

private lemma integral_cos_cos_neg_pi_pi_eq_J0 (z : ℝ) :
    ∫ α in -Real.pi..Real.pi, Real.cos (z * Real.cos α) = 2 * Real.pi * OMA.S_mo_473556.J0 z := by
  have h_even : ∫ α in -Real.pi..0, Real.cos (z * Real.cos α) =
      ∫ α in (0 : ℝ)..Real.pi, Real.cos (z * Real.cos α) := by
    have hs := intervalIntegral.integral_comp_neg (fun α => Real.cos (z * Real.cos α))
      (a := 0) (b := Real.pi)
    simpa [Real.cos_neg, neg_zero] using hs.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) 0)
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi), h_even, two_mul,
    OMA.S_mo_473556.J0]
  field_simp [Real.pi_ne_zero]

private lemma sphere_avg_cexp_eq_sinc (u v t : ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi / 2, ∫ β in -Real.pi..Real.pi,
      (Real.sin φ : ℂ) * Complex.exp (-Complex.I * t * Real.sin φ * (u * Real.cos β + v * Real.sin β)) =
      ((2 * Real.pi * Real.sinc (t * Real.sqrt (u ^ 2 + v ^ 2)) : ℝ) : ℂ) := by
  let x := Real.sqrt (u ^ 2 + v ^ 2)
  have h_rot : ∀ φ : ℝ,
      ∫ β in -Real.pi..Real.pi,
        (Real.sin φ : ℂ) * Complex.exp (-Complex.I * t * Real.sin φ * (u * Real.cos β + v * Real.sin β)) =
      ∫ β in -Real.pi..Real.pi,
        (Real.sin φ : ℂ) * Complex.exp (-Complex.I * t * Real.sin φ * (x * Real.cos β)) := by
    intro φ
    by_cases hxy : u = 0 ∧ v = 0
    · simp [x, hxy.1, hxy.2]
    · have hx_pos : 0 < x := by
        refine Real.sqrt_pos.mpr ?_
        rcases not_and_or.mp hxy with hu | hv <;> positivity
      let zC : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
      have hzC_norm : ‖zC‖ = x := by
        rw [Complex.norm_def, Complex.normSq_add_mul_I]
      let α := Complex.arg zC
      have hu_eq : u = x * Real.cos α := by
        have := Complex.norm_mul_cos_arg zC
        rw [hzC_norm] at this
        simpa [zC] using this.symm
      have hv_eq : v = x * Real.sin α := by
        have := Complex.norm_mul_sin_arg zC
        rw [hzC_norm] at this
        simpa [zC] using this.symm
      have h_ang : ∀ β : ℝ, u * Real.cos β + v * Real.sin β = x * Real.cos (β - α) := by
        intro β
        rw [hu_eq, hv_eq, Real.cos_sub]
        ring
      have h_angC : ∀ β : ℝ, (u : ℂ) * (Real.cos β : ℂ) + (v : ℂ) * (Real.sin β : ℂ) =
          (x : ℂ) * (Real.cos (β - α) : ℂ) := fun β => by exact_mod_cast h_ang β
      simp_rw [h_angC]
      let F : ℝ → ℂ := fun β =>
        (Real.sin φ : ℂ) * Complex.exp (-Complex.I * t * Real.sin φ * (x * Real.cos β))
      have h_per : Function.Periodic F (2 * Real.pi) := by
        intro β
        simp only [F, Real.cos_add_two_pi]
      have hcomp := intervalIntegral.integral_comp_sub_right F α (a := -Real.pi) (b := Real.pi)
      change ∫ β in -Real.pi..Real.pi, F (β - α) = ∫ β in -Real.pi..Real.pi, F β
      rw [hcomp, show Real.pi - α = (-Real.pi - α) + 2 * Real.pi by ring]
      have hadd := h_per.intervalIntegral_add_eq (-Real.pi - α) (-Real.pi)
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hadd
      exact hadd
  simp_rw [h_rot]
  have h_re_im : ∀ φ : ℝ,
      ∫ β in -Real.pi..Real.pi,
        (Real.sin φ : ℂ) * Complex.exp (-Complex.I * t * Real.sin φ * (x * Real.cos β)) =
      ((∫ β in -Real.pi..Real.pi, Real.sin φ * Real.cos (t * x * Real.sin φ * Real.cos β) : ℝ) : ℂ) := by
    intro φ
    have hint : IntervalIntegrable (fun β => (Real.sin φ : ℂ) *
        Complex.exp (-Complex.I * t * Real.sin φ * (x * Real.cos β))) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi
    have h_fn_re : ∀ β : ℝ,
        ((Real.sin φ : ℂ) * Complex.exp (-Complex.I * t * Real.sin φ * (x * Real.cos β))).re =
        Real.sin φ * Real.cos (t * x * Real.sin φ * Real.cos β) := by
      intro β
      have hang : -Complex.I * t * Real.sin φ * (x * Real.cos β) =
          ((-(t * x * Real.sin φ * Real.cos β) : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring
      rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
    have h_fn_im : ∀ β : ℝ,
        ((Real.sin φ : ℂ) * Complex.exp (-Complex.I * t * Real.sin φ * (x * Real.cos β))).im =
        -Real.sin φ * Real.sin (t * x * Real.sin φ * Real.cos β) := by
      intro β
      have hang : -Complex.I * t * Real.sin φ * (x * Real.cos β) =
          ((-(t * x * Real.sin φ * Real.cos β) : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring
      rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_mul, zero_add]
      ring
    have hre : (∫ β in -Real.pi..Real.pi, (Real.sin φ : ℂ) *
        Complex.exp (-Complex.I * t * Real.sin φ * (x * Real.cos β))).re =
        ∫ β in -Real.pi..Real.pi, Real.sin φ * Real.cos (t * x * Real.sin φ * Real.cos β) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
      exact intervalIntegral.integral_congr fun β _ => h_fn_re β
    have him : (∫ β in -Real.pi..Real.pi, (Real.sin φ : ℂ) *
        Complex.exp (-Complex.I * t * Real.sin φ * (x * Real.cos β))).im = 0 := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
      simp_rw [Complex.imCLM_apply, h_fn_im, intervalIntegral.integral_const_mul,
        integral_sin_cos_neg_pi_pi (t * x * Real.sin φ), mul_zero]
    exact Complex.ext (hre.trans (Complex.ofReal_re _).symm) (him.trans (Complex.ofReal_im _).symm)
  simp_rw [h_re_im]
  simp_rw [← Complex.ofRealCLM_apply]
  rw [Complex.ofRealCLM.intervalIntegral_comp_comm
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)), Complex.ofRealCLM_apply]
  congr 1
  exact sphere_avg_cos_eq_sinc (t * x)

private noncomputable def U (a t r : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), OMA.S_mo_473556.J0 (r * x) * Real.exp (-a * x ^ 2) * Real.sin (t * x)

private lemma J0_abs_le_one (z : ℝ) : |OMA.S_mo_473556.J0 z| ≤ 1 := by
  rw [OMA.S_mo_473556.J0, abs_mul, abs_inv, abs_of_pos Real.pi_pos]
  have h_le : |∫ θ in (0 : ℝ)..Real.pi, Real.cos (z * Real.cos θ)| ≤ Real.pi := by
    calc |∫ θ in (0 : ℝ)..Real.pi, Real.cos (z * Real.cos θ)|
        ≤ ∫ θ in (0 : ℝ)..Real.pi, |Real.cos (z * Real.cos θ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le
            (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
            intervalIntegrable_const fun θ _ => Real.abs_cos_le_one _
      _ = Real.pi := by simp
  calc Real.pi⁻¹ * |∫ θ in (0 : ℝ)..Real.pi, Real.cos (z * Real.cos θ)|
      ≤ Real.pi⁻¹ * Real.pi := by gcongr
    _ = 1 := inv_mul_cancel₀ Real.pi_ne_zero

private lemma continuous_J0 : Continuous OMA.S_mo_473556.J0 := by
  have h_eq : OMA.S_mo_473556.J0 = fun z =>
      Real.pi⁻¹ * ∫ θ in Set.Ioc 0 Real.pi, Real.cos (z * Real.cos θ) := by
    ext z
    rw [OMA.S_mo_473556.J0, intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [h_eq]
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro z; exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro z; filter_upwards with θ; rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  · exact integrableOn_const (hs := by simp [Real.volume_Ioc])
  · filter_upwards with θ
    exact Real.continuous_cos.comp (continuous_id.mul continuous_const)

private lemma integrable_exp_neg_mul_sq (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) := by
  have h := integrable_cexp_neg_mul_sq (b := (a : ℂ)) (by simpa using ha)
  refine h.norm.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.norm_exp]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]

private lemma integrable_mul_exp_neg_mul_sq_Ioi (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-a * x ^ 2)) (Set.Ioi 0) := by
  let C := max 1 (a / 2)⁻¹
  refine ((integrable_exp_neg_mul_sq (a / 2) (by positivity)).const_mul C |>.integrableOn).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := hx.out.le
    have h_exp : (a / 2) * x ^ 2 + 1 ≤ Real.exp ((a / 2) * x ^ 2) :=
      Real.add_one_le_exp ((a / 2) * x ^ 2)
    have h_x : x ≤ C * Real.exp ((a / 2) * x ^ 2) := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have h1 : (1 : ℝ) ≤ Real.exp ((a / 2) * x ^ 2) := by
          have : 0 ≤ (a / 2) * x ^ 2 := by positivity
          linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
        calc x ≤ 1 * 1 := by linarith
          _ ≤ C * Real.exp ((a / 2) * x ^ 2) := by gcongr; exact le_max_left _ _
      · have hx2 : x ≤ x ^ 2 := by nlinarith
        have h2 : x ^ 2 ≤ (a / 2)⁻¹ * Real.exp ((a / 2) * x ^ 2) := by
          have hpos : 0 < a / 2 := by positivity
          calc x ^ 2 = (a / 2)⁻¹ * ((a / 2) * x ^ 2) := by field_simp [hpos.ne']
            _ ≤ (a / 2)⁻¹ * Real.exp ((a / 2) * x ^ 2) := by gcongr; linarith [h_exp]
        calc x ≤ x ^ 2 := hx2
          _ ≤ (a / 2)⁻¹ * Real.exp ((a / 2) * x ^ 2) := h2
          _ ≤ C * Real.exp ((a / 2) * x ^ 2) := by gcongr; exact le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx0 (Real.exp_pos _).le)]
    calc x * Real.exp (-a * x ^ 2)
        ≤ (C * Real.exp ((a / 2) * x ^ 2)) * Real.exp (-a * x ^ 2) := by gcongr
      _ = C * Real.exp (-(a / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring

private lemma U_integrableOn_Ioi (a t r : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ =>
      OMA.S_mo_473556.J0 (r * x) * Real.exp (-a * x ^ 2) * Real.sin (t * x)) (Set.Ioi 0) := by
  refine ((integrable_exp_neg_mul_sq a ha).integrableOn).mono' ?_ ?_
  · exact (continuous_J0.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop)) |>.mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |OMA.S_mo_473556.J0 (r * x)| * Real.exp (-a * x ^ 2) * |Real.sin (t * x)|
        ≤ 1 * Real.exp (-a * x ^ 2) * 1 := by
          gcongr
          · exact J0_abs_le_one _
          · exact Real.abs_sin_le_one _
      _ = Real.exp (-a * x ^ 2) := by ring

private lemma U_eq_double_integral (a t r : ℝ) (ha : 0 < a) :
    U a t r = t / (4 * Real.pi * a) *
      ∫ φ in (0 : ℝ)..Real.pi / 2, ∫ β in -Real.pi..Real.pi,
        Real.sin φ * Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β +
          t ^ 2 * Real.sin φ ^ 2) / (4 * a)) := by
  let μ_φ : Measure ℝ := volume.restrict (Set.Ioc 0 (Real.pi / 2))
  let μ_β : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let μ_ang : Measure (ℝ × ℝ) := μ_φ.prod μ_β
  have : IsFiniteMeasure μ_φ := ⟨by simp [μ_φ, Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
  have : IsFiniteMeasure μ_β := ⟨by simp [μ_β, Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
  have : IsFiniteMeasure μ_ang := Measure.prod.instIsFiniteMeasure _ _
  have h_ang_eq : μ_ang = volume.restrict (Set.Ioc 0 (Real.pi / 2) ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
    dsimp [μ_ang, μ_φ, μ_β]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  let G : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun uv φβ =>
    Complex.exp (-((a : ℂ) * ((uv.1 : ℂ) ^ 2 + (uv.2 : ℂ) ^ 2)) + Complex.I * r * uv.1) *
      (t : ℂ) * (Real.sin φβ.1 : ℂ) *
      Complex.exp (-Complex.I * t * Real.sin φβ.1 *
        (uv.1 * Real.cos φβ.2 + uv.2 * Real.sin φβ.2))
  have hG_int : Integrable (Function.uncurry G) ((volume : Measure (ℝ × ℝ)).prod μ_ang) := by
    have h_meas : AEStronglyMeasurable (Function.uncurry G) ((volume : Measure (ℝ × ℝ)).prod μ_ang) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have h_uv : Integrable (fun uv : ℝ × ℝ => |t| * Real.exp (-a * (uv.1 ^ 2 + uv.2 ^ 2)))
        (volume : Measure (ℝ × ℝ)) := by
      have h1 : Integrable (fun u : ℝ => |t| * Real.exp (-a * u ^ 2)) :=
        (integrable_exp_neg_mul_sq a ha).const_mul |t|
      have h2 : Integrable (fun v : ℝ => Real.exp (-a * v ^ 2)) := integrable_exp_neg_mul_sq a ha
      rw [Measure.volume_eq_prod]
      exact (h1.mul_prod h2).congr (Eventually.of_forall fun uv => by
        dsimp only; rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    refine (h_uv.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) μ_ang)).mono'
      h_meas ?_
    filter_upwards with ⟨⟨u, v⟩, ⟨φ, β⟩⟩
    simp only [Function.uncurry_apply_pair, G, norm_mul, Complex.norm_exp, Complex.norm_real]
    have hre1 : (-((a : ℂ) * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) + Complex.I * r * u).re =
        -a * (u ^ 2 + v ^ 2) := by
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        ← Complex.ofReal_neg, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hre2 : (-Complex.I * t * Real.sin φ * (u * Real.cos β + v * Real.sin β)).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre1, hre2, Real.exp_zero, mul_one, Real.norm_eq_abs]
    calc Real.exp (-a * (u ^ 2 + v ^ 2)) * |t| * |Real.sin φ|
        ≤ Real.exp (-a * (u ^ 2 + v ^ 2)) * |t| * 1 := by gcongr; exact Real.abs_sin_le_one φ
      _ = |t| * Real.exp (-a * (u ^ 2 + v ^ 2)) * 1 := by ring
  have h_swap := integral_integral_swap hG_int
  have h_polar : ∫ uv : ℝ × ℝ, ∫ φβ : ℝ × ℝ, G uv φβ ∂μ_ang =
      ((4 * Real.pi ^ 2 * U a t r : ℝ) : ℂ) := by
    have h_inner : ∀ uv : ℝ × ℝ, ∫ φβ : ℝ × ℝ, G uv φβ ∂μ_ang =
        Complex.exp (-((a : ℂ) * ((uv.1 : ℂ) ^ 2 + (uv.2 : ℂ) ^ 2)) + Complex.I * r * uv.1) *
          (t : ℂ) * ((2 * Real.pi * Real.sinc (t * Real.sqrt (uv.1 ^ 2 + uv.2 ^ 2)) : ℝ) : ℂ) := by
      intro ⟨u, v⟩
      have h_fact : (fun φβ : ℝ × ℝ => G (u, v) φβ) =
          fun φβ : ℝ × ℝ =>
            (Complex.exp (-((a : ℂ) * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) + Complex.I * r * u) * (t : ℂ)) *
              ((Real.sin φβ.1 : ℂ) *
                Complex.exp (-Complex.I * t * Real.sin φβ.1 * (u * Real.cos φβ.2 + v * Real.sin φβ.2))) := by
        ext ⟨φ, β⟩; ring
      rw [h_fact, MeasureTheory.integral_const_mul]
      congr 1
      have h_int_ang : Integrable (fun φβ : ℝ × ℝ => (Real.sin φβ.1 : ℂ) *
          Complex.exp (-Complex.I * t * Real.sin φβ.1 * (u * Real.cos φβ.2 + v * Real.sin φβ.2))) μ_ang := by
        refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards with ⟨φ, β⟩
        rw [norm_mul, Complex.norm_real, Complex.norm_exp]
        have hre : (-Complex.I * t * Real.sin φ * (u * Real.cos β + v * Real.sin β)).re = 0 := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        rw [hre, Real.exp_zero, mul_one, Real.norm_eq_abs]
        exact Real.abs_sin_le_one φ
      rw [MeasureTheory.integral_prod _ h_int_ang]
      dsimp only [μ_φ, μ_β]
      simp_rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
      exact sphere_avg_cexp_eq_sinc u v t
    simp_rw [h_inner]
    rw [← integral_comp_polarCoord_symm, polarCoord_target]
    simp_rw [polarCoord_symm_apply]
    have h_int_pol : IntegrableOn (fun p : ℝ × ℝ =>
        p.1 • (Complex.exp (-((a : ℂ) * ((p.1 * Real.cos p.2 : ℝ) ^ 2 +
            (p.1 * Real.sin p.2 : ℝ) ^ 2)) + Complex.I * r * (p.1 * Real.cos p.2 : ℝ)) *
          (t : ℂ) * ((2 * Real.pi * Real.sinc (t * Real.sqrt ((p.1 * Real.cos p.2) ^ 2 +
            (p.1 * Real.sin p.2) ^ 2)) : ℝ) : ℂ)))
        (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have h_maj : IntegrableOn (fun p : ℝ × ℝ => (2 * Real.pi * |t|) * (p.1 * Real.exp (-a * p.1 ^ 2)))
          (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
        have h1 : IntegrableOn (fun x : ℝ => (2 * Real.pi * |t|) * (x * Real.exp (-a * x ^ 2))) (Set.Ioi 0) :=
          (integrable_mul_exp_neg_mul_sq_Ioi a ha).const_mul _
        have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) :=
          integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        simpa using h1.mul_prod h2
      refine h_maj.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      have h_ae : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi),
          p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
      filter_upwards [h_ae] with ⟨x, α⟩ hx
      have hx_pos : 0 < x := hx.1
      rw [Complex.real_smul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx_pos, Complex.norm_exp, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hre : (-((a : ℂ) * ((x * Real.cos α : ℝ) ^ 2 + (x * Real.sin α : ℝ) ^ 2)) +
          Complex.I * r * (x * Real.cos α : ℝ)).re = -a * x ^ 2 := by
        have hsq : (x * Real.cos α) ^ 2 + (x * Real.sin α) ^ 2 = x ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
        simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_mul,
          ← Complex.ofReal_neg, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [hsq]; ring
      rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc x * (Real.exp (-a * x ^ 2) * |t| * (2 * Real.pi * |Real.sinc _|))
          ≤ x * (Real.exp (-a * x ^ 2) * |t| * (2 * Real.pi * 1)) := by
            gcongr; exact Real.abs_sinc_le_one _
        _ = 2 * Real.pi * |t| * (x * Real.exp (-a * x ^ 2)) := by ring
    have h_rew_pol : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • (Complex.exp (-((a : ℂ) * ((p.1 * Real.cos p.2 : ℝ) ^ 2 +
            (p.1 * Real.sin p.2 : ℝ) ^ 2)) + Complex.I * r * (p.1 * Real.cos p.2 : ℝ)) *
          (t : ℂ) * ((2 * Real.pi * Real.sinc (t * Real.sqrt ((p.1 * Real.cos p.2) ^ 2 +
            (p.1 * Real.sin p.2) ^ 2)) : ℝ) : ℂ)) =
        (2 * Real.pi : ℂ) * ((Real.exp (-a * p.1 ^ 2) * Real.sin (t * p.1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * r * p.1 * Real.cos p.2) := by
      intro ⟨x, α⟩ hp
      dsimp only
      have hx_pos : 0 < x := hp.1
      have hsq : (x * Real.cos α) ^ 2 + (x * Real.sin α) ^ 2 = x ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      have hsqC : ((x * Real.cos α : ℝ) : ℂ) ^ 2 + ((x * Real.sin α : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
        exact_mod_cast hsq
      have hsinc : x * (t * Real.sinc (t * x)) = Real.sin (t * x) := by
        by_cases ht : t = 0
        · simp [ht]
        · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hx_pos.ne')]
          field_simp [ht, hx_pos.ne']
      rw [hsq, Real.sqrt_sq hx_pos.le, hsqC, Complex.real_smul]
      have hexp_add : Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2) + Complex.I * r * ((x * Real.cos α : ℝ) : ℂ)) =
          ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * r * x * Real.cos α) := by
        rw [Complex.exp_add, Complex.ofReal_exp]
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]; ring_nf
      rw [hexp_add, Complex.ofReal_mul (2 * Real.pi) (Real.sinc (t * x)),
        Complex.ofReal_mul 2 Real.pi, Complex.ofReal_ofNat]
      have hsincC : (x : ℂ) * ((t : ℂ) * (Real.sinc (t * x) : ℂ)) = (Real.sin (t * x) : ℂ) := by
        exact_mod_cast hsinc
      calc (x : ℂ) * (((Real.exp (-a * x ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * r * x * Real.cos α) * (t : ℂ) *
              (2 * (Real.pi : ℂ) * (Real.sinc (t * x) : ℂ)))
          = (2 * Real.pi : ℂ) * ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) *
              ((x : ℂ) * ((t : ℂ) * (Real.sinc (t * x) : ℂ))) *
              Complex.exp (Complex.I * r * x * Real.cos α) := by ring
        _ = (2 * Real.pi : ℂ) * ((Real.exp (-a * x ^ 2) * Real.sin (t * x) : ℝ) : ℂ) *
              Complex.exp (Complex.I * r * x * Real.cos α) := by
            rw [hsincC, Complex.ofReal_mul]; ring
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h_rew_pol]
    rw [Measure.volume_eq_prod] at h_int_pol ⊢
    rw [MeasureTheory.setIntegral_prod _ (h_int_pol.congr_fun h_rew_pol
      (measurableSet_Ioi.prod measurableSet_Ioo))]
    have h_alpha : ∀ x : ℝ, ∫ α in Set.Ioo (-Real.pi) Real.pi,
        (2 * Real.pi : ℂ) * ((Real.exp (-a * x ^ 2) * Real.sin (t * x) : ℝ) : ℂ) *
          Complex.exp (Complex.I * r * x * Real.cos α) =
        ((4 * Real.pi ^ 2 * (OMA.S_mo_473556.J0 (r * x) * Real.exp (-a * x ^ 2) *
          Real.sin (t * x)) : ℝ) : ℂ) := by
      intro x
      simp_rw [mul_assoc, MeasureTheory.integral_const_mul]
      have h_int_α : ∫ α in Set.Ioo (-Real.pi) Real.pi,
          Complex.exp (Complex.I * r * x * Real.cos α) =
          ((2 * Real.pi * OMA.S_mo_473556.J0 (r * x) : ℝ) : ℂ) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        have hint_α : IntervalIntegrable (fun α => Complex.exp (Complex.I * r * x * Real.cos α))
            volume (-Real.pi) Real.pi :=
          Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi
        have h_fn_re : ∀ α : ℝ, (Complex.exp (Complex.I * r * x * Real.cos α)).re =
            Real.cos (r * x * Real.cos α) := by
          intro α
          rw [show Complex.I * r * x * Real.cos α = ((r * x * Real.cos α : ℝ) : ℂ) * Complex.I by
            simp only [Complex.ofReal_mul]; ring, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        have h_fn_im : ∀ α : ℝ, (Complex.exp (Complex.I * r * x * Real.cos α)).im =
            Real.sin (r * x * Real.cos α) := by
          intro α
          rw [show Complex.I * r * x * Real.cos α = ((r * x * Real.cos α : ℝ) : ℂ) * Complex.I by
            simp only [Complex.ofReal_mul]; ring, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
        have hre : (∫ α in -Real.pi..Real.pi, Complex.exp (Complex.I * r * x * Real.cos α)).re =
            2 * Real.pi * OMA.S_mo_473556.J0 (r * x) := by
          rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_α,
            ← integral_cos_cos_neg_pi_pi_eq_J0 (r * x)]
          exact intervalIntegral.integral_congr fun α _ => h_fn_re α
        have him : (∫ α in -Real.pi..Real.pi, Complex.exp (Complex.I * r * x * Real.cos α)).im = 0 := by
          rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_α]
          simp_rw [Complex.imCLM_apply, h_fn_im, integral_sin_cos_neg_pi_pi (r * x)]
        exact Complex.ext (hre.trans (Complex.ofReal_re _).symm) (him.trans (Complex.ofReal_im _).symm)
      simp_rw [← mul_assoc] at h_int_α ⊢
      rw [h_int_α]
      push_cast; ring
    simp_rw [h_alpha]
    rw [← Complex.ofRealCLM_apply]
    change ∫ x in Set.Ioi (0 : ℝ), Complex.ofRealCLM
        (4 * Real.pi ^ 2 * (OMA.S_mo_473556.J0 (r * x) * Real.exp (-a * x ^ 2) * Real.sin (t * x))) =
      Complex.ofRealCLM (4 * Real.pi ^ 2 * U a t r)
    rw [Complex.ofRealCLM.integral_comp_comm
      ((U_integrableOn_Ioi a t r ha).const_mul (4 * Real.pi ^ 2))]
    rw [MeasureTheory.integral_const_mul]
    simp [U]
  have h_cart : ∫ φβ : ℝ × ℝ, ∫ uv : ℝ × ℝ, G uv φβ ∂volume ∂μ_ang =
      ((t * Real.pi / a * ∫ φ in (0 : ℝ)..Real.pi / 2, ∫ β in -Real.pi..Real.pi,
        Real.sin φ * Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β +
          t ^ 2 * Real.sin φ ^ 2) / (4 * a)) : ℝ) : ℂ) := by
    have h_uv_eval : ∀ φβ : ℝ × ℝ, ∫ uv : ℝ × ℝ, G uv φβ ∂volume =
        (t : ℂ) * (Real.sin φβ.1 : ℂ) * (Real.pi / (a : ℂ)) *
          ((Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φβ.1 * Real.cos φβ.2 +
            t ^ 2 * Real.sin φβ.1 ^ 2) / (4 * a)) : ℝ) : ℂ) := by
      intro ⟨φ, β⟩
      let ξ : ℝ := r - t * Real.sin φ * Real.cos β
      let η : ℝ := -(t * Real.sin φ * Real.sin β)
      have h_fact : (fun uv : ℝ × ℝ => G uv (φ, β)) = fun uv : ℝ × ℝ =>
          ((t : ℂ) * (Real.sin φ : ℂ)) *
            (Complex.exp (-(a : ℂ) * (uv.1 : ℂ) ^ 2 + Complex.I * ξ * uv.1) *
              Complex.exp (-(a : ℂ) * (uv.2 : ℂ) ^ 2 + Complex.I * η * uv.2)) := by
        ext ⟨u, v⟩
        simp only [G, ξ, η]
        rw [show Complex.exp (-((a : ℂ) * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) + Complex.I * r * u) *
            (t : ℂ) * (Real.sin φ : ℂ) *
            Complex.exp (-Complex.I * t * Real.sin φ * (u * Real.cos β + v * Real.sin β)) =
          (t : ℂ) * (Real.sin φ : ℂ) *
            (Complex.exp (-((a : ℂ) * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) + Complex.I * r * u) *
             Complex.exp (-Complex.I * t * Real.sin φ * (u * Real.cos β + v * Real.sin β))) by ring]
        rw [← Complex.exp_add, ← Complex.exp_add]
        have h_exp : -((a : ℂ) * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) + Complex.I * r * u +
            -Complex.I * t * Real.sin φ * (u * Real.cos β + v * Real.sin β) =
            (-(a : ℂ) * (u : ℂ) ^ 2 + Complex.I * ↑(r - t * Real.sin φ * Real.cos β) * u) +
              (-(a : ℂ) * (v : ℂ) ^ 2 + Complex.I * ↑(-(t * Real.sin φ * Real.sin β)) * v) := by
          push_cast; ring
        rw [h_exp]
      rw [h_fact, MeasureTheory.integral_const_mul, Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul (f := fun u : ℝ => Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2 + Complex.I * ξ * u))
          (g := fun v : ℝ => Complex.exp (-(a : ℂ) * (v : ℂ) ^ 2 + Complex.I * η * v))]
      have ha_re : (-(a : ℂ)).re < 0 := by simpa using ha
      have hu_int := integral_cexp_quadratic ha_re (Complex.I * ξ) 0
      have hv_int := integral_cexp_quadratic ha_re (Complex.I * η) 0
      simp only [add_zero] at hu_int hv_int
      rw [hu_int, hv_int]
      have hpa : (Real.pi / -(-(a : ℂ))) ^ (1 / 2 : ℂ) * (Real.pi / -(-(a : ℂ))) ^ (1 / 2 : ℂ) =
          (Real.pi / (a : ℂ)) := by
        have hne : (Real.pi : ℂ) / (a : ℂ) ≠ 0 :=
          div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr ha.ne')
        rw [neg_neg, ← Complex.cpow_add _ _ hne]
        norm_num
      have h_exps : Complex.exp (0 - (Complex.I * ξ) ^ 2 / (4 * -(a : ℂ))) *
          Complex.exp (0 - (Complex.I * η) ^ 2 / (4 * -(a : ℂ))) =
          ((Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β +
            t ^ 2 * Real.sin φ ^ 2) / (4 * a)) : ℝ) : ℂ) := by
        rw [← Complex.exp_add, Complex.ofReal_exp]
        congr 1
        have hsq_sum : ξ ^ 2 + η ^ 2 =
            r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β + t ^ 2 * Real.sin φ ^ 2 := by
          dsimp [ξ, η]
          have h1 : t ^ 2 * Real.sin φ ^ 2 * Real.cos β ^ 2 + (t * Real.sin φ * Real.sin β) ^ 2 =
              t ^ 2 * Real.sin φ ^ 2 := by
            rw [show (t * Real.sin φ * Real.sin β) ^ 2 = t ^ 2 * Real.sin φ ^ 2 * Real.sin β ^ 2 by ring,
              ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
          linarith [show (r - t * Real.sin φ * Real.cos β) ^ 2 =
            r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β + t ^ 2 * Real.sin φ ^ 2 * Real.cos β ^ 2 by ring]
        rw [← hsq_sum]
        push_cast
        have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
        field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
        linear_combination (ξ ^ 2 + η ^ 2) * hI2
      calc (t : ℂ) * (Real.sin φ : ℂ) *
            (((Real.pi / -(-(a : ℂ))) ^ (1 / 2 : ℂ) *
              Complex.exp (0 - (Complex.I * ξ) ^ 2 / (4 * -(a : ℂ)))) *
             ((Real.pi / -(-(a : ℂ))) ^ (1 / 2 : ℂ) *
              Complex.exp (0 - (Complex.I * η) ^ 2 / (4 * -(a : ℂ)))))
          = (t : ℂ) * (Real.sin φ : ℂ) *
              ((Real.pi / -(-(a : ℂ))) ^ (1 / 2 : ℂ) * (Real.pi / -(-(a : ℂ))) ^ (1 / 2 : ℂ)) *
              (Complex.exp (0 - (Complex.I * ξ) ^ 2 / (4 * -(a : ℂ))) *
               Complex.exp (0 - (Complex.I * η) ^ 2 / (4 * -(a : ℂ)))) := by ring
        _ = (t : ℂ) * (Real.sin φ : ℂ) * (Real.pi / (a : ℂ)) *
              ((Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β +
                t ^ 2 * Real.sin φ ^ 2) / (4 * a)) : ℝ) : ℂ) := by
            rw [hpa, h_exps]
    simp_rw [h_uv_eval]
    have h_rew_ang : (fun φβ : ℝ × ℝ => (t : ℂ) * (Real.sin φβ.1 : ℂ) * (Real.pi / (a : ℂ)) *
        ((Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φβ.1 * Real.cos φβ.2 +
          t ^ 2 * Real.sin φβ.1 ^ 2) / (4 * a)) : ℝ) : ℂ)) =
        fun φβ : ℝ × ℝ => ((t * Real.pi / a : ℝ) : ℂ) *
          ((Real.sin φβ.1 * Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φβ.1 * Real.cos φβ.2 +
            t ^ 2 * Real.sin φβ.1 ^ 2) / (4 * a)) : ℝ) : ℂ) := by
      ext ⟨φ, β⟩; push_cast; ring
    rw [h_rew_ang, MeasureTheory.integral_const_mul]
    have h_int_real : Integrable (fun φβ : ℝ × ℝ => Real.sin φβ.1 *
        Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φβ.1 * Real.cos φβ.2 +
          t ^ 2 * Real.sin φβ.1 ^ 2) / (4 * a))) μ_ang := by
      have hc : Continuous (fun φβ : ℝ × ℝ => Real.sin φβ.1 *
          Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φβ.1 * Real.cos φβ.2 +
            t ^ 2 * Real.sin φβ.1 ^ 2) / (4 * a))) := by fun_prop
      have h_on : IntegrableOn (fun φβ : ℝ × ℝ => Real.sin φβ.1 *
          Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φβ.1 * Real.cos φβ.2 +
            t ^ 2 * Real.sin φβ.1 ^ 2) / (4 * a)))
          (Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) volume :=
        hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [h_ang_eq]
      exact h_on.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    change ((t * Real.pi / a : ℝ) : ℂ) * ∫ φβ : ℝ × ℝ, Complex.ofRealCLM
        (Real.sin φβ.1 * Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φβ.1 * Real.cos φβ.2 +
          t ^ 2 * Real.sin φβ.1 ^ 2) / (4 * a))) ∂μ_ang = _
    rw [Complex.ofRealCLM.integral_comp_comm h_int_real, Complex.ofRealCLM_apply]
    rw [MeasureTheory.integral_prod _ h_int_real]
    dsimp only [μ_φ, μ_β]
    simp_rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    push_cast; ring
  have h_eqC : ((4 * Real.pi ^ 2 * U a t r : ℝ) : ℂ) =
      ((t * Real.pi / a * ∫ φ in (0 : ℝ)..Real.pi / 2, ∫ β in -Real.pi..Real.pi,
        Real.sin φ * Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β +
          t ^ 2 * Real.sin φ ^ 2) / (4 * a)) : ℝ) : ℂ) := by
    rw [← h_polar, h_swap, h_cart]
  have h_eqR := congr_arg Complex.re h_eqC
  simp only [Complex.ofReal_re] at h_eqR
  have h_div : U a t r = (4 * Real.pi ^ 2)⁻¹ * (4 * Real.pi ^ 2 * U a t r) := by
    field_simp [Real.pi_ne_zero]
  rw [h_div, h_eqR]
  field_simp [Real.pi_ne_zero, ha.ne']
  congr 1
  apply intervalIntegral.integral_congr
  intro φ _
  apply intervalIntegral.integral_congr
  intro β _
  ring

private lemma hasDerivAt_U_one (a r : ℝ) (ha : 0 < a) :
    HasDerivAt (fun t => U a t r) (OMA.S_mo_473556.f a r) 1 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t x =>
    OMA.S_mo_473556.J0 (r * x) * Real.exp (-a * x ^ 2) * Real.sin (t * x)
  let F' : ℝ → ℝ → ℝ := fun t x =>
    OMA.S_mo_473556.J0 (r * x) * Real.exp (-a * x ^ 2) * Real.cos (t * x) * x
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (x₀ := (1 : ℝ)) (s := Metric.ball (1 : ℝ) (1 / 2))
    (bound := fun x => x * Real.exp (-a * x ^ 2))
    (Metric.ball_mem_nhds 1 (by norm_num))
    (Eventually.of_forall fun t =>
      (continuous_J0.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop)) |>.mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
    (U_integrableOn_Ioi a 1 r ha)
    ((continuous_J0.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop)) |>.mul
      (Continuous.aestronglyMeasurable (by fun_prop)) |>.mul
      (Continuous.aestronglyMeasurable (by fun_prop)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro t _
      have hx0 : 0 ≤ x := hx.out.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hx0]
      calc |OMA.S_mo_473556.J0 (r * x)| * Real.exp (-a * x ^ 2) * |Real.cos (t * x)| * x
          ≤ 1 * Real.exp (-a * x ^ 2) * 1 * x := by
            gcongr
            · exact J0_abs_le_one _
            · exact Real.abs_cos_le_one _
        _ = x * Real.exp (-a * x ^ 2) := by ring)
    (integrable_mul_exp_neg_mul_sq_Ioi a ha)
    (Eventually.of_forall fun x t _ => by
      have hd := (Real.hasDerivAt_sin (t * x)).comp t ((hasDerivAt_id t).mul_const x)
      exact ((hd.const_mul (OMA.S_mo_473556.J0 (r * x) * Real.exp (-a * x ^ 2))).congr_deriv
        (by ring)))
  simpa [U, OMA.S_mo_473556.f, F, F', mul_assoc] using h.2

private lemma beta_series_id (y A : ℝ) :
    ∫ β in -Real.pi..Real.pi, Real.exp (y * Real.cos β) * (A + y * Real.cos β) =
      (∑' m : ℕ, 2 * Real.pi * A * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2) +
        ∑' m : ℕ, 2 * Real.pi * (2 * (m : ℝ)) * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 := by
  have h_series_beta : ∀ β : ℝ,
      Real.exp (y * Real.cos β) * (A + y * Real.cos β) =
        ∑' k : ℕ, (A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k +
          ∑' k : ℕ, (y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1) := by
    intro β
    have hexp : Real.exp (y * Real.cos β) =
        ∑' k : ℕ, (y * Real.cos β) ^ k / (Nat.factorial k : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (y * Real.cos β)).tsum_eq.symm
    rw [hexp, mul_add, ← tsum_mul_right, ← tsum_mul_right]
    congr 1
    · congr 1; ext k; rw [mul_pow]; ring
    · congr 1; ext k; rw [mul_pow, pow_succ]; ring
  have hs1 : Summable fun k : ℕ => ∫ β in Set.Ioc (-Real.pi) Real.pi,
      ‖(A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k‖ := by
    have hb : ∀ k : ℕ, ∫ β in Set.Ioc (-Real.pi) Real.pi,
        ‖(A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k‖ ≤
        (2 * Real.pi * |A|) * (|y| ^ k / (Nat.factorial k : ℝ)) := by
      intro k
      calc ∫ β in Set.Ioc (-Real.pi) Real.pi, ‖(A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k‖
          ≤ ∫ _ in Set.Ioc (-Real.pi) Real.pi, |A| * (|y| ^ k / (Nat.factorial k : ℝ)) := by
            refine setIntegral_mono_on
              ((Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi).1.norm)
              (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc fun β _ => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, Nat.abs_cast, abs_pow, abs_pow,
              mul_div_assoc']
            exact mul_le_of_le_one_right (by positivity)
              (pow_le_one₀ (abs_nonneg (Real.cos β)) (Real.abs_cos_le_one β))
        _ = (2 * Real.pi * |A|) * (|y| ^ k / (Nat.factorial k : ℝ)) := by
            simp only [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
              Real.volume_Ioc]
            rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
            ring
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hb
      ((Real.summable_pow_div_factorial |y|).mul_left _)
  have hs2 : Summable fun k : ℕ => ∫ β in Set.Ioc (-Real.pi) Real.pi,
      ‖(y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1)‖ := by
    have hb : ∀ k : ℕ, ∫ β in Set.Ioc (-Real.pi) Real.pi,
        ‖(y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1)‖ ≤
        (2 * Real.pi * |y|) * (|y| ^ k / (Nat.factorial k : ℝ)) := by
      intro k
      calc ∫ β in Set.Ioc (-Real.pi) Real.pi, ‖(y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1)‖
          ≤ ∫ _ in Set.Ioc (-Real.pi) Real.pi, |y| * (|y| ^ k / (Nat.factorial k : ℝ)) := by
            refine setIntegral_mono_on
              ((Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi).1.norm)
              (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc fun β _ => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow, abs_pow, pow_succ',
              mul_div_assoc']
            exact mul_le_of_le_one_right (by positivity)
              (pow_le_one₀ (abs_nonneg (Real.cos β)) (Real.abs_cos_le_one β))
        _ = (2 * Real.pi * |y|) * (|y| ^ k / (Nat.factorial k : ℝ)) := by
            simp only [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
              Real.volume_Ioc]
            rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
            ring
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hb
      ((Real.summable_pow_div_factorial |y|).mul_left _)
  have hint1 : Integrable (fun β => ∑' k : ℕ, (A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k)
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    have : (fun β => ∑' k : ℕ, (A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k) =
        fun β => A * Real.exp (y * Real.cos β) := by
      ext β
      have hexp : Real.exp (y * Real.cos β) =
          ∑' k : ℕ, (y * Real.cos β) ^ k / (Nat.factorial k : ℝ) := by
        rw [Real.exp_eq_exp_ℝ]
        exact (NormedSpace.expSeries_div_hasSum_exp (y * Real.cos β)).tsum_eq.symm
      rw [hexp, ← tsum_mul_left]
      congr 1; ext k; rw [mul_pow]; ring
    rw [this]
    exact (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi).1
  have hint2 : Integrable (fun β => ∑' k : ℕ, (y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    have : (fun β => ∑' k : ℕ, (y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1)) =
        fun β => y * Real.cos β * Real.exp (y * Real.cos β) := by
      ext β
      have hexp : Real.exp (y * Real.cos β) =
          ∑' k : ℕ, (y * Real.cos β) ^ k / (Nat.factorial k : ℝ) := by
        rw [Real.exp_eq_exp_ℝ]
        exact (NormedSpace.expSeries_div_hasSum_exp (y * Real.cos β)).tsum_eq.symm
      rw [hexp, ← tsum_mul_left]
      congr 1; ext k; rw [mul_pow, pow_succ]; ring
    rw [this]
    exact (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi).1
  have h_int_split :
      ∫ β in -Real.pi..Real.pi, Real.exp (y * Real.cos β) * (A + y * Real.cos β) =
        (∑' k : ℕ, ∫ β in -Real.pi..Real.pi, (A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k) +
          ∑' k : ℕ, ∫ β in -Real.pi..Real.pi, (y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1) := by
    simp_rw [h_series_beta, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    rw [MeasureTheory.integral_add hint1 hint2,
      integral_tsum_of_summable_integral_norm
        (fun k => (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi).1) hs1,
      integral_tsum_of_summable_integral_norm
        (fun k => (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi).1) hs2]
  rw [h_int_split]
  have hs_even_odd1 :
      ∑' k : ℕ, ∫ β in -Real.pi..Real.pi, (A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k =
        ∑' m : ℕ, 2 * Real.pi * A * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 := by
    have h_summ : Summable fun k : ℕ =>
        ∫ β in -Real.pi..Real.pi, (A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k := by
      have hb : ∀ k : ℕ, ‖∫ β in -Real.pi..Real.pi, (A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k‖ ≤
          (2 * Real.pi * |A|) * (|y| ^ k / (Nat.factorial k : ℝ)) := by
        intro k
        calc ‖∫ β in -Real.pi..Real.pi, (A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k‖
            ≤ ∫ β in -Real.pi..Real.pi, ‖(A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
          _ ≤ ∫ _ in -Real.pi..Real.pi, |A| * (|y| ^ k / (Nat.factorial k : ℝ)) := by
              refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
                (Continuous.intervalIntegrable (by fun_prop) _ _).norm
                intervalIntegrable_const fun β _ => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, Nat.abs_cast, abs_pow, abs_pow,
                mul_div_assoc']
              exact mul_le_of_le_one_right (by positivity)
                (pow_le_one₀ (abs_nonneg (Real.cos β)) (Real.abs_cos_le_one β))
          _ = (2 * Real.pi * |A|) * (|y| ^ k / (Nat.factorial k : ℝ)) := by
              simp [sub_neg_eq_add, two_mul]; ring
      exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial |y|).mul_left _) hb
    have h_ev1 : Summable fun m : ℕ =>
        ∫ β in -Real.pi..Real.pi, (A * y ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * Real.cos β ^ (2 * m) :=
      h_summ.comp_injective (fun a b h => by omega)
    have h_od1 : Summable fun m : ℕ =>
        ∫ β in -Real.pi..Real.pi,
          (A * y ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) * Real.cos β ^ (2 * m + 1) :=
      h_summ.comp_injective (fun a b h => by omega)
    rw [← tsum_even_add_odd (f := fun k : ℕ => ∫ β in -Real.pi..Real.pi,
        (A * y ^ k / (Nat.factorial k : ℝ)) * Real.cos β ^ k) h_ev1 h_od1]
    have h_odd0 : (∑' m : ℕ, ∫ β in -Real.pi..Real.pi,
        (A * y ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) * Real.cos β ^ (2 * m + 1)) = 0 := by
      rw [tsum_congr fun m => by rw [intervalIntegral.integral_const_mul, integral_cos_pow_neg_pi_pi_odd,
        mul_zero], tsum_zero]
    rw [h_odd0, add_zero]
    refine tsum_congr fun m => ?_
    rw [intervalIntegral.integral_const_mul, integral_cos_pow_neg_pi_pi_even m]
    have h2m : (Nat.factorial (2 * m) : ℝ) ≠ 0 := by positivity
    have hm2 : (Nat.factorial m : ℝ) ^ 2 ≠ 0 := by positivity
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [div_pow, show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num]
    field_simp [h2m, hm2, h4m]
  have hs_even_odd2 :
      ∑' k : ℕ, ∫ β in -Real.pi..Real.pi, (y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1) =
        ∑' m : ℕ, 2 * Real.pi * (2 * (m : ℝ)) * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 := by
    have h_summ : Summable fun k : ℕ =>
        ∫ β in -Real.pi..Real.pi, (y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1) := by
      have hb : ∀ k : ℕ, ‖∫ β in -Real.pi..Real.pi,
            (y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1)‖ ≤
          (2 * Real.pi * |y|) * (|y| ^ k / (Nat.factorial k : ℝ)) := by
        intro k
        calc ‖∫ β in -Real.pi..Real.pi, (y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1)‖
            ≤ ∫ β in -Real.pi..Real.pi, ‖(y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
          _ ≤ ∫ _ in -Real.pi..Real.pi, |y| * (|y| ^ k / (Nat.factorial k : ℝ)) := by
              refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
                (Continuous.intervalIntegrable (by fun_prop) _ _).norm
                intervalIntegrable_const fun β _ => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow, abs_pow, pow_succ',
                mul_div_assoc']
              exact mul_le_of_le_one_right (by positivity)
                (pow_le_one₀ (abs_nonneg (Real.cos β)) (Real.abs_cos_le_one β))
          _ = (2 * Real.pi * |y|) * (|y| ^ k / (Nat.factorial k : ℝ)) := by
              simp [sub_neg_eq_add, two_mul]; ring
      exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial |y|).mul_left _) hb
    have h_ev2 : Summable fun m : ℕ =>
        ∫ β in -Real.pi..Real.pi, (y ^ (2 * m + 1) / (Nat.factorial (2 * m) : ℝ)) * Real.cos β ^ (2 * m + 1) :=
      h_summ.comp_injective (fun a b h => by omega)
    have h_od2 : Summable fun m : ℕ =>
        ∫ β in -Real.pi..Real.pi,
          (y ^ (2 * m + 1 + 1) / (Nat.factorial (2 * m + 1) : ℝ)) * Real.cos β ^ (2 * m + 1 + 1) :=
      h_summ.comp_injective (fun a b h => by omega)
    rw [← tsum_even_add_odd (f := fun k : ℕ => ∫ β in -Real.pi..Real.pi,
        (y ^ (k + 1) / (Nat.factorial k : ℝ)) * Real.cos β ^ (k + 1)) h_ev2 h_od2]
    have h_even0 : (∑' m : ℕ, ∫ β in -Real.pi..Real.pi,
        (y ^ (2 * m + 1) / (Nat.factorial (2 * m) : ℝ)) * Real.cos β ^ (2 * m + 1)) = 0 := by
      rw [tsum_congr fun m => by rw [intervalIntegral.integral_const_mul, integral_cos_pow_neg_pi_pi_odd,
        mul_zero], tsum_zero]
    rw [h_even0, zero_add]
    have h_shift : (∑' m : ℕ, ∫ β in -Real.pi..Real.pi,
        (y ^ (2 * m + 1 + 1) / (Nat.factorial (2 * m + 1) : ℝ)) * Real.cos β ^ (2 * m + 1 + 1)) =
        ∑' m : ℕ, 2 * Real.pi * (2 * ((m + 1 : ℕ) : ℝ)) * (y / 2) ^ (2 * (m + 1)) /
          ((Nat.factorial (m + 1) : ℝ) ^ 2) := by
      refine tsum_congr fun m => ?_
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, intervalIntegral.integral_const_mul,
        integral_cos_pow_neg_pi_pi_even (m + 1)]
      have hfact : (Nat.factorial (2 * (m + 1)) : ℝ) = (2 * (m : ℝ) + 2) * (Nat.factorial (2 * m + 1) : ℝ) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ]
        push_cast; ring
      have h2m1 : (Nat.factorial (2 * m + 1) : ℝ) ≠ 0 := by positivity
      have hm1 : (Nat.factorial (m + 1) : ℝ) ^ 2 ≠ 0 := by positivity
      have h4m1 : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      rw [div_pow, show (2 : ℝ) ^ (2 * (m + 1)) = (4 : ℝ) ^ (m + 1) by rw [pow_mul]; norm_num,
        hfact]
      push_cast
      field_simp [h2m1, hm1, h4m1]
    rw [h_shift]
    have h_summ_m : Summable fun m : ℕ =>
        2 * Real.pi * (2 * (m : ℝ)) * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 := by
      have hb : ∀ m : ℕ, ‖2 * Real.pi * (2 * (m : ℝ)) * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2‖ ≤
          (4 * Real.pi) * (|y / 2| ^ (2 * m) / (Nat.factorial m : ℝ)) := by
        intro m
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial m : ℝ) ^ 2),
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (2 * (m : ℝ))), abs_pow]
        rcases m with _ | m
        · simp; positivity
        · have hm_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by positivity
          have hle : ((m + 1 : ℕ) : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by
            exact_mod_cast Nat.self_le_factorial (m + 1)
          calc 2 * Real.pi * (2 * ((m + 1 : ℕ) : ℝ)) * |y / 2| ^ (2 * (m + 1)) /
                (Nat.factorial (m + 1) : ℝ) ^ 2
              ≤ 2 * Real.pi * (2 * (Nat.factorial (m + 1) : ℝ)) * |y / 2| ^ (2 * (m + 1)) /
                (Nat.factorial (m + 1) : ℝ) ^ 2 := by gcongr
            _ = 4 * Real.pi * (|y / 2| ^ (2 * (m + 1)) / (Nat.factorial (m + 1) : ℝ)) := by
                field_simp [hm_pos.ne']; ring
      refine Summable.of_norm_bounded (Summable.mul_left _ ?_) hb
      have h_eq : (fun m : ℕ => |y / 2| ^ (2 * m) / (Nat.factorial m : ℝ)) =
          fun m => (|y / 2| ^ 2) ^ m / (Nat.factorial m : ℝ) := by
        ext m; rw [pow_mul]
      rw [h_eq]; exact Real.summable_pow_div_factorial _
    rw [h_summ_m.tsum_eq_zero_add]
    rw [show (2 : ℝ) * Real.pi * (2 * ((0 : ℕ) : ℝ)) * (y / 2) ^ (2 * 0) /
      (Nat.factorial 0 : ℝ) ^ 2 = 0 by simp, zero_add]
  rw [hs_even_odd1, hs_even_odd2]

private lemma f_eq_series (a r : ℝ) (ha : 0 < a) :
    OMA.S_mo_473556.f a r = (2 * a)⁻¹ * Real.exp (-r ^ 2 / (4 * a)) *
      ∑' m : ℕ, (r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
        ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
          Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)) := by
  let μ_φ : Measure ℝ := volume.restrict (Set.Ioc 0 (Real.pi / 2))
  let μ_β : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let μ_ang : Measure (ℝ × ℝ) := μ_φ.prod μ_β
  have : IsFiniteMeasure μ_φ := ⟨by simp [μ_φ, Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
  have : IsFiniteMeasure μ_β := ⟨by simp [μ_β, Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
  have : IsFiniteMeasure μ_ang := Measure.prod.instIsFiniteMeasure _ _
  have h_ang_eq : μ_ang = volume.restrict (Set.Ioc 0 (Real.pi / 2) ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
    dsimp [μ_ang, μ_φ, μ_β]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  let K : ℝ → ℝ × ℝ → ℝ := fun t φβ =>
    t * Real.sin φβ.1 * Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φβ.1 * Real.cos φβ.2 +
      t ^ 2 * Real.sin φβ.1 ^ 2) / (4 * a))
  let K' : ℝ → ℝ × ℝ → ℝ := fun t φβ =>
    Real.sin φβ.1 * Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φβ.1 * Real.cos φβ.2 +
      t ^ 2 * Real.sin φβ.1 ^ 2) / (4 * a)) *
      (1 + t * (r * Real.sin φβ.1 * Real.cos φβ.2 - t * Real.sin φβ.1 ^ 2) / (2 * a))
  have h_U_eq : ∀ t : ℝ, U a t r = (4 * Real.pi * a)⁻¹ * ∫ φβ : ℝ × ℝ, K t φβ ∂μ_ang := by
    intro t
    rw [U_eq_double_integral a t r ha]
    have h_intK : Integrable (K t) μ_ang := by
      have hc : Continuous (K t) := by fun_prop
      have h_on : IntegrableOn (K t)
          (Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) volume :=
        hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [h_ang_eq]
      exact h_on.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_prod _ h_intK]
    dsimp only [μ_φ, μ_β]
    simp_rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    have h_mul : ∫ φ in (0 : ℝ)..Real.pi / 2, ∫ β in -Real.pi..Real.pi, K t (φ, β) =
        t * ∫ φ in (0 : ℝ)..Real.pi / 2, ∫ β in -Real.pi..Real.pi,
          Real.sin φ * Real.exp (-(r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β +
            t ^ 2 * Real.sin φ ^ 2) / (4 * a)) := by
      dsimp only [K]
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [h_mul, div_eq_mul_inv]
    ring
  have hK_diff : ∀ t₀ : ℝ, ∀ φβ : ℝ × ℝ, HasDerivAt (fun t => K t φβ) (K' t₀ φβ) t₀ := by
    intro t₀ ⟨φ, β⟩
    have h_arg : HasDerivAt (fun t => -(r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β +
        t ^ 2 * Real.sin φ ^ 2) / (4 * a))
        ((r * Real.sin φ * Real.cos β - t₀ * Real.sin φ ^ 2) / (2 * a)) t₀ := by
      have h1 := (hasDerivAt_const t₀ (r ^ 2)).sub
        (((hasDerivAt_id t₀).const_mul (2 * r)).mul_const (Real.sin φ * Real.cos β))
      have h2 := ((hasDerivAt_pow 2 t₀).mul_const (Real.sin φ ^ 2))
      have h3 : HasDerivAt (fun t => -(r ^ 2 - 2 * r * t * Real.sin φ * Real.cos β +
          t ^ 2 * Real.sin φ ^ 2) / (4 * a))
          ((r * Real.sin φ * Real.cos β - t₀ * Real.sin φ ^ 2) / (2 * a)) t₀ :=
        (((h1.add h2).neg.div_const (4 * a)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by dsimp; ring)).congr_deriv (by norm_num; ring)
      exact h3
    have hexp := (Real.hasDerivAt_exp _).comp t₀ h_arg
    have hp := ((hasDerivAt_id t₀).mul_const (Real.sin φ)).mul hexp
    refine hp.congr_deriv ?_
    dsimp [K']
    ring
  let S_comp : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ (Set.Icc 0 (Real.pi / 2) ×ˢ Set.Icc (-Real.pi) Real.pi)
  have hK'_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => K' p.1 p.2) := by
    dsimp [K']; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact S_comp).exists_bound_of_continuousOn hK'_cont.continuousOn
  have h_deriv_rhs : HasDerivAt (fun t => (4 * Real.pi * a)⁻¹ * ∫ φβ : ℝ × ℝ, K t φβ ∂μ_ang)
      ((4 * Real.pi * a)⁻¹ * ∫ φβ : ℝ × ℝ, K' 1 φβ ∂μ_ang) 1 := by
    refine HasDerivAt.const_mul _ (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ_ang) (F := K) (F' := K') (x₀ := (1 : ℝ)) (s := Metric.ball (1 : ℝ) (1 / 2))
      (bound := fun _ => B)
      (Metric.ball_mem_nhds 1 (by norm_num))
      (Eventually.of_forall fun t => Continuous.aestronglyMeasurable (by dsimp [K]; fun_prop))
      (by
        have hc : Continuous (K 1) := by dsimp [K]; fun_prop
        have h_on : IntegrableOn (K 1)
            (Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) volume :=
          hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        rw [h_ang_eq]
        exact h_on.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
      (Continuous.aestronglyMeasurable (by dsimp [K']; fun_prop))
      (by
        have h_ae : ∀ᵐ φβ : ℝ × ℝ ∂μ_ang,
            φβ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ Set.Ioc (-Real.pi) Real.pi := by
          rw [h_ang_eq]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        filter_upwards [h_ae] with ⟨φ, β⟩ hφβ
        intro t ht
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        refine hB (t, (φ, β)) ⟨⟨by linarith, by linarith⟩,
          ⟨Set.Ioc_subset_Icc_self hφβ.1, Set.Ioc_subset_Icc_self hφβ.2⟩⟩)
      (integrable_const B)
      (Eventually.of_forall fun φβ t _ => hK_diff t φβ)).2
  have h_deriv_rhs' : HasDerivAt (fun t => U a t r)
      ((4 * Real.pi * a)⁻¹ * ∫ φβ : ℝ × ℝ, K' 1 φβ ∂μ_ang) 1 :=
    h_deriv_rhs.congr_of_eventuallyEq (Eventually.of_forall fun t => h_U_eq t)
  have h_f_eq : OMA.S_mo_473556.f a r = (4 * Real.pi * a)⁻¹ * ∫ φβ : ℝ × ℝ, K' 1 φβ ∂μ_ang :=
    (hasDerivAt_U_one a r ha).unique h_deriv_rhs'
  rw [h_f_eq]
  have h_intK' : Integrable (K' 1) μ_ang := by
    have hc : Continuous (K' 1) := by dsimp [K']; fun_prop
    have h_on : IntegrableOn (K' 1)
        (Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) volume :=
      hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [h_ang_eq]
    exact h_on.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [MeasureTheory.integral_prod _ h_intK']
  dsimp only [μ_φ, μ_β]
  simp_rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have h_beta : ∀ φ : ℝ,
      ∫ β in -Real.pi..Real.pi, K' 1 (φ, β) =
        Real.exp (-r ^ 2 / (4 * a)) * (2 * Real.pi) *
          ∑' m : ℕ, (r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
            (Real.sin φ ^ (2 * m + 1) * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
              (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))) := by
    intro φ
    let y : ℝ := r * Real.sin φ / (2 * a)
    let A : ℝ := 1 - Real.sin φ ^ 2 / (2 * a)
    have h_rew_K' : ∀ β : ℝ, K' 1 (φ, β) =
        Real.exp (-r ^ 2 / (4 * a)) * Real.sin φ * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
          (Real.exp (y * Real.cos β) * (A + y * Real.cos β)) := by
      intro β
      dsimp [K', y, A]
      have h_ex : -(r ^ 2 - 2 * r * 1 * Real.sin φ * Real.cos β + 1 ^ 2 * Real.sin φ ^ 2) / (4 * a) =
          -r ^ 2 / (4 * a) + -Real.sin φ ^ 2 / (4 * a) + r * Real.sin φ * Real.cos β / (2 * a) := by
        ring
      rw [h_ex, Real.exp_add, Real.exp_add]
      have hyc : r * Real.sin φ / (2 * a) * Real.cos β = r * Real.sin φ * Real.cos β / (2 * a) := by
        ring
      rw [hyc]
      ring_nf
    simp_rw [h_rew_K', intervalIntegral.integral_const_mul]
    rw [beta_series_id y A]
    have h_s1 : Summable fun m : ℕ => 2 * Real.pi * A * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 := by
      have hb : ∀ m : ℕ, ‖2 * Real.pi * A * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2‖ ≤
          (2 * Real.pi * |A|) * ((|y / 2| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
        intro m
        have hm1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_pow, abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial m : ℝ) ^ 2), pow_mul]
        have h_sq : (Nat.factorial m : ℝ) ≤ (Nat.factorial m : ℝ) ^ 2 := le_self_pow₀ hm1 two_ne_zero
        calc 2 * Real.pi * |A| * (|y / 2| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2
            ≤ 2 * Real.pi * |A| * (|y / 2| ^ 2) ^ m / (Nat.factorial m : ℝ) := by gcongr
          _ = 2 * Real.pi * |A| * ((|y / 2| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by ring
      exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _) hb
    have h_s2 : Summable fun m : ℕ =>
        2 * Real.pi * (2 * (m : ℝ)) * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 := by
      have hb : ∀ m : ℕ, ‖2 * Real.pi * (2 * (m : ℝ)) * (y / 2) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2‖ ≤
          (4 * Real.pi) * ((|y / 2| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
        intro m
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ)),
          abs_pow, abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial m : ℝ) ^ 2), pow_mul]
        rcases m with _ | m
        · simp; positivity
        · have hm_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by positivity
          have hle : ((m + 1 : ℕ) : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by
            exact_mod_cast Nat.self_le_factorial (m + 1)
          calc 2 * Real.pi * (2 * ((m + 1 : ℕ) : ℝ)) * (|y / 2| ^ 2) ^ (m + 1) /
                (Nat.factorial (m + 1) : ℝ) ^ 2
              ≤ 2 * Real.pi * (2 * (Nat.factorial (m + 1) : ℝ)) * (|y / 2| ^ 2) ^ (m + 1) /
                (Nat.factorial (m + 1) : ℝ) ^ 2 := by gcongr
            _ = 4 * Real.pi * ((|y / 2| ^ 2) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
                field_simp [hm_pos.ne']; ring
      exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _) hb
    rw [← h_s1.tsum_add h_s2]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hy2 : y / 2 = (r / (4 * a)) * Real.sin φ := by dsimp [y]; ring
    rw [hy2, mul_pow]
    dsimp [A]
    rw [pow_succ']
    ring
  simp_rw [h_beta]
  rw [intervalIntegral.integral_const_mul]
  have h_swap_sum :
      ∫ φ in (0 : ℝ)..Real.pi / 2, ∑' m : ℕ, (r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
          (Real.sin φ ^ (2 * m + 1) * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
            (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))) =
        ∑' m : ℕ, (r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
          ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
            Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have h_int_m : ∀ m : ℕ, Integrable (fun φ : ℝ =>
        (r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
          (Real.sin φ ^ (2 * m + 1) * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
            (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))))
        (volume.restrict (Set.Ioc 0 (Real.pi / 2))) :=
      fun m => (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)).1
    have h_summ : Summable fun m : ℕ => ∫ φ in Set.Ioc (0 : ℝ) (Real.pi / 2),
        ‖(r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
          (Real.sin φ ^ (2 * m + 1) * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
            (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)))‖ := by
      have hb : ∀ m : ℕ, ∫ φ in Set.Ioc (0 : ℝ) (Real.pi / 2),
          ‖(r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
            (Real.sin φ ^ (2 * m + 1) * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
              (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)))‖ ≤
          (Real.pi / 2) * (1 + 2 * (m : ℝ) + (2 * a)⁻¹) *
            ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2) := by
        intro m
        have h_pt : ∀ φ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
            ‖(r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
              (Real.sin φ ^ (2 * m + 1) * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
                (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)))‖ ≤
            (1 + 2 * (m : ℝ) + (2 * a)⁻¹) * ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2) := by
          intro φ _
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
            abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial m : ℝ) ^ 2), abs_mul, abs_mul,
            abs_pow, abs_of_pos (Real.exp_pos _)]
          have hs1 : |Real.sin φ| ^ (2 * m + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one φ)
          have he1 : Real.exp (-Real.sin φ ^ 2 / (4 * a)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
          have hlin : |1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)| ≤
              1 + 2 * (m : ℝ) + (2 * a)⁻¹ := by
            have h1 := abs_sub (1 + 2 * (m : ℝ)) (Real.sin φ ^ 2 / (2 * a))
            have h2 : |1 + 2 * (m : ℝ)| = 1 + 2 * (m : ℝ) := abs_of_nonneg (by positivity)
            have h3 : |Real.sin φ ^ 2 / (2 * a)| ≤ (2 * a)⁻¹ := by
              rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
              exact mul_le_of_le_one_left (by positivity) (Real.sin_sq_le_one φ)
            linarith
          have h_prod1 : |Real.sin φ| ^ (2 * m + 1) * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
              |1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)| ≤ 1 * 1 * (1 + 2 * (m : ℝ) + (2 * a)⁻¹) := by
            gcongr
          rw [pow_mul]
          nlinarith [show (0 : ℝ) ≤ (|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2 by positivity]
        calc ∫ φ in Set.Ioc (0 : ℝ) (Real.pi / 2),
              ‖(r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
                (Real.sin φ ^ (2 * m + 1) * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
                  (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)))‖
            ≤ ∫ _ in Set.Ioc (0 : ℝ) (Real.pi / 2),
                (1 + 2 * (m : ℝ) + (2 * a)⁻¹) * ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2) := by
              refine setIntegral_mono_on (h_int_m m).norm
                (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc h_pt
          _ = (Real.pi / 2) * (1 + 2 * (m : ℝ) + (2 * a)⁻¹) *
                ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2) := by
              simp only [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
                Real.volume_Ioc]
              rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
              ring
      have h_maj : Summable fun m : ℕ =>
          (Real.pi / 2) * (1 + 2 * (m : ℝ) + (2 * a)⁻¹) *
            ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2) := by
        have h_maj2 : ∀ m : ℕ,
            (Real.pi / 2) * (1 + 2 * (m : ℝ) + (2 * a)⁻¹) *
              ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2) ≤
            (Real.pi / 2 * (3 + (2 * a)⁻¹)) * ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
          intro m
          have hm1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have hm_le : (m : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.lt_succ_of_le (Nat.self_le_factorial m) |> Nat.le_of_lt_succ
          have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
          have h_term : (1 + 2 * (m : ℝ) + (2 * a)⁻¹) / (Nat.factorial m : ℝ) ≤ 3 + (2 * a)⁻¹ := by
            rw [div_le_iff₀ hm_pos]
            nlinarith [hm1, hm_le, show (0 : ℝ) ≤ (2 * a)⁻¹ by positivity]
          have h_nn : 0 ≤ (|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) := by positivity
          calc (Real.pi / 2) * (1 + 2 * (m : ℝ) + (2 * a)⁻¹) *
                ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2)
              = (Real.pi / 2) * ((1 + 2 * (m : ℝ) + (2 * a)⁻¹) / (Nat.factorial m : ℝ)) *
                  ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
                field_simp [hm_pos.ne']
            _ ≤ (Real.pi / 2) * (3 + (2 * a)⁻¹) * ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
                gcongr
            _ = (Real.pi / 2 * (3 + (2 * a)⁻¹)) * ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by ring
        exact Summable.of_nonneg_of_le (fun _ => by positivity) h_maj2
          ((Real.summable_pow_div_factorial _).mul_left _)
      exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hb h_maj
    rw [← integral_tsum_of_summable_integral_norm h_int_m h_summ]
    congr 1; ext m
    rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_const_mul]
  rw [h_swap_sum]
  have h_pref : (4 * Real.pi * a)⁻¹ * (Real.exp (-r ^ 2 / (4 * a)) * (2 * Real.pi)) =
      (2 * a)⁻¹ * Real.exp (-r ^ 2 / (4 * a)) := by
    field_simp [Real.pi_ne_zero, ha.ne']
    ring
  rw [← mul_assoc, h_pref]

private noncomputable def D (y : ℝ) : ℝ :=
  Real.exp (-y ^ 2) * ∫ u in (0 : ℝ)..y, Real.exp (u ^ 2)

private lemma integral_sin_mul_comp_cos (h : ℝ → ℝ) (hc : Continuous h) :
    ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ * h (Real.cos φ) = ∫ t in (0 : ℝ)..1, h t := by
  let H : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, h u
  have h_deriv : ∀ φ : ℝ, HasDerivAt (fun φ => -H (Real.cos φ)) (Real.sin φ * h (Real.cos φ)) φ := by
    intro φ
    have hH : HasDerivAt H (h (Real.cos φ)) (Real.cos φ) :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (Real.cos φ))
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have hd := (hH.comp φ (Real.hasDerivAt_cos φ)).neg
    refine hd.congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ => h_deriv φ) ((continuous_sin.mul (hc.comp continuous_cos)).intervalIntegrable 0 (Real.pi / 2))
  simp only [Real.cos_pi_div_two, Real.cos_zero] at hftc
  have hH0 : H 0 = 0 := by simp [H]
  rw [hftc, hH0]
  dsimp [H]; ring

private lemma c0_eq_integral_zero_one (a : ℝ) (ha : 0 < a) :
    ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ *
        Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 - Real.sin φ ^ 2 / (2 * a)) =
      1 - (2 * a)⁻¹ * ∫ t in (0 : ℝ)..1, Real.exp (-(1 - t ^ 2) / (4 * a)) := by
  have h_rew : (fun φ : ℝ => Real.sin φ * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
      (1 - Real.sin φ ^ 2 / (2 * a))) =
      fun φ => Real.sin φ * (Real.exp (-(1 - Real.cos φ ^ 2) / (4 * a)) *
        (1 - (1 - Real.cos φ ^ 2) / (2 * a))) := by
    ext φ
    rw [show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
    ring
  rw [h_rew, integral_sin_mul_comp_cos
    (fun t => Real.exp (-(1 - t ^ 2) / (4 * a)) * (1 - (1 - t ^ 2) / (2 * a))) (by fun_prop)]
  let G : ℝ → ℝ := fun t => t * Real.exp (-(1 - t ^ 2) / (4 * a))
  have hG : ∀ t : ℝ, HasDerivAt G (Real.exp (-(1 - t ^ 2) / (4 * a)) * (1 + t ^ 2 / (2 * a))) t := by
    intro t
    have h_arg : HasDerivAt (fun t => -(1 - t ^ 2) / (4 * a)) (t / (2 * a)) t := by
      have hd := ((hasDerivAt_const t 1).sub (hasDerivAt_pow 2 t)).neg.div_const (4 * a)
      refine hd.congr_deriv ?_
      norm_num; field_simp [ha.ne']; ring
    have hd := (hasDerivAt_id t).mul ((Real.hasDerivAt_exp _).comp t h_arg)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp [G])).congr_deriv
      (by dsimp; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hG t) (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hG1 : G 1 = 1 := by simp [G]
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG1, hG0, sub_zero] at hftc
  have h_diff : ∫ t in (0 : ℝ)..1, Real.exp (-(1 - t ^ 2) / (4 * a)) *
        (1 - (1 - t ^ 2) / (2 * a)) =
      (∫ t in (0 : ℝ)..1, Real.exp (-(1 - t ^ 2) / (4 * a)) * (1 + t ^ 2 / (2 * a))) -
        (2 * a)⁻¹ * ∫ t in (0 : ℝ)..1, Real.exp (-(1 - t ^ 2) / (4 * a)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    congr 1; ext t; ring
  rw [h_diff, hftc]

private lemma c0_eq_dawson (a : ℝ) (ha : 0 < a) :
    ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ *
        Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 - Real.sin φ ^ 2 / (2 * a)) =
      1 - 2 * (2 * Real.sqrt a)⁻¹ * D (2 * Real.sqrt a)⁻¹ := by
  rw [c0_eq_integral_zero_one a ha]
  let y := (2 * Real.sqrt a)⁻¹
  have hy_pos : 0 < y := by positivity
  have h_rew : (fun t : ℝ => Real.exp (-(1 - t ^ 2) / (4 * a))) =
      fun t => Real.exp (-y ^ 2) * Real.exp ((y * t) ^ 2) := by
    ext t
    rw [← Real.exp_add]
    congr 1
    have hsq : y ^ 2 = (4 * a)⁻¹ := by
      dsimp [y]; rw [inv_pow, mul_pow, Real.sq_sqrt ha.le]; norm_num
    rw [mul_pow, hsq]
    ring
  rw [h_rew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => Real.exp (u ^ 2)) hy_pos.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  dsimp [D]
  have ha_eq : (2 * a)⁻¹ * (Real.exp (-y ^ 2) * (y⁻¹ * ∫ u in (0 : ℝ)..y, Real.exp (u ^ 2))) =
      2 * y * (Real.exp (-y ^ 2) * ∫ u in (0 : ℝ)..y, Real.exp (u ^ 2)) := by
    have hy2 : y ^ 2 = (4 * a)⁻¹ := by
      dsimp [y]; rw [inv_pow, mul_pow, Real.sq_sqrt ha.le]; norm_num
    have h2y : (2 * a)⁻¹ = 2 * y ^ 2 := by rw [hy2]; ring
    rw [h2y]
    field_simp [hy_pos.ne']
  rw [ha_eq]

private lemma dawson_hasDerivAt (y : ℝ) :
    HasDerivAt D (1 - 2 * y * D y) y := by
  have hI : HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2)) (Real.exp (y ^ 2)) y :=
    intervalIntegral.integral_hasDerivAt_right
      (Continuous.intervalIntegrable (by fun_prop) 0 y)
      ((by fun_prop : Continuous fun u : ℝ => Real.exp (u ^ 2)).stronglyMeasurableAtFilter _ _)
      (by fun_prop : Continuous fun u : ℝ => Real.exp (u ^ 2)).continuousAt
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (-2 * y * Real.exp (-y ^ 2)) y := by
    have hd := (Real.hasDerivAt_exp (-y ^ 2)).comp y ((hasDerivAt_pow 2 y).neg)
    exact hd.congr_deriv (by norm_num; ring)
  have hp := hE.mul hI
  refine hp.congr_deriv ?_
  dsimp [D]
  rw [← Real.exp_add]
  ring_nf
  simp [Real.exp_zero]
  ring

private lemma dawson_deriv_hasDerivAt (y : ℝ) :
    HasDerivAt (fun t => 1 - 2 * t * D t) (-2 * D y - 2 * y * (1 - 2 * y * D y)) y := by
  have h1 : HasDerivAt (fun t => 2 * t) 2 y := ((hasDerivAt_id y).const_mul 2).congr_deriv (by ring)
  have hp := h1.mul (dawson_hasDerivAt y)
  exact ((hasDerivAt_const y 1).sub hp).congr_deriv (by ring)

private lemma exp_neg_ge_cubic (u : ℝ) (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have h0 : ∀ s : ℝ, 0 ≤ s → Real.exp (-s) ≤ 1 := fun s hs => Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have h1 : ∀ s : ℝ, 0 ≤ s → 1 - s ≤ Real.exp (-s) := by
    intro s hs
    have hm : MonotoneOn (fun t => Real.exp (-t) - (1 - t)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro t ht; rw [interior_Ici] at ht
      have hd := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).sub
        ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
      have hder : deriv (fun t => Real.exp (-t) - (1 - t)) t = Real.exp (-t) * -1 - (0 - 1) := hd.deriv
      rw [hder]; linarith [h0 t ht.le]
    have hmem := hm (Set.mem_Ici.mpr le_rfl) hs hs
    simp only [neg_zero, Real.exp_zero, sub_zero, sub_self] at hmem
    linarith
  have h2 : ∀ s : ℝ, 0 ≤ s → Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
    intro s hs
    have hm : MonotoneOn (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro t ht; rw [interior_Ici] at ht
      have hd := (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
      have hder : deriv (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) t =
          0 - 1 + ↑2 * t ^ (2 - 1) / 2 - Real.exp (-t) * -1 := hd.deriv
      rw [hder]; norm_num; linarith [h1 t ht.le]
    have hmem := hm (Set.mem_Ici.mpr le_rfl) hs hs
    simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero, sub_self] at hmem
    linarith
  have hm : MonotoneOn (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht; rw [interior_Ici] at ht
    have hd := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).sub
      ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6))
    have hder : deriv (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) t =
        Real.exp (-t) * -1 - (0 - 1 + ↑2 * t ^ (2 - 1) / 2 - ↑3 * t ^ (3 - 1) / 6) := hd.deriv
    rw [hder]; norm_num; linarith [h2 t ht.le]
  have hmem := hm (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at hmem
  linarith

private lemma c0_one_sixth_neg :
    ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ *
        Real.exp (-Real.sin φ ^ 2 / (4 * (1 / 6 : ℝ))) *
        (1 - Real.sin φ ^ 2 / (2 * (1 / 6 : ℝ))) < 0 := by
  rw [c0_eq_integral_zero_one (1 / 6) (by norm_num)]
  have h_poly : ∫ t in (0 : ℝ)..1,
      (1 - (3 / 2 : ℝ) * (1 - t ^ 2) + ((3 / 2 : ℝ) * (1 - t ^ 2)) ^ 2 / 2 -
        ((3 / 2 : ℝ) * (1 - t ^ 2)) ^ 3 / 6) = 12 / 35 := by
    let P : ℝ → ℝ := fun t =>
      t - (3 / 2 : ℝ) * (t - t ^ 3 / 3) + (9 / 8 : ℝ) * (t - 2 * t ^ 3 / 3 + t ^ 5 / 5) -
        (9 / 16 : ℝ) * (t - t ^ 3 + 3 * t ^ 5 / 5 - t ^ 7 / 7)
    have hP : ∀ t : ℝ, HasDerivAt P
        (1 - (3 / 2 : ℝ) * (1 - t ^ 2) + ((3 / 2 : ℝ) * (1 - t ^ 2)) ^ 2 / 2 -
          ((3 / 2 : ℝ) * (1 - t ^ 2)) ^ 3 / 6) t := by
      intro t
      have h1 := hasDerivAt_id t
      have h3 := (hasDerivAt_pow 3 t).div_const 3
      have h5 := (hasDerivAt_pow 5 t).div_const 5
      have h7 := (hasDerivAt_pow 7 t).div_const 7
      have hd := ((h1.sub ((h1.sub h3).const_mul (3 / 2 : ℝ))).add
        (((h1.sub (h3.const_mul 2)).add h5).const_mul (9 / 8 : ℝ))).sub
        ((((h1.sub (hasDerivAt_pow 3 t)).add (h5.const_mul 3)).sub h7).const_mul (9 / 16 : ℝ))
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        dsimp [P]; ring)).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hP t)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    dsimp [P]
    norm_num
  have h_le : 12 / 35 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-(1 - t ^ 2) / (4 * (1 / 6 : ℝ))) := by
    rw [← h_poly]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht => ?_
    have hu : 0 ≤ (3 / 2 : ℝ) * (1 - t ^ 2) := by
      nlinarith [ht.1, ht.2]
    have hexp := exp_neg_ge_cubic ((3 / 2 : ℝ) * (1 - t ^ 2)) hu
    convert hexp using 2
    ring
  linarith

private lemma threshold_exists :
    ∃ a₀ : ℝ, 1 / 6 < a₀ ∧ ∀ a : ℝ, 0 < a → (0 < OMA.S_mo_473556.f a 0 ↔ a₀ < a) := by
  have h_f0 : ∀ a : ℝ, 0 < a →
      OMA.S_mo_473556.f a 0 = (2 * a)⁻¹ * (1 - 2 * (2 * Real.sqrt a)⁻¹ * D (2 * Real.sqrt a)⁻¹) := by
    intro a ha
    rw [f_eq_series a 0 ha]
    have h_zero : (fun m : ℕ => ((0 : ℝ) / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
        ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
          Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))) =
        fun m => if m = 0 then ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ *
          Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 - Real.sin φ ^ 2 / (2 * a)) else 0 := by
      ext m
      rcases m with _ | m
      · simp
      · simp
    rw [h_zero, tsum_ite_eq, show -(0 : ℝ) ^ 2 / (4 * a) = 0 by simp, Real.exp_zero, mul_one,
      c0_eq_dawson a ha]
  let g : ℝ → ℝ := fun y => 1 - 2 * y * D y
  have hD_pos : ∀ y : ℝ, 0 < y → 0 < D y := by
    intro y hy
    refine mul_pos (Real.exp_pos _) ?_
    calc (0 : ℝ) < ∫ _ in (0 : ℝ)..y, (1 : ℝ) := by simp [hy]
      _ ≤ ∫ u in (0 : ℝ)..y, Real.exp (u ^ 2) := by
          refine intervalIntegral.integral_mono_on hy.le intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) 0 y) fun u _ =>
              Real.one_le_exp (sq_nonneg u)
  have hD_cont : Continuous D := by
    have h_deriv : ∀ y : ℝ, DifferentiableAt ℝ D y := fun y => (dawson_hasDerivAt y).differentiableAt
    exact continuous_iff_continuousAt.mpr fun y => (h_deriv y).continuousAt
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_zero : g 0 = 1 := by simp [g]
  have hg_y1 : g (Real.sqrt (3 / 2)) < 0 := by
    have hy : (2 * Real.sqrt (1 / 6 : ℝ))⁻¹ = Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num),
        ← Real.sqrt_inv]
      norm_num
    dsimp [g]
    rw [← hy, ← c0_eq_dawson (1 / 6) (by norm_num)]
    exact c0_one_sixth_neg
  have h_iv : ∃ y₀ ∈ Set.Ioo 0 (Real.sqrt (3 / 2)), g y₀ = 0 := by
    have hy_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hmem : (0 : ℝ) ∈ Set.Icc (g (Real.sqrt (3 / 2))) (g 0) := ⟨hg_y1.le, by linarith [hg_zero]⟩
    have hiv := intermediate_value_Icc' hy_pos.le hg_cont.continuousOn hmem
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hiv
    refine ⟨y₀, ⟨lt_of_le_of_ne hy₀_mem.1 ?_, lt_of_le_of_ne hy₀_mem.2 ?_⟩, hy₀_eq⟩
    · intro h0; rw [← h0, hg_zero] at hy₀_eq; norm_num at hy₀_eq
    · intro h1; rw [h1] at hy₀_eq; linarith
  obtain ⟨y₀, ⟨hy₀_pos, hy₀_lt⟩, hy₀_eq⟩ := h_iv
  have h_no_min : ∀ a b z : ℝ, 0 < a → a < b → z ∈ Set.Ioo a b → IsMinOn D (Set.Icc a b) z → False := by
    intro a b z ha_pos hab hz hmin
    have hz_loc : IsLocalMin D z := hmin.isLocalMin (Icc_mem_nhds hz.1 hz.2)
    have hDz : 1 - 2 * z * D z = 0 := hz_loc.hasDerivAt_eq_zero (dawson_hasDerivAt z)
    have hz_pos : 0 < z := lt_trans ha_pos hz.1
    have hD_dd : HasDerivAt g (-2 * D z) z := by
      have h := dawson_deriv_hasDerivAt z
      rwa [hDz, mul_zero, sub_zero] at h
    have h_neg : -2 * D z < 0 := by linarith [hD_pos z hz_pos]
    have h_ev : ∃ δ > 0, z + δ ≤ b ∧ ∀ t ∈ Set.Ioo z (z + δ), g t < 0 := by
      have h_lim := (hD_dd.tendsto_slope_zero_right).eventually (eventually_lt_nhds h_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_lim
      obtain ⟨ε, hε_pos, hε⟩ := h_lim
      refine ⟨min (ε / 2) (b - z), lt_min (by positivity) (sub_pos.mpr hz.2),
        by linarith [min_le_right (ε / 2) (b - z)], fun t ht => ?_⟩
      have h_dist : dist (t - z) 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ht.1)]
        linarith [ht.2, min_le_left (ε / 2) (b - z)]
      have h_sl := hε h_dist (sub_pos.mpr ht.1)
      simp only [smul_eq_mul, add_sub_cancel] at h_sl
      nlinarith [inv_pos.mpr (sub_pos.mpr ht.1)]
    obtain ⟨δ, hδ_pos, hzb, h_neg_g⟩ := h_ev
    have h_anti : AntitoneOn D (Set.Icc z (z + δ / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc z (z + δ / 2)) hD_cont.continuousOn
        (fun t _ => (dawson_hasDerivAt t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Icc] at ht
      rw [(dawson_hasDerivAt t).deriv]
      exact (h_neg_g t ⟨ht.1, by linarith [ht.2]⟩).le
    have h_strict : D (z + δ / 2) < D z := by
      have h_anti_le := h_anti (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
        (by linarith)
      have h_ne : D (z + δ / 2) ≠ D z := by
        intro heq
        have h_const : ∀ t ∈ Set.Icc z (z + δ / 2), D t = D z := fun t ht =>
          le_antisymm (h_anti (Set.left_mem_Icc.mpr (by linarith)) ht ht.1)
            (heq ▸ h_anti ht (Set.right_mem_Icc.mpr (by linarith)) ht.2)
        have hm_mem : (z + δ / 4) ∈ Set.Ioo z (z + δ) := ⟨by linarith, by linarith⟩
        have h_deriv_zero : HasDerivWithinAt D 0 (Set.Icc z (z + δ / 2)) (z + δ / 4) := by
          refine (hasDerivWithinAt_const (z + δ / 4) (Set.Icc z (z + δ / 2)) (D z)).congr
            (fun t ht => h_const t ht) (h_const _ ⟨by linarith, by linarith⟩)
        have h_eq0 : g (z + δ / 4) = 0 := by
          have h_const_deriv : HasDerivAt D 0 (z + δ / 4) :=
            (hasDerivAt_const (z + δ / 4) (D z)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : z < z + δ / 4)
                (by linarith : z + δ / 4 < z + δ / 2))
                fun t ht => h_const t ⟨ht.1.le, ht.2.le⟩)
          exact (dawson_hasDerivAt (z + δ / 4)).unique h_const_deriv
        linarith [h_neg_g (z + δ / 4) hm_mem]
      exact lt_of_le_of_ne h_anti_le h_ne
    have h_in : z + δ / 2 ∈ Set.Icc a b := ⟨by linarith [hz.1], by linarith⟩
    have h_min_le : D z ≤ D (z + δ / 2) := hmin h_in
    linarith
  have h_pos_left : ∀ y : ℝ, 0 < y → y < y₀ → 0 < g y := by
    intro y hy hyy₀
    by_contra h_le
    push Not at h_le
    have hD_y0_dd : HasDerivAt g (-2 * D y₀) y₀ := by
      have h := dawson_deriv_hasDerivAt y₀
      dsimp [g] at hy₀_eq
      rwa [hy₀_eq, mul_zero, sub_zero] at h
    have hw : ∃ w ∈ Set.Ioo y y₀, 0 < g w := by
      have h_neg : -2 * D y₀ < 0 := by linarith [hD_pos y₀ hy₀_pos]
      have h_lim := (hD_y0_dd.tendsto_slope_zero_left).eventually (eventually_lt_nhds h_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_lim
      obtain ⟨ε, hε_pos, hε⟩ := h_lim
      let δ := min (ε / 2) ((y₀ - y) / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
      have hδ_le_y : δ ≤ (y₀ - y) / 2 := min_le_right _ _
      have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
      let w := y₀ - δ
      refine ⟨w, ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩, ?_⟩
      have h_neg_w : w - y₀ < 0 := by
        dsimp [w]; linarith
      have h_dist : dist (w - y₀) 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_neg h_neg_w]
        dsimp [w]
        linarith
      have h_sl := hε h_dist h_neg_w
      simp only [smul_eq_mul] at h_sl
      rw [add_sub_cancel, show g y₀ = 0 from hy₀_eq, sub_zero] at h_sl
      nlinarith [inv_lt_zero.mpr h_neg_w]
    obtain ⟨w, ⟨hyw, hwy₀⟩, hgw_pos⟩ := hw
    obtain ⟨z, hz_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn ⟨y, Set.left_mem_Icc.mpr hyw.le⟩
      hD_cont.continuousOn
    have hz_ne_w : z ≠ w := by
      intro hzw
      rw [hzw] at hz_min
      have hw_loc := (dawson_hasDerivAt w)
      have hgw_pos' : (0 : ℝ) < 1 - 2 * w * D w := hgw_pos
      have h_pos_g := (hw_loc.tendsto_slope_zero_left).eventually (eventually_gt_nhds hgw_pos')
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_pos_g
      obtain ⟨ε, hε_pos, hε⟩ := h_pos_g
      let δ := min (ε / 2) ((w - y) / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
      have hδ_le_y : δ ≤ (w - y) / 2 := min_le_right _ _
      have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
      let t := w - δ
      have h_neg_t : t - w < 0 := by
        dsimp [t]; linarith
      have h_dist : dist (t - w) 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_neg h_neg_t]
        dsimp [t]
        linarith
      have h_sl := hε h_dist h_neg_t
      simp only [smul_eq_mul] at h_sl
      rw [add_sub_cancel] at h_sl
      have hDt : D t < D w := by
        have hmul : (t - w) * ((t - w)⁻¹ * (D t - D w)) < 0 := mul_neg_of_neg_of_pos h_neg_t h_sl
        rw [← mul_assoc, mul_inv_cancel₀ h_neg_t.ne, one_mul] at hmul
        linarith
      have ht_in : t ∈ Set.Icc y w :=
        ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
      have h_min_le : D w ≤ D t := hz_min ht_in
      linarith
    have hz_ne_y : z ≠ y := by
      intro hzy
      rw [hzy] at hz_min
      have h_dd : HasDerivAt g (-2 * D y - 2 * y * g y) y := dawson_deriv_hasDerivAt y
      have h_ev_neg : ∃ δ > 0, y + δ ≤ w ∧ ∀ t ∈ Set.Ioo y (y + δ), g t < 0 := by
        rcases lt_or_eq_of_le h_le with hlt | heq
        · have hc := (hg_cont.continuousAt.tendsto (x := y)).eventually (eventually_lt_nhds hlt)
          rw [Metric.eventually_nhds_iff] at hc
          obtain ⟨ε, hε_pos, hε⟩ := hc
          refine ⟨min (ε / 2) (w - y), lt_min (by linarith) (sub_pos.mpr hyw),
            by linarith [min_le_right (ε / 2) (w - y)], fun t ht => ?_⟩
          refine hε ?_
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          linarith [ht.2, min_le_left (ε / 2) (w - y), hε_pos]
        · have h_rhs_neg : -2 * D y - 2 * y * g y < 0 := by
            rw [heq, mul_zero, sub_zero]; linarith [hD_pos y hy]
          have h_lim := (h_dd.tendsto_slope_zero_right).eventually (eventually_lt_nhds h_rhs_neg)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_lim
          obtain ⟨ε, hε_pos, hε⟩ := h_lim
          refine ⟨min (ε / 2) (w - y), lt_min (by linarith) (sub_pos.mpr hyw),
            by linarith [min_le_right (ε / 2) (w - y)], fun t ht => ?_⟩
          have h_dist : dist (t - y) 0 < ε := by
            rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ht.1)]
            linarith [ht.2, min_le_left (ε / 2) (w - y), hε_pos]
          have h_sl := hε h_dist (sub_pos.mpr ht.1)
          simp only [smul_eq_mul] at h_sl
          rw [add_sub_cancel, heq, sub_zero] at h_sl
          nlinarith [inv_pos.mpr (sub_pos.mpr ht.1)]
      obtain ⟨δ, hδ_pos, hyw', hg_neg⟩ := h_ev_neg
      have h_anti : AntitoneOn D (Set.Icc y (y + δ / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc y (y + δ / 2)) hD_cont.continuousOn
          (fun t _ => (dawson_hasDerivAt t).differentiableAt.differentiableWithinAt)
        intro t ht; rw [interior_Icc] at ht; rw [(dawson_hasDerivAt t).deriv]
        exact (hg_neg t ⟨ht.1, by linarith [ht.2]⟩).le
      have h_dy : D (y + δ / 2) < D y := by
        have h1 := h_anti (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
          (by linarith)
        have hne : D (y + δ / 2) ≠ D y := by
          intro heq
          have h_const : ∀ t ∈ Set.Icc y (y + δ / 2), D t = D y := fun t ht =>
            le_antisymm (h_anti (Set.left_mem_Icc.mpr (by linarith)) ht ht.1)
              (heq ▸ h_anti ht (Set.right_mem_Icc.mpr (by linarith)) ht.2)
          have h0 : g (y + δ / 4) = 0 := by
            have h_const_deriv : HasDerivAt D 0 (y + δ / 4) :=
              (hasDerivAt_const (y + δ / 4) (D y)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : y < y + δ / 4)
                  (by linarith : y + δ / 4 < y + δ / 2))
                  fun t ht => h_const t ⟨ht.1.le, ht.2.le⟩)
            exact (dawson_hasDerivAt (y + δ / 4)).unique h_const_deriv
          linarith [hg_neg (y + δ / 4) ⟨by linarith, by linarith⟩]
        exact lt_of_le_of_ne h1 hne
      have h_min_le : D y ≤ D (y + δ / 2) := hz_min ⟨by linarith, by linarith⟩
      linarith
    exact h_no_min y w z hy hyw ⟨lt_of_le_of_ne hz_mem.1 hz_ne_y.symm,
      lt_of_le_of_ne hz_mem.2 hz_ne_w⟩ hz_min
  have h_neg_right : ∀ y : ℝ, y₀ < y → g y < 0 := by
    intro y hy₀y
    by_contra h_ge
    push Not at h_ge
    have hD_y0_dd : HasDerivAt g (-2 * D y₀) y₀ := by
      have h := dawson_deriv_hasDerivAt y₀
      dsimp [g] at hy₀_eq
      rwa [hy₀_eq, mul_zero, sub_zero] at h
    have hw : ∃ w ∈ Set.Ioo y₀ y, g w < 0 := by
      have h_neg : -2 * D y₀ < 0 := by linarith [hD_pos y₀ hy₀_pos]
      have h_lim := (hD_y0_dd.tendsto_slope_zero_right).eventually (eventually_lt_nhds h_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_lim
      obtain ⟨ε, hε_pos, hε⟩ := h_lim
      let δ := min (ε / 2) ((y - y₀) / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
      have hδ_le_y : δ ≤ (y - y₀) / 2 := min_le_right _ _
      have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
      let w := y₀ + δ
      refine ⟨w, ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩, ?_⟩
      have h_pos_w : 0 < w - y₀ := by
        dsimp [w]; linarith
      have h_dist : dist (w - y₀) 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos h_pos_w]
        dsimp [w]
        linarith
      have h_sl := hε h_dist h_pos_w
      simp only [smul_eq_mul] at h_sl
      rw [add_sub_cancel, show g y₀ = 0 from hy₀_eq, sub_zero] at h_sl
      nlinarith [inv_pos.mpr h_pos_w]
    obtain ⟨w, ⟨hy₀w, hwy⟩, hgw_neg⟩ := hw
    obtain ⟨z, hz_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn ⟨w, Set.left_mem_Icc.mpr hwy.le⟩
      hD_cont.continuousOn
    have hz_ne_w : z ≠ w := by
      intro hzw
      rw [hzw] at hz_min
      have h_neg_g := (hg_cont.continuousAt.tendsto (x := w)).eventually (eventually_lt_nhds hgw_neg)
      rw [Metric.eventually_nhds_iff] at h_neg_g
      obtain ⟨ε, hε_pos, hε⟩ := h_neg_g
      let δ := min (ε / 2) ((y - w) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have h_anti : AntitoneOn D (Set.Icc w (w + δ)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc w (w + δ)) hD_cont.continuousOn
          (fun t _ => (dawson_hasDerivAt t).differentiableAt.differentiableWithinAt)
        intro t ht; rw [interior_Icc] at ht; rw [(dawson_hasDerivAt t).deriv]
        have h_d : dist t w < ε := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          dsimp [δ] at ht
          linarith [ht.2, min_le_left (ε / 2) ((y - w) / 2), hε_pos]
        exact (hε h_d).le
      have h_dw : D (w + δ) < D w := by
        have h1 := h_anti (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
          (by linarith)
        have hne : D (w + δ) ≠ D w := by
          intro heq
          have h_const : ∀ t ∈ Set.Icc w (w + δ), D t = D w := fun t ht =>
            le_antisymm (h_anti (Set.left_mem_Icc.mpr (by linarith)) ht ht.1)
              (heq ▸ h_anti ht (Set.right_mem_Icc.mpr (by linarith)) ht.2)
          have h0 : g (w + δ / 2) = 0 := by
            have h_const_deriv : HasDerivAt D 0 (w + δ / 2) :=
              (hasDerivAt_const (w + δ / 2) (D w)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : w < w + δ / 2)
                  (by linarith : w + δ / 2 < w + δ))
                  fun t ht => h_const t ⟨ht.1.le, ht.2.le⟩)
            exact (dawson_hasDerivAt (w + δ / 2)).unique h_const_deriv
          have ht_neg : g (w + δ / 2) < 0 := by
            refine hε ?_
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith : 0 < δ / 2)]
            dsimp [δ]
            linarith [min_le_left (ε / 2) ((y - w) / 2), hε_pos]
          linarith
        exact lt_of_le_of_ne h1 hne
      have h_min_le : D w ≤ D (w + δ) :=
        hz_min ⟨by linarith, by dsimp [δ]; linarith [min_le_right (ε / 2) ((y - w) / 2)]⟩
      linarith
    have hz_ne_y : z ≠ y := by
      intro hzy
      rw [hzy] at hz_min
      have h_ev_pos : ∃ δ > 0, w ≤ y - δ ∧ ∀ t ∈ Set.Ioo (y - δ) y, 0 < g t := by
        rcases lt_or_eq_of_le h_ge with heq | hgt
        · have hc := (hg_cont.continuousAt.tendsto (x := y)).eventually (eventually_gt_nhds heq)
          rw [Metric.eventually_nhds_iff] at hc
          obtain ⟨ε, hε_pos, hε⟩ := hc
          refine ⟨min (ε / 2) ((y - w) / 2), lt_min (by linarith) (by linarith),
            by linarith [min_le_right (ε / 2) ((y - w) / 2)], fun t ht => ?_⟩
          refine hε ?_
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]
          linarith [ht.1, min_le_left (ε / 2) ((y - w) / 2), hε_pos]
        · have h_dd := dawson_deriv_hasDerivAt y
          dsimp [g] at hgt
          rw [← hgt, mul_zero, sub_zero] at h_dd
          have h_neg : -2 * D y < 0 := by linarith [hD_pos y (lt_trans hy₀_pos hy₀y)]
          have h_lim := (h_dd.tendsto_slope_zero_left).eventually (eventually_lt_nhds h_neg)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_lim
          obtain ⟨ε, hε_pos, hε⟩ := h_lim
          refine ⟨min (ε / 2) ((y - w) / 2), lt_min (by linarith) (by linarith),
            by linarith [min_le_right (ε / 2) ((y - w) / 2)], fun t ht => ?_⟩
          have h_neg_t : t - y < 0 := sub_neg.mpr ht.2
          have h_dist : dist (t - y) 0 < ε := by
            rw [Real.dist_eq, sub_zero, abs_of_neg h_neg_t]
            linarith [ht.1, min_le_left (ε / 2) ((y - w) / 2), hε_pos]
          have h_sl := hε h_dist h_neg_t
          simp only [smul_eq_mul] at h_sl
          rw [add_sub_cancel] at h_sl
          rw [← hgt, sub_zero] at h_sl
          dsimp [g]
          nlinarith [inv_lt_zero.mpr h_neg_t]
      obtain ⟨δ, hδ_pos, hwy', hg_pos⟩ := h_ev_pos
      have h_mono : MonotoneOn D (Set.Icc (y - δ / 2) y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (y - δ / 2) y) hD_cont.continuousOn
          (fun t _ => (dawson_hasDerivAt t).differentiableAt.differentiableWithinAt)
        intro t ht; rw [interior_Icc] at ht; rw [(dawson_hasDerivAt t).deriv]
        exact (hg_pos t ⟨by linarith [ht.1], ht.2⟩).le
      have h_dy : D (y - δ / 2) < D y := by
        have h1 := h_mono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
          (by linarith)
        have hne : D (y - δ / 2) ≠ D y := by
          intro heq
          have h_const : ∀ t ∈ Set.Icc (y - δ / 2) y, D t = D y := fun t ht =>
            le_antisymm (h_mono ht (Set.right_mem_Icc.mpr (by linarith)) ht.2)
              (heq ▸ h_mono (Set.left_mem_Icc.mpr (by linarith)) ht ht.1)
          have h0 : g (y - δ / 4) = 0 := by
            have h_const_deriv : HasDerivAt D 0 (y - δ / 4) :=
              (hasDerivAt_const (y - δ / 4) (D y)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : y - δ / 2 < y - δ / 4)
                  (by linarith : y - δ / 4 < y))
                  fun t ht => h_const t ⟨ht.1.le, ht.2.le⟩)
            exact (dawson_hasDerivAt (y - δ / 4)).unique h_const_deriv
          linarith [hg_pos (y - δ / 4) ⟨by linarith, by linarith⟩]
        exact lt_of_le_of_ne h1 hne
      have h_min_le : D y ≤ D (y - δ / 2) := hz_min ⟨by linarith, by linarith⟩
      linarith
    exact h_no_min w y z (lt_trans hy₀_pos hy₀w) hwy ⟨lt_of_le_of_ne hz_mem.1 hz_ne_w.symm,
      lt_of_le_of_ne hz_mem.2 hz_ne_y⟩ hz_min
  let a₀ : ℝ := (4 * y₀ ^ 2)⁻¹
  have ha₀_lb : 1 / 6 < a₀ := by
    have hsq : y₀ ^ 2 < 3 / 2 := by
      have h1 : y₀ ^ 2 < (Real.sqrt (3 / 2)) ^ 2 := pow_lt_pow_left₀ hy₀_lt hy₀_pos.le two_ne_zero
      rwa [Real.sq_sqrt (by norm_num)] at h1
    dsimp [a₀]
    rw [show (1 / 6 : ℝ) = (4 * (3 / 2 : ℝ))⁻¹ by norm_num]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  refine ⟨a₀, ha₀_lb, fun a ha => ?_⟩
  rw [h_f0 a ha]
  have h2a_pos : 0 < (2 * a)⁻¹ := by positivity
  rw [mul_pos_iff_of_pos_left h2a_pos]
  let y := (2 * Real.sqrt a)⁻¹
  have hy_pos : 0 < y := by positivity
  have hy_lt_iff : y < y₀ ↔ a₀ < a := by
    dsimp [y, a₀]
    have h1 : (2 * Real.sqrt a)⁻¹ < y₀ ↔ y₀⁻¹ < 2 * Real.sqrt a := inv_lt_comm₀ (by positivity) hy₀_pos
    rw [h1]
    have h2 : y₀⁻¹ < 2 * Real.sqrt a ↔ (y₀⁻¹) ^ 2 < (2 * Real.sqrt a) ^ 2 := by
      constructor
      · intro h; exact pow_lt_pow_left₀ h (by positivity) two_ne_zero
      · intro h; exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h
    rw [h2, inv_pow, mul_pow, Real.sq_sqrt ha.le]
    have h4 : (y₀ ^ 2)⁻¹ < (2 ^ 2 : ℝ) * a ↔ (4 * y₀ ^ 2)⁻¹ < a := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity), inv_lt_iff_one_lt_mul₀ (by positivity)]
      constructor <;> intro h <;> linarith
    exact h4
  change 0 < g y ↔ a₀ < a
  rw [← hy_lt_iff]
  constructor
  · intro hgy
    by_contra h_le
    push Not at h_le
    rcases eq_or_lt_of_le h_le with rfl | hgt
    · linarith [hy₀_eq]
    · linarith [h_neg_right y hgt]
  · intro hy_lt
    exact h_pos_left y hy_pos hy_lt

end MO473556Proof

theorem OMA.solution : type_of% @OMA.S_mo_473556.main := by
  obtain ⟨a₀, ha₀_lb, ha₀_iff⟩ := MO473556Proof.threshold_exists
  refine ⟨a₀, by linarith, ha₀_iff, fun a ha r _ => ?_⟩
  have ha_pos : 0 < a := by linarith
  have ha_sixth : 1 / 6 < a := by linarith
  rw [MO473556Proof.f_eq_series a r ha_pos]
  have h_pref_pos : 0 < (2 * a)⁻¹ * Real.exp (-r ^ 2 / (4 * a)) := by positivity
  refine mul_pos h_pref_pos ?_
  have h_c0_pos : 0 < ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ *
      Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 - Real.sin φ ^ 2 / (2 * a)) := by
    have hf0 : 0 < OMA.S_mo_473556.f a 0 := (ha₀_iff a ha_pos).mpr ha
    rw [MO473556Proof.f_eq_series a 0 ha_pos] at hf0
    have h_zero : (fun m : ℕ => ((0 : ℝ) / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
        ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
          Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))) =
        fun m => if m = 0 then ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ *
          Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 - Real.sin φ ^ 2 / (2 * a)) else 0 := by
      ext m; rcases m with _ | m <;> simp
    rw [h_zero, tsum_ite_eq, show -(0 : ℝ) ^ 2 / (4 * a) = 0 by simp, Real.exp_zero, mul_one] at hf0
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < (2 * a)⁻¹)).mp hf0
  have h_cm_nonneg : ∀ m : ℕ, 0 ≤ (r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
      ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
        Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)) := by
    intro m
    rcases m with _ | m
    · simpa using h_c0_pos.le
    · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun φ hφ => ?_)
      have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc
        ⟨hφ.1, hφ.2.trans (by linarith [Real.pi_pos])⟩
      have hsin_le : Real.sin φ ^ 2 ≤ 1 := by
        nlinarith [Real.sin_le_one φ, hsin_nn]
      have h_lin : 0 ≤ 1 + 2 * ((m + 1 : ℕ) : ℝ) - Real.sin φ ^ 2 / (2 * a) := by
        have h1 : Real.sin φ ^ 2 / (2 * a) ≤ 1 / (2 * a) := by gcongr
        have h2 : 1 / (2 * a) < 3 := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        have h3 : (3 : ℝ) ≤ 1 + 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      exact mul_nonneg (mul_nonneg (pow_nonneg hsin_nn _) (Real.exp_pos _).le) h_lin
  have h_summ : Summable fun m : ℕ => (r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
      ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
        Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)) := by
    have hb : ∀ m : ℕ, ‖(r / (4 * a)) ^ (2 * m) / (Nat.factorial m : ℝ) ^ 2 *
          ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
            Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))‖ ≤
        (Real.pi / 2 * (3 + (2 * a)⁻¹)) * ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
      intro m
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial m : ℝ) ^ 2)]
      have h_int_bd : |∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
            Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))| ≤
          (Real.pi / 2) * (1 + 2 * (m : ℝ) + (2 * a)⁻¹) := by
        calc |∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
                Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))|
            ≤ ∫ φ in (0 : ℝ)..Real.pi / 2, |Real.sin φ ^ (2 * m + 1) *
                Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))| :=
              intervalIntegral.abs_integral_le_integral_abs (by positivity)
          _ ≤ ∫ _ in (0 : ℝ)..Real.pi / 2, (1 + 2 * (m : ℝ) + (2 * a)⁻¹) := by
              have hint_norm : IntervalIntegrable (fun φ : ℝ => |Real.sin φ ^ (2 * m + 1) *
                  Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))|)
                  volume 0 (Real.pi / 2) :=
                Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
              refine intervalIntegral.integral_mono_on (by positivity) hint_norm
                intervalIntegrable_const fun φ _ => ?_
              rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
              have hs1 : |Real.sin φ| ^ (2 * m + 1) ≤ 1 :=
                pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one φ)
              have he1 : Real.exp (-Real.sin φ ^ 2 / (4 * a)) ≤ 1 := by
                rw [Real.exp_le_one_iff]
                exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
              have hlin : |1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)| ≤
                  1 + 2 * (m : ℝ) + (2 * a)⁻¹ := by
                have h1 := abs_sub (1 + 2 * (m : ℝ)) (Real.sin φ ^ 2 / (2 * a))
                have h2 : |1 + 2 * (m : ℝ)| = 1 + 2 * (m : ℝ) := abs_of_nonneg (by positivity)
                have h3 : |Real.sin φ ^ 2 / (2 * a)| ≤ (2 * a)⁻¹ := by
                  rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
                  exact mul_le_of_le_one_left (by positivity) (Real.sin_sq_le_one φ)
                linarith
              calc |Real.sin φ| ^ (2 * m + 1) * Real.exp (-Real.sin φ ^ 2 / (4 * a)) *
                    |1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a)|
                  ≤ 1 * 1 * (1 + 2 * (m : ℝ) + (2 * a)⁻¹) := by gcongr
                _ = 1 + 2 * (m : ℝ) + (2 * a)⁻¹ := by ring
          _ = (Real.pi / 2) * (1 + 2 * (m : ℝ) + (2 * a)⁻¹) := by simp [mul_comm]; ring
      have hm1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hm_le : (m : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.self_le_factorial m
      have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
      have h_term : (1 + 2 * (m : ℝ) + (2 * a)⁻¹) / (Nat.factorial m : ℝ) ≤ 3 + (2 * a)⁻¹ := by
        rw [div_le_iff₀ hm_pos]; nlinarith [hm1, hm_le, show (0 : ℝ) ≤ (2 * a)⁻¹ by positivity]
      rw [pow_mul]
      calc (|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2 *
            |∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * m + 1) *
              Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * (m : ℝ) - Real.sin φ ^ 2 / (2 * a))|
          ≤ (|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ) ^ 2 *
            ((Real.pi / 2) * (1 + 2 * (m : ℝ) + (2 * a)⁻¹)) := by gcongr
        _ = (Real.pi / 2) * ((1 + 2 * (m : ℝ) + (2 * a)⁻¹) / (Nat.factorial m : ℝ)) *
              ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by field_simp [hm_pos.ne']
        _ ≤ (Real.pi / 2 * (3 + (2 * a)⁻¹)) * ((|r / (4 * a)| ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
            gcongr
    exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _) hb
  have h_le_sum := h_summ.le_tsum 0 (fun m _ => h_cm_nonneg m)
  have h_m0_pos : 0 < (r / (4 * a)) ^ (2 * 0) / (Nat.factorial 0 : ℝ) ^ 2 *
      ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sin φ ^ (2 * 0 + 1) *
        Real.exp (-Real.sin φ ^ 2 / (4 * a)) * (1 + 2 * ((0 : ℕ) : ℝ) - Real.sin φ ^ 2 / (2 * a)) := by
    simpa using h_c0_pos
  linarith

