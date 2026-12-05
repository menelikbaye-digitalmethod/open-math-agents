import OMAStatements.S_mo_140292
import Mathlib

namespace W281C

open MeasureTheory

lemma F_eq (t : ℝ) (ht : 0 ≤ t) (hn : ∀ n : ℕ, t ≠ n) :
    OMA.S_mo_140292.F t = t - (Nat.floor t : ℝ) := by
  unfold OMA.S_mo_140292.F
  set n := Nat.floor t with hn'
  set u := t - (n : ℝ) with hu
  have h1 : (n : ℝ) ≤ t := Nat.floor_le ht
  have h2 : t < n + 1 := Nat.lt_floor_add_one t
  have hne : t ≠ n := hn n
  have hu0 : 0 < u := by
    have : (n : ℝ) < t := lt_of_le_of_ne h1 (Ne.symm hne)
    linarith
  have hu1 : u < 1 := by linarith
  have hpi := Real.pi_pos
  have ht' : Real.pi * t = Real.pi * u + n * Real.pi := by rw [hu]; ring
  have hsin : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hcot : Real.cot (Real.pi * t) = Real.tan (Real.pi / 2 - Real.pi * u) := by
    rw [Real.cot_eq_cos_div_sin, ht', Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi,
      Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    have : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  rw [hcot, Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp
  ring

end W281C

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_140292.main := by
  intro s hs
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := by linear_combination h
    rw [this] at hs; simp at hs
  have hζ : riemannZeta s =
      s * ∫ t in Set.Ioi (1 : ℝ), ((Nat.floor t : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← LSeries_one_eq_riemannZeta hs]
    rw [LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs]
    · congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp
    · apply Asymptotics.isBigO_of_le
      intro n
      simp
  have hA : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    have : -(s + 1) + 1 = -s := by ring
    rw [this]
    simp
  have hB : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    simp
    have : (-s + 1) = -(s - 1) := by ring
    rw [this, div_neg, neg_div, neg_neg, one_div]
  have iA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have iB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have iC : IntegrableOn (fun t : ℝ => ((Nat.floor t : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) := by
    refine Integrable.mono' (show Integrable (fun t : ℝ => (t : ℂ) ^ (-s))
      (volume.restrict (Set.Ioi 1)) from iB).norm ?_ ?_
    · apply AEStronglyMeasurable.mul
      · exact (Measurable.comp (by fun_prop) (Nat.measurable_floor (R := ℝ))).aestronglyMeasurable
      · exact iA.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      rw [norm_mul, Complex.norm_natCast]
      have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * (t : ℂ) := by
        have h3 : (t : ℂ) ^ (-(s + 1) + 1) = (t : ℂ) ^ (-(s + 1)) * (t : ℂ) ^ (1 : ℂ) :=
          Complex.cpow_add _ _ (by exact_mod_cast ht0.ne')
        rw [Complex.cpow_one] at h3
        rw [← h3]
        ring_nf
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_comm]
      apply mul_le_mul_of_nonneg_left (Nat.floor_le ht0.le) (norm_nonneg _)
  have hcount : (Set.range (fun n : ℕ => (n : ℝ))).Countable := Set.countable_range _
  have hae : (fun t : ℝ => ((1 / 2 - OMA.S_mo_140292.F t : ℝ) : ℂ) / (t : ℂ) ^ (s + 1))
      =ᵐ[volume.restrict (Set.Ioi 1)]
      (fun t : ℝ => (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1)) - (t : ℂ) ^ (-s) +
        ((Nat.floor t : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    have hnull : volume (Set.range (fun n : ℕ => (n : ℝ))) = 0 := hcount.measure_zero _
    have : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.range (fun n : ℕ => (n : ℝ)) :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [this] with t htn ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hn : ∀ n : ℕ, t ≠ n := fun n h => htn ⟨n, h.symm⟩
    rw [W281C.F_eq t ht0.le hn]
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * (t : ℂ) := by
      have h3 : (t : ℂ) ^ (-(s + 1) + 1) = (t : ℂ) ^ (-(s + 1)) * (t : ℂ) ^ (1 : ℂ) :=
        Complex.cpow_add _ _ htc
      rw [Complex.cpow_one] at h3
      rw [← h3]
      ring_nf
    rw [e, Complex.cpow_neg, div_eq_mul_inv]
    push_cast
    ring
  unfold OMA.S_mo_140292.Z
  rw [integral_congr_ae hae, integral_add _ iC, integral_sub _ iB, integral_const_mul, hA, hB, hζ]
  · field_simp
    ring
  · exact iA.const_mul _
  · exact (iA.const_mul _).sub iB
