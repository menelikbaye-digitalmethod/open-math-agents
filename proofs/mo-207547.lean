import OMAStatements.S_mo_207547

open scoped BigOperators ComplexConjugate
open MeasureTheory Set Filter

namespace OMA.P207547

private lemma exists_nat_bound_of_hasCompactSupport {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    ∃ K : ℕ, ∀ t : ℝ, (K : ℝ) < |t| → φ t = 0 := by
  have hb : Bornology.IsBounded (tsupport φ) := hsupp.isBounded
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℝ)
  obtain ⟨K, hK⟩ := exists_nat_gt R
  refine ⟨K, fun t ht => ?_⟩
  by_contra hne
  have hmem : t ∈ tsupport φ := subset_tsupport φ hne
  have hball := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
  linarith

private lemma memLp_ofReal_comp {ψ : ℝ → ℝ} {μ : Measure ℝ} (hψ : MemLp ψ 2 μ) :
    MemLp (fun t : ℝ => (ψ t : ℂ)) 2 μ :=
  ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hψ.aestronglyMeasurable,
    (eLpNorm_mono_ae (ae_of_all _ fun t => by simp)).trans_lt hψ.eLpNorm_lt_top⟩

private lemma memLp_comp_add_right_complex {φ : ℝ → ℝ} (hL2 : MemLp φ 2 volume) (k : ℤ) :
    MemLp (fun t : ℝ => (φ (t + (k : ℝ)) : ℂ)) 2 volume := by
  have hmp : MeasurePreserving (fun t : ℝ => t + (k : ℝ)) volume volume :=
    measurePreserving_add_right volume (k : ℝ)
  exact memLp_ofReal_comp (hL2.comp_measurePreserving hmp)

private lemma memLp_mul_exp_ofReal {ψ : ℝ → ℂ} {μ : Measure ℝ} (hψ : MemLp ψ 2 μ) (c : ℝ → ℝ)
    (hc : Continuous c) :
    MemLp (fun t : ℝ => ψ t * Complex.exp ((c t : ℂ) * Complex.I)) 2 μ := by
  have hexp : Continuous (fun t : ℝ => Complex.exp ((c t : ℂ) * Complex.I)) := by fun_prop
  refine ⟨hψ.aestronglyMeasurable.mul hexp.aestronglyMeasurable, ?_⟩
  refine (eLpNorm_mono_ae (ae_of_all _ fun t => ?_)).trans_lt hψ.eLpNorm_lt_top
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma memLp_summand {φ : ℝ → ℝ} (hL2 : MemLp φ 2 volume) (x : ℝ) (k : ℤ) :
    MemLp (fun t : ℝ => (φ (t + (k : ℝ)) : ℂ) * Complex.exp (-Complex.I * x * (t + k)))
      2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hbase := (memLp_comp_add_right_complex hL2 k).restrict (Ioc (0 : ℝ) 1)
  have hc : Continuous (fun t : ℝ => -(x * (t + (k : ℝ)))) := by fun_prop
  refine MemLp.ae_eq (ae_of_all _ fun t => ?_) (memLp_mul_exp_ofReal hbase _ hc)
  dsimp only
  congr 2
  push_cast
  ring

private lemma exp_shift_two_pi_int (x t : ℝ) (n k : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * n * t) *
        Complex.exp (-Complex.I * x * (t + k)) =
      Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * (t + k)) := by
  rw [← Complex.exp_add]
  have h1 : Complex.exp (((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (n * k)
  have hsum : -2 * (Real.pi : ℂ) * Complex.I * n * t + (-Complex.I * x * (t + k)) =
      -Complex.I * (x + 2 * Real.pi * n) * (t + k) +
        ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hsum, Complex.exp_add, h1, mul_one]

theorem main :
    ∀ (φ : ℝ → ℝ), MemLp φ 2 volume → HasCompactSupport φ →
      ∃ (N : ℕ) (a : ℕ → ℝ), ∀ (x : ℝ),
        HasSum (fun n : ℤ =>
          ‖∫ t : ℝ, (φ t : ℂ) * Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * t)‖ ^ 2)
          (∑ k ∈ Finset.range (N + 1), a k * Real.cos (k * x)) := by
  intro φ hL2 hsupp
  obtain ⟨K, hK⟩ := exists_nat_bound_of_hasCompactSupport hsupp
  let S : Finset ℤ := Finset.Icc (-(K : ℤ) - 1) K
  let N : ℕ := 2 * K + 1
  have hI_int : ∀ k m : ℤ,
      IntervalIntegrable (fun t : ℝ => φ (t + k) * φ (t + m)) volume 0 1 := by
    intro k m
    have hkR : MemLp (fun t : ℝ => φ (t + k)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hmp : MeasurePreserving (fun t : ℝ => t + (k : ℝ)) volume volume :=
        measurePreserving_add_right volume (k : ℝ)
      exact (hL2.comp_measurePreserving hmp).restrict _
    have hmR : MemLp (fun t : ℝ => φ (t + m)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hmp : MeasurePreserving (fun t : ℝ => t + (m : ℝ)) volume volume :=
        measurePreserving_add_right volume (m : ℝ)
      exact (hL2.comp_measurePreserving hmp).restrict _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hkR.integrable_mul hmR
  let I : ℤ → ℤ → ℝ := fun k m => ∫ t in (0 : ℝ)..1, φ (t + k) * φ (t + m)
  let a : ℕ → ℝ := fun d =>
    ∑ k ∈ S, ∑ m ∈ S, if Int.natAbs (m - k) = d then I k m else 0
  refine ⟨N, a, fun x => ?_⟩
  let g : ℝ → ℂ := fun t =>
    ∑ k ∈ S, (φ (t + k) : ℂ) * Complex.exp (-Complex.I * x * (t + k))
  have hgL2 : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    memLp_finsetSum S (fun k _ => memLp_summand hL2 x k)
  have hparseval := hasSum_sq_fourierCoeffOn zero_lt_one hgL2
  have hcoeff : ∀ n : ℤ,
      ‖fourierCoeffOn zero_lt_one g n‖ ^ 2 =
        ‖∫ t : ℝ, (φ t : ℂ) * Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * t)‖ ^ 2 := by
    intro n
    congr 1
    have hf1 : fourierCoeffOn zero_lt_one g n =
        ∫ t in (0 : ℝ)..1, fourier (-n) (t : AddCircle ((1 : ℝ) - 0)) * g t := by
      rw [fourierCoeffOn_eq_integral]
      simp [sub_zero, one_smul, smul_eq_mul]
    rw [hf1]
    have hterm_int : ∀ k ∈ S,
        IntervalIntegrable (fun t : ℝ =>
          (φ (t + (k : ℝ)) : ℂ) * Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * (t + k)))
          volume 0 1 := by
      intro k _
      have hL := memLp_summand hL2 (x + 2 * Real.pi * n) k
      have hL1 := hL.integrable one_le_two
      simpa [Complex.ofReal_add, Complex.ofReal_mul] using
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hL1
    have hf2 : (∫ t in (0 : ℝ)..1, fourier (-n) (t : AddCircle ((1 : ℝ) - 0)) * g t) =
        ∑ k ∈ S, ∫ t in (0 : ℝ)..1,
          (φ (t + (k : ℝ)) : ℂ) * Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * (t + k)) := by
      have hpt : ∀ t : ℝ, fourier (-n) (t : AddCircle ((1 : ℝ) - 0)) * g t =
          ∑ k ∈ S, (φ (t + (k : ℝ)) : ℂ) *
            Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * (t + k)) := by
        intro t
        have hfcoe : fourier (-n) (t : AddCircle ((1 : ℝ) - 0)) =
            Complex.exp (-2 * Real.pi * Complex.I * n * t) := by
          rw [fourier_coe_apply]
          congr 1
          simp only [sub_zero, Complex.ofReal_one, div_one, Int.cast_neg]
          ring
        rw [hfcoe]
        dsimp only [g]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← mul_assoc, mul_comm (Complex.exp (-2 * Real.pi * Complex.I * n * t)) (φ (t + k) : ℂ),
          mul_assoc, exp_shift_two_pi_int]
      simp_rw [hpt]
      exact intervalIntegral.integral_finsetSum hterm_int
    rw [hf2]
    have hf3 : ∀ k ∈ S,
        (∫ t in (0 : ℝ)..1,
          (φ (t + (k : ℝ)) : ℂ) * Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * (t + k))) =
        ∫ u in (k : ℝ)..((k + 1 : ℤ) : ℝ),
          (φ u : ℂ) * Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * u) := by
      intro k _
      have hsub := intervalIntegral.integral_comp_add_right
        (fun u : ℝ => (φ u : ℂ) * Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * u))
        (a := (0 : ℝ)) (b := 1) (k : ℝ)
      simpa [zero_add, Int.cast_add, Int.cast_one, add_comm (1 : ℝ) (k : ℝ)] using hsub
    rw [Finset.sum_congr rfl hf3]
    let f : ℝ → ℂ := fun u =>
      (φ u : ℂ) * Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * u)
    have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
      intro a b
      have hL2_c : MemLp (fun u : ℝ => (φ u : ℂ)) 2 volume := memLp_ofReal_comp hL2
      have hc : Continuous (fun u : ℝ => -((x + 2 * Real.pi * n) * u)) := by fun_prop
      have hfL2 : MemLp f 2 volume := by
        refine MemLp.ae_eq (ae_of_all _ fun u => ?_) (memLp_mul_exp_ofReal hL2_c _ hc)
        dsimp only [f]
        congr 2
        push_cast
        ring
      have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      exact intervalIntegrable_iff.mpr ((hfL2.restrict _).integrable one_le_two)
    have htele : (∑ k ∈ S, ∫ u in (k : ℝ)..((k + 1 : ℤ) : ℝ), f u) =
        ∫ u in ((-(K : ℤ) - 1 : ℤ) : ℝ)..((K + 1 : ℤ) : ℝ), f u := by
      clear hf3 hf2 hf1 hterm_int hparseval hgL2
      have : ∀ m : ℕ, (∑ k ∈ Finset.Icc (-(K : ℤ) - 1) (-(K : ℤ) - 1 + m - 1),
          ∫ u in (k : ℝ)..((k + 1 : ℤ) : ℝ), f u) =
          ∫ u in ((-(K : ℤ) - 1 : ℤ) : ℝ)..(((-(K : ℤ) - 1 + m : ℤ)) : ℝ), f u := by
        intro m
        induction m with
        | zero =>
          simp only [Nat.cast_zero, add_zero]
          have he : Finset.Icc (-(K : ℤ) - 1) (-(K : ℤ) - 1 - 1) = ∅ :=
            Finset.Icc_eq_empty (by omega)
          rw [he, Finset.sum_empty, intervalIntegral.integral_same]
        | succ m ih =>
          have hIcc : Finset.Icc (-(K : ℤ) - 1) (-(K : ℤ) - 1 + ↑(m + 1) - 1) =
              insert (-(K : ℤ) - 1 + m) (Finset.Icc (-(K : ℤ) - 1) (-(K : ℤ) - 1 + m - 1)) := by
            ext z
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : (-(K : ℤ) - 1 + m) ∉ Finset.Icc (-(K : ℤ) - 1) (-(K : ℤ) - 1 + m - 1) := by
            simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot, ih, add_comm]
          have htrans' := intervalIntegral.integral_add_adjacent_intervals
            (a := ((-(K : ℤ) - 1 : ℤ) : ℝ))
            (b := ((-(K : ℤ) - 1 + m : ℤ) : ℝ))
            (c := (((-(K : ℤ) - 1 + m + 1 : ℤ) : ℝ)))
            (hf_int _ _) (hf_int _ _)
          simpa [Int.cast_add, Int.cast_one, add_assoc] using htrans'
      have hspec := this (2 * K + 2)
      have hS : Finset.Icc (-(K : ℤ) - 1) (-(K : ℤ) - 1 + ↑(2 * K + 2) - 1) = S := by
        ext z; simp only [S, Finset.mem_Icc]; omega
      have hU : ((-(K : ℤ) - 1 + ↑(2 * K + 2) : ℤ) : ℝ) = ((K + 1 : ℤ) : ℝ) := by
        push_cast; ring
      rw [hS] at hspec
      rwa [hU] at hspec
    rw [htele]
    congr 1
    refine intervalIntegral.integral_eq_integral_of_support_subset fun u hu => ?_
    have hphi : φ u ≠ 0 := fun h0 => hu (by simp [f, h0])
    have habs : |u| ≤ (K : ℝ) := by
      by_contra hlt
      push Not at hlt
      exact hphi (hK u hlt)
    rw [mem_Ioc]
    obtain ⟨hl, hr⟩ := abs_le.mp habs
    push_cast
    constructor <;> linarith
  have hnorm_eq : ((1 - 0 : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) =
      ∑ k ∈ Finset.range (N + 1), a k * Real.cos (k * x) := by
    simp only [sub_zero, inv_one, one_smul]
    have hpt_norm : ∀ t : ℝ, ‖g t‖ ^ 2 =
        ∑ k ∈ S, ∑ m ∈ S, (φ (t + k) * φ (t + m)) * Real.cos ((m - k : ℤ) * x) := by
      intro t
      have hc : ‖g t‖ ^ 2 = (g t * conj (g t)).re := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hc]
      dsimp only [g]
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_mul, Complex.conj_ofReal]
      have hre_sum : (∑ k ∈ S, ∑ m ∈ S,
          ((φ (t + k) : ℂ) * Complex.exp (-Complex.I * x * (t + k))) *
            ((φ (t + m) : ℂ) * conj (Complex.exp (-Complex.I * x * (t + m))))).re =
          ∑ k ∈ S, ∑ m ∈ S, (φ (t + k) * φ (t + m)) * Real.cos ((m - k : ℤ) * x) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have hconj : conj (Complex.exp (-Complex.I * x * (t + m))) =
            Complex.exp (Complex.I * x * (t + m)) := by
          rw [← Complex.exp_conj]
          congr 1
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_add,
            map_intCast]
          ring
        rw [hconj]
        have hmul : ((φ (t + k) : ℂ) * Complex.exp (-Complex.I * x * (t + k))) *
            ((φ (t + m) : ℂ) * Complex.exp (Complex.I * x * (t + m))) =
            ((φ (t + k) * φ (t + m) : ℝ) : ℂ) *
              Complex.exp (((m - k : ℤ) * x : ℝ) * Complex.I) := by
          calc ((φ (t + k) : ℂ) * Complex.exp (-Complex.I * x * (t + k))) *
                ((φ (t + m) : ℂ) * Complex.exp (Complex.I * x * (t + m)))
              = ((φ (t + k) * φ (t + m) : ℝ) : ℂ) *
                  (Complex.exp (-Complex.I * x * (t + k)) * Complex.exp (Complex.I * x * (t + m))) := by
                  push_cast; ring
            _ = ((φ (t + k) * φ (t + m) : ℝ) : ℂ) *
                  Complex.exp (((m - k : ℤ) * x : ℝ) * Complex.I) := by
                  rw [← Complex.exp_add]
                  congr 2
                  push_cast; ring
        rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact hre_sum
    simp_rw [hpt_norm]
    have hint1 : ∀ k ∈ S, IntervalIntegrable
        (fun t : ℝ => ∑ m ∈ S, (φ (t + k) * φ (t + m)) * Real.cos ((m - k : ℤ) * x))
        volume 0 1 := by
      intro k _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact integrable_finsetSum S (fun m _ =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ((hI_int k m).mul_const _))
    rw [intervalIntegral.integral_finsetSum hint1]
    have hint2 : ∀ k ∈ S,
        (∫ t in (0 : ℝ)..1, ∑ m ∈ S, (φ (t + k) * φ (t + m)) * Real.cos ((m - k : ℤ) * x)) =
        ∑ m ∈ S, I k m * Real.cos (↑(Int.natAbs (m - k)) * x) := by
      intro k _
      rw [intervalIntegral.integral_finsetSum (fun m _ => (hI_int k m).mul_const _)]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [intervalIntegral.integral_mul_const]
      congr 1
      rcases le_or_gt (0 : ℤ) (m - k) with hnonneg | hneg
      · have hcast : ((Int.natAbs (m - k) : ℕ) : ℤ) = m - k := Int.natAbs_of_nonneg hnonneg
        conv_lhs => rw [← hcast, Int.cast_natCast]
      · have hcast : ((Int.natAbs (m - k) : ℕ) : ℤ) = -(m - k) := Int.ofNat_natAbs_of_nonpos hneg.le
        rw [← Real.cos_neg, ← neg_mul, ← Int.cast_neg]
        conv_lhs => rw [← hcast, Int.cast_natCast]
    rw [Finset.sum_congr rfl hint2]
    have hbound : ∀ k ∈ S, ∀ m ∈ S, Int.natAbs (m - k) ∈ Finset.range (N + 1) := by
      intro k hk m hm
      rw [Finset.mem_Icc] at hk hm
      rw [Finset.mem_range]
      dsimp only [N]
      omega
    have hgroup : (∑ k ∈ S, ∑ m ∈ S, I k m * Real.cos (↑(Int.natAbs (m - k)) * x)) =
        ∑ d ∈ Finset.range (N + 1), a d * Real.cos (d * x) := by
      dsimp only [a]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      trans ∑ k ∈ S, ∑ d ∈ Finset.range (N + 1),
          ∑ m ∈ S, if Int.natAbs (m - k) = d then I k m * Real.cos (↑d * x) else 0
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [Finset.sum_ite_eq]
        rw [if_pos (hbound k hk m hm)]
      · exact Finset.sum_comm
    exact hgroup
  simp_rw [← hcoeff]
  rwa [hnorm_eq] at hparseval

end OMA.P207547

theorem OMA.solution : type_of% @OMA.S_mo_207547.main := by
  exact OMA.P207547.main
