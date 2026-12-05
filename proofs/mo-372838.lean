import OMAStatements.S_mo_372838
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_372838.main := by
  intro Ω _ P _ X hi hg hm B
  let E (K n : ℕ) : Set Ω := (X n) ⁻¹' Set.Icc (-(K : ℝ)) K
  have hEq (K n : ℕ) : P (E K n) = gaussianReal 0 1 (Set.Icc (-(K : ℝ)) K) := by
    rw [← hg n, Measure.map_apply (hm n) measurableSet_Icc]
  have hnull (K : ℕ) : P (⋂ n, E K n) = 0 := by
    let p := gaussianReal 0 1 (Set.Icc (-(K : ℝ)) K)
    have htail : 0 < gaussianReal 0 1 (Ioi (K : ℝ)) := by
      rw [gaussianReal_apply 0 one_ne_zero, setLIntegral_pos_iff (measurable_gaussianPDF 0 1),
        Function.support_eq_univ (fun x => (gaussianPDF_pos 0 one_ne_zero x).ne'), univ_inter,
        Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    have hcompl : 0 < (gaussianReal 0 1) (Icc (-(K : ℝ)) K)ᶜ :=
      htail.trans_le (measure_mono (by intro x hx hx'; exact (not_le_of_gt hx) hx'.2))
    have hp : p < 1 := by
      rw [prob_compl_eq_one_sub measurableSet_Icc] at hcompl
      simpa [p, tsub_pos_iff_lt] using hcompl
    have hfin (n : ℕ) : P (⋂ i ∈ Finset.range n, E K i) = p ^ n := by
      change P (⋂ i ∈ Finset.range n, X i ⁻¹' Icc (-(K : ℝ)) K) = p ^ n
      rw [hi.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ => Icc (-(K : ℝ)) K)
        (fun _ _ => measurableSet_Icc)]
      change (∏ i ∈ Finset.range n, P (E K i)) = p ^ n
      simp [hEq, p]
    have hb (n : ℕ) : P (⋂ i, E K i) ≤ p ^ n := by
      rw [← hfin]
      exact measure_mono (by intro x hx; simp only [Set.mem_iInter] at *; exact fun i _ => hx i)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) hb) bot_le
  have he : {ω | ∃ K : ℕ, ∀ n, |X n ω| ≤ (K : ℝ)} = ⋃ K, ⋂ n, E K n := by
    ext ω
    simp [E, abs_le]
  have hbounded : P {ω | ∃ K : ℕ, ∀ n, |X n ω| ≤ (K : ℝ)} = 0 := by
    rw [he]
    exact measure_iUnion_null hnull
  refine ⟨hbounded, ?_⟩
  have hB : P B = 0 := by
    apply measure_mono_null _ hbounded
    intro ω hω
    obtain ⟨f, hf, ⟨C, hC⟩, hX⟩ := hω
    obtain ⟨K, hK⟩ := exists_nat_ge C
    refine ⟨K, fun n => ?_⟩
    let J := Ioc (n : ℝ) ((n : ℝ) + 1)
    have hvol : volume J = 1 := by simp [J, Real.volume_Ioc]
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by simp [hvol]⟩
    have hb' := norm_integral_le_of_norm_le_const (μ := (volume : Measure ℝ).restrict J)
      (f := f) (C := C) (ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hC))
    have hr : ((volume : Measure ℝ).restrict J).real univ = 1 := by
      simp [Measure.real_def, hvol]
    rw [hr, mul_one, Real.norm_eq_abs] at hb'
    exact (hX n ▸ hb').trans hK
  exact ⟨hB, by simp [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hB]⟩
