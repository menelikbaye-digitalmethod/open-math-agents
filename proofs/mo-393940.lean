import OMAStatements.S_mo_393940
import Mathlib

open OMA.S_mo_393940 MeasureTheory

/-- The constant distribution (integration against Lebesgue measure) is
 tempered but is not compactly supported.  Taking compact support itself as
 the asserted property refutes the unrestricted inference. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393940.main) := by
  intro h
  let u : TemperedDistribution ℝ ℂ := SchwartzMap.integralCLM ℂ volume
  obtain ⟨K, hK, hu⟩ := h CompactlySupported (fun _ h' => h') u
  obtain ⟨M, hM⟩ := hK.bddAbove
  let b : ContDiffBump (M + 3) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := Complex.ofRealCLM ∘ (b : ℝ → ℝ)
  have hgc : HasCompactSupport g :=
    b.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (by simp)
  have hgd : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ := hgc.toSchwartzMap hgd
  have hdis : Disjoint K (tsupport φ) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxφ
    have hx' := tsupport_comp_subset
      (g := (Complex.ofRealCLM : ℝ → ℂ)) (by simp) (b : ℝ → ℝ) hxφ
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hx'
    have hle := (abs_le.mp hx').1
    have hbound := hM hx
    change -(2 : ℝ) ≤ x - (M + 3) at hle
    linarith
  have hz := hu φ hgc hdis
  change (∫ x, (b x : ℂ)) = 0 at hz
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  exact (b.integral_pos (μ := volume)).ne' hz
