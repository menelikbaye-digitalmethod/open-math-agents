import OMAStatements.S_mo_107039

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace OMA.Markov107039

open OMA.S_mo_107039

private theorem perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L Δ : E →L[ℝ] E) (u : E) (π : ℝ → E →L[ℝ] ℝ)
    (hLu : L u = u)
    (hπ : ∀ᶠ ε in 𝓝 (0 : ℝ), π ε u = 1 ∧
      ∀ x, π ε ((L + ε • Δ) x) = π ε x)
    {r C : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hgap : ∀ n : ℕ, ‖L ^ n - (π 0).smulRight u‖ ≤ C * r ^ n)
    (g : E) : AnalyticAt ℝ (fun ε => π ε g) 0 := by
  have hπ₀ : π 0 u = 1 ∧ ∀ x, π 0 (L x) = π 0 x := by
    simpa using mem_of_mem_nhds hπ
  let P : E →L[ℝ] E := (π 0).smulRight u
  have hLP : L * P = P := by
    ext x
    change L (π 0 x • u) = π 0 x • u
    rw [map_smul, hLu]
  have hPL : P * L = P := by
    ext x
    change π 0 (L x) • u = π 0 x • u
    rw [hπ₀.2]
  have hPP : P * P = P := by
    ext x
    change π 0 (π 0 x • u) • u = π 0 x • u
    rw [map_smul, hπ₀.1, smul_eq_mul, mul_one]
  let A := L - P
  have hp (n : ℕ) : L ^ n * P = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hLP, ih]
  have hpowers (n : ℕ) : A ^ (n + 1) = L ^ (n + 1) - P := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        change (L ^ (n + 1) - P) * (L - P) = L ^ (n + 1) * L - P
        rw [mul_sub, sub_mul, sub_mul, hp (n + 1), hPL, hPP, sub_self, sub_zero]
  have hs : Summable (fun n : ℕ => A ^ n) := by
    apply (summable_nat_add_iff 1).mp
    have hgeom : Summable (fun n : ℕ => C * r ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr ((summable_geometric_of_lt_one hr hr₁).mul_left C)
    exact hgeom.of_norm_bounded fun n => by rw [hpowers]; exact hgap (n + 1)
  let J : E →L[ℝ] E := ∑' n : ℕ, A ^ n
  have hPA : P * A = 0 := by rw [show A = L - P from rfl, mul_sub, hPL, hPP, sub_self]
  have hfactor : (1 - P) * (1 - A) = 1 - L := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hPA, sub_zero]
    dsimp [A]
    abel
  have hJ : (1 - L) * J = 1 - P := by
    rw [← hfactor, mul_assoc, hs.one_sub_mul_tsum_pow, mul_one]
  let D := Δ * J
  have hformula : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ x, π ε ((1 - ε • D) x) = π 0 x := by
    filter_upwards [hπ] with ε hε x
    have hsplit : J x - L (J x) = x - π 0 x • u :=
      congrArg (fun M : E →L[ℝ] E => M x) hJ
    have h₁ := congrArg (π ε) hsplit
    simp only [map_sub, map_smul, hε.1, smul_eq_mul, mul_one] at h₁
    have h₂ := hε.2 (J x)
    change π ε (L (J x) + ε • Δ (J x)) = π ε (J x) at h₂
    simp only [map_add, map_smul, smul_eq_mul] at h₂
    change π ε (x - ε • Δ (J x)) = π 0 x
    simp only [map_sub, map_smul, smul_eq_mul]
    linarith
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖ε • D‖ < 1 := by
    have hc : ContinuousAt (fun ε : ℝ => ‖ε • D‖) 0 := by fun_prop
    have hone : (0 : ℝ) < 1 := zero_lt_one
    apply hc.eventually_lt continuousAt_const
    simpa using hone
  let evaluation : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (π 0).comp (ContinuousLinearMap.apply ℝ E g)
  have hscale : AnalyticAt ℝ (fun ε : ℝ => ε • D) 0 := by fun_prop
  have hinv : AnalyticAt ℝ (fun ε : ℝ => Ring.inverse (1 - ε • D)) 0 :=
    (analyticAt_inverse_one_sub ℝ (E →L[ℝ] E)).comp_of_eq hscale (zero_smul ℝ D)
  apply ((evaluation.analyticAt _).comp hinv).congr
  filter_upwards [hformula, hsmall] with ε hε hsmallε
  let B : E →L[ℝ] E := 1 - ε • D
  have hB : IsUnit B := (Units.oneSub (ε • D) hsmallε).isUnit
  have hBInv : B * Ring.inverse B = 1 := Ring.mul_inverse_cancel B hB
  have hx : B (Ring.inverse B g) = g :=
    congrArg (fun M : E →L[ℝ] E => M g) hBInv
  exact (hε (Ring.inverse B g)).symm.trans (congrArg (π ε) hx)

private theorem testFunction_injective {Ω : Type*} [MetricSpace Ω] :
    Function.Injective (testFunction (Ω := Ω)) := by
  intro f g h
  change (show ↥(lipschitzSubmodule Ω) from f) = (show ↥(lipschitzSubmodule Ω) from g)
  let f' : ↥(lipschitzSubmodule Ω) := f
  let g' : ↥(lipschitzSubmodule Ω) := g
  change f' = g'
  apply Subtype.ext
  apply (WithLp.ofLp_injective 1)
  apply Prod.ext h
  ext xy
  have hf := f'.property xy
  have hg := g'.property xy
  change f'.val.fst = g'.val.fst at h
  rw [h] at hf
  exact mul_left_cancel₀ (dist_ne_zero.mpr xy.property) (hf.symm.trans hg)

private theorem expectation_one {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : ProbabilityMeasure Ω) :
    expectation μ (constOne Ω) = 1 := by
  change (∫ _ : Ω, (1 : ℝ) ∂(μ : Measure Ω)) = 1
  simp

private theorem expectation_invariant {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {L : BoundedLipschitz Ω →L[ℝ] BoundedLipschitz Ω} {κ : Kernel Ω Ω} [IsMarkovKernel κ]
    {μ : ProbabilityMeasure Ω} (hL : ActsByKernel L κ)
    (hμ : κ ∘ₘ (μ : Measure Ω) = (μ : Measure Ω)) (f : BoundedLipschitz Ω) :
    expectation μ (L f) = expectation μ f := by
  change (∫ x, testFunction (L f) x ∂(μ : Measure Ω)) =
    ∫ x, testFunction f x ∂(μ : Measure Ω)
  simp_rw [hL f]
  have hi := (testFunction f).integrable (κ ∘ₘ (μ : Measure Ω))
  rw [Measure.comp_eq_comp_const_apply] at hi
  have he := Kernel.integral_comp hi
  change (∫ y, testFunction f y ∂(κ ∘ₘ (μ : Measure Ω))) =
    (∫ x, ∫ y, testFunction f y ∂κ x ∂(μ : Measure Ω)) at he
  rw [hμ] at he
  exact he.symm

end OMA.Markov107039

open OMA.S_mo_107039 OMA.Markov107039

theorem OMA.solution : type_of% @OMA.S_mo_107039.main := by
  intro Ω _ _ _ _ L Δ κ μ _ _ h g
  obtain ⟨r, hr, hr₁, hevent⟩ := h
  have hzero := mem_of_mem_nhds hevent
  haveI := hzero.1
  have hL : ActsByKernel L (κ 0) := by simpa only [zero_smul, add_zero] using hzero.2.1
  have hconst : L (constOne Ω) = constOne Ω := by
    apply testFunction_injective
    ext x
    rw [hL]
    change (∫ _ : Ω, (1 : ℝ) ∂κ 0 x) = 1
    simp
  have hgap : HasGap L (μ 0) r := by simpa only [zero_smul, add_zero] using hzero.2.2.2.2.2
  obtain ⟨C, _, hC⟩ := hgap
  apply perturbation L Δ (constOne Ω) (fun ε => expectation (μ ε)) hconst
    ?_ hr hr₁ hC g
  filter_upwards [hevent] with ε hε
  haveI := hε.1
  exact ⟨expectation_one (μ ε), expectation_invariant hε.2.1 hε.2.2.1⟩
