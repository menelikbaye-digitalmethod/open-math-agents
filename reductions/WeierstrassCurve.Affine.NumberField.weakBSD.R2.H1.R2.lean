import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Meromorphic continuation from a finite small-argument expansion. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2

open Complex Set MeasureTheory Asymptotics Filter
open scoped Topology

/-- Large-argument decay and the Mellin formula on the absolute-convergence half-plane. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    LocallyIntegrableOn θ (Ioi 0) ∧ (∀ r : ℝ, θ =O[atTop] (fun x ↦ x ^ r)) ∧
      ∀ s : ℂ, 3 / 2 < s.re → HasMellin θ s (Gamma s ^ d * E.LSeries s)

/-- Near zero, allow finitely many powers and a remainder smaller than every real power.
No reflection equation or conductor scale is required. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ), (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧
      ∀ r : ℝ, (θ - ∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j))
        =O[𝓝[>] 0] (fun x ↦ x ^ r)

lemma hasMellin_finset_sum {ι : Type*} (I : Finset ι) {s : ℂ}
    {u : ι → ℝ → ℂ} {v : ι → ℂ} (h : ∀ i ∈ I, HasMellin (u i) s (v i)) :
    HasMellin (∑ i ∈ I, u i) s (∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | insert i I hi ih =>
    have hu := h i (Finset.mem_insert_self i I)
    have hv := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have ha := hasMellin_add hu.1 hv.1
    rw [hu.2, hv.2] at ha
    simp only [Finset.sum_insert hi]
    exact ha

lemma hasMellin_cutoffPowers {k : ℕ} (b a : Fin k → ℂ) {s : ℂ}
    (h : ∀ j, 0 < s.re + (a j).re) :
    HasMellin (∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j)) s
      (∑ j, b j / (s + a j)) := by
  refine hasMellin_finset_sum Finset.univ (fun j _ ↦ ?_)
  have hu := hasMellin_cpow_Ioc (a j) (h j)
  have hj := hasMellin_const_smul hu.1 (b j)
  rw [hu.2] at hj
  change HasMellin (fun t : ℝ ↦ b j • (Ioc 0 1).indicator (fun x : ℝ ↦ (x : ℂ) ^ a j) t) s _
  simpa only [smul_eq_mul, div_eq_mul_inv, one_mul] using hj

lemma locallyIntegrable_of_mellin_two {f : ℝ → ℂ} (h : MellinConvergent f 2) :
    LocallyIntegrableOn f (Ioi 0) := by
  have hw : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * f t) (Ioi 0) := by
    simpa only [MellinConvergent, show (2 : ℂ) - 1 = 1 by norm_num, cpow_one, smul_eq_mul] using h
  have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ)⁻¹) (Ioi 0) :=
    continuous_ofReal.continuousOn.inv₀ fun t ht ↦ ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
  refine (hw.locallyIntegrableOn.continuousOn_mul hc isOpen_Ioi.isLocallyClosed).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'), one_mul]

lemma meromorphic_mellin {k : ℕ} (b a : Fin k → ℂ) (g : ℝ → ℂ)
    (hI : LocallyIntegrableOn g (Ioi 0))
    (hTop : ∀ r : ℝ, g =O[atTop] (fun x ↦ x ^ r))
    (hZero : ∀ r : ℝ, g =O[𝓝[>] 0] (fun x ↦ x ^ r)) :
    let P : ℝ → ℂ := ∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j)
    ∃ F : ℂ → ℂ, Meromorphic F ∧ ∀ s, (∀ j, 0 < s.re + (a j).re) → HasMellin (g + P) s (F s) := by
  intro P
  have hd : Differentiable ℂ (mellin g) := fun s ↦
    mellin_differentiableAt_of_isBigO_rpow hI (hTop (-(s.re + 1))) (by linarith)
      (hZero (-(s.re - 1))) (by linarith)
  have hsum : Meromorphic (∑ j, (fun s : ℂ ↦ b j / (s + a j))) := by
    apply Meromorphic.sum
    intro j _
    exact (Meromorphic.const _).fun_div (fun z ↦ (by fun_prop : AnalyticAt ℂ (fun s ↦ s + a j) z).meromorphicAt)
  refine ⟨mellin g + ∑ j, (fun s : ℂ ↦ b j / (s + a j)),
    (show Meromorphic (mellin g) from fun z ↦ (hd.analyticAt z).meromorphicAt).add hsum,
    fun s hs ↦ ?_⟩
  have hg := mellinConvergent_of_isBigO_rpow hI (hTop (-(s.re + 1))) (by linarith)
    (hZero (-(s.re - 1))) (by linarith)
  have hc := hasMellin_cutoffPowers b a hs
  rw [Pi.add_apply, Finset.sum_apply, ← hc.2]
  exact hasMellin_add hg hc.1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H1 := by
  intro hM hZ K _ _ _ E _
  let d := Module.finrank ℚ K
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
  obtain ⟨hI, ht, hm⟩ := hM K E
  change ∀ s : ℂ, 3 / 2 < s.re → HasMellin θ s (Gamma s ^ d * E.LSeries s) at hm
  obtain ⟨k, b, a, ha, hz⟩ := hZ K E
  let P : ℝ → ℂ := ∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j)
  let g : ℝ → ℂ := θ - P
  have hp : LocallyIntegrableOn P (Ioi 0) := locallyIntegrable_of_mellin_two
    (hasMellin_cutoffPowers b a (s := 2) (fun j ↦ by
      norm_num [show (2 : ℂ).re = 2 by norm_num]
      linarith [ha j])).1
  have hg : LocallyIntegrableOn g (Ioi 0) := hI.sub hp
  have heq : g =ᶠ[atTop] θ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hn : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ ht.not_ge h.2
    simp [g, P, Finset.sum_apply, indicator_of_notMem hn]
  obtain ⟨F, hF, hEq⟩ := meromorphic_mellin b a g hg (fun r ↦ (ht r).congr' heq.symm .rfl) hz
  have hG : Differentiable ℂ (fun s : ℂ ↦ (Gamma s)⁻¹ ^ d) := differentiable_one_div_Gamma.pow d
  refine ⟨fun s ↦ (Gamma s)⁻¹ ^ d * F s, ?_, ?_⟩
  · exact fun z ↦ ((hG.analyticAt z).meromorphicAt).fun_mul (hF z)
  · intro s hs
    have hFs := (hEq s fun j ↦ by linarith [ha j]).2
    change mellin (g + P) s = F s at hFs
    rw [show g + P = θ from sub_add_cancel θ P] at hFs
    dsimp only
    rw [← hFs, (hm s hs).2, inv_pow]
    have hgn := Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
    field_simp [pow_ne_zero d hgn]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2
