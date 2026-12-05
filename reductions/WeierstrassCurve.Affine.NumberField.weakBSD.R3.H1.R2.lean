import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

/-!
# Reflection of the Hasse–Weil series over a number field

The first input supplies the gamma-completed series on the right of Re s = 1/2.
The second supplies its local reflection law, in the normalization of Gross,
Lectures on the conjecture of Birch and Swinnerton-Dyer, Lecture 2.
The identity theorem gives reflection on the overlap. Gluing the branches and
removing the archimedean factors gives the required meromorphic continuation.
-/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1
-- Credit: @perturbedmuffin

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2

open Filter Set
open scoped Topology

/-- Extend a right half-plane branch by a meromorphic functional equation.
The overlap may be arbitrarily thin and the multiplier may have poles. -/
theorem exists_meromorphic_extension {σ : ℝ} (hσ : σ < 1)
    {F M : ℂ → ℂ}
    (hF : MeromorphicOn F {s | σ < s.re})
    (hM : MeromorphicOn M {s | s.re < 2-σ})
    (hfe : ∀ s : ℂ, σ < s.re → s.re < 2-σ → F s = M s * F (2-s)) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, σ < s.re → L s = F s := by
  let L (s : ℂ) := if σ < s.re then F s else M s * F (2-s)
  have hr : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hl : IsOpen {s : ℂ | s.re < 2-σ} := isOpen_lt Complex.continuous_re continuous_const
  refine ⟨L, ?_, fun s hs => if_pos hs⟩
  intro s
  by_cases hs : σ < s.re
  · apply (hF s hs).congr
    filter_upwards [nhdsWithin_le_nhds (hr.mem_nhds hs)] with z hz
    exact (if_pos hz).symm
  · have hsL : s.re < 2-σ := by linarith
    have href : σ < ((2:ℂ)-s).re := by simp; linarith
    have hcomp : MeromorphicAt (fun z : ℂ => F (2-z)) s :=
      (hF (2-s) href).comp_analyticAt (g := fun z : ℂ => 2-z) (by fun_prop)
    apply ((hM s hsL).mul hcomp).congr
    filter_upwards [nhdsWithin_le_nhds (hl.mem_nhds hsL)] with z hz
    change M z * F (2-z) = (if σ < z.re then F z else M z * F (2-z))
    split_ifs with h
    · exact (hfe z h hz).symm
    · rfl

/-- An accumulating sequence at the central point determines the functional
equation on the whole overlap of the two half-planes. -/
theorem reflection_on_strip_of_frequently_eq {σ : ℝ} (hσ : σ < 1)
    {F M : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F {s | σ < s.re})
    (hM : ∀ s : ℂ, AnalyticAt ℂ M s)
    (hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = M s * F (2-s)) :
    ∀ s : ℂ, σ < s.re → s.re < 2-σ → F s = M s * F (2-s) := by
  let U := {z : ℂ | σ < z.re} ∩ {z : ℂ | z.re < 2-σ}
  have hU : IsPreconnected U :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_re_lt (2-σ))).isPreconnected
  have h1 : (1 : ℂ) ∈ U := by
    change σ < (1 : ℂ).re ∧ (1 : ℂ).re < 2-σ
    simp only [Complex.one_re]
    constructor <;> linarith
  have hF' : AnalyticOnNhd ℂ F U := fun z hz => hF z hz.1
  have hR : AnalyticOnNhd ℂ (fun z => M z * F (2-z)) U := by
    intro z hz
    have hzr : z.re < 2-σ := hz.2
    have hre : σ < ((2:ℂ)-z).re := by simp; linarith
    exact (hM z).mul ((hF (2-z) hre).comp (by fun_prop : AnalyticAt ℂ (fun w : ℂ => 2-w) z))
  intro s hs hs'
  exact hF'.eqOn_of_preconnected_of_frequently_eq hR hU h1 hfreq ⟨hs, hs'⟩

theorem extension_of_exponential_reflection {σ a : ℝ} (hσ : σ < 1)
    {F : ℂ → ℂ} (ε : ℂ) (hF : AnalyticOnNhd ℂ F {s | σ < s.re})
    (hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℂ),
      F s = ε * Complex.exp ((a : ℂ) * (1-s)) * F (2-s)) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, σ < s.re → L s = F s := by
  let M (s : ℂ) := ε * Complex.exp ((a : ℂ) * (1-s))
  have hM (s : ℂ) : AnalyticAt ℂ M s := by dsimp [M]; fun_prop
  exact exists_meromorphic_extension hσ (fun s hs => (hF s hs).meromorphicAt)
    (fun s _ => (hM s).meromorphicAt) (reflection_on_strip_of_frequently_eq hσ hF hM hfreq)

/-- Continue the series with its archimedean factors to the half-plane Re s > 1/2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

/-- The conductor and root number give reflection on a set accumulating at the center. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ (a : ℝ) (ε : ℂ), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
      (∀ s : ℂ, 3 / 2 < s.re →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
      ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = ε * Complex.exp ((a : ℂ) * (1 - s)) * F (2 - s)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H1 := by
  intro right symmetry K _ _ _ E _
  obtain ⟨F, hF, hseries⟩ := right K E
  obtain ⟨a, ε, hsym⟩ := symmetry K E
  obtain ⟨L, hL, hagree⟩ := extension_of_exponential_reflection
    (σ := 1 / 2) (a := a) (by norm_num) ε hF (hsym F hF hseries)
  refine ⟨fun s ↦ L s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K, ?_, ?_⟩
  · intro s
    exact (hL s).mul ((Complex.differentiable_Gammaℂ_inv.analyticAt s).meromorphicAt.pow _)
  · intro s hs
    change L s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s
    rw [hagree s (by linarith)]
    exact hseries s hs

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2
