import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2

/-! In logarithmic coordinates the integral defining W is the d-fold multiplicative
convolution of exp(-t) with itself. Its Mellin multiplier is Γ(s)^d, where d = [K:ℚ].
All archimedean and conductor scaling constants can be absorbed into c > 0. -/

-- Credit: @perturbedmuffin
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology BigOperators

/-- Compute the Mellin transform from the Dirichlet coefficients by absolute convergence,
and control the large-argument tail of this explicit smoothed series. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
  let d := Module.finrank ℚ K
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun c x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * x) : ℂ)
  ∀ c : ℝ, 0 < c → LocallyIntegrableOn (θ c) (Ioi 0) ∧
    (∀ r : ℝ, θ c =O[atTop] (fun x : ℝ ↦ x ^ r)) ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasMellin (θ c) s
      ((c : ℂ) ^ (-s) * Gamma s ^ d * E.LSeries s)

/-- The weight-two inversion law for the same coefficient kernel at the conductor scale. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
  let d := Module.finrank ℚ K
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun c x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * x) : ℂ)
  ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
    ∀ x : ℝ, 0 < x → θ c (1 / x) = (ε * (x : ℂ) ^ 2) * θ c x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H1 := by
  intro hM hInv K _ _ _ E _
  let d := Module.finrank ℚ K
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun c x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * x) : ℂ)
  obtain ⟨c, hc, ε, hsign, hfe⟩ := hInv K E
  obtain ⟨hi, hinf, hm⟩ := hM K E c hc
  change ∀ x : ℝ, 0 < x → θ c (1 / x) = (ε * (x : ℂ) ^ 2) * θ c x at hfe
  change ∀ r : ℝ, θ c =O[atTop] (fun x : ℝ ↦ x ^ r) at hinf
  let P : WeakFEPair ℂ := {
    f := θ c, g := θ c, k := 2, ε := ε, f₀ := 0, g₀ := 0
    hf_int := hi, hg_int := hi, hk := by norm_num
    hε := by rcases hsign with rfl | rfl <;> norm_num
    hf_top := fun r ↦ by simpa using hinf r
    hg_top := fun r ↦ by simpa using hinf r
    h_feq := fun x hx ↦ by simpa using hfe x hx }
  have hsP : IsStrongFEPair P := ⟨rfl, rfl⟩
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  let L := fun s : ℂ ↦ P.Λ s * (c : ℂ) ^ s * ((Gamma s)⁻¹) ^ d
  have hL : Differentiable ℂ L :=
    (hsP.differentiable_Λ.mul (differentiable_id.const_cpow (.inl hc'))).mul
      (differentiable_one_div_Gamma.pow d)
  refine ⟨L, fun s ↦ (hL.analyticAt s).meromorphicAt, fun s hs ↦ ?_⟩
  have hΓ := Gamma_ne_zero_of_re_pos (s := s) (by linarith)
  have hcs : (c : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hc')
  have hΛ : P.Λ s = (c : ℂ) ^ (-s) * Gamma s ^ d * E.LSeries s :=
    (hsP.hasMellin s).2.symm.trans (hm s hs).2
  dsimp only [L]
  rw [hΛ, cpow_neg, inv_pow]
  field_simp

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1
