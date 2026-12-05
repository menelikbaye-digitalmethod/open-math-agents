import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0):
   Cylinder/Estimate, LocalEnergyCylinder, Packet/RestrictedBound and SectorFromPDE.
   The PDE witness is the corrected packet energy on the three-dimensional cylinder. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture Laplacian Real Set
open scoped ContDiff ENNReal FourierTransform
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def H1 : Prop := ∀ (U : Set (Space 3)) (f : Space 3 → ℝ) (δ : ℝ)
    (γ : ℝ × ℝ → Space 3) (x₀ : Space 3) (q : ℝ → ℝ) (M : ℝ),
    Continuous γ → (∀ p, γ p ∈ U) → Continuous q →
    (∀ t ∈ Icc (1:ℝ) 2, ∀ θ, q t ≤ f (γ (t,θ))) → f x₀ ≤ M →
    (∃ F : Space 3 → ℝ, ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0) ∧
      (∀ x ∈ U, f x ≤ F x) ∧ ∀ x, F x ≤ f x + 4*δ) →
    ∃ F : Space 3 → ℝ, (ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0)) ∧
      (2*π)*(∫ t in (1:ℝ)..2, q t) ≤ (∫ t in (1:ℝ)..2, ∫ θ in (0:ℝ)..(2*π), F (γ (t,θ))) ∧ F x₀ ≤ M+4*δ

def H2 : Prop := ∀ (n : ℕ), let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let k := fun y : V => (y none + ‖y‖)/√2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => ((y (some i):ℝ):ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  ∀ K : Set V, IsCompact K → (∀ y ∈ K, 0 < k y) → (∀ y ∈ K, ‖v y‖ ≤ 1/40) → ∀ A : ℝ, 0 ≤ A →
  ∃ C D b : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < b ∧ b ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ b →
  let J := Fin (n+2) → ℤ
  let ξ := fun j : J => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  ∀ (R : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (s : Finset J) (c : J → ℂ),
  let y := fun j => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm (R (h • ξ j))
  let l := 1+log h⁻¹
  (∀ j ∈ s, y j ∈ K ∧ √(D*l)*‖v (y j)‖ ≤ A) →
  let W := fun (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x
  let p := 2*(((n:ℝ)+2)/(n+1))
  let a := h*(D*l)
  0 < a ∧ 4*a ≤ 1 ∧
  let rad := fun x : Space 3 => √((x 1)^2+(x 2)^2)
  let U := {x | a < rad x ∧ rad x < 4}
  let z := fun t r θ : ℝ => (WithLp.toLp 2 ![t,r*cos θ,r*sin θ] : Space 3)
  let γ := fun p : ℝ × ℝ => z p.1 (2*a) p.2
  ∃ (f : Space 3 → ℝ) (δ M : ℝ) (q : ℝ → ℝ), Continuous q ∧
    (∀ t ∈ Icc (1:ℝ) 2, ∀ θ, q t ≤ f (γ (t,θ))) ∧ f (z 0 (4*a) 0) ≤ M ∧
    (∃ F : Space 3 → ℝ, ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0) ∧
      (∀ x ∈ U, f x ≤ F x) ∧ ∀ x, F x ≤ f x + 4*δ) ∧
    eLpNorm (fun q : ℝ × _ => W q.1 q.2) (.ofReal p) ((volume.restrict (Icc (1:ℝ) 2)).prod volume)^p ≤ ENNReal.ofReal ((2*π)*(∫ t in (1:ℝ)..2, q t)) ∧
    ENNReal.ofReal ((1+|log (2*a)|)^3 * (M+4*δ)) ≤ ENNReal.ofReal (C*l^(p*(3*((n:ℝ)+5)/2))) * (eLpNorm (W 0) ⊤ volume^(p-2)*eLpNorm (W 0) 2 volume^(2:ℝ))

theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro client packets n
  dsimp only
  intro K hk hv hcap A hA
  obtain ⟨C,D,b,hC,hD,hb,hb1,step⟩ := packets n K hk hv hcap A hA
  refine ⟨C,D,b,hC,hD,hb,hb1,?_⟩
  intro h hh hsmall R s c hf
  obtain ⟨ha,ha4,f,δ,M,q,hq,hp,hi,hw,hn,hbudget⟩ := step h hh hsmall R s c hf
  let a := h*(D*(1+log h⁻¹))
  let γ := fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1,(2*a)*cos p.2,(2*a)*sin p.2] : Space 3)
  have hc : Continuous γ := by dsimp [γ]; fun_prop (disch := aesop)
  obtain ⟨F,hgood,hlo,hhi⟩ := client _ f δ γ _ q M hc (fun p => by
    change a < √(((2*a)*cos p.2)^2+((2*a)*sin p.2)^2) ∧ _
    have he : ((2*a)*cos p.2)^2+((2*a)*sin p.2)^2 = (2*a)^2 := by
      linear_combination (2*a)^2 * Real.sin_sq_add_cos_sq p.2
    change 0 < a at ha
    change 4*a ≤ 1 at ha4
    change a < √(((2*a)*cos p.2)^2+((2*a)*sin p.2)^2) ∧ √(((2*a)*cos p.2)^2+((2*a)*sin p.2)^2) < 4
    rw [he,Real.sqrt_sq (by positivity)]
    constructor <;> linarith) hq hp hi hw
  exact ⟨ha,ha4,F,hgood,hn.trans (ENNReal.ofReal_le_ofReal hlo),
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hhi (by positivity))).trans hbudget⟩

end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2
