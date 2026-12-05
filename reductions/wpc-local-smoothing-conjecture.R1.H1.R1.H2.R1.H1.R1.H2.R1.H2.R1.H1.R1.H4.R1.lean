import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0):
   Cylinder/Estimate, LocalEnergyCylinder, Packet/RestrictedBound and SectorFromPDE.
   The PDE witness is the corrected packet energy on the three-dimensional cylinder. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture Laplacian Real Set
open scoped ContDiff ENNReal FourierTransform
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def H1 : Prop := ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, 0 < a → 4*a ≤ 1 →
  let rad := fun x : Space 3 => √((x 1)^2+(x 2)^2)
  let U := {x | a < rad x ∧ rad x < 4}
  let z := fun t r θ : ℝ => (WithLp.toLp 2 ![t,r*cos θ,r*sin θ] : Space 3)
  ∀ F : Space 3 → ℝ, (ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0)) → (∫ t in (1:ℝ)..2, ∫ θ in (0:ℝ)..(2*π), F (z t (2*a) θ)) ≤ M * ((1+|log (2*a)|)^3 * F (z 0 (4*a) 0))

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
  ∃ F : Space 3 → ℝ, (ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0)) ∧
  eLpNorm (fun q : ℝ × _ => W q.1 q.2) (.ofReal p) ((volume.restrict (Icc (1:ℝ) 2)).prod volume)^p ≤ ENNReal.ofReal (∫ t in (1:ℝ)..2, ∫ θ in (0:ℝ)..(2*π), F (z t (2*a) θ)) ∧
  ENNReal.ofReal ((1+|log (2*a)|)^3 * F (z 0 (4*a) 0)) ≤ ENNReal.ofReal (C*l^(p*(3*((n:ℝ)+5)/2))) * (eLpNorm (W 0) ⊤ volume^(p-2)*eLpNorm (W 0) 2 volume^(2:ℝ))

def H3 : Prop := ∀ (n : ℕ) (φ : Space (n+2) → ℂ) (h : ℝ), HasCompactSupport φ → 0 < h →
  let ξ := fun (j : Fin (n+2) → ℤ) => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  ∃ s : Finset (Fin (n+2) → ℤ), ∀ j, j ∈ s ↔ φ (h • ξ j) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro hc he hf n K
  dsimp only
  intro hK hk hv A hA
  obtain ⟨M,hM,hc⟩ := hc
  obtain ⟨C,D,b,hC,hD,hb,hb1,he⟩ := he n K hK hk hv A hA
  refine ⟨M*C,D,b,mul_pos hM hC,hD,hb,hb1,?_⟩
  intro h hh hsmall R φ hφ hmem hvel g
  obtain ⟨s,hs⟩ := hf n φ h hφ hh
  let ξ := fun (j : Fin (n+2) → ℤ) => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  let c := fun j => φ (h • ξ j) * UnitAddTorus.mFourierCoeff g j
  obtain ⟨ha,ha4,F,hF,hlo,hhi⟩ := he h hh hsmall R s c (fun j hj =>
    ⟨hmem _ (subset_tsupport _ ((hs j).mp hj)), hvel _ (subset_tsupport _ ((hs j).mp hj))⟩)
  have htrace := hc _ ha ha4 F hF
  let w := fun (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x
  have eqw (t : ℝ) (x : UnitAddTorus (Fin (n+2))) :
      (∑' j, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * φ (h • ξ j) * UnitAddTorus.mFourierCoeff g j * UnitAddTorus.mFourier j x) = w t x := by
    rw [tsum_eq_sum (s := s) (fun j hj => by simp [show φ (h • ξ j) = 0 from not_ne_iff.mp (fun hn => hj ((hs j).mpr hn))])]
    simp only [w,c,mul_assoc]
  have step := hlo.trans (ENNReal.ofReal_le_ofReal htrace)
  rw [ENNReal.ofReal_mul hM.le] at step
  let W := fun (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑' j, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * φ (h • ξ j) * UnitAddTorus.mFourierCoeff g j * UnitAddTorus.mFourier j x
  let p := 2*(((n:ℝ)+2)/(n+1))
  change eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n+2)) => W q.1 q.2) _ _ ^ p ≤ ENNReal.ofReal _ * (eLpNorm (W 0) ⊤ volume ^ (p-2) * eLpNorm (W 0) 2 volume ^ (2:ℝ))
  rw [show W = w from funext fun t => funext (eqw t)]
  refine (step.trans (mul_le_mul_of_nonneg_left hhi zero_le)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le, mul_assoc M C]

end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
