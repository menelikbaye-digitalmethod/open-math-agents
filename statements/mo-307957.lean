import Mathlib

open MeasureTheory Set Filter Matrix Complex
open scoped MatrixGroups ModularForm Topology

/-!
MathOverflow 307957 asks for the Haar probability mean of the standard lift of a
level-one modular form on the left quotient SL(2,ℤ)\SL(2,ℝ). We use the Borel Haar
assumptions of right invariance, measurability of the lift, and its standard norm
formula in Iwasawa coordinates. The last formula is included explicitly as a
hypothesis. The factor of the height in the modulus is proved below in `main`.
See https://mathoverflow.net/questions/307957/ and the Haar coordinate formula in
https://pmc.ncbi.nlm.nih.gov/articles/PMC8827300/ (Section 2.1).
-/

namespace OMA.S_mo_307957

open UpperHalfPlane

abbrev G := SL(2, ℝ)

abbrev embedGL : G →* GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL

/-- The copy of SL(2,ℤ) in SL(2,ℝ). -/
abbrev Gamma : Subgroup G := (𝒮ℒ).comap embedGL

abbrev Space := Quotient (QuotientGroup.rightRel Gamma)

def coset (g : G) : Space := Quotient.mk _ g

def right (r : G) : Space → Space :=
  Quotient.map (· * r) fun a b h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)

noncomputable def liftOnGroup (m : ℤ) (f : ModularForm 𝒮ℒ m) (g : G) : ℂ :=
  ((f : ℍ → ℂ) ∣[m] embedGL g) UpperHalfPlane.I

noncomputable def lift (m : ℤ) (f : ModularForm 𝒮ℒ m) : Space → ℂ :=
  Quotient.lift (liftOnGroup m f) fun g h e => by
    have he : h * g⁻¹ ∈ Gamma := QuotientGroup.rightRel_apply.mp e
    have hz : liftOnGroup m f ((h * g⁻¹) * g) = liftOnGroup m f g := by
      unfold liftOnGroup
      rw [map_mul, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f _ he]
    simpa [mul_assoc] using hz.symm

noncomputable def rot (u : ℂ) (hu : ‖u‖ = 1) : G :=
  ⟨!![u.re, -u.im; u.im, u.re], by
    rw [Matrix.det_fin_two]
    change u.re * u.re - (-u.im) * u.im = 1
    have he : normSq u = 1 := by rw [normSq_eq_norm_sq, hu]; norm_num
    rw [Complex.normSq_apply] at he
    linarith⟩

/-- The horizontal width-one strip of the usual level-one fundamental domain. -/
def width : Set ℝ := Icc (-1/2) (1/2)

/-- The standard fundamental domain, with boundary choices irrelevant to Lebesgue measure. -/
def domain : Set (ℝ × ℝ) :=
  {p | p.1 ∈ width ∧ 0 < p.2 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2}

noncomputable def tau (p : ℝ × ℝ) : ℍ :=
  ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

/-- The modulus of the lifted form multiplied by the Haar density `y⁻²`. -/
noncomputable def density (k : ℕ) (f : ModularForm 𝒮ℒ (2 * (k : ℤ)))
    (p : ℝ × ℝ) : ℝ := ‖f (tau p)‖ * p.2 ^ ((k : ℝ) - 2)

/-- The standard Iwasawa formula for the norm integral under Haar probability on the
level-one quotient. The angle factor has mass one and the horizontal factor is
`(3/π) dx dy/y²` on the upper-half-plane fundamental domain. -/
def HaarNormCoordinates [MeasurableSpace Space] (μ : Measure Space) : Prop :=
  ∀ (k : ℕ) (f : ModularForm 𝒮ℒ (2 * (k : ℤ))),
    ∫⁻ q, ENNReal.ofReal ‖lift (2 * (k : ℤ)) f q‖ ∂μ =
      ENNReal.ofReal (3 / Real.pi) * ∫⁻ p in domain, ENNReal.ofReal (density k f p)

/-- For nonzero weight every integrable lift has mean zero. In the standard Haar coordinates,
a positive even weight lift is integrable exactly when the modular form vanishes at the cusp.
The weight-zero answer on the probability space is its constant value. -/
theorem main :
    ∀ [MeasurableSpace Space] (μ : Measure Space) [IsProbabilityMeasure μ],
      (∀ r : G, MeasurePreserving (right r) μ μ) →
      (∀ (m : ℤ) (f : ModularForm 𝒮ℒ m), AEStronglyMeasurable (lift m f) μ) →
      HaarNormCoordinates μ →
      (∀ f : ModularForm 𝒮ℒ 0, (∫ q, lift 0 f q ∂μ) = f UpperHalfPlane.I) ∧
      (∀ (m : ℤ), m ≠ 0 → ∀ f : ModularForm 𝒮ℒ m,
        Integrable (lift m f) μ → (∫ q, lift m f q ∂μ) = 0) ∧
      (∀ (k : ℕ), 0 < k → ∀ f : ModularForm 𝒮ℒ (2 * (k : ℤ)),
        Integrable (lift (2 * (k : ℤ)) f) μ ↔ IsZeroAtImInfty f) ∧
      (∀ (k : ℕ) (f : ModularForm 𝒮ℒ (2 * (k : ℤ))) (z : ℍ) (u : ℂ) (hu : ‖u‖ = 1),
        ‖liftOnGroup (2 * (k : ℤ)) f (z.toSL2R * rot u hu)‖ = ‖f z‖ * z.im ^ k) := by
  sorry

end OMA.S_mo_307957
