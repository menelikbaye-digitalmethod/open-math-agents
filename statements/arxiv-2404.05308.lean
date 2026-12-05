import Mathlib

/-!
# Stable crossing number conjecture

Source: https://arxiv.org/html/2404.05308v1
Credit: @OrcaWhisper

Baker and Motegi, The stable crossing number of a twist family of knots and the satellite
crossing number conjecture. We use the smooth knot model and the standard unknot in the
unit sphere in ℂ × ℂ. Any twisting unknot can be put in this position by ambient isotopy.
-/

namespace OMA.S_arxiv_2404_05308

open Filter Set
open scoped ContDiff Topology

abbrev ThreeSphere := {z : ℂ × ℂ // ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1}

abbrev Knot := Circle → ThreeSphere

/-- Lift a parametrization to the real angle variable for differentiation. -/
noncomputable def lift (K : Knot) (t : ℝ) : ℂ × ℂ :=
  (K (Circle.exp t)).val

def IsSmoothKnot (K : Knot) : Prop :=
  Function.Injective K ∧ ContDiff ℝ ∞ (lift K) ∧ ∀ t : ℝ, deriv (lift K) t ≠ 0

/-- Smooth isotopy through embeddings in the indicated ambient open set.
By isotopy extension this gives the usual knot equivalence there. -/
def IsotopicIn (U : Set ThreeSphere) (K L : Knot) : Prop :=
  ∃ H : ℝ → Knot, H 0 = K ∧ H 1 = L ∧
    ContDiff ℝ ∞ (fun st : ℝ × ℝ ↦ lift (H st.1) st.2) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, IsSmoothKnot (H s) ∧ ∀ z : Circle, H s z ∈ U

/-- The complement of the twisting circle `{z₂ = 0}`. -/
def axisComplement : Set ThreeSphere := {z | z.val.2 ≠ 0}

/-- The interior of the spanning disk `Im z₂ = 0, Re z₂ ≥ 0` of the twisting circle. -/
def meridianInterior : Set ThreeSphere := {z | z.val.2.im = 0 ∧ 0 < z.val.2.re}

/-- Minimize the transverse intersections with the fixed spanning disk over isotopies in the
solid-torus complement. Meridional disks of a solid torus are isotopic. -/
noncomputable def wrappingNumber (K : Knot) : ℕ :=
  sInf {m : ℕ | ∃ L : Knot, IsotopicIn axisComplement K L ∧
    (∀ t : ℝ, L (Circle.exp t) ∈ meridianInterior →
      deriv (fun s : ℝ ↦ (lift L s).2.im) t ≠ 0) ∧
    (L ⁻¹' meridianInterior).Finite ∧ (L ⁻¹' meridianInterior).ncard = m}

/-- Stereographic coordinates from the pole `(1, 0)`, followed by the projection
that forgets the coordinate coming from `Im z₁`. -/
noncomputable def diagramProjection (z : ThreeSphere) : ℝ × ℝ :=
  (z.val.2.re / (1 - z.val.1.re), z.val.2.im / (1 - z.val.1.re))

def crossingPoints (P : Circle → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {y | ∃ a b : Circle, a ≠ b ∧ P a = y ∧ P b = y}

/-- A regular projection is an immersion with only transverse double points. -/
def IsRegularProjection (P : Circle → ℝ × ℝ) : Prop :=
  let p : ℝ → ℝ × ℝ := fun t ↦ P (Circle.exp t)
  (∀ t : ℝ, deriv p t ≠ 0) ∧
  (∀ a b c : Circle, P a = P b → P a = P c → a = b ∨ a = c ∨ b = c) ∧
  (∀ s t : ℝ, Circle.exp s ≠ Circle.exp t → p s = p t →
    let u := deriv p s
    let v := deriv p t
    u.1 * v.2 - u.2 * v.1 ≠ 0) ∧
  (crossingPoints P).Finite

/-- The least number of crossings in a regular diagram of a knot representative. -/
noncomputable def crossingNumber (K : Knot) : ℕ :=
  sInf {m : ℕ | ∃ L : Knot, IsotopicIn univ K L ∧
    (∀ z : Circle, (L z).val.1.re ≠ 1) ∧
    IsRegularProjection (diagramProjection ∘ L) ∧
    (crossingPoints (diagramProjection ∘ L)).ncard = m}

noncomputable def phase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- In the solid-torus complement, the meridional coordinate turns `n` times
as the longitudinal coordinate goes once around the circle. -/
noncomputable def twist (n : ℕ) (z : ThreeSphere) : ThreeSphere :=
  ⟨(phase z.val.2 ^ n * z.val.1, z.val.2), by
    have h : ‖phase z.val.2‖ = 1 := by
      by_cases hz : z.val.2 = 0
      · simp [phase, hz]
      · rw [phase, if_neg hz, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
    simpa [norm_mul, norm_pow, h] using z.property⟩

/-- The limiting crossing number per full twist, with the paper's assumption `η ≥ 2`. -/
theorem main :
    ∀ K : Knot, IsSmoothKnot K → (∀ z : Circle, K z ∈ axisComplement) →
      2 ≤ wrappingNumber K →
      Tendsto (fun n : ℕ ↦ (crossingNumber (twist n ∘ K) : ℝ) / (n : ℝ)) atTop
        (𝓝 ((wrappingNumber K : ℝ) * ((wrappingNumber K : ℝ) - 1))) := by
  sorry

end OMA.S_arxiv_2404_05308
