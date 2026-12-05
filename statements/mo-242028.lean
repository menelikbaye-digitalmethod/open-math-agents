import Mathlib

/-!
# Weak convergence in the solenoidal Sobolev space and strong convergence in L²

Source: https://mathoverflow.net/questions/242028 (user14319, 2016-06-12; CC BY-SA).
Credit: @Toolbloxindex

For an open set with the stated boundary regularity and the two closures of the compactly
supported smooth divergence-free fields, the question asks whether weak convergence has a
strongly convergent subsequence with the same limit. Is the following statement true?
Suppose $u_m\to u$ weakly in $V$. Then there exists a subsequence $u_{m'}\to u$ strongly in $H$.

Conventions: The ambient space is `EuclideanSpace ℝ (Fin n)` for finite natural dimension `n`.
The open set can be unbounded. Its frontier is locally flattened to a hyperplane by mutually
inverse `C^k` charts, for finite natural `k ≥ 2`. Test fields are represented by their smooth
zero extensions, with compact topological support contained in the open set. Divergence is the
trace of the Fréchet derivative. Both `Lp` factors use exponent two and Lebesgue volume restricted
to the open set, so their representatives are identified almost everywhere. The closure of the
test-field graphs realises `V` in the product of `H` and the derivative `Lp` space. The product
norm and the derivative operator norm induce the same topology as the full Sobolev norm in
finite ambient dimension. Weak convergence is tested by all continuous real linear functionals
on `V`. Sequence indices are natural numbers, and a subsequence uses a strictly increasing
index map. The projection to `H` retains the field component, with strong convergence in its
inherited `L²` norm.

Not stated here: The observations about weak convergence implying boundedness, compactness
of the inclusion on bounded domains, and the argument conditional on compactness.
-/

namespace OMA.S_mo_242028

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- The real Euclidean space of dimension `n`, for points and vector field values. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The frontier of the open set is locally a `C^k` embedded hypersurface. -/
def HasContDiffFrontier {n : ℕ} (Ω : Set (E n)) (k : ℕ) : Prop :=
  ∀ x ∈ frontier Ω,
    ∃ (e : OpenPartialHomeomorph (E n) (E n)) (ℓ : E n →L[ℝ] ℝ),
      x ∈ e.source ∧ ℓ ≠ 0 ∧
        ContDiffOn ℝ k e e.source ∧ ContDiffOn ℝ k e.symm e.target ∧
        e '' (frontier Ω ∩ e.source) = e.target ∩ {y | ℓ y = 0}

/-- The `L²` space of vector fields on the open set. -/
abbrev FieldL2 {n : ℕ} (Ω : Set (E n)) := Lp (E n) 2 (volume.restrict Ω)

/-- The `L²` space for the first derivatives of vector fields on the open set. -/
abbrev DerivativeL2 {n : ℕ} (Ω : Set (E n)) :=
  Lp (E n →L[ℝ] E n) 2 (volume.restrict Ω)

/-- A zero-extended smooth, compactly supported divergence-free test field on `Ω`. -/
def IsTestField {n : ℕ} (Ω : Set (E n)) (f : E n → E n) : Prop :=
  ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
    ∀ x, LinearMap.trace ℝ (E n) (fderiv ℝ f x).toLinearMap = 0

/-- The `L²` classes of a test field and its first derivative, paired in graph order. -/
def testGraphs {n : ℕ} (Ω : Set (E n)) : Set (FieldL2 Ω × DerivativeL2 Ω) :=
  {p | ∃ f : E n → E n, IsTestField Ω f ∧
    (⇑p.1 =ᵐ[volume.restrict Ω] f) ∧ (⇑p.2 =ᵐ[volume.restrict Ω] fderiv ℝ f)}

/-- The closure of the divergence-free test fields in the vector-valued `L²` space. -/
def H {n : ℕ} (Ω : Set (E n)) : Submodule ℝ (FieldL2 Ω) :=
  (Submodule.span ℝ (Prod.fst '' testGraphs Ω)).topologicalClosure

/-- The closure of the divergence-free test fields in the full `H₀¹` topology. -/
def V {n : ℕ} (Ω : Set (E n)) : Submodule ℝ (H Ω × DerivativeL2 Ω) :=
  (Submodule.span ℝ {p | ((p.1 : FieldL2 Ω), p.2) ∈ testGraphs Ω}).topologicalClosure

theorem main :
    ∀ (n : ℕ) (Ω : Set (E n)) (k : ℕ),
      (IsOpen Ω → (2 ≤ k) → HasContDiffFrontier Ω k →
        ∀ (uₘ : ℕ → V Ω) (u : V Ω),
          ((∀ ℓ : V Ω →L[ℝ] ℝ,
              Filter.Tendsto (fun m => ℓ (uₘ m)) Filter.atTop (𝓝 (ℓ u))) →
            ∃ s : ℕ → ℕ, StrictMono s ∧
              Filter.Tendsto (fun m => (uₘ (s m)).1.1) Filter.atTop (𝓝 u.1.1))) := by
  sorry

end

end OMA.S_mo_242028
