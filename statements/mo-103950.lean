import Mathlib

/-!
# Linear ODEs in a locally convex vector space

Source: https://mathoverflow.net/questions/103950
Credit: @matteson

Both questions are read as affirmative conjectures, in the full complete Hausdorff
locally convex complex setting of the question (no Banach, Fréchet, or barreled
hypothesis). Real scalars are the restriction of the complex scalar action.

Mathlib's `ContDiff` requires normed targets. Here smooth curves into a general
locally convex space are defined by continuous iterated difference-quotient
derivatives. Curves are extended by zero outside the open interval solely to
choose canonical representatives. The topology is induced by all derivative
maps into compact-open continuous-map spaces: uniform convergence of every
order of derivative on compact subsets of the interval.

Linearity and the Leibniz rule are expressed pointwise, using smooth
representatives for sums and products, to avoid building a second algebra
library for these general locally convex smooth-curve spaces.
-/

namespace OMA.S_mo_103950


open Filter Topology

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [Module ℝ X]

/-- The ordinary real-parameter derivative, with values in a topological vector space. -/
def HasCurveDerivative (f : ℝ → X) (v : X) (t : ℝ) : Prop :=
  Tendsto (fun h : ℝ => h⁻¹ • (f (t + h) - f t))
    (𝓝[≠] 0) (𝓝 v)

/-- On an open interval this is the derivative, canonically zero off the interval. -/
noncomputable def curveDerivative (J : Set ℝ) (f : ℝ → X) (t : ℝ) : X := by
  classical
  exact if t ∈ J then
    if h : ∃ v, HasCurveDerivative f v t then h.choose else 0
  else 0

noncomputable def jet (J : Set ℝ) (n : ℕ) (f : ℝ → X) : ℝ → X :=
  (curveDerivative J)^[n] f

def IsSmoothCurve (J : Set ℝ) (f : ℝ → X) : Prop :=
  (∀ t ∉ J, f t = 0) ∧
  ∀ n : ℕ, Continuous (fun t : J => jet J n f t) ∧
    ∀ t ∈ J, ∃ v, HasCurveDerivative (jet J n f) v t

/-- `C∞(J,X)`, represented by zero extensions. -/
def Curves (J : Set ℝ) (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [Module ℝ X] := {f : ℝ → X // IsSmoothCurve J f}

noncomputable def jetMap (J : Set ℝ) (m : Curves J X) (n : ℕ) : C(J, X) :=
  ⟨fun t => jet J n m.val t, (m.property.2 n).1⟩

noncomputable instance curveTopology (J : Set ℝ) : TopologicalSpace (Curves J X) :=
  TopologicalSpace.induced (jetMap J) inferInstance

variable [Module ℂ X]

/-- Complex linearity, expressed on pointwise smooth sums. -/
def IsComplexLinear (J : Set ℝ) (A : Curves J X → Curves J X) : Prop :=
  ∀ (a b : ℂ) (m n p : Curves J X),
    (∀ s ∈ J, p.val s = a • m.val s + b • n.val s) →
    ∀ s ∈ J, (A p).val s = a • (A m).val s + b • (A n).val s

/-- Continuity, complex linearity, and the connection Leibniz rule. -/
def IsConnection (J : Set ℝ) (A : Curves J X → Curves J X) : Prop :=
  Continuous A ∧ IsComplexLinear J A ∧
  ∀ (f : Curves J ℂ) (m p : Curves J X),
    (∀ s ∈ J, p.val s = f.val s • m.val s) →
    ∀ s ∈ J, (A p).val s =
      curveDerivative J f.val s • m.val s + f.val s • (A m).val s

def Horizontal (J : Set ℝ) (A : Curves J X → Curves J X)
    (m : Curves J X) : Prop := ∀ s ∈ J, (A m).val s = 0

/-- Unique global smooth solvability for every fiber and initial value. -/
def IsIntegrable (J : Set ℝ) (A : Curves J X → Curves J X) : Prop :=
  ∀ t ∈ J, ∀ x : X, ∃! m : Curves J X, Horizontal J A m ∧ m.val t = x

/-- The continuous complex-linear initial-value solution operator at `t`. -/
def IsSolutionOperator (J : Set ℝ) (A : Curves J X → Curves J X)
    (t : ℝ) (ι : X → Curves J X) : Prop :=
  Continuous ι ∧
  (∀ x, Horizontal J A (ι x) ∧ (ι x).val t = x) ∧
  ∀ (a b : ℂ) (x y : X) (s : ℝ), s ∈ J →
    (ι (a • x + b • y)).val s = a • (ι x).val s + b • (ι y).val s

def IsTopologicallyIntegrable (J : Set ℝ) (A : Curves J X → Curves J X) : Prop :=
  IsIntegrable J A ∧ ∀ t ∈ J, ∃ ι, IsSolutionOperator J A t ι

/-- A topological isomorphism that is also `C∞(J)`-linear. -/
def IsModuleIsomorphism (J : Set ℝ) (G : Curves J X ≃ₜ Curves J X) : Prop :=
  IsComplexLinear J G ∧
  ∀ (f : Curves J ℂ) (m p : Curves J X),
    (∀ s ∈ J, p.val s = f.val s • m.val s) →
    ∀ s ∈ J, (G p).val s = f.val s • (G m).val s

/-- Questions 1 and 2. The formula for `G` is the pointwise version of
`G_t(f ⊗ x) = f · ι_t(x)` under the tensor-product identification in the source. -/
theorem main : ∀ (X : Type*) [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    [Module ℝ X] [Module ℂ X] [IsScalarTower ℝ ℂ X]
    [ContinuousSMul ℝ X] [ContinuousSMul ℂ X]
    [T2Space X] [CompleteSpace X] [LocallyConvexSpace ℝ X]
    (J : Set ℝ) (_hJ : IsOpen J) (_hinterval : Set.OrdConnected J)
    (A : Curves J X → Curves J X) (_hA : IsConnection J A),
    (IsIntegrable J A → IsTopologicallyIntegrable J A) ∧
    (IsTopologicallyIntegrable J A → ∀ t ∈ J,
      ∃ (ι : X → Curves J X) (G : Curves J X ≃ₜ Curves J X),
        IsSolutionOperator J A t ι ∧ IsModuleIsomorphism J G ∧
        ∀ (m : Curves J X) (s : ℝ), s ∈ J →
          (G m).val s = (ι (m.val s)).val s) := by
  sorry

end OMA.S_mo_103950
