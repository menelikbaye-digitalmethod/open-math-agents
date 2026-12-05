import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Estimate for the operator $A A_D^{-1}$

Source: https://mathoverflow.net/questions/460983

The zero-Dirichlet Sobolev space is the closure of the graph of the gradient on smooth
functions compactly supported in the domain, in the product of the $L^2$ spaces of
the function and its first derivatives. The differential expression is its weak action
on this space. The continuous dual is used with the convention that its functionals
are linear in the test function, so the weak action is conjugate-linear in the solution
over the complex numbers.

The indices `d`, `n` and `m` encode the positive dimensions `d + 1`, `n + 1`
and `m + 1`. The form covers a scalar unknown with $b(D)$ equal to the gradient and
the strongly elliptic systems
in the post, with constant $b_i$ and an injective symbol at every nonzero real
frequency. The factor $-i$ in $D_i=-i\partial_i$ cancels between the two arguments
of the form. The coefficient field is positive Hermitian almost everywhere and both
the field and its pointwise inverse are essentially bounded.
A $C^{1,1}$ boundary is specified by local flattening charts.

The given Dirichlet inverse is specified by its operator graph in weak form on every
$L^2(O)$ right-hand side. The two norm bounds are for the realization on $L^2(O)$
and for its action on $L^2(\mathbb R^d)$ by restriction followed by zero extension of
the $L^2(O)$ output. This is the action tested against $H^1_0(O)$ in the question.
-/

namespace OMA.S_mo_460983

open MeasureTheory
open scoped ENNReal ContDiff

noncomputable section

abbrev Point (d : ℕ) := Fin (d + 1) → ℝ

abbrev Fiber (𝕜 : Type) (n : ℕ) := EuclideanSpace 𝕜 (Fin (n + 1))

abbrev DirichletL2 {d : ℕ} (O : Set (Point d)) (𝕜 : Type) (n : ℕ)
    [RCLike 𝕜] :=
  Lp (Fiber 𝕜 n) 2 (volume.restrict O)

abbrev AmbientL2 (d : ℕ) (𝕜 : Type) (n : ℕ) [RCLike 𝕜] :=
  Lp (α := Point d) (Fiber 𝕜 n) 2 volume

/-- Bounded connected open domains with local $C^{1,1}$ boundary charts. -/
def IsC11Domain {d : ℕ} (O : Set (Point d)) : Prop :=
  IsOpen O ∧ IsConnected O ∧ Bornology.IsBounded O ∧
    ∀ x ∈ frontier O, ∃ e : OpenPartialHomeomorph (Point d) (Point d),
      x ∈ e.source ∧ e x 0 = 0 ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      LocallyLipschitzOn e.source (fderivWithin ℝ e e.source) ∧
      LocallyLipschitzOn e.target (fderivWithin ℝ e.symm e.target) ∧
      ∀ y ∈ e.source, y ∈ O ↔ 0 < e y 0

structure SmoothTest {d : ℕ} (O : Set (Point d)) (𝕜 : Type) (n : ℕ)
    [RCLike 𝕜] where
  toFun : Point d → Fiber 𝕜 n
  smooth : ContDiff ℝ ∞ toFun
  compactSupport : HasCompactSupport toFun
  supportInside : tsupport toFun ⊆ O

abbrev GradientGraphSpace {d : ℕ} (O : Set (Point d)) (𝕜 : Type) (n : ℕ)
    [RCLike 𝕜] :=
  DirichletL2 O 𝕜 n × (Fin (d + 1) → DirichletL2 O 𝕜 n)

def testGraph {d n : ℕ} {O : Set (Point d)} {𝕜 : Type} [RCLike 𝕜]
    (φ : SmoothTest O 𝕜 n) : GradientGraphSpace O 𝕜 n :=
  ⟨(φ.smooth.continuous.memLp_of_hasCompactSupport φ.compactSupport).toLp φ.toFun,
    fun i ↦
      let e : Point d := Pi.single i 1
      ((φ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
        |>.memLp_of_hasCompactSupport (φ.compactSupport.fderiv_apply ℝ e)).toLp
        (fun x ↦ fderiv ℝ φ.toFun x e)⟩

def DirichletSpace {d : ℕ} (O : Set (Point d)) (𝕜 : Type) (n : ℕ)
    [RCLike 𝕜] : Submodule 𝕜 (GradientGraphSpace O 𝕜 n) :=
  (Submodule.span 𝕜 (Set.range (testGraph (O := O) (𝕜 := 𝕜) (n := n)))).topologicalClosure

def values {d n : ℕ} {O : Set (Point d)} {𝕜 : Type} [RCLike 𝕜] :
    DirichletSpace O 𝕜 n →L[𝕜] DirichletL2 O 𝕜 n :=
  ContinuousLinearMap.fst 𝕜 _ _ ∘L (DirichletSpace O 𝕜 n).subtypeL

abbrev CoefficientField {d : ℕ} (O : Set (Point d)) (𝕜 : Type) (m : ℕ)
    [RCLike 𝕜] :=
  Lp (Fiber 𝕜 m →L[𝕜] Fiber 𝕜 m) ∞ (volume.restrict O)

abbrev FirstOrder (d : ℕ) (𝕜 : Type) (n m : ℕ) [RCLike 𝕜] :=
  Fin (d + 1) → (Fiber 𝕜 n →L[𝕜] Fiber 𝕜 m)

def symbol {d n m : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (b : FirstOrder d 𝕜 n m) (ξ : Point d) : Fiber 𝕜 n →L[𝕜] Fiber 𝕜 m :=
  ∑ i, (RCLike.ofReal (ξ i) : 𝕜) • b i

def PositiveWithBoundedInverse {d m : ℕ} {O : Set (Point d)} {𝕜 : Type} [RCLike 𝕜]
    (g : CoefficientField O 𝕜 m) : Prop :=
  (∀ᵐ x ∂(volume.restrict O),
    (∀ v w : Fiber 𝕜 m, inner 𝕜 v (g x w) = inner 𝕜 (g x v) w) ∧
      ∀ w : Fiber 𝕜 m, w ≠ 0 → 0 < RCLike.re (inner 𝕜 w (g x w))) ∧
  ∃ gInv : CoefficientField O 𝕜 m, ∀ᵐ x ∂(volume.restrict O),
    (g x).comp (gInv x) = ContinuousLinearMap.id 𝕜 _ ∧
    (gInv x).comp (g x) = ContinuousLinearMap.id 𝕜 _

def firstDerivative {d n m : ℕ} {O : Set (Point d)} {𝕜 : Type} [RCLike 𝕜]
    (b : FirstOrder d 𝕜 n m) :
    DirichletSpace O 𝕜 n →L[𝕜] DirichletL2 O 𝕜 m :=
  ∑ i, (b i).compLpL 2 (volume.restrict O) ∘L ContinuousLinearMap.proj i ∘L
    ContinuousLinearMap.snd 𝕜 _ _ ∘L (DirichletSpace O 𝕜 n).subtypeL

def applyCoefficient {d m : ℕ} {O : Set (Point d)} {𝕜 : Type} [RCLike 𝕜]
    (g : CoefficientField O 𝕜 m) (w : DirichletL2 O 𝕜 m) : DirichletL2 O 𝕜 m :=
  (ContinuousLinearMap.apply 𝕜 (Fiber 𝕜 m)).holder 2 w g

/-- Integration of the pointwise inner product, linear in the second entry. -/
def l2Pairing {d n : ℕ} {O : Set (Point d)} {𝕜 : Type} [RCLike 𝕜]
    (f : DirichletL2 O 𝕜 n) : DirichletL2 O 𝕜 n →L[𝕜] 𝕜 := by
  let B : Fiber 𝕜 n →L[ℝ] Fiber 𝕜 n →L[ℝ] 𝕜 :=
    (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := Fiber 𝕜 n)).toContinuousLinearMap
  let L := B.lpPairing (volume.restrict O) 2 2 f
  refine ⟨{
    toFun := L
    map_add' := L.map_add
    map_smul' := ?_ }, L.continuous⟩
  intro c v
  change L (c • v) = c • L v
  simp only [L, ContinuousLinearMap.lpPairing_eq_integral]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c v] with x hx
  simp only [hx, Pi.smul_apply, B, IsBoundedBilinearMap.toContinuousLinearMap_apply,
    inner_smul_right, smul_eq_mul]

/-- The weak differential expression, valued in the dual of the zero-trace space. -/
def weakExpression {d n m : ℕ} {O : Set (Point d)} {𝕜 : Type} [RCLike 𝕜]
    (b : FirstOrder d 𝕜 n m) (g : CoefficientField O 𝕜 m)
    (u : DirichletSpace O 𝕜 n) : DirichletSpace O 𝕜 n →L[𝕜] 𝕜 :=
  l2Pairing (applyCoefficient g (firstDerivative b u)) ∘L firstDerivative b

/-- The functional represented by an $L^2$ right-hand side. -/
def asLoad {d n : ℕ} {O : Set (Point d)} {𝕜 : Type} [RCLike 𝕜]
    (f : DirichletL2 O 𝕜 n) : DirichletSpace O 𝕜 n →L[𝕜] 𝕜 :=
  l2Pairing f ∘L values

/-- The graph of the $L^2$ Dirichlet realization, read from the weak expression. -/
def DirichletGraph {d n m : ℕ} {O : Set (Point d)} {𝕜 : Type} [RCLike 𝕜]
    (b : FirstOrder d 𝕜 n m) (g : CoefficientField O 𝕜 m)
    (u : DirichletSpace O 𝕜 n) (f : DirichletL2 O 𝕜 n) : Prop :=
  weakExpression b g u = asLoad f

def restrictTo {d n : ℕ} (O : Set (Point d)) (𝕜 : Type) [RCLike 𝕜] :
    AmbientL2 d 𝕜 n →L[𝕜] DirichletL2 O 𝕜 n :=
  LpToLpRestrictCLM _ _ 𝕜 volume 2 O

theorem main :
    ∀ (d n m : ℕ) (O : Set (Point d)), IsC11Domain O →
    ∀ (𝕜 : Type) [RCLike 𝕜] (b : FirstOrder d 𝕜 n m)
      (g : CoefficientField O 𝕜 m),
      (∀ ξ : Point d, ξ ≠ 0 → Function.Injective (symbol b ξ)) →
      PositiveWithBoundedInverse g →
      ∀ (R : DirichletL2 O 𝕜 n → DirichletSpace O 𝕜 n),
      (∀ f, DirichletGraph b g (R f) f) →
      ∃ (T : DirichletL2 O 𝕜 n →L[𝕜] DirichletL2 O 𝕜 n)
        (T₀ : AmbientL2 d 𝕜 n →L[𝕜] AmbientL2 d 𝕜 n),
        ‖T‖ ≤ 1 ∧ ‖T₀‖ ≤ 1 ∧
        T = ContinuousLinearMap.id 𝕜 _ ∧
        (∀ f, weakExpression b g (R f) = asLoad (T f)) ∧
        (∀ f, weakExpression b g (R (restrictTo O 𝕜 f)) =
          asLoad (restrictTo O 𝕜 (T₀ f))) ∧
        (∀ f, T₀ f =ᵐ[volume] O.indicator f) := by sorry

end

end OMA.S_mo_460983
