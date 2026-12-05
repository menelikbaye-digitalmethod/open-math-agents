import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Compact four-dimensional shrinking Ricci solitons: Einstein or Kähler?

Source: https://arxiv.org/abs/2203.14916 (Cheng, Ribeiro, Zhou)
Catalogue: https://lefttosolve.com/p/aist-compact-4d-shrinking-ricci-solitons
Credit: @pix3l-p33p3r

A compact (closed, connected) four-dimensional gradient shrinking Ricci soliton is a compact
connected smooth Riemannian 4-manifold `(M, g)` together with a smooth potential function
`f : M → ℝ` and a constant `λ > 0` satisfying `Ric + ∇²f = λ g`.

Open question: Is every compact connected four-dimensional gradient shrinking Ricci soliton
either Einstein (`Ric = μ g` for some constant `μ`, equivalently `f` constant on compact `M`)
or Kähler (`g` is Kähler for some integrable complex structure `J` on `M`)?

Conventions:
- Smooth 4-manifolds are modeled on `Model4 := EuclideanSpace ℝ (Fin 4)` without boundary
  (`𝓘(ℝ, Model4)`), with `[CompactSpace M] [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]`
  and Mathlib's smooth Riemannian tangent bundle `[RiemannianBundle (fun x => TangentSpace ... x)]`
  and `[IsContMDiffRiemannianBundle ...]`.
- Christoffel symbols, Ricci curvature (with sign convention `Ric = +(n-1) g` on the unit
  sphere `S^n`), and the covariant Hessian `∇²f` are defined in the smooth chart `extChartAt`
  around each point `p : M`.
- By the fundamental characterization of Kähler geometry (Newlander-Nirenberg), `(M, g)` is
  Kähler for some complex structure on `M` iff there exists a smooth endomorphism field `J` of
  `TM` satisfying `J² = -id`, `g(Ju, Jv) = g(u, v)`, and `∇J = 0` for the Levi-Civita connection.
-/

namespace OMA.S_aist_compact_4d_shrinking_ricci_solitons

open Bundle
open scoped Bundle ContDiff Manifold

/-- Standard 4-dimensional Euclidean model space. -/
abbrev Model4 := EuclideanSpace ℝ (Fin 4)

/-- Standard coordinate basis vector `e_i` of `ℝ^4`. -/
noncomputable def basisVec (i : Fin 4) : Model4 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Coordinate directional derivative `∂_i φ (y)` in `ℝ^4`. -/
noncomputable def partialDeriv (φ : Model4 → ℝ) (i : Fin 4) (y : Model4) : ℝ :=
  fderiv ℝ φ y (basisVec i)

section LocalGeometry

variable (M : Type) [TopologicalSpace M] [ChartedSpace Model4 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]

/-- Components `g_{ij}(y)` of the Riemannian metric in the chart `extChartAt` around `p`. -/
noncomputable def metricInChart (p : M) (y : Model4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let e := extChartAt (𝓘(ℝ, Model4)) p
  let d := mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y
  Matrix.of fun i j => inner ℝ (d (basisVec i)) (d (basisVec j))

/-- Inverse metric matrix `g^{ij}(y)` in the chart around `p`. -/
noncomputable def invMetricInChart (p : M) (y : Model4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (metricInChart M p y)⁻¹

/-- Levi-Civita Christoffel symbols `Γ^k_{ij}(y)` in the chart around `p`. -/
noncomputable def christoffelInChart (p : M) (k i j : Fin 4) (y : Model4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 4, invMetricInChart M p y k l *
    (partialDeriv (fun z => metricInChart M p z j l) i y +
     partialDeriv (fun z => metricInChart M p z i l) j y -
     partialDeriv (fun z => metricInChart M p z i j) l y)

/-- Ricci curvature tensor `Ric_{jk}(y)` in the chart around `p`
(positive on round spheres: `Ric = +(n-1) g` on unit `S^n`). -/
noncomputable def ricciInChart (p : M) (j k : Fin 4) (y : Model4) : ℝ :=
  ∑ i : Fin 4,
    (partialDeriv (christoffelInChart M p i j k) i y -
     partialDeriv (christoffelInChart M p i i k) j y +
     ∑ m : Fin 4,
       (christoffelInChart M p i i m y * christoffelInChart M p m j k y -
        christoffelInChart M p i j m y * christoffelInChart M p m i k y))

/-- Coordinate representation `f ∘ e⁻¹` of a function `f : M → ℝ` in the chart around `p`. -/
noncomputable def funInChart (f : M → ℝ) (p : M) (y : Model4) : ℝ :=
  f ((extChartAt (𝓘(ℝ, Model4)) p).symm y)

/-- Covariant Hessian `(∇²f)_{jk}(y) = ∂_j ∂_k f - ∑_l Γ^l_{jk} ∂_l f` in the chart around `p`. -/
noncomputable def hessianInChart (f : M → ℝ) (p : M) (j k : Fin 4) (y : Model4) : ℝ :=
  partialDeriv (partialDeriv (funInChart M f p) k) j y -
    ∑ l : Fin 4, christoffelInChart M p l j k y * partialDeriv (funInChart M f p) l y

/-- `(M, g, f, λ)` is a gradient shrinking Ricci soliton: `f` is smooth, `λ > 0`, and
`Ric + ∇²f = λ g` at every point `p ∈ M`. -/
def IsGradientShrinkingRicciSoliton (f : M → ℝ) (lam : ℝ) : Prop :=
  ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f ∧
  0 < lam ∧
  ∀ (p : M) (j k : Fin 4),
    let y := extChartAt (𝓘(ℝ, Model4)) p p
    ricciInChart M p j k y + hessianInChart M f p j k y = lam * metricInChart M p y j k

/-- `(M, g)` is Einstein: `Ric = μ g` for some constant `μ : ℝ`. -/
def IsEinstein : Prop :=
  ∃ μ : ℝ, ∀ (p : M) (j k : Fin 4),
    let y := extChartAt (𝓘(ℝ, Model4)) p p
    ricciInChart M p j k y = μ * metricInChart M p y j k

/-- Matrix representation `J^k_j(y)` of an endomorphism field `J` of `TM` in the chart around `p`. -/
noncomputable def endomInChart
    (J : (p : M) → TangentSpace (𝓘(ℝ, Model4)) p →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) p)
    (p : M) (y : Model4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let e := extChartAt (𝓘(ℝ, Model4)) p
  let q := e.symm y
  let dInv := mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y
  let dFwd := mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e q
  Matrix.of fun k j =>
    let v : Model4 := dFwd (J q (dInv (basisVec j)))
    v k

/-- `(M, g)` is Kähler for some complex structure on `M`, characterized equivalently by the
existence of a smooth orthogonal almost complex structure `J` parallel for the Levi-Civita
connection (`J² = -id`, `g(Ju, Jv) = g(u, v)`, `∇J = 0`). -/
def IsKahler : Prop :=
  ∃ J : (p : M) → TangentSpace (𝓘(ℝ, Model4)) p →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) p,
    (∀ (p : M) (k j : Fin 4),
      ContDiffOn ℝ ∞ (fun y => endomInChart M J p y k j)
        (extChartAt (𝓘(ℝ, Model4)) p).target) ∧
    (∀ (p : M) (v : TangentSpace (𝓘(ℝ, Model4)) p), J p (J p v) = -v) ∧
    (∀ (p : M) (u v : TangentSpace (𝓘(ℝ, Model4)) p),
      inner ℝ (J p u) (J p v) = inner ℝ u v) ∧
    (∀ (p : M) (i j k : Fin 4),
      let y := extChartAt (𝓘(ℝ, Model4)) p p
      partialDeriv (fun z => endomInChart M J p z k j) i y +
        ∑ l : Fin 4, christoffelInChart M p k i l y * endomInChart M J p y l j -
        ∑ l : Fin 4, christoffelInChart M p l i j y * endomInChart M J p y k l = 0)

end LocalGeometry

/-- Every compact connected four-dimensional gradient shrinking Ricci soliton is either
Einstein or Kähler. -/
theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
      [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
      [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
        (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)],
      ∀ (f : M → ℝ) (lam : ℝ),
        IsGradientShrinkingRicciSoliton M f lam →
        IsEinstein M ∨ IsKahler M := by
  sorry

end OMA.S_aist_compact_4d_shrinking_ricci_solitons
