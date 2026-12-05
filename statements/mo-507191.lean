import Mathlib

/-!
# Banach-valued simplex interpolation in parameter-space supremum and L² norms

Source: Jjj, https://mathoverflow.net/questions/507191 (CC BY-SA 4.0).
Credit: @thomasharvey94

The compact reference cell has fixed nodes and continuous scalar Lagrange
shape functions reproducing polynomials of total degree at most p. Its
affine images form the mesh; at each data point, the cell selector chooses
a containing cell and its reference coordinates. The mesh diameter bounds
the distance to every node of the selected cell.

The output E is an arbitrary real Banach space. A contraction J maps E into
the space in which the error is measured. For the original problem take
E = H¹(Ω_x), F = L²(Ω_x), the canonical inclusion for J, and parameter
Lebesgue measure for μ. The input extends canonically to boundary nodes.

Membership in the two Bochner spaces follows for measurable cell selection and
piecewise continuous reference coordinates, as on an ordinary finite-element mesh.

The mixed derivative indexed by a coordinate tuple is an ordinary repeated
coordinate partial. L bounds their Lipschitz constants for tuples of length
p. The Lebesgue constant Λ can be chosen before the mesh, data, and target
spaces are specified.
-/

open Set MeasureTheory MvPolynomial
open scoped NNReal ENNReal
namespace OMA.S_mo_507191
universe u v
variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Param (N : ℕ) := EuclideanSpace ℝ (Fin N)

noncomputable def basisVector {N : ℕ} (i : Fin N) : Param N := EuclideanSpace.single i 1

noncomputable def mixed {N p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin p → Fin N) (f : Param N → E) (x : Param N) : E :=
  iteratedFDeriv ℝ p f x (fun i => basisVector (j i))

noncomputable def interpolate {q : ℕ} (z : Fin q → V) (w : Fin q → ℝ) (f : V → E) : E :=
  ∑ i, w i • f (z i)

def PolynomialExact {N q : ℕ} (p : ℕ) (z : Fin q → Param N) (x : Param N)
    (w : Fin q → ℝ) : Prop :=
  ∀ P : MvPolynomial (Fin N) ℝ, P.totalDegree ≤ p →
    ∑ i, w i * (eval (z i) P) = eval x P

def affineNode {N : ℕ} (o : Param N) (L : Param N →L[ℝ] Param N) (y : Param N) := o+L y

noncomputable def meshError {N q : ℕ} (Ω : Set (Param N)) (f : Param N → E)
    (J : E →L[ℝ] F) (z : Param N → Fin q → Param N)
    (w : Param N → Fin q → ℝ) (t : Param N) :=
  J (interpolate (z t) (w t) (extendFrom Ω f) - f t)

noncomputable def nodalError {N m q : ℕ} {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (Param N)) (f : Param N → E) (J : E →L[ℝ] F)
    (node : Fin q → Param N) (φ : Fin q → Param N → ℝ)
    (o : Fin m → Param N) (A : Fin m → Param N →L[ℝ] Param N)
    (cell : Param N → Fin m) (ξ : Param N → Param N) : Param N → F :=
  meshError Ω f J (fun x i => affineNode (o (cell x)) (A (cell x)) (node i))
    (fun x i => φ i (ξ x))

def MeshEstimate.{u',v'} (N p q : ℕ) (R : Set (Param N)) (node : Fin q → Param N)
    (φ : Fin q → Param N → ℝ) (Λ : ℝ) : Prop :=
  ∀ (E : Type u') (F : Type v') [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (J : E →L[ℝ] F), (∀ u, ‖J u‖ ≤ ‖u‖) →
    ∀ Ω : Set (Param N), IsOpen Ω → Convex ℝ Ω → Ω.Nonempty →
    ∀ (μ : Measure (Param N)) (f : Param N → E),
    ContDiffOn ℝ (p+1:ℕ) f Ω → ∀ L₀ L : ℝ≥0, LipschitzOnWith L₀ f Ω →
    (∀ j : Fin p → Fin N, LipschitzOnWith L (mixed j f) Ω) →
    ∀ (m : ℕ) (o : Fin m → Param N) (A : Fin m → Param N →L[ℝ] Param N)
      (cell : Param N → Fin m) (ξ : Param N → Param N) (h : ℝ), 0 ≤ h →
    (∀ t∈Ω, ξ t ∈ R ∧ affineNode (o (cell t)) (A (cell t)) (ξ t) = t) →
    (∀ t∈Ω, ∀ i, affineNode (o (cell t)) (A (cell t)) (node i) ∈ closure Ω) →
    (∀ t∈Ω, ∀ i, ‖affineNode (o (cell t)) (A (cell t)) (node i)-t‖ ≤ h) →
    let g := nodalError Ω f J node φ o A cell ξ
    let C := Λ*((N:ℝ)^(p+1)*L*h^(p+1)/(p+1).factorial)
    (∀ t∈Ω, ‖g t‖ ≤ C) ∧
      eLpNorm g ∞ (μ.restrict Ω) ≤ ENNReal.ofReal C ∧
      eLpNorm g 2 (μ.restrict Ω) ≤ ENNReal.ofReal C*(μ Ω)^(1/2:ℝ) ∧
      (∀ [IsFiniteMeasure (μ.restrict Ω)],
        (∀ k, MeasurableSet {x ∈ Ω | cell x = k}) →
        (∀ k, ContinuousOn ξ {x ∈ Ω | cell x = k}) →
        MemLp g ∞ (μ.restrict Ω) ∧ MemLp g 2 (μ.restrict Ω))

theorem main : ∀ {N p q : ℕ} (R : Set (Param N)), IsCompact R →
    ∀ (node : Fin q → Param N) (φ : Fin q → Param N → ℝ),
    (∀ i, ContinuousOn (φ i) R) →
    (∀ t∈R, PolynomialExact p node t (fun i => φ i t)) →
    ∃ Λ : ℝ, 0 ≤ Λ ∧ MeshEstimate.{u,v} N p q R node φ Λ := by
  sorry

end OMA.S_mo_507191
