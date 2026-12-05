import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.LocallyFinite

/-!
# Blurring a smooth triangulation
Source: https://mathoverflow.net/questions/234778
The compatible barycentric simplex maps are smooth embeddings on
their affine spans. The triangulation is locally finite.
-/
open Set
open scoped Manifold BigOperators

namespace OMA.S_mo_234778

abbrev Coordinates (V : Type*) [DecidableEq V] (s : Finset V) :=
  EuclideanSpace ℝ (↥s)

def simplex {V : Type*} [DecidableEq V] (s : Finset V) :
    Set (Coordinates V s) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1}

noncomputable def faceMap {V : Type*} [DecidableEq V]
    {s t : Finset V} (x : Coordinates V s) : Coordinates V t :=
  (WithLp.equiv 2 _).symm (fun i => if h : i.val ∈ s then x ⟨i.val,h⟩ else 0)

def IsSmoothTriangulation {n : ℕ} {M V : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [DecidableEq V] (faces : Set (Finset V))
    (f : ∀ s : Finset V, Coordinates V s → M) : Prop :=
  (∀ s ∈ faces, ∀ t ⊆ s, t ∈ faces) ∧
  (∀ s ∈ faces, ∃ U : Set (Coordinates V s), IsOpen U ∧ simplex s ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, Coordinates V s) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ (f s) U ∧
    InjOn (f s) (simplex s) ∧
    ∀ x ∈ simplex s, ∀ v : Coordinates V s, (∑ i, v i) = 0 →
      mfderiv 𝓘(ℝ, Coordinates V s) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f s) x v = 0 →
      v = 0) ∧
  (∀ s ∈ faces, ∀ t ∈ faces, s ⊆ t → ∀ x ∈ simplex s, f t (faceMap x) = f s x) ∧
  (∀ s ∈ faces, ∀ t ∈ faces,
    f s '' simplex s ∩ f t '' simplex t = f (s ∩ t) '' simplex (s ∩ t)) ∧
  (⋃ s : faces, f s.val '' simplex s.val) = univ ∧
  LocallyFinite (fun s : faces => f s.val '' simplex s.val)

def AdmitsBlurring {n : ℕ} {M V : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [DecidableEq V] (faces : Set (Finset V))
    (f : ∀ s : Finset V, Coordinates V s → M) : Prop :=
  ∃ h : ℝ × M → M,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ h (Icc 0 1 ×ˢ univ) ∧
    (∀ x, h (0,x) = x) ∧
    (∀ t ∈ Icc 0 1, ∀ s ∈ faces, MapsTo (fun x => h (t,x))
      (f s '' simplex s) (f s '' simplex s)) ∧
    ∀ s ∈ faces, ∃ U : Set M, IsOpen U ∧ f s '' simplex s ⊆ U ∧
      MapsTo (fun x => h (1,x)) U (f s '' simplex s)

theorem main :
    ∀ (n : ℕ) (M V : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ M]
      [DecidableEq V] (faces : Set (Finset V)) (f : ∀ s : Finset V, Coordinates V s → M),
      IsSmoothTriangulation (n := n) faces f → AdmitsBlurring (n := n) faces f := by
  sorry

end OMA.S_mo_234778
