import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1
import Mathlib

/-!
Separate the finite locally flat triangulation theorem for compact connected topological
3-manifolds (`R1.H3.R2.H1.R1.H1`) into:
* `H1`: Moise's PL structure theorem — every compact connected topological 3-manifold admits
  a piecewise-linear (PL) atlas whose transition maps are locally piecewise-affine on finite
  covers by compact H-polytopes;
* `H2`: PL triangulation existence — every compact connected PL 3-manifold admits a finite
  pure 3-dimensional locally flat geometric triangulation homeomorphic to `M`.

Aligned with `DifferentialGeometry.Topology.PiecewiseLinear.plGroupoid` and
`exists_pLTriangulation` in `liao9yuan/differential-geometry-mathdb` (`9f65eaf9`, Apache-2.0).
-/

open Set Geometry TopologicalSpace
open scoped Manifold Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1

def H1 : Prop :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let isHPoly (C : Set E3) : Prop :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → E3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
      C = {x | ∀ i, l i x ≤ c i}
  let isPA (f : E3 → E3) (s : Set E3) : Prop :=
    ∀ x ∈ s, ∃ (m : ℕ) (C : Fin m → Set E3) (A : Fin m → E3 →ᵃ[ℝ] E3),
      (∀ i, isHPoly (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace E3 M] [ConnectedSpace M],
    ∃ a : ChartedSpace E3 M,
      ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, isPA (e.symm.trans e') (e.symm.trans e').source

def H2 : Prop :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let isHPoly (C : Set E3) : Prop :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → E3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
      C = {x | ∀ i, l i x ≤ c i}
  let isPA (f : E3 → E3) (s : Set E3) : Prop :=
    ∀ x ∈ s, ∃ (m : ℕ) (C : Fin m → Set E3) (A : Fin m → E3 →ᵃ[ℝ] E3),
      (∀ i, isHPoly (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ConnectedSpace M] (a : ChartedSpace E3 M),
    (∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, isPA (e.symm.trans e') (e.symm.trans e').source) →
    ∃ n : ℕ,
      let E := EuclideanSpace ℝ (Fin n)
      letI : DecidableEq E := Classical.decEq E
      ∃ K : SimplicialComplex ℝ E,
        let link (s : Finset E) := {t | t ∈ K.faces ∧ Disjoint s t ∧ s ∪ t ∈ K.faces}
        let star (p : E) := {t | t ∈ K.faces ∧ {p} ∪ t ∈ K.faces}
        let carrier (faces : Set (Finset E)) := ⋃ t ∈ faces, convexHull ℝ (t : Set E)
        K.faces.Finite ∧
        (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) ∧
        (∀ t ∈ K.faces, t.card = 2 → IsConnected (carrier (link t))) ∧
        (∀ t ∈ K.faces, t.card = 3 → ({q : E | {q} ∈ link t} : Set E).ncard = 2) ∧
        (∀ p : E, {p} ∈ K.faces →
          ∃ f : E → E3,
            (∀ s ∈ star p, ∃ aff : E →ᴬ[ℝ] E3,
              EqOn f aff (convexHull ℝ (s : Set E))) ∧
            InjOn f (carrier (star p)) ∧ (interior (f '' carrier (star p))).Nonempty) ∧
        Nonempty (M ≃ₜ K.space)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1.H1 := by
  intro hPL hTri M _ _ _ _ _ _
  obtain ⟨a, ha⟩ := hPL M
  exact hTri M a ha

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1
