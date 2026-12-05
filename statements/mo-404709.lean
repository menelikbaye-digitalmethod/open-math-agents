import Mathlib

/-!
# An independent-set obstruction to a spanning 2-sphere

Source: https://mathoverflow.net/questions/404709
Credit: Agelos (MathOverflow question).

An embedded 2-sphere in the 2-skeleton occupies either all or none of
the interior of each triangle, by invariance of domain, so it is
carried by a subcomplex. Each independent vertex on that sphere has
degree at least three. The planar bipartite bound on its edges to the
other vertices implies the stated limit on the size of the independent set.

For a counterexample, perform two stellar subdivisions of tetrahedra
in the boundary of a 4-simplex. The resulting 3-sphere has seven
vertices and eleven facets. Subdivide every one of those facets.
The eleven new vertices are independent and violate the bound.
-/

namespace OMA.S_mo_404709

abbrev Complex (n : ℕ) := Finset (Fin n) → Prop

def PureComplex {n : ℕ} (K : Complex n) (d : ℕ) : Prop :=
  K ∅ ∧ (∀ v, K {v}) ∧ (∀ s t, s ⊆ t → K t → K s) ∧
    (∃ t, K t ∧ t.card = d + 1) ∧
    ∀ s, K s → ∃ t, K t ∧ t.card = d + 1 ∧ s ⊆ t

noncomputable def realization {n : ℕ} (K : Complex n) : Set (Fin n → ℝ) := by
  classical
  exact {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧
    K (Finset.univ.filter fun v => x v ≠ 0)}

abbrev Sphere (d : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

def TriangulatesThreeSphere {n : ℕ} (K : Complex n) : Prop :=
  PureComplex K 3 ∧ Nonempty (↥(realization K) ≃ₜ Sphere 3)

def SpansWithSphere {n : ℕ} (K : Complex n) : Prop :=
  ∃ S : Set (Fin n → ℝ),
    S ⊆ realization (fun s => K s ∧ s.card ≤ 3) ∧
    (∀ i : Fin n, (fun v => if v = i then (1 : ℝ) else 0) ∈ S) ∧
    Nonempty (↥S ≃ₜ Sphere 2)

def Independent {n : ℕ} (K : Complex n) (I : Finset (Fin n)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ K {i, j}

theorem main :
    (∀ (n : ℕ) (K : Complex n), TriangulatesThreeSphere K → SpansWithSphere K →
      ∀ I : Finset (Fin n), Independent K I → I.card + 4 ≤ 2 * (n - I.card)) ∧
    (∃ (K : Complex 18) (I : Finset (Fin 18)),
      TriangulatesThreeSphere K ∧ I.card = 11 ∧ Independent K I ∧ ¬ SpansWithSphere K) := by
  sorry

end OMA.S_mo_404709
