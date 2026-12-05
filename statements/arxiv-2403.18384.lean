import Mathlib

namespace OMA.S_arxiv_2403_18384

/-- The open straight-line segment between two points `p` and `q` in `ℝ²`. -/
def openSeg (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r = ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)}

/-- A simple graph `G` is planar if it admits a straight-line embedding in `ℝ²`
(by Fáry's theorem, equivalent to topological planarity for finite simple graphs):
vertices map injectively into `ℝ²`, no vertex lies in the open interior of any edge segment,
and distinct edges have disjoint open interiors. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ pos : V → ℝ × ℝ,
    Function.Injective pos ∧
    (∀ u v w : V, G.Adj u v → pos w ∉ openSeg (pos u) (pos v)) ∧
    (∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      (u₁ ≠ u₂ ∨ v₁ ≠ v₂) → (u₁ ≠ v₂ ∨ v₁ ≠ u₂) →
      openSeg (pos u₁) (pos v₁) ∩ openSeg (pos u₂) (pos v₂) = ∅)

/-- A finite simple graph `G` on `n = |V|` vertices is Hamiltonian if `n ≥ 3` and there is
a cyclic ordering `f : Fin n ≃ V` of all vertices such that cyclically consecutive vertices
are adjacent in `G`. -/
def IsHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (h : 3 ≤ Fintype.card V) (f : Fin (Fintype.card V) ≃ V),
    ∀ i : Fin (Fintype.card V),
      G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩)

/-- A finite simple graph `G` is hypohamiltonian if `G` is not Hamiltonian, yet for every
vertex `v`, the vertex-deleted induced subgraph `G - v` is Hamiltonian. -/
def IsHypohamiltonian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ¬ IsHamiltonian G ∧ ∀ v : V, IsHamiltonian (G.induce {w : V | w ≠ v})

/-- There exists a planar hypohamiltonian graph on 41 vertices (arXiv:2403.18384). -/
theorem main : ∃ G : SimpleGraph (Fin 41), IsPlanar G ∧ IsHypohamiltonian G := by
  sorry

end OMA.S_arxiv_2403_18384
