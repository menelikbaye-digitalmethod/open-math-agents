import Mathlib

/-!
# Planar linkage isomorphic to an exotic sphere
Source: https://mathoverflow.net/questions/396173

The question explicitly specifies its moduli space to be the set of all maps
satisfying the bar equations, with no pin constraints or quotient. For this
specified space no adjacency matrix and positive edge weights can work. We
also identify the translation factor by exhibiting a product decomposition
with the space in which one vertex is fixed. This distinguishes the space
in the question's definition from normalized spaces in universality results.
-/
namespace OMA.S_mo_396173

def Config {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) :=
  {p : V → ℝ × ℝ // ∀ i j, G.Adj i j → ((p i).1 - (p j).1)^2 + ((p i).2 - (p j).2)^2 = (w s(i,j))^2}

instance {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) : TopologicalSpace (Config G w) := inferInstanceAs (TopologicalSpace (Subtype _))

def Pinned {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) :=
  {p : Config G w // p.val v = 0}

instance {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) : TopologicalSpace (Pinned G w v) := inferInstanceAs (TopologicalSpace (Subtype _))

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), (∀ e ∈ G.edgeSet, 0 < w e) →
    (∀ (p : Config G w) (X : Type) [TopologicalSpace X] [CompactSpace X] [Nontrivial X], ¬ Nonempty (X ≃ₜ ↥(connectedComponent p))) ∧
    (∀ v : Fin n, ∃ e : Config G w ≃ₜ ((ℝ × ℝ) × Pinned G w v), ∀ p : Config G w, (e p).1 = p.val v) := by sorry

end OMA.S_mo_396173
