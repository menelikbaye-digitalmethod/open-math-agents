import Mathlib

namespace OMA.S_mo_93231

/-- # Complexity of Labeled Graph Homomorphism
Source: https://mathoverflow.net/questions/93231

The target is initially unlabeled. A solution sends edges to edges and
never identifies differently labeled source vertices. -/
def Feasible {a b : ℕ} (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin b))
    (label : Fin a → ℕ) : Prop :=
  ∃ f : Fin a → Fin b,
    (∀ i j, G.Adj i j → H.Adj (f i) (f j)) ∧
    (∀ i j, f i = f j → label i = label j)

/-- Checking a supplied vertex map takes two Boolean checks per ordered
source vertex pair. Hardness reductions are given both from 3-coloring
(with a fixed target) and from Hamiltonian path (with a path as source). -/
theorem main :
    (∀ (a b : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin b))
      [DecidableRel G.Adj] [DecidableRel H.Adj] (label : Fin a → ℕ),
      (Finset.univ : Finset (Fin a × Fin a)).card = a * a ∧
      (Feasible G H label ↔ ∃ f : Fin a → Fin b,
        ((Finset.univ : Finset (Fin a × Fin a)).toList.all fun p =>
          ((!decide (G.Adj p.1 p.2)) || decide (H.Adj (f p.1) (f p.2))) &&
          ((!decide (f p.1 = f p.2)) || decide (label p.1 = label p.2))) = true)) ∧
    (∀ (a : ℕ) (G : SimpleGraph (Fin a)),
      Feasible G (⊤ : SimpleGraph (Fin 3)) (fun _ => 0) ↔
        ∃ c : Fin a → Fin 3, ∀ i j, G.Adj i j → c i ≠ c j) ∧
    (∀ (a : ℕ) (H : SimpleGraph (Fin a)),
      Feasible (SimpleGraph.pathGraph a) H Fin.val ↔
        ∃ e : Fin a ≃ Fin a, ∀ (i j : Fin a), i.val + 1 = j.val → H.Adj (e i) (e j)) := by sorry

end OMA.S_mo_93231
