import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Relation

namespace OMA.S_arxiv_2502_10147

/-- Swap two colours on the component of a single vertex in the
subgraph induced by those colours. -/
def IsKempeChange {n k : ℕ} (G : SimpleGraph (Fin n))
    (source target : G.Coloring (Fin k)) : Prop :=
  ∃ a b : Fin k, a ≠ b ∧
    let allowed : Set (Fin n) := {v | source v = a ∨ source v = b}
    ∃ root : allowed, ∀ v : Fin n,
      let onComponent := ∃ hv : v ∈ allowed, (G.induce allowed).Reachable root ⟨v, hv⟩
      (onComponent → target v = Equiv.swap a b (source v)) ∧
      (¬ onComponent → target v = source v)

def IsRecolorable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ source target : G.Coloring (Fin k),
    Relation.ReflTransGen (IsKempeChange G) source target

/-- Conjectures 2 and 3, with the ceiling bounds cleared by the
positive denominators three and nine. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
      letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
      (G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k → IsRecolorable G k) ∧
      (G.CliqueFree 3 → 8 + 5 * (G.maxDegree + 1) ≤ 9 * k → IsRecolorable G k) := by
  sorry

end OMA.S_arxiv_2502_10147
