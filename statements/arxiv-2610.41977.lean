import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace OMA.S_arxiv_2610_41977

/-- An edge in the OR power requires adjacency in at least one coordinate. -/
def orPower {V : Type} (G : SimpleGraph V) (r : ℕ) : SimpleGraph (Fin r → V) :=
  ⨆ i : Fin r, G.comap (fun x => x i)

/-- Each edge in the categorical product requires adjacency in both coordinates. -/
def categoricalProduct {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) :=
  G.comap Prod.fst ⊓ H.comap Prod.snd

noncomputable def orCapacity {V : Type} (G : SimpleGraph V) : ℝ :=
  sSup {c : ℝ | ∃ r : ℕ, 0 < r ∧ c = ((orPower G r).cliqueNum : ℝ) ^ (1 / (r : ℝ))}

/-- The weak Hedetniemi conjecture for Shannon OR-capacity, equation (3.2). -/
theorem main :
    ∀ B : ℝ, 0 < B → ∃ T : ℝ, 0 < T ∧
      ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
        T ≤ min (orCapacity G) (orCapacity H) →
        B < orCapacity (categoricalProduct G H) := by
  sorry

end OMA.S_arxiv_2610_41977
