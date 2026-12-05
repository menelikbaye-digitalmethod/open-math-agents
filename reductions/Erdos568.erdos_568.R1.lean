import FormalConjectures.ErdosProblems.«568»

open scoped Classical

namespace OMA.R_Erdos568_erdos_568_R1

/-- Transporting `G` onto `Fin k`, proving graph-Ramsey finiteness and upward closure, and
counting undirected edges via ordered pairs `p.1 < p.2` eliminates `V : Type`, `Fintype`,
`graphRamsey`, `IsRamseySizeLinear`, `DecidableRel`, `degree`, `edgeSet.ncard`, `sInf`, and
`ℝ`, reducing Erdős Problem 568 to pure-`ℕ` graph-Ramsey embedding implications. -/
def H1 : Prop :=
  (∀ (k : ℕ) (G : SimpleGraph (Fin k)),
      (∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
        ∀ C : SimpleGraph (Fin (C₁ * n)),
          (∃ f : Fin k → Fin (C₁ * n), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
          (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧ ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v))) →
      (∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
        (∃ f : Fin k → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v)) →
      ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
        (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
        ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
          (∃ f : Fin k → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
            Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
          (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
            Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∃ c₁ > (0 : ℝ), ∀ (n : ℕ) (T : SimpleGraph (Fin n)),
      T.IsTree → (SimpleGraph.graphRamsey G T : ℝ) ≤ c₁ * n) →
    (∃ c₂ > (0 : ℝ), ∀ (n : ℕ),
      (SimpleGraph.graphRamsey G (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ c₂ * (n : ℝ) ^ 2) →
    G.IsRamseySizeLinear

/-- Every finite graph `G` on `Fin k` satisfying pure-`ℕ` linear tree-Ramsey and quadratic
clique-Ramsey embedding bounds satisfies a linear embedding bound in the number of ordered
edges `p.1 < p.2` of every isolate-free graph `H`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)),
    (∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin k → Fin (C₁ * n), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧ ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v))) →
    (∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin k → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v)) →
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
        (∃ f : Fin k → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

theorem main : H1 → H2 → type_of% @Erdos568.erdos_568 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos568_erdos_568_R1
