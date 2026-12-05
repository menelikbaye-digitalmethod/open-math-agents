import FormalConjectures.ErdosProblems.«566»

open SimpleGraph

open scoped Classical

namespace OMA.R_Erdos566_erdos_566_R1

/-- Counting undirected edges of induced subgraphs and arbitrary isolate-free graphs `H` via
ordered pairs `e.1 < e.2` and unpacking `IsRamseySizeLinear` and `graphRamsey` eliminates
`G.induce`, `edgeSet.ncard`, `degree`, `DecidableRel`, `sInf`, and `ℝ`, reducing Erdős Problem
566 to pure-`ℕ` Ramsey embedding witnesses for 2-sparse graphs. -/
def H1 : Prop :=
  (∀ (p : ℕ) (G : SimpleGraph (Fin p)),
      (∀ S : Finset (Fin p), 2 ≤ S.card →
        ((S ×ˢ S).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).card ≤ 2 * S.card - 3) →
      ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
        (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
        ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card)),
          (∃ f : Fin p → Fin (C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card),
            Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
          (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card),
            Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) →
  ∀ (p : ℕ) (G : SimpleGraph (Fin p)),
    (∀ S : Finset (Fin p), 2 ≤ S.card → (G.induce S).edgeSet.ncard ≤ 2 * S.card - 3) →
    G.IsRamseySizeLinear

/-- Every graph `G` on `Fin p` where every subset `S` of size `≥ 2` spans at most `2 * |S| - 3`
ordered edges admits a constant `C₀ ≥ 1` such that for every isolate-free graph `H` on `Fin n`,
every 2-edge-coloring on `C₀ * |E(H)|` vertices contains `G` in color 1 or `H` in color 2. -/
def H2 : Prop :=
  ∀ (p : ℕ) (G : SimpleGraph (Fin p)),
    (∀ S : Finset (Fin p), 2 ≤ S.card →
      ((S ×ˢ S).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).card ≤ 2 * S.card - 3) →
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card)),
        (∃ f : Fin p → Fin (C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card),
          Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card),
          Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

theorem main : H1 → H2 → type_of% @Erdos566.erdos_566 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos566_erdos_566_R1
