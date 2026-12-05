import FormalConjectures.ErdosProblems.«567»

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos567_erdos_567_parts_ii_R1

/-- Unpacking `K33 ⊑ C` into disjoint injective triples `a, b : Fin 3 → Fin M` with all 9 cross
edges in `C`, counting edges of `H` via ordered pairs `p.1 < p.2`, and unpacking
`IsRamseySizeLinear` eliminates `K33`, `completeBipartiteGraph`, `graphRamsey`, `IsContained`,
`degree`, `DecidableRel`, `edgeSet.ncard`, `sInf`, and `ℝ`. -/
def H1 : Prop :=
  (∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
        (∃ a b : Fin 3 → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
        (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) →
  IsRamseySizeLinear Erdos567.K33

/-- There exists `C₀ ≥ 1` such that for every isolate-free graph `H` on `Fin n` with `m` ordered
edges, every 2-edge-coloring on `C₀ * m` vertices contains a complete bipartite `K_{3,3}` in
color 1 or a copy of `H` in color 2. -/
def H2 : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
    ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
      (∃ a b : Fin 3 → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

theorem main : H1 → H2 → type_of% @Erdos567.erdos_567.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos567_erdos_567_parts_ii_R1
