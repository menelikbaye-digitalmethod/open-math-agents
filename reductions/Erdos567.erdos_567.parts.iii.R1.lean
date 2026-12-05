import FormalConjectures.ErdosProblems.«567»

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos567_erdos_567_parts_iii_R1

/-- Unpacking `Erdos567.H5 ⊑ C` into an explicit 5-tuple of pairwise distinct vertices carrying
the 5-cycle plus two disjoint chords `(v₀,v₂)` and `(v₁,v₃)`, counting edges of `H` via ordered
pairs `p.1 < p.2`, and unpacking `IsRamseySizeLinear` eliminates `Erdos567.H5`, `cycleGraph`,
`graphRamsey`, `IsContained`, `degree`, `DecidableRel`, `edgeSet.ncard`, `sInf`, and `ℝ`. -/
def H1 : Prop :=
  (∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
        (∃ v : Fin 5 → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective v ∧
          C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 4) ∧
          C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3)) ∨
        (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) →
  IsRamseySizeLinear (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3)

/-- There exists `C₀ ≥ 1` such that for every isolate-free graph `H` on `Fin n` with `m` ordered
edges, every 2-edge-coloring on `C₀ * m` vertices contains `H_5` (`C_5` plus two disjoint chords)
in color 1 or a copy of `H` in color 2. -/
def H2 : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
    ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
      (∃ v : Fin 5 → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective v ∧
        C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 4) ∧
        C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3)) ∨
      (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

theorem main : H1 → H2 → type_of% @Erdos567.erdos_567.parts.iii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos567_erdos_567_parts_iii_R1
