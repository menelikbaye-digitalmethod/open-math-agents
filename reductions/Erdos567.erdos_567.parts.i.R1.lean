import FormalConjectures.ErdosProblems.«567»

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos567_erdos_567_parts_i_R1

/-- Unpacking `Erdos567.Q3 ⊑ C` into an explicit injective 8-tuple `v : Bool → Bool → Bool → Fin M`
whose single-bit flips are adjacent in `C`, counting edges of `H` via ordered pairs `p.1 < p.2`,
and unpacking `IsRamseySizeLinear` eliminates `Erdos567.Q3`, `hypercube`, `graphRamsey`,
`IsContained`, `degree`, `DecidableRel`, `edgeSet.ncard`, `sInf`, and `ℝ`. -/
def H1 : Prop :=
  (∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
        (∃ v : Bool → Bool → Bool → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective (fun t : Bool × Bool × Bool => v t.1 t.2.1 t.2.2) ∧
          ∀ a b c : Bool,
            C.Adj (v a b c) (v (!a) b c) ∧
            C.Adj (v a b c) (v a (!b) c) ∧
            C.Adj (v a b c) (v a b (!c))) ∨
        (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) →
  IsRamseySizeLinear Erdos567.Q3

/-- There exists `C₀ ≥ 1` such that for every isolate-free graph `H` on `Fin n` with `m` ordered
edges, every 2-edge-coloring on `C₀ * m` vertices contains the 3-cube `Q_3` in color 1 or a copy
of `H` in color 2. -/
def H2 : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
    ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
      (∃ v : Bool → Bool → Bool → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective (fun t : Bool × Bool × Bool => v t.1 t.2.1 t.2.2) ∧
        ∀ a b c : Bool,
          C.Adj (v a b c) (v (!a) b c) ∧
          C.Adj (v a b c) (v a (!b) c) ∧
          C.Adj (v a b c) (v a b (!c))) ∨
      (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

theorem main : H1 → H2 → type_of% @Erdos567.erdos_567.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos567_erdos_567_parts_i_R1
