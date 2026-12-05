import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3

-- Credit: @Oceanswave

/-!
# Caccetta–Häggkvist Conjecture (Non-Semicomplete Branch): Oriented `r`-Out-Regular `Fin n` Reduction

`opg-caccetta-haggkvist-conjecture.R3.H2` asks that every simple loopless non-semicomplete digraph
`G` on a finite nonempty type `V` with `r ≥ 1` and minimum outdegree `≥ r` contains a directed
cycle of length `k ≤ ⌈|V| / r⌉₊`.

This reduction performs four classical structural normalizations of Caccetta–Häggkvist (1978):
1. **Discharge `r = 1`**: following any deterministic out-neighbor walk `f^[t] v₀` and applying
   pigeonhole on `|V| + 1` steps extracts a minimal-period injective directed cycle of length
   `2 ≤ k ≤ |V| = ⌈|V| / 1⌉₊`.
2. **Discharge digons (2-cycles)**: any mutual pair `G.Adj u v ∧ G.Adj v u` gives a directed
   2-cycle, and looplessness forces `r ≤ |V| - 1 < |V|`, hence `2 ≤ ⌈|V| / r⌉₊`. Thus `G` may be
   assumed **oriented** (`G.Adj u v → ¬ G.Adj v u`).
3. **Arc-counting lower bound `2 * r + 2 ≤ |V|`**: in an oriented non-semicomplete digraph with
   minimum outdegree `r`, doubling the arc count yields `2 * |V| * r + 2 ≤ |V| * (|V| - 1)`,
   forcing `2 * r + 2 ≤ |V|`.
4. **`r`-out-regular thinning and `Fin n` transport**: trimming each vertex's out-neighborhood to
   exact cardinality `r` preserves looplessness, orientation, non-semicompleteness, and cycles, and
   `Fintype.equivFin V` transports the digraph to `Fin n`.

* `H1`: Bridge proving all four normalizations (`r = 1` pigeonhole, digon discharge, `2r + 2 ≤ n`
  arc counting, and `r`-out-regular thinning + `Fin n` canonicalization).
* `H2`: Caccetta–Häggkvist for oriented, loopless, `r`-out-regular, non-semicomplete digraphs on
  `Fin n` with `2 ≤ r` and `2 * r + 2 ≤ n`.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1

/-- Bridge: Caccetta–Häggkvist for oriented, loopless, `r`-out-regular, non-semicomplete digraphs
on `Fin n` with `2 ≤ r` and `2 * r + 2 ≤ n` implies `R3.H2` for all finite nonempty types `V`,
`r ≥ 1`, and minimum outdegree `≥ r`. -/
def H1 : Prop :=
  (∀ (n r : ℕ) (G : Digraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ r → 2 * r + 2 ≤ n →
    (∀ v : Fin n, ¬ G.Adj v v) →
    (∀ u v : Fin n, G.Adj u v → ¬ G.Adj v u) →
    (∀ v : Fin n, OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G v = r) →
    (∃ u v : Fin n, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    ∃ k : ℕ, k ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ ∧
      OMA.S_opg_caccetta_haggkvist_conjecture.HasDirectedCycleOfLength G k) →
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    1 ≤ r → (∀ v : V, ¬ G.Adj v v) →
    (∀ v : V, r ≤ OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G v) →
    ¬ (∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u) →
    ∃ k : ℕ, k ≤ ⌈(Fintype.card V : ℚ) / (r : ℚ)⌉₊ ∧
      OMA.S_opg_caccetta_haggkvist_conjecture.HasDirectedCycleOfLength G k

/-- Oriented `r`-out-regular `Fin n` Caccetta–Häggkvist target: every oriented, loopless,
`r`-out-regular, non-semicomplete digraph on `Fin n` with `2 ≤ r` and `2 * r + 2 ≤ n` has a
directed cycle of length `k ≤ ⌈n / r⌉₊`. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (G : Digraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ r → 2 * r + 2 ≤ n →
    (∀ v : Fin n, ¬ G.Adj v v) →
    (∀ u v : Fin n, G.Adj u v → ¬ G.Adj v u) →
    (∀ v : Fin n, OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G v = r) →
    (∃ u v : Fin n, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    ∃ k : ℕ, k ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ ∧
      OMA.S_opg_caccetta_haggkvist_conjecture.HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R3.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1
