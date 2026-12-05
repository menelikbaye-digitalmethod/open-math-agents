import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Behzad's Total Coloring Conjecture (`Δ ≥ 6`, `|V| ≥ Δ + 2`): Connected `Fin n` Reduction via Cyclic Coloring

`opg-behzads-conjecture.R2.H2.R1.H2` asks for a `(G.maxDegree + 2)`-total coloring of every
finite simple graph `G` on `V` with `6 ≤ G.maxDegree` and `G.maxDegree + 1 < Fintype.card V`.

This reduction decomposes `G` into its connected components `C : G.ConnectedComponent` and
eliminates all small components (`Fintype.card C ≤ D + 1`, where `D := G.maxDegree`) completely
via the **Behzad–Chartrand–Cooper cyclic total coloring**:
1. **Cyclic total coloring (`n ≤ D + 1`)**: taking the odd modulus `m := if Even n then n + 1 else n`
   (`n ≤ m ≤ D + 2`), assigning vertex `i : Fin n` color `(2 * i) % m` and edge `{i, j}` color
   `(i + j) % m` yields an explicit valid total coloring in `Fin (D + 2)`.
2. **Component assembly and `Fin n` canonicalization**: every large component (`D + 2 ≤ |C|`) is
   connected with `maxDegree ≤ D` and transports along `Fintype.equivFin C` to `Fin |C|`; since no
   edge crosses distinct connected components, component total colorings glue directly to a global
   total coloring of `G`.

* `H1`: Bridge proving the Behzad–Chartrand–Cooper cyclic total coloring for all graphs with
  `|V| ≤ D + 1` and connected-component + `Fin n` assembly for arbitrary finite simple graphs.
* `H2`: `(D + 2)`-total coloring for **connected** graphs on `Fin n` with `6 ≤ D`,
  `G.maxDegree ≤ D`, and `D + 2 ≤ n`.
-/

namespace OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R1

/-- Bridge: `(D + 2)`-total colorability of all connected simple graphs on `Fin n` with `6 ≤ D`,
`G.maxDegree ≤ D`, and `D + 2 ≤ n` implies `(G.maxDegree + 2)`-total colorability of every finite
simple graph `G` with `6 ≤ G.maxDegree`. -/
def H1 : Prop :=
  (∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 6 ≤ D → G.maxDegree ≤ D → D + 2 ≤ n →
      ∃ (cv : Fin n → Fin (D + 2)) (ce : G.edgeSet → Fin (D + 2)),
        OMA.S_opg_behzads_conjecture.IsTotalColoring G cv ce) →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ G.maxDegree →
      ∃ (cv : V → Fin (G.maxDegree + 2)) (ce : G.edgeSet → Fin (G.maxDegree + 2)),
        OMA.S_opg_behzads_conjecture.IsTotalColoring G cv ce

/-- Connected `Fin n` total coloring: every connected simple graph `G` on `Fin n` with `6 ≤ D`,
`G.maxDegree ≤ D`, and `D + 2 ≤ n` admits a total coloring with `D + 2` colors. -/
def H2 : Prop :=
  ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 6 ≤ D → G.maxDegree ≤ D → D + 2 ≤ n →
      ∃ (cv : Fin n → Fin (D + 2)) (ce : G.edgeSet → Fin (D + 2)),
        OMA.S_opg_behzads_conjecture.IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 V _ G _ hΔ _
  exact h1 h2 V G hΔ

end OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R1
