import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1

-- Reduction GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R1.H2.R1 of step GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R1.H2
-- Credit: @Oceanswave

/-!
# Gyárfás BFS-Layering & Radius-2 Ball Reduction (`GyarfasSumnerConjecture`)

Reduces `OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1.H2` (uniform coloring
control of connected `T`-free hosts `G` whose radius-2 connected induced subgraphs are
`d`-colorable) to coloring individual BFS distance spheres `L_k(v₀) = {v | G.dist v₀ v = k}` for
`k ≥ 3` and `d ≥ 2`:

* `H1`: **Gyárfás BFS-Layering & Small-`d` Elimination** —
  1. For `d ≤ 1`, any connected host `G` whose radius-2 connected induced subgraphs are
     `d`-colorable is already `d`-colorable (impossible for `d = 0`, edgeless for `d = 1`).
  2. For any connected host `G`, root `v₀ : V`, and `c ≥ d`, the closed radius-2 ball
     `B₂(v₀) = {v | G.dist v₀ v ≤ 2}` is a connected induced subgraph of internal radius at most `2`
     (hence `d`-colorable, covering BFS layers `k = 0, 1, 2`). Combined with `c`-colorability of
     every sphere `L_k(v₀)` for `k ≥ 3`, partitioning layers by distance parity (`even` vs `odd`,
     using `Adj.diff_dist_adj`) produces a proper `(2 * c)`-coloring of `G`.
* `H2`: **BFS Distance-Sphere Core (`d ≥ 2`, `k ≥ 3`)** — for every non-radius-2, non-path tree
  `T` and every `d ≥ 2`, there exists `c ≥ d` such that in every connected `T`-free host `G` with
  `d`-colorable radius-2 connected induced subgraphs, every BFS sphere `G.induce {v | G.dist v₀ v = k}`
  at depth `k ≥ 3` is `c`-colorable.
-/

namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H2_R1

open SimpleGraph

/-- Gyárfás BFS-layering and small-`d` elimination: discharges `d ≤ 1` directly and packs
`c`-colorings of the radius-2 ball and BFS spheres `k ≥ 3` into a `(2 * c)`-coloring of `G`. -/
def H1 : Prop :=
  (∀ d : ℕ, d ≤ 1 → ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    G.Connected →
    (∀ {U : Type} [Fintype U] (B : SimpleGraph U), B.IsIndContained G →
      B.Connected → (∃ c : U, ∀ w : U, B.dist c w ≤ 2) → B.Colorable d) →
    G.Colorable d) ∧
  (∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d c : ℕ),
    G.Connected → d ≤ c →
    (∀ {U : Type} [Fintype U] (B : SimpleGraph U), B.IsIndContained G →
      B.Connected → (∃ r : U, ∀ w : U, B.dist r w ≤ 2) → B.Colorable d) →
    ∀ v₀ : V,
    (∀ k : ℕ, 3 ≤ k → (G.induce {v : V | G.dist v₀ v = k}).Colorable c) →
    G.Colorable (2 * c))

/-- BFS distance-sphere coloring core for `d ≥ 2` and depths `k ≥ 3`. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : W, ∀ w : W, T.dist c w ≤ 2) → (∃ w : W, 3 ≤ T.degree w) →
    ∀ d : ℕ, 2 ≤ d → ∃ c : ℕ, d ≤ c ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → ¬ T.IsIndContained G →
      (∀ {U : Type} [Fintype U] (B : SimpleGraph U), B.IsIndContained G →
        B.Connected → (∃ r : U, ∀ w : U, B.dist r w ≤ 2) → B.Colorable d) →
      ∀ v₀ : V, ∀ k : ℕ, 3 ≤ k → (G.induce {v : V | G.dist v₀ v = k}).Colorable c

theorem main : H1 → H2 →
    OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 W _ _ T _ htree hrad hdeg d
  obtain ⟨hsmall, hlayer⟩ := h1
  by_cases hd : d ≤ 1
  · exact ⟨d, fun G hconn _ hball => hsmall d hd G hconn hball⟩
  · obtain ⟨c, hdc, hc⟩ := h2 T htree hrad hdeg d (by omega)
    refine ⟨2 * c, fun G hconn hfree hball => ?_⟩
    obtain ⟨v₀⟩ := hconn.nonempty
    exact hlayer G d c hconn hdc hball v₀ (hc G hconn hfree hball v₀)

end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H2_R1
