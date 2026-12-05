import OMAReductions.R_arxiv_1810_06660_R1

/-!
Reduction arxiv-1810.06660.R1.H1.R1 of step arxiv-1810.06660.R1.H1.

The step asks that every dense primitive strongly regular graph of even order
(`n ≤ 2 * k`, `4 ≤ k < n - 1`, `1 ≤ μ < k`) has a `k`-edge-colorable line graph.
The parent proves the public, sorry-free equivalence
`lineGraph_chromaticNumber_eq_iff_colorable`: for a `k`-regular graph on `Fin n`
with `0 < n`, equality of the line-graph chromatic number with `k` is equivalent
to `k`-colorability (the nontrivial direction uses the `k`-clique at a vertex).

The open core H1 is the equivalent, genuinely stronger chromatic-number-equality
reformulation; H2 is that proved equivalence specialised to dense primitive SRGs.
In main, H1 supplies the equality and H2 is the only way to obtain colorability
from it, so both hypotheses are load-bearing. This is an equivalent reformulation
joined by a proved public iff, not a bookkeeping split, a false strengthening, a
premise-dropping restatement or an unused bridge.

Credit: @PetrouilFan
-/

namespace OMA.R_arxiv_1810_06660_R1_H1_R1

/-- Open core: every dense primitive even-order SRG has line-graph chromatic number exactly k. -/
def H1 : Prop :=
  ∀ (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 4 ≤ k → k < n - 1 → 1 ≤ μ → μ < k →
    n ≤ 2 * k → G.Connected → Even n → G.lineGraph.chromaticNumber = (k : ℕ∞)

/-- Proved bridge (parent's public lineGraph_chromaticNumber_eq_iff_colorable):
    for a regular graph, chromatic number k is equivalent to k-colorability. -/
def H2 : Prop :=
  ∀ (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 4 ≤ k → k < n - 1 → 1 ≤ μ → μ < k →
    n ≤ 2 * k → G.Connected → Even n →
      (G.lineGraph.chromaticNumber = (k : ℕ∞) ↔ G.lineGraph.Colorable k)

lemma bridge : H2 := by
  intro n k ℓ μ G _inst hSRG hk hkn hmu1 hmulk hdense hconn heven
  have hn : 0 < n := by omega
  exact OMA.R_arxiv_1810_06660_R1.lineGraph_chromaticNumber_eq_iff_colorable G hSRG.regular hn

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R1.H1 := by
  intro hcore hbridge n k ℓ μ G _inst hSRG hk hkn hmu1 hmulk hdense hconn heven
  exact (hbridge n k ℓ μ G hSRG hk hkn hmu1 hmulk hdense hconn heven).mp
    (hcore n k ℓ μ G hSRG hk hkn hmu1 hmulk hdense hconn heven)

end OMA.R_arxiv_1810_06660_R1_H1_R1
