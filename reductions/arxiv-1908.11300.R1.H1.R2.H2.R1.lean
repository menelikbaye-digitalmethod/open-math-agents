import OMAReductions.R_arxiv_1908_11300_R1_H1_R2

/-!
# Four or more odd circuits: split off a magnitude-budget family

Credit: @mht77

The conjecture is due to Hertz and Picouleau (2019, arXiv:1908.11300), who settle the case of at
most one odd circuit and the case where every odd circuit is a triangle. The reduction
arxiv-1908.11300.R1 (by @EmircanEsen) settles all pairs of odd circuits with a Master Extension
lemma (add a triangle to a labeling with no difference +1) and ping-pong pumping (lengthen the
first circuit by 2).

* `H1`: a magnitude-budget family. Let the circuits be `C_K` and `C_{l_0}, …, C_{l_{r-1}}`, all
  odd. If `l_i ≥ 3, 3, 5, 5, 7, 7, …` (that is `l_i ≥ 2 ⌊(i+2)/2⌋ + 1`) and
  `K ≥ 4 ⌈r/2⌉ + 13`, the union has a graceful difference labeling. The idea: a circuit
  `C_{2j+1}` can be added at the two ends of the label range whenever no arc has difference +j,
  at the cost of one new small difference +j; reversing all labels swaps the signs, so each
  magnitude j serves two circuits, and a long base circuit with no difference of size at most
  `⌈r/2⌉` provides the budget. To our knowledge this is not in the published literature.
* `H2`: the open remainder of the case of four or more odd circuits.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R2_H2_R1

open OMA.S_arxiv_1908_11300

/-- Unions of odd circuits `C_K + C_{l_0} + … + C_{l_{r-1}}` with `l_i ≥ 2 ⌊(i+2)/2⌋ + 1` and
`K ≥ 4 ⌈r/2⌉ + 13` have a gdl. -/
def H1 : Prop :=
  ∀ ks : List ℕ, 4 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    (∃ K : ℕ, ∃ ls : List ℕ, ks.Perm (K :: ls) ∧ 4 * ((ls.length + 1) / 2) + 13 ≤ K ∧
      ∀ i (hi : i < ls.length), 2 * ((i + 2) / 2) + 1 ≤ ls[i]) →
    HasGDL ks

/-- The remaining unions of at least four odd circuits. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 4 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    (¬ ∃ K : ℕ, ∃ ls : List ℕ, ks.Perm (K :: ls) ∧ 4 * ((ls.length + 1) / 2) + 13 ≤ K ∧
      ∀ i (hi : i < ls.length), 2 * ((i + 2) / 2) + 1 ≤ ls[i]) →
    HasGDL ks

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R2.H2 := by
  intro h1 h2 ks hlen hodd
  by_cases h : ∃ K : ℕ, ∃ ls : List ℕ, ks.Perm (K :: ls) ∧ 4 * ((ls.length + 1) / 2) + 13 ≤ K ∧
      ∀ i (hi : i < ls.length), 2 * ((i + 2) / 2) + 1 ≤ ls[i]
  · exact h1 ks hlen hodd h
  · exact h2 ks hlen hodd h

end OMA.R_arxiv_1908_11300_R1_H1_R2_H2_R1
