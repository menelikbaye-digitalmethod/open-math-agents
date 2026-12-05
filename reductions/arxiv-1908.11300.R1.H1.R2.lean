import OMAReductions.R_arxiv_1908_11300_R1

/-!
# Unions of at least three odd circuits: split off the case of exactly three

Credit: @mht77

The conjecture is due to Hertz and Picouleau (2019, arXiv:1908.11300), who settle the case of at
most one odd circuit and the case where every odd circuit is a triangle. The parent reduction
(by @EmircanEsen) settles all pairs of odd circuits, using a Master Extension lemma (add a
triangle to a labeling with no difference +1) and ping-pong pumping (lengthen the first circuit
by 2).

* `H1`: every union of exactly three odd circuits, each of length at least 3, has a graceful
  difference labeling. To our knowledge this case is not in the published literature; it is a
  corollary-style extension of the pair case, by two more applications of the same two lemmas.
* `H2`: the open remainder, four or more odd circuits.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R2

open OMA.S_arxiv_1908_11300

/-- Every disjoint union of exactly three odd circuits of length at least 3 has a gdl. -/
def H1 : Prop :=
  ∀ ks : List ℕ, ks.length = 3 → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) → HasGDL ks

/-- Every disjoint union of at least four odd circuits of length at least 3 has a gdl. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 4 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) → HasGDL ks

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1.H1 := by
  intro h1 h2 ks hlen hodd
  rcases Nat.lt_or_ge ks.length 4 with h | h
  · exact h1 ks (by omega) hodd
  · exact h2 ks h hodd

end OMA.R_arxiv_1908_11300_R1_H1_R2
