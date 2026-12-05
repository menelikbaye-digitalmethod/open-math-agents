import OMAReductions.R_arxiv_1908_11300_R1_H1_R2_H2_R1

/-!
# Four or more odd circuits: split off one long circuit with any number of triangles

Credit: @mht77

The conjecture is due to Hertz and Picouleau (2019, arXiv:1908.11300). They prove C_3 + C_k type
results (their Lemma 6 covers C_k + C_3 for k ≥ 5) and the case where every odd circuit is a
triangle, and list general unions of odd circuits as open. To our knowledge the family split off
here is not in the literature (no prior proof found).

* `H1`: `C_K + k C_3` has a gdl for `k ≥ 3`, `K` odd and `K ≥ 8k + 9`. The triangles sit at the
  two ends of the label range: with `n = K`, triangle `i` gets the labels `i`, `n + 3k - 1 - 2i`,
  `n + k + 2i`, and the long circuit, labelled so that no difference has size below `2k`, is
  shifted by `k`.
* `H2`: the remaining unions of at least four odd circuits.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R2_H2_R1_H2_R1

open OMA.S_arxiv_1908_11300

/-- A long odd circuit `C_K` together with `k ≥ 3` triangles, `K ≥ 8k + 9`, has a gdl. -/
def H1 : Prop :=
  ∀ ks : List ℕ, (∃ K k : ℕ, ks.Perm (K :: List.replicate k 3) ∧ 3 ≤ k ∧ K % 2 = 1 ∧
    8 * k + 9 ≤ K) → HasGDL ks

/-- The remaining unions of at least four odd circuits. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 4 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    (¬ ∃ K : ℕ, ∃ ls : List ℕ, ks.Perm (K :: ls) ∧ 4 * ((ls.length + 1) / 2) + 13 ≤ K ∧
      ∀ i (hi : i < ls.length), 2 * ((i + 2) / 2) + 1 ≤ ls[i]) →
    (¬ ∃ K k : ℕ, ks.Perm (K :: List.replicate k 3) ∧ 3 ≤ k ∧ K % 2 = 1 ∧ 8 * k + 9 ≤ K) →
    HasGDL ks

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 ks hlen hodd hnb
  by_cases h : ∃ K k : ℕ, ks.Perm (K :: List.replicate k 3) ∧ 3 ≤ k ∧ K % 2 = 1 ∧ 8 * k + 9 ≤ K
  · exact h1 ks h
  · exact h2 ks hlen hodd hnb h

end OMA.R_arxiv_1908_11300_R1_H1_R2_H2_R1_H2_R1
