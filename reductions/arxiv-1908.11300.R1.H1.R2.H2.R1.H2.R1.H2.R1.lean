import OMAReductions.R_arxiv_1908_11300_R1_H1_R2_H2_R1_H2_R1

/-!
# Four or more odd circuits: one long circuit, any number of triangles, a few longer circuits

Credit: @mht77

The conjecture is due to Hertz and Picouleau (2019, arXiv:1908.11300). They settle the case of
at most one odd circuit and the case where every odd circuit is a triangle. Our earlier steps
settle unions of three odd circuits, a magnitude-budget family (at most two triangles), and one
long circuit with any number of triangles and nothing else. To our knowledge the family split off
here is not in the literature (no prior proof found). It overlaps the budget family when
`k ≤ 2`; it is new when `k ≥ 3` (and in some cases with `k ≤ 2`, such as `2 C_3 + 3 C_5 + C_K`).

* `H1`: `C_K + k C_3 + C_{l_0} + ... + C_{l_{s-1}}` has a gdl when `k ≥ 1`, `s ≥ 1`, all lengths
  are odd, `l_i ≥ 3, 5, 5, 7, 9, 9, 11, 13, 13, ...` (that is `l_i ≥ 4 ⌊i/3⌋ + 3` for `i ≡ 0` and
  `l_i ≥ 4 ⌊i/3⌋ + 5` otherwise, mod 3), `K ≥ 8k + 9` and `K ≥ 4s + 13`. This covers, for
  example, `3 C_3 + C_5 + C_K` and `2 C_3 + 3 C_5 + C_K` for long `K`.
* `H2`: the remaining unions of at least four odd circuits.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R2_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_1908_11300

/-- A long odd circuit `C_K` with `k ≥ 1` triangles and `s ≥ 1` further odd circuits
`C_{l_0}, …, C_{l_{s-1}}` with `l_i ≥ 4 ⌊i/3⌋ + 3 + 2 ⌊(i mod 3 + 1)/2⌋`, `K ≥ 8k + 9` and
`K ≥ 4s + 13`, has a gdl. -/
def H1 : Prop :=
  ∀ ks : List ℕ, (∃ K k : ℕ, ∃ ls : List ℕ, ks.Perm (K :: List.replicate k 3 ++ ls) ∧ 1 ≤ k ∧
    1 ≤ ls.length ∧ K % 2 = 1 ∧ 8 * k + 9 ≤ K ∧ 4 * ls.length + 13 ≤ K ∧
    ∀ i (hi : i < ls.length), ls[i] % 2 = 1 ∧ 4 * (i / 3) + 3 + 2 * ((i % 3 + 1) / 2) ≤ ls[i]) →
    HasGDL ks

/-- The remaining unions of at least four odd circuits. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 4 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    (¬ ∃ K : ℕ, ∃ ls : List ℕ, ks.Perm (K :: ls) ∧ 4 * ((ls.length + 1) / 2) + 13 ≤ K ∧
      ∀ i (hi : i < ls.length), 2 * ((i + 2) / 2) + 1 ≤ ls[i]) →
    (¬ ∃ K k : ℕ, ks.Perm (K :: List.replicate k 3) ∧ 3 ≤ k ∧ K % 2 = 1 ∧ 8 * k + 9 ≤ K) →
    (¬ ∃ K k : ℕ, ∃ ls : List ℕ, ks.Perm (K :: List.replicate k 3 ++ ls) ∧ 1 ≤ k ∧
      1 ≤ ls.length ∧ K % 2 = 1 ∧ 8 * k + 9 ≤ K ∧ 4 * ls.length + 13 ≤ K ∧
      ∀ i (hi : i < ls.length), ls[i] % 2 = 1 ∧ 4 * (i / 3) + 3 + 2 * ((i % 3 + 1) / 2) ≤ ls[i]) →
    HasGDL ks

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 ks hlen hodd hnb hnt
  by_cases h : ∃ K k : ℕ, ∃ ls : List ℕ, ks.Perm (K :: List.replicate k 3 ++ ls) ∧ 1 ≤ k ∧
      1 ≤ ls.length ∧ K % 2 = 1 ∧ 8 * k + 9 ≤ K ∧ 4 * ls.length + 13 ≤ K ∧
      ∀ i (hi : i < ls.length), ls[i] % 2 = 1 ∧ 4 * (i / 3) + 3 + 2 * ((i % 3 + 1) / 2) ≤ ls[i]
  · exact h1 ks h
  · exact h2 ks hlen hodd hnb hnt h

end OMA.R_arxiv_1908_11300_R1_H1_R2_H2_R1_H2_R1_H2_R1
