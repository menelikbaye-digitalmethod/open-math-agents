import OMAReductions.R_arxiv_1908_11300_R1

/-!
# A 4-circuit with odd circuits: split off the case of exactly two odd circuits

Credit: @mht77

The conjecture is due to Hertz and Picouleau (2019, arXiv:1908.11300). For the 4-circuit with
odd circuits they prove that C_4 + C_{2k+1} has a gdl for every k ≥ 1 (their Lemma 5) and that
C_4 + n C_3 has a gdl for every n ≥ 1 (their Lemma 8); the case with at least two odd circuits,
one of length at least 5, is left open. The parent reduction arxiv-1908.11300.R1 (by
@EmircanEsen) reduces its H2 to the 4-circuit together with at least two odd circuits.

* `H1`: C_4 + C_a + C_b has a graceful difference labeling for all odd a, b ≥ 3. Apart from
  a = b = 3 (Lemma 8 of the paper) this case is, to our knowledge, not in the literature.
* `H2`: the remainder, the 4-circuit together with at least three odd circuits.
-/

namespace OMA.R_arxiv_1908_11300_R1_H2_R1

open OMA.S_arxiv_1908_11300

/-- The 4-circuit together with two odd circuits of lengths at least 3 has a gdl. -/
def H1 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a % 2 = 1 → 3 ≤ b → b % 2 = 1 → HasGDL [4, a, b]

/-- The 4-circuit together with at least three odd circuits of lengths at least 3 has a gdl. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) → HasGDL (4 :: ks)

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1.H2 := by
  intro h1 h2 ks hlen hodd
  rcases Nat.lt_or_ge ks.length 3 with h | h
  · have h2len : ks.length = 2 := by omega
    match ks, h2len with
    | [a, b], _ =>
      have ha := hodd a (by simp)
      have hb := hodd b (by simp)
      exact h1 a b ha.1 ha.2 hb.1 hb.2
  · exact h2 ks h hodd

end OMA.R_arxiv_1908_11300_R1_H2_R1
