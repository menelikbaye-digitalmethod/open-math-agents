import OMAStatements.S_oeis_a088199

/-!
An elementary proof of Adorjan's A088199 observation. If the maximum
nonresidue at p is below the preceding prime q, both p-1 and p-2 must
be squares modulo p. Mathlib's classical supplementary laws then force
p = 1 (mod 8). In fact the argument works for any pair of odd primes q<p.
The 2004 paper lists this as Observation 11; its separate Lemma 3.4
concerns primality of the distance and is not used here.
Credit: @rgoldman73-dev (Codex).
-/

open OMA.S_oeis_a088199

namespace A088199Proof

lemma largest_lt {p : ℕ} (hp : 0 < p) : largestNonresidue p < p := by
  classical
  unfold largestNonresidue
  exact (Finset.sup_lt_iff hp).2 fun a ha => (Finset.mem_filter.1 ha).1 |> Finset.mem_range.1

lemma le_largest {p a : ℕ} (ha : a < p) (hns : ¬ IsSquare (a : ZMod p)) :
    a ≤ largestNonresidue p := by
  classical
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 ha, hns⟩)

lemma residue_class {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hq3 : 3 ≤ q)
    (hqp : q < p) (h : largestNonresidue p ≤ largestNonresidue q) : p % 8 = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hqodd := hq.mod_two_eq_one_iff_ne_two.mpr (show q ≠ 2 by omega)
  have hlt : largestNonresidue p < q := lt_of_le_of_lt h (largest_lt hq.pos)
  have hn1 : IsSquare (-1 : ZMod p) := by
    by_contra hn
    have hc : ((p-1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      simp
    have hb := le_largest (show p-1 < p by omega) (hc ▸ hn)
    omega
  have hmod4 := ZMod.exists_sq_eq_neg_one_iff.mp hn1
  have hn2 : IsSquare (-2 : ZMod p) := by
    by_contra hn
    have hc : ((p-2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]
      simp
    have hb := le_largest (show p-2 < p by omega) (hc ▸ hn)
    omega
  have hmod8 := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hn2
  omega

end A088199Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a088199.main := by
  intro q p hq hp hq3 hqp _ h
  exact A088199Proof.residue_class hq hp hq3 hqp h
