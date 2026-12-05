import OMAStatements.S_oeis_a067589

namespace Proof_S_oeis_a067589

open Finset OMA.S_oeis_a067589

private def summand (m n k : ℕ) : ℕ :=
  k ^ (2 * m + 1) * q k * q (n - k)

private theorem b_eq_sum_range (m n : ℕ) :
    b m n = ∑ k ∈ range (n + 1), summand m n k := by
  change (∑ k ∈ Icc 1 n, summand m n k) = _
  apply Finset.sum_subset
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k hk hnot
    have hk' := Finset.mem_range.mp hk
    have hzero : k = 0 := by
      by_contra hne
      exact hnot (Finset.mem_Icc.mpr (by omega))
    subst k
    simp [summand, pow_succ]

-- Pair each index in the first block with its reflection in the last block.
private theorem sum_reflect_middle (f : ℕ → ℕ) (n h c : ℕ) (hn : n + 1 = h + c + h) :
    (∑ k ∈ range (n + 1), f k) =
      (∑ k ∈ range h, (f k + f (n - k))) + ∑ k ∈ range c, f (h + k) := by
  have hreflect : (∑ k ∈ range h, f (h + c + k)) = ∑ k ∈ range h, f (n - k) := by
    rw [← Finset.sum_range_reflect (fun k => f (h + c + k)) h]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    congr 1
    omega
  rw [hn, Finset.sum_range_add f (h + c) h, Finset.sum_range_add f h c,
    hreflect, Finset.sum_add_distrib, add_right_comm]

-- The pairing in Fried's proof for A067567 applies to any weights of the
-- form q k * q (n - k). See Theorem 8 in https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.pdf
private theorem dvd_paired_sum (m n h : ℕ) (hh : h ≤ n + 1) :
    n ∣ ∑ k ∈ range h, (summand m n k + summand m n (n - k)) := by
  apply Finset.dvd_sum
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hkn : k ≤ n := by omega
  have hpow : n ∣ k ^ (2 * m + 1) + (n - k) ^ (2 * m + 1) := by
    simpa only [Nat.add_sub_of_le hkn] using
      (odd_two_mul_add_one m).nat_add_dvd_pow_add_pow k (n - k)
  have hpair : summand m n k + summand m n (n - k) =
      (k ^ (2 * m + 1) + (n - k) ^ (2 * m + 1)) * q k * q (n - k) := by
    rw [summand, summand, Nat.sub_sub_self hkn]
    ring
  rw [hpair]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _

private theorem isTerm_iff {n : ℕ} (hn : 0 < n) :
    IsTerm n ↔ Odd n ∧ Odd (q n) := by
  -- Each odd partition has as many parts modulo two as its total size.
  have hparts (p : n.Partition) (hp : p ∈ Nat.Partition.odds n) :
      p.parts.card ≡ n [MOD 2] := by
    change p ∈ Finset.univ.filter (fun x : n.Partition => ∀ i ∈ x.parts, ¬ Even i) at hp
    have hall := (Finset.mem_filter.mp hp).2
    have h := Nat.ModEq.multisetSum_map (n := 2) (s := p.parts)
      (f := Function.const ℕ 1) (g := id)
      (fun a ha => (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hall a ha))).symm)
    simpa only [Multiset.map_const, Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_one,
      Multiset.map_id, p.parts_sum] using h
  have htotal : totalOddParts n ≡ q n * n [MOD 2] := by
    simpa only [totalOddParts, Finset.sum_const, Nat.nsmul_eq_mul,
      Nat.Partition.card_odds_eq_card_distincts, q] using Nat.ModEq.sum hparts
  simp only [IsTerm, hn, true_and]
  calc
    Odd (totalOddParts n) ↔ Odd (q n * n) := by
      simp only [Nat.odd_iff]
      rw [show totalOddParts n % 2 = (q n * n) % 2 from htotal]
    _ ↔ Odd n ∧ Odd (q n) := Nat.odd_mul.trans and_comm

theorem odd_input (m n : ℕ) (hn : Odd n) : n ∣ b m n := by
  obtain ⟨t, ht⟩ := odd_iff_exists_bit1.mp hn
  rw [b_eq_sum_range, sum_reflect_middle (summand m n) n (t + 1) 0 (by omega)]
  simpa only [range_zero, sum_empty, add_zero] using
    dvd_paired_sum m n (t + 1) (by omega)

theorem even_input (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    n ∣ b m (2 * n) ∧ (Odd (b m (2 * n) / n) ↔ IsTerm n) := by
  obtain ⟨t, ht⟩ := dvd_paired_sum m (2 * n) n (by omega)
  rw [b_eq_sum_range, sum_reflect_middle (summand m (2 * n)) (2 * n) n 1 (by omega)]
  rw [Finset.sum_range_one, add_zero, ht]
  let center := n ^ (2 * m) * q n * q n
  have hc : summand m (2 * n) n = n * center := by
    unfold summand center
    rw [show 2 * n - n = n by omega, pow_succ]
    ac_rfl
  rw [hc, show 2 * n * t + n * center = n * (2 * t + center) by ring]
  refine ⟨Nat.dvd_mul_right _ _, ?_⟩
  rw [Nat.mul_div_cancel_left _ hn, isTerm_iff hn]
  have hparity : Odd (2 * t + center) ↔ Odd center := by
    simp only [Nat.odd_iff]
    omega
  rw [hparity]
  simp only [center, Nat.odd_mul, Nat.odd_pow_iff (show 2 * m ≠ 0 by omega),
    and_assoc, and_self]

end Proof_S_oeis_a067589

theorem OMA.solution : type_of% @OMA.S_oeis_a067589.main := by
  intro m hm
  exact ⟨Proof_S_oeis_a067589.odd_input m,
    fun n hn => Proof_S_oeis_a067589.even_input m n hm hn⟩
