import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1
import Mathlib

/-!
# Step `H1` of the reduction `Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R1.H2.R2.H2.R1`

If `p ^ L ∣ n + 1`, then the lowest `L` base-`p` digits of `n` are all `p - 1`:
writing `n + 1 = p ^ j * (t + 1)` for `1 ≤ j ≤ L` gives `n % p ^ j = p ^ j - 1`,
so position `j` is a carry when adding `n + n`, i.e. `p ^ j ≤ 2 * (n % p ^ j)`.
Hence the `L` positions `1 ≤ j ≤ L` all lie in the carry set, and `L` is at most
its cardinality.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro p n L hp hn hdiv
  have hsub : Finset.Ico 1 (L + 1) ⊆
      (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := Finset.mem_Ico.mp hj
    have hjLe : j ≤ L := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, ?_⟩, ?_⟩
    · have hp2 : 2 ≤ p := hp.two_le
      have hpow : L < 2 ^ L := Nat.lt_two_pow_self
      have htwo : L + 1 ≤ 2 ^ L := by omega
      have hpL : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp2 L
      have hn1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdiv
      omega
    · have hjdvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjLe).trans hdiv
      have hpj : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
      obtain ⟨t, ht⟩ := hjdvd
      have htpos : 0 < t := by
        have hmul : 0 < p ^ j * t := by omega
        exact Nat.pos_of_mul_pos_left hmul
      have ht_eq : t = (t - 1) + 1 := by omega
      rw [ht_eq, Nat.mul_add, Nat.mul_one] at ht
      have hn_eq : n = (p ^ j - 1) + p ^ j * (t - 1) := by omega
      have hmod : n % p ^ j = p ^ j - 1 := by
        rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
  have hcard : (Finset.Ico 1 (L + 1)).card = L := by simp
  simpa [hcard] using Finset.card_le_card hsub
