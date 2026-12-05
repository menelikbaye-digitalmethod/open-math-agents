import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1

/-!
# Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H1

With `d` the base-`p` digit of `m` at position `j - 1`, `m % p ^ j = m % p ^ (j - 1) + p ^ (j - 1) d` (`Nat.mod_pow_succ`), so `p ≤ 2 d` gives `p ^ j ≤ 2 (m % p ^ j)`: every large-digit position is a carry position.
-/

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1
-- Credit: @SulkBash

namespace Erdos396Carry

open Finset

/-- The Kummer term `⌊2n/q⌋ - 2⌊n/q⌋` is the carry indicator `[q ≤ 2 (n % q)]`. -/
lemma carry_term (n q : ℕ) (hq : 0 < q) :
    2 * n / q - 2 * (n / q) = if q ≤ 2 * (n % q) then 1 else 0 := by
  have hdm := Nat.div_add_mod n q
  have hr := Nat.mod_lt n hq
  have h1 : 2 * n / q = 2 * (n % q) / q + 2 * (n / q) := by
    have h2 : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
      calc 2 * n = 2 * (q * (n / q) + n % q) := by rw [hdm]
        _ = 2 * (n % q) + q * (2 * (n / q)) := by ring
    rw [h2, Nat.add_mul_div_left _ _ hq]
  rw [h1, Nat.add_sub_cancel]
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

/-- Sums of Kummer terms count carries. -/
lemma carry_sum (n p : ℕ) (hp : 0 < p) (s : Finset ℕ) :
    ∑ j ∈ s, (2 * n / p ^ j - 2 * (n / p ^ j)) =
      (s.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [card_filter]
  exact sum_congr rfl (fun j _ => carry_term n (p ^ j) (pow_pos hp j))

/-- A base-`p` digit `d` at position `j - 1` with `p ≤ 2 d` forces a carry at position `j`. -/
lemma digit_carry {m p j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (h : p ≤ 2 * ((m / p ^ (j - 1)) % p)) :
    p ^ j ≤ 2 * (m % p ^ j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.mul_le_mul_left (p ^ i) h
  nlinarith [Nat.zero_le (m % p ^ i)]

/-- `p ^ L ∣ n + 1` makes every position `1 ≤ j ≤ L` carry: `n % p ^ j = p ^ j - 1`. -/
lemma carries_of_dvd {p n L j : ℕ} (hp : 2 ≤ p) (hL : p ^ L ∣ n + 1) (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    p ^ j ≤ 2 * (n % p ^ j) := by
  have hq2 : 2 ≤ p ^ j := hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) hj1)
  have hdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hL
  have h0 : (n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hr := Nat.mod_lt n (by omega : 0 < p ^ j)
  by_contra hlt
  push_neg at hlt
  have hr1 : n % p ^ j + 1 < p ^ j := by omega
  have hdm := Nat.div_add_mod n (p ^ j)
  have hm : (n + 1) % p ^ j = n % p ^ j + 1 := by
    rw [show n + 1 = (n % p ^ j + 1) + p ^ j * (n / p ^ j) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr1]
  omega

/-- Positions `j ≤ L` with `p ^ L ∣ n + 1` lie below `log_p (2 n)`. -/
lemma log_bound {p n L j : ℕ} (hp : 2 ≤ p) (hn : 0 < n) (hL : p ^ L ∣ n + 1) (hjL : j ≤ L) :
    j ≤ Nat.log p (2 * n) := by
  apply Nat.le_log_of_pow_le (by omega)
  calc p ^ j ≤ p ^ L := Nat.pow_le_pow_right (by omega) hjL
    _ ≤ n + 1 := Nat.le_of_dvd (by omega) hL
    _ ≤ 2 * n := by omega

end Erdos396Carry

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro m p hp hm
  apply card_le_card
  intro j hj
  obtain ⟨hjs, hd⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hjs, Erdos396Carry.digit_carry hp.pos (mem_Ico.mp hjs).1 hd⟩
