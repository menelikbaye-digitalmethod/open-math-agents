import OMAStatements.S_oeis_a341309
import Mathlib

open OMA.S_oeis_a341309 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a341309.main := by
  intro n hn
  have T (d) : d ≤ t n ↔ d * (d + 1) ≤ 2 * n := by
    have : 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt.2 (by omega)
    rw [t, Nat.le_div_iff_mul_le (by norm_num), show d * 2 ≤ Nat.sqrt (8 * n + 1) - 1 ↔ 2 * d + 1 ≤ Nat.sqrt (8 * n + 1) by omega, Nat.le_sqrt]
    constructor <;> intro <;> nlinarith
  have S (x j : ℕ) : ∑ i ∈ range (2 * j + 1), (x + i) = (2 * j + 1) * (x + j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]; ring
  unfold a parts
  rw [sum_congr rfl fun k hk => show k * ((Icc 1 n).filter (fun x => ∑ i ∈ range k, (x + i) = n)).card = if k ∣ n ∧ k * (k + 1) ≤ 2 * n then k else 0 from ?_, ← sum_filter, filter_filter]
  · refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_range, T]
    constructor
    · rintro ⟨⟨hd, _⟩, hodd, hle⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd), hodd, hd, hle⟩
    · rintro ⟨_, hodd, hd, hle⟩
      exact ⟨⟨hd, by omega⟩, hodd, hle⟩
  obtain ⟨j, rfl⟩ := (mem_filter.1 hk).2
  simp only [S]
  have kp : 0 < 2 * j + 1 := by omega
  split_ifs with hc
  · obtain ⟨⟨q, rfl⟩, hq⟩ := hc
    have : j + 1 ≤ q := by nlinarith
    have : q ≤ (2 * j + 1) * q := Nat.le_mul_of_pos_left q kp
    rw [card_eq_one.2 ⟨q - j, ?_⟩, mul_one]
    ext x
    simp only [mem_filter, mem_Icc, mem_singleton, Nat.mul_left_cancel_iff kp]
    omega
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx e => hc ⟨Dvd.intro _ e, by rw [mem_Icc] at hx; nlinarith⟩), mul_zero]
