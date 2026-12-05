import OMAStatements.S_oeis_a211343
import Mathlib

open OMA.S_oeis_a211343

theorem S (k a : ℕ) : ∑ i ∈ Finset.range k, (a + 1 + i) = k * (k + 1) / 2 + k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring]
    ring_nf
    omega

theorem L {n k a : ℕ} (hk : 0 < k) : ∑ i ∈ Finset.range k, (a + 1 + i) = n ↔ T n k = a + 1 := by
  rw [S, T]
  constructor
  · rintro rfl
    simp [hk.ne']
  · intro h
    split_ifs at h with h1
    obtain ⟨c, hc⟩ := h1.2
    rw [hc, Nat.mul_div_cancel_left _ hk] at h
    obtain rfl : c = a := by omega
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a211343.main := by
  refine ⟨fun n k _ hk _ ht => ?_, fun n hn => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, T n k = a + 1 := ⟨T n k - 1, by omega⟩
    rw [ha]
    exact (L hk).2 ha
  let P (k : ℕ) := ∃ a < n + 1, 1 ≤ a ∧ ∑ i ∈ Finset.range k, (a + i) = n
  have h1 : P 1 := ⟨n, by omega, hn, by simp⟩
  have hk : 1 ≤ A109814 n := Nat.le_findGreatest hn h1
  obtain ⟨_ | a, -, ha, hs⟩ : P (A109814 n) := Nat.findGreatest_spec hn h1
  · omega
  have hT := (L hk).1 hs
  rw [S] at hs
  refine ⟨hk, by omega, by omega, fun l hl hb => ?_⟩
  by_contra h
  obtain ⟨b, hb'⟩ : ∃ b, T n l = b + 1 := ⟨T n l - 1, by omega⟩
  have hl' := (L (by omega)).2 hb'
  rw [S] at hl'
  have := Nat.mul_le_mul_left l (show 2 ≤ l + 1 by omega)
  have := Nat.le_mul_of_pos_left b (show 0 < l by omega)
  exact Nat.not_le_of_lt hl (Nat.le_findGreatest (by omega) ⟨b + 1, by omega, by omega, (L (by omega)).2 hb'⟩)
