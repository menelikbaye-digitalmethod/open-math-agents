import OMAStatements.S_oeis_a090634
import Mathlib

open OMA.S_oeis_a090634 Finset

def g : ℕ → ℕ → ℚ
  | 0, j => 1 / ((j : ℚ) + 1)
  | m + 1, j => (g m j + g m (j + 1)) / 2

theorem iter (m L : ℕ) : (avg^[m]) ((List.range (L + m)).map (g 0)) = (List.range L).map (g m) := by
  induction m generalizing L with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← add_assoc, add_right_comm, ih]
    apply List.ext_getElem <;> simp [avg, List.getElem_zipWith, g]

theorem gc (m : ℕ) : ∀ j : ℕ, g m j = (∑ i ∈ range (m + 1), (m.choose i : ℚ) / (j + i + 1)) / 2 ^ m := by
  induction m with
  | zero => simp [g]
  | succ m ih =>
    intro j
    rw [g, ih, ih, sum_range_succ' _ (m + 1)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_div, sum_add_distrib]
    rw [sum_range_succ' (fun i => (m.choose i : ℚ) / _) m, sum_range_succ (fun i => (m.choose (i + 1) : ℚ) / _) m]
    simp [Nat.choose_succ_self, pow_succ]
    ring_nf

theorem OMA.solution : type_of% @OMA.S_oeis_a090634.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs := Nat.sum_range_choose (m + 1)
  rw [sum_range_succ'] at hs
  rw [a, F, add_tsub_cancel_right, start, show (List.range (m + 1)).map _ = (List.range (1 + m)).map (g 0) by simp [add_comm, g], iter m 1, List.range_one, List.map_cons, List.map_nil, List.headD_cons, gc,
    sum_congr rfl fun i _ => show (m.choose i : ℚ) / ((0:ℕ) + i + 1) = ((m + 1).choose (i + 1) : ℚ) / (m + 1) by
      rw [div_eq_div_iff (by positivity) (by positivity), Nat.cast_zero, zero_add]; exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq m i)]
  rw [← sum_div]
  simp at hs
  rw [← Nat.cast_sum, show ((∑ k ∈ range (m + 1), (m + 1).choose (k + 1) : ℕ) : ℚ) = 2 ^ (m + 1) - 1 by rw [eq_sub_iff_add_eq]; exact_mod_cast hs]
  congr 1
  push_cast
  field_simp
  ring
