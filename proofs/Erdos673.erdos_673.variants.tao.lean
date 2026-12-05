import FormalConjectures.ErdosProblems.«673»

/-!
Put `c = Nat.count (· ∣ n)`, so that `n` has `c n + 1` divisors (`e`) and `G n` is a sum over `range (c n)`.
* `H`: consecutive divisors increase, by `Nat.nth_lt_nth'`; no explicit finite set of divisors is needed, since
  `Nat.count_lt_card` at `n` bounds the index. This gives both the upper bound (every ratio is at most `1`)
  and the positivity of the denominators.
* `F`: for `a ∣ n / m`, both `a < m * a` divide `n` and the index `c a` is in range.
Distinct `a` have distinct `c a`, so the `τ (n / m)` ratios at these indices form a sub-sum of `G n`. The divisor
after `a` is at most `m * a` (`Nat.le_nth_of_lt_nth_succ`), so each of these ratios is at least `1 / m`.

Reused from the previous proof on main: the overall plan (ranking divisors by `Nat.count`, mapping `a ∣ n / m` to
the ratio at its rank, bounding the successor of `a` by `m * a`, and bounding all ratios by `1` above).
The finite-set bookkeeping and the comparison of ranks of `a` and `m * a` are gone.
-/

open Finset Nat Erdos673

theorem OMA.solution : type_of% @Erdos673.erdos_673.variants.tao := by
  intro n m hn hm d
  have e := count_succ (· ∣ n) n
  rw [count_eq_card_filter_range, filter_dvd_eq_divisors hn.ne', if_pos dvd_rfl] at e
  let c := count (· ∣ n)
  have H i (h : i + 1 ≤ c n) := nth_lt_nth' i.lt_add_one fun f => h.trans_lt (count_lt_card f dvd_rfl)
  have F a (h : a ∈ (n / m).divisors) : a ∣ n ∧ a < m * a ∧ m * a ∣ n ∧ c a < c n := by
    have x := lt_mul_left (pos_of_mem_divisors h) hm
    have y := mul_dvd_of_dvd_div d (dvd_of_mem_divisors h)
    have z := dvd_of_mul_left_dvd y
    exact ⟨z, x, y, count_strict_mono z (x.trans_le (le_of_dvd hn y))⟩
  rw [G, ← sum_range fun i => (nth (· ∣ n) i / nth (· ∣ n) (i + 1) : ℝ), e, div_eq_mul_inv, ← nsmul_eq_mul]
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.2 fun a h => mem_range.2 (F a h).2.2.2) fun _ _ _ => by positivity)
    rw [sum_image fun a h b w => count_injective (F a h).1 (F b w).1]
    refine card_nsmul_le_sum _ _ _ fun a h => ?_
    obtain ⟨z, x, y, w⟩ := F a h
    have q := nth_count (p := (· ∣ n)) z
    rw [le_div_iff₀ (mod_cast pos_of_gt (H _ w)), inv_mul_le_iff₀ (mod_cast pos_of_gt hm),
      q]
    norm_cast
    exact not_lt.1 fun u => x.not_ge ((le_nth_of_lt_nth_succ u y).trans_eq q)
  · exact (sum_le_card_nsmul _ _ 1 fun i h =>
      div_le_one_of_le₀ (mod_cast (H i (mem_range.1 h)).le) (by positivity)).trans (by simp)
