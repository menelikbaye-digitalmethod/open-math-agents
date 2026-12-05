import OMAStatements.S_oeis_a390468
import Mathlib

-- Problem: OEIS A390468, Pol's conjectures a(2^k) = 4^k and a(2^k) = 1 + A323650(2^k).
-- Upstream: formal-conjectures statements/oeis-a390468.lean:0 (declaration OMA.S_oeis_a390468.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! With `wt` the binary weight, `wt (2j) = wt j` and `wt (2j+1) = wt j + 1`, so
`∑_{m < 2^k} 3^wt(m) = 4^k`. Since `3 L(m) = 4·3^wt(m)` for `m ≥ 1` and `L 0 = 1`,
`3·A147562(2^k) + 1 = 4^(k+1)`. The toothpick recurrence at `n = 2^k` gives
`3·A139250(2^k) = 2·4^k + 1`. Averaging, `a(2^k) = 4^k`. Finally
`A323650(2N) = ∑_{j<N} (L j + 2 L j) = 3·A147562(N)`, so `1 + A323650(2^k) = 4^k`. -/

namespace A390468Aux

open OMA.S_oeis_a390468

def wt (m : ℕ) : ℕ := (Nat.digits 2 m).sum

theorem wt_odd (j : ℕ) : wt (2 * j + 1) = wt j + 1 := by
  unfold wt
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * j + 1)]
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2, List.sum_cons]
  ring

theorem wt_even (j : ℕ) : wt (2 * j) = wt j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · unfold wt
    rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * j)]
    have h1 : (2 * j) % 2 = 0 := by omega
    have h2 : (2 * j) / 2 = j := by omega
    rw [h1, h2, List.sum_cons, zero_add]

theorem wt_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ wt m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [wt_even]; exact ih j (by omega) (by omega)
    · rw [wt_odd]; omega

theorem sum_two_mul (f : ℕ → ℕ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), f m = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

theorem pow_wt_sum (k : ℕ) : ∑ m ∈ Finset.range (2 ^ k), 3 ^ wt m = 4 ^ k := by
  induction k with
  | zero => simp [wt]
  | succ k ih =>
    rw [pow_succ, mul_comm (2 ^ k) 2, sum_two_mul]
    have h : ∀ j, 3 ^ wt (2 * j) + 3 ^ wt (2 * j + 1) = 4 * 3 ^ wt j := by
      intro j
      rw [wt_even, wt_odd, pow_succ]
      ring
    rw [Finset.sum_congr rfl (fun j _ => h j), ← Finset.mul_sum, ih, pow_succ]
    ring

theorem uw_sum (n : ℕ) : uw n = ∑ m ∈ Finset.range n, L m := by
  induction n with
  | zero => simp [uw]
  | succ n ih => rw [uw, ih, Finset.sum_range_succ]

theorem fg_sum (n : ℕ) : fg n = ∑ m ∈ Finset.range n, (m % 2 + 1) * L (m / 2) := by
  induction n with
  | zero => simp [fg]
  | succ n ih => rw [fg, ih, Finset.sum_range_succ]

theorem three_L (m : ℕ) (hm : 1 ≤ m) : 3 * L m = 4 * 3 ^ wt m := by
  unfold L
  rw [if_neg (by omega)]
  have h := wt_pos m hm
  obtain ⟨w, hw⟩ : ∃ w, wt m = w + 1 := ⟨wt m - 1, by omega⟩
  show 3 * (4 * 3 ^ (wt m - 1)) = 4 * 3 ^ wt m
  rw [hw, Nat.add_sub_cancel, pow_succ]
  ring

theorem uw_closed (N : ℕ) (hN : 1 ≤ N) :
    3 * uw N + 1 = 4 * ∑ m ∈ Finset.range N, 3 ^ wt m := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN'
    · simp [uw, L, wt]
    · rw [uw, Finset.sum_range_succ, mul_add, mul_add, ← three_L N hN']
      have := ih hN'
      omega

theorem dvd3 (j : ℕ) : 3 ∣ 2 * 4 ^ j + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨4 * c - 1, ?_⟩
    rw [pow_succ]
    omega

theorem tp_pow (k : ℕ) : 3 * tp (2 ^ k) = 2 * 4 ^ k + 1 := by
  have h0 : tp 0 = 0 := by rw [tp, if_pos (Nat.zero_le 1)]
  have h1 : tp 1 = 1 := by rw [tp, if_pos (le_refl 1)]
  rcases k with _ | k
  · rw [pow_zero, h1, pow_zero]
    norm_num
  · have hlog : Nat.log 2 (2 ^ (k + 1)) = k + 1 := Nat.log_pow (by norm_num) _
    have hgt : ¬ (2 ^ (k + 1) ≤ 1) := by
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [tp, if_neg hgt, hlog, Nat.sub_self, zero_add, h0, h1]
    have e : 2 ^ (2 * (k + 1) + 1) = 2 * 4 ^ (k + 1) := by
      rw [pow_succ, pow_mul]
      ring
    rw [e]
    have := Nat.mul_div_cancel' (dvd3 (k + 1))
    omega

theorem solve : (∀ k : ℕ, a (2 ^ k) = 4 ^ k) ∧
    (∀ k : ℕ, 1 ≤ k → a (2 ^ k) = 1 + (fg (2 ^ k) : ℚ)) := by
  have huw : ∀ k, 3 * uw (2 ^ k) + 1 = 4 ^ (k + 1) := by
    intro k
    rw [uw_closed _ Nat.one_le_two_pow, pow_wt_sum, pow_succ]
    ring
  have ha : ∀ k, a (2 ^ k) = 4 ^ k := by
    intro k
    have h1' : (3 : ℚ) * uw (2 ^ k) + 1 = 4 ^ (k + 1) := by exact_mod_cast huw k
    have h2' : (3 : ℚ) * tp (2 ^ k) = 2 * 4 ^ k + 1 := by exact_mod_cast tp_pow k
    unfold a
    rw [pow_succ] at h1'
    linarith
  refine ⟨ha, fun k hk => ?_⟩
  rw [ha]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hfg : fg (2 ^ (j + 1)) = 3 * uw (2 ^ j) := by
    rw [fg_sum, pow_succ, mul_comm (2 ^ j) 2, sum_two_mul, uw_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show (2 * i % 2 + 1) * L (2 * i / 2) + ((2 * i + 1) % 2 + 1) * L ((2 * i + 1) / 2) = 3 * L i
    have e1 : (2 * i) % 2 = 0 := by omega
    have e2 : (2 * i) / 2 = i := by omega
    have e3 : (2 * i + 1) % 2 = 1 := by omega
    have e4 : (2 * i + 1) / 2 = i := by omega
    rw [e1, e2, e3, e4]
    ring
  have h' : ((fg (2 ^ (j + 1)) : ℕ) : ℚ) + 1 = 4 ^ (j + 1) := by
    rw [hfg]
    exact_mod_cast huw j
  linarith

end A390468Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a390468.main := A390468Aux.solve
