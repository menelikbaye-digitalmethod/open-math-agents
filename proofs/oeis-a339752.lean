import OMAStatements.S_oeis_a339752
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace A339752

def threshold : ℕ → ℕ
  | 0 => 0
  | k + 1 => 10 * (threshold k + 1)

def loss : ℕ → ℕ
  | 0 => 0
  | k + 1 => 10 * loss k + 19 * (k + 1)

/-- Iterating the contribution of the complete ten-number blocks gives
a linear lower bound. The lost incomplete blocks are covered by `loss`. -/
theorem digit_count_bound (C : ℕ → ℕ)
    (hC : ∀ n, 10 ≤ n → 10 * C (n / 10 - 1) + (n / 10 - 1) ≤ C n)
    (k n : ℕ) (hn : threshold k ≤ n) :
    k * n ≤ 10 * C n + loss k := by
  induction k generalizing n with
  | zero => simp [loss]
  | succ k ih =>
    let q := n / 10 - 1
    have hthreshold : 10 * (threshold k + 1) ≤ n := hn
    have hq : threshold k ≤ q := by dsimp [q]; omega
    have h10 : 10 ≤ n := by omega
    have hnq : n ≤ 10 * q + 19 := by dsimp [q]; omega
    have hl := ih q hq
    have hcn : 10 * C q + q ≤ C n := hC n h10
    calc
      (k + 1) * n ≤ (k + 1) * (10 * q + 19) := Nat.mul_le_mul_left _ hnq
      _ = 10 * (k * q + q) + 19 * (k + 1) := by ring
      _ ≤ 10 * C n + loss (k + 1) := by rw [loss]; omega

theorem digit_count_tail (C : ℕ → ℕ)
    (hC : ∀ n, 10 ≤ n → 10 * C (n / 10 - 1) + (n / 10 - 1) ≤ C n)
    (n : ℕ) (hn : 20000000000000 ≤ n) : n + 1 ≤ C n := by
  have ht : threshold 13 ≤ n :=
    (show threshold 13 ≤ 20000000000000 by decide).trans hn
  have hl := digit_count_bound C hC 13 n ht
  change 13 * n ≤ 10 * C n + 23456790123427 at hl
  omega

end A339752

namespace A339752

open OMA.S_oeis_a339752

/-- Count complete ten-number blocks, then the final partial block. -/
def fastCount (d n : ℕ) : ℕ :=
  if n < 10 then
    if 0 < d ∧ d ≤ n then 1 else 0
  else
    let q := n / 10
    let r := n % 10
    10 * fastCount d (q - 1) + (r + 1) * digitCount d q +
      (q - 1) + (if 0 < d then 1 else 0) + (if d ≤ r then 1 else 0)
termination_by n
decreasing_by omega

private theorem fast_small (d n : ℕ) (hn : n < 10) :
    fastCount d n = if 0 < d ∧ d ≤ n then 1 else 0 := by
  rw [fastCount, if_pos hn]

private theorem fast_block (d q r : ℕ) (hq : 0 < q) (hr : r < 10) :
    fastCount d (10 * q + r) =
      10 * fastCount d (q - 1) + (r + 1) * digitCount d q +
        (q - 1) + (if 0 < d then 1 else 0) + (if d ≤ r then 1 else 0) := by
  rw [fastCount, if_neg (by omega), show (10 * q + r) / 10 = q by omega,
    show (10 * q + r) % 10 = r by omega]

private theorem digitCount_snoc (d q r : ℕ) (hq : 0 < q) (hr : r < 10) :
    digitCount d (10 * q + r) = digitCount d q + if d = r then 1 else 0 := by
  unfold digitCount
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 10 * q + r)]
  rw [show (10 * q + r) / 10 = q by omega, show (10 * q + r) % 10 = r by omega]
  by_cases he : d = r
  · subst d
    simp [Nat.add_comm]
  · simp [he, Ne.symm he]

private theorem digitCount_small (d n : ℕ) (hn : 0 < n) (hn' : n < 10) :
    digitCount d n = if d = n then 1 else 0 := by
  by_cases he : d = n
  · subst d
    simp [digitCount, Nat.digits_of_lt 10 n (by omega) hn']
  · simp [digitCount, Nat.digits_of_lt 10 n (by omega) hn', he, Ne.symm he]

private theorem indicator_step (d r : ℕ) :
    (if d ≤ r + 1 then 1 else 0 : ℕ) =
      (if d ≤ r then 1 else 0) + (if d = r + 1 then 1 else 0) := by
  by_cases h : d ≤ r
  · simp [h, show d ≤ r + 1 by omega, show d ≠ r + 1 by omega]
  · by_cases he : d = r + 1
    · simp [he]
    · simp [h, he, show ¬d ≤ r + 1 by omega]

theorem fastCount_succ (d : ℕ) (hd : d < 10) (n : ℕ) :
    fastCount d (n + 1) = fastCount d n + digitCount d (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 9
    · rw [fast_small _ _ (by omega), fast_small _ _ (by omega),
        digitCount_small _ _ (by omega) (by omega)]
      by_cases hd0 : 0 < d
      · simp only [hd0, true_and]
        exact indicator_step d n
      · have he : d = 0 := by omega
        simp [he]
    by_cases h9 : n = 9
    · subst n
      rw [show 9 + 1 = 10 * 1 + 0 by decide, fast_block _ _ _ (by decide) (by decide),
        digitCount_snoc _ _ _ (by decide) (by decide), fast_small _ _ (by decide),
        fast_small _ _ (by decide)]
      by_cases h0 : d = 0
      · simp [h0]
      · simp [h0, show 0 < d by omega, show d ≤ 9 by omega, show ¬d ≤ 0 by omega, Nat.add_comm]
    have hq : 0 < n / 10 := by omega
    have hr : n % 10 < 10 := Nat.mod_lt _ (by decide)
    let q := n / 10
    let r := n % 10
    have he : n = 10 * q + r := by dsimp [q, r]; omega
    have hq' : 0 < q := hq
    have hr' : r < 10 := hr
    by_cases hlast : r = 9
    · have he' : n + 1 = 10 * (q + 1) + 0 := by omega
      have hrec := ih (q - 1) (by dsimp [q]; omega)
      rw [show q - 1 + 1 = q by omega] at hrec
      rw [he', fast_block _ _ _ (by omega) (by decide), digitCount_snoc _ _ _ (by omega) (by decide),
        he, fast_block d q r hq' hr', hlast, show q + 1 - 1 = q by omega, hrec]
      by_cases h0 : d = 0
      · simp [h0]
        omega
      · simp [h0, show d ≤ 9 by omega, show ¬d ≤ 0 by omega]
        omega
    · have he' : n + 1 = 10 * q + (r + 1) := by omega
      rw [he', fast_block d q (r + 1) hq' (by omega),
        digitCount_snoc d q (r + 1) hq' (by omega),
        he, fast_block d q r hq' hr', indicator_step d r, Nat.add_mul, Nat.one_mul]
      omega

theorem fastCount_eq (d : ℕ) (hd : d < 10) (n : ℕ) : fastCount d n = cumulative d n := by
  induction n with
  | zero => rw [fast_small _ _ (by decide), cumulative]; split <;> omega
  | succ n ih => rw [fastCount_succ d hd, cumulative, ih]

end A339752

namespace A339752

open OMA.S_oeis_a339752

theorem cumulative_mono (d : ℕ) : Monotone (cumulative d) :=
  monotone_nat_of_le_succ fun n => by rw [cumulative]; omega

theorem fastCount_mono (d : ℕ) (hd : d < 10) : Monotone (fastCount d) := by
  intro a b hab
  rw [fastCount_eq d hd, fastCount_eq d hd]
  exact cumulative_mono d hab

theorem fastCount_lower (d n : ℕ) (hn : 10 ≤ n) :
    10 * fastCount d (n / 10 - 1) + (n / 10 - 1) ≤ fastCount d n := by
  conv_rhs => rw [fastCount, if_neg (by omega)]
  dsimp only
  omega

def prunable (d lo hi : ℕ) : Prop :=
  hi < lo ∨ hi ≤ fastCount d (lo - 1) ∨ fastCount d hi < lo

instance (d lo hi : ℕ) : Decidable (prunable d lo hi) := by
  unfold prunable
  infer_instance

/-- Verify an interval by monotonicity, subdividing only if necessary. -/
def excludes (d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (prunable d lo hi)
  | fuel + 1, lo, hi =>
    if prunable d lo hi then true
    else
      let mid := (lo + hi) / 2
      excludes d fuel lo mid && excludes d fuel (mid + 1) hi

private theorem prunable_sound (d lo hi n : ℕ) (hd : d < 10)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hp : prunable d lo hi) :
    ¬ (fastCount d (n - 1) < n ∧ n ≤ fastCount d n) := by
  rcases hp with h | h | h
  · omega
  · have hm := fastCount_mono d hd (show lo - 1 ≤ n - 1 by omega)
    omega
  · have hm := fastCount_mono d hd hhi
    omega

theorem excludes_sound (d : ℕ) (hd : d < 10) (fuel lo hi n : ℕ)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hc : excludes d fuel lo hi = true) :
    ¬ (fastCount d (n - 1) < n ∧ n ≤ fastCount d n) := by
  induction fuel generalizing lo hi with
  | zero =>
    exact prunable_sound d lo hi n hd hlo hhi (of_decide_eq_true hc)
  | succ fuel ih =>
    rw [excludes] at hc
    split at hc
    · rename_i hp
      exact prunable_sound d lo hi n hd hlo hhi hp
    · simp only [Bool.and_eq_true] at hc
      by_cases hm : n ≤ (lo + hi) / 2
      · exact ih lo _ hlo hm hc.1
      · exact ih _ hi (by omega) hhi hc.2

end A339752

namespace A339752

open OMA.S_oeis_a339752

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem finite_certificate (d : ℕ) (hd : d < 10) :
    excludes d 45 100559404367 20000000000000 = true := by
  interval_cases d <;> decide +kernel

theorem solution : IsGreatest {n : ℕ | Coincidence n} 100559404366 := by
  constructor
  · change Coincidence 100559404366
    refine ⟨by decide, 0, by decide, ?_⟩
    rw [← fastCount_eq 0 (by decide), ← fastCount_eq 0 (by decide)]
    decide +kernel
  · intro n hn
    change Coincidence n at hn
    rcases hn with ⟨_, d, hd, hbefore, hat⟩
    by_contra! h
    by_cases hcap : n ≤ 20000000000000
    · exact excludes_sound d hd 45 _ _ n (by omega) hcap (finite_certificate d hd)
        ⟨by rwa [fastCount_eq d hd], by rwa [fastCount_eq d hd]⟩
    · have htail := digit_count_tail (fastCount d) (fastCount_lower d)
        (n - 1) (by omega)
      rw [fastCount_eq d hd] at htail
      omega

end A339752

theorem OMA.solution : type_of% @OMA.S_oeis_a339752.main := A339752.solution
