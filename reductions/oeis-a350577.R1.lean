import OMAStatements.S_oeis_a350577
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinitely many primes with balanced binary suffixes

A350577 asks whether infinitely many primes have at least as many ones as zeros in
every suffix of their ordinary binary expansion. The following argument gives an
affirmative answer using an unconditional theorem on primes in arithmetic progressions.

Fix a positive integer `s`, put `x = 2^(5s)` and `q = 2^(2s)`, and consider primes in
`(x/2, x]` congruent to `-1` modulo `q`. In equation (3.2) of Thorner and Zaman,
take `h = x/2` and the residue `q-1`. The radical of `q` is the fixed integer 2,
so the exceptional-zero exclusion in Section 3.1 applies for all sufficiently large `s`.
Also `h/φ(q) = 8^s = x^(3/5)`, and `3/5 > 7/12 + 1/120`.
The denominator in the exponent of the relative error is
`O(s^(3/4) (log s)^(3/4))`, while `log x` grows linearly in `s`.
Thus the sum of `log p` over these primes is asymptotic to `8^s`. Since each
`log p ≤ 5s log 2`, there are at least `8^s/(10s log 2)` such primes for large `s`.

Every candidate has the form `p = q*m + q-1`, with `0 ≤ m < 2^(3s)`. Its last
`2s` binary digits are ones. Pad the upper block `m` to `3s` bits with leading
zeros. If this block contains at least `s` ones, it contains at most `2s` zeros.
A suffix contained in the tail consists entirely of ones. Every longer suffix
contains the whole tail, hence also has at least as many ones as zeros.

Give a padded upper block with `z` zeros weight `2^z`. Summing over all blocks
gives `3^(3s)`, since a zero contributes weight 2 and a one contributes weight 1.
Each block with fewer than `s` ones has weight at least `4^s`. There are therefore
at most `(27/4)^s` exceptional blocks. Their number divided by the lower bound
for the number of primes tends to zero, since `s*(27/32)^s` tends to zero.
A suitable prime thus exists in `(2^(5s-1), 2^(5s)]` for each sufficiently large
`s`. These intervals are disjoint, proving infinitude.

The formal reduction names the prime estimate `H1` and the combinatorial estimate
`H2`. The lemma `few_low_weight` proves `H2`. The last theorem derives the exact
original statement from `H1` alone. Equation (3.2) supplies `H1` because its
interval is contained in the indexed progression and every prime has positive logarithm.

* [OEIS A350577](https://oeis.org/A350577)
* [J. Thorner and A. Zaman, equation (3.2), p. 7](https://arxiv.org/pdf/2108.10878v2#page=7)
-/

namespace OMA.R_oeis_a350577_R1

open Finset

/-- A lower bound for the logarithmically weighted primes below `2^(5s)` in the
residue class `-1` modulo `2^(2s)`. -/
def H1 : Prop :=
  ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
    (8 : ℝ) ^ s ≤ 2 * ∑ m ∈ (range (2 ^ (3 * s))).filter
        (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime),
      Real.log ((2 ^ (2 * s) * m + (2 ^ (2 * s) - 1) : ℕ) : ℝ)

/-- There are few upper blocks with fewer than `s` ones among their `3s` bits. -/
def H2 : Prop :=
  ∀ s : ℕ, 4 ^ s *
    ((range (2 ^ (3 * s))).filter (fun m : ℕ => (Nat.digits 2 m).count 1 < s)).card ≤ 27 ^ s

private theorem digits_with_low_ones (k m : ℕ) :
    Nat.digits 2 (2 ^ k * m + (2 ^ k - 1)) =
      List.replicate k 1 ++ Nat.digits 2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    have hstep : 2 ^ (k + 1) * m + (2 ^ (k + 1) - 1) =
        1 + 2 * (2 ^ k * m + (2 ^ k - 1)) := by
      rw [pow_succ', mul_assoc, mul_add]
      omega
    rw [hstep, Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
      ih, List.replicate_succ, List.cons_append]

private theorem count_binary_digits (l : List ℕ) (hb : ∀ d ∈ l, d < 2) :
    l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd : d < 2 := hb d (by simp)
    have hl : ∀ e ∈ l, e < 2 := fun e he => hb e (by simp [he])
    have h : d = 0 ∨ d = 1 := by omega
    have hc := ih hl
    rcases h with rfl | rfl <;> simp <;> omega

theorem good_block (s m : ℕ) (hm : m < 2 ^ (3 * s))
    (hw : s ≤ (Nat.digits 2 m).count 1) :
    OMA.S_oeis_a350577.HasBalancedBinarySuffixes (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)) := by
  have hlen : (Nat.digits 2 m).length ≤ 3 * s :=
    (Nat.digits_length_le_iff (by decide : 1 < 2) m).mpr hm
  have hcount := count_binary_digits (Nat.digits 2 m)
    (fun d hd => Nat.digits_lt_base (by decide) hd)
  have hzero : (Nat.digits 2 m).count 0 ≤ 2 * s := by omega
  simp only [OMA.S_oeis_a350577.HasBalancedBinarySuffixes, digits_with_low_ones]
  intro k _
  rw [List.take_append]
  simp [List.count_replicate]
  by_cases hk : k ≤ 2 * s
  · simp [Nat.sub_eq_zero_of_le hk]
  · have hz := (List.take_sublist (k - 2 * s) (Nat.digits 2 m)).count_le 0
    rw [min_eq_right (by omega : 2 * s ≤ k)]
    omega

private lemma binary_count_append_bit (m b : ℕ) (hb : b < 2) :
    (Nat.digits 2 (b + 2 * m)).count 1 = (Nat.digits 2 m).count 1 + b := by
  by_cases hz : b ≠ 0 ∨ m ≠ 0
  · rw [Nat.digits_add 2 (by decide) b m hb hz]
    interval_cases b <;> simp
  · have hm : m = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [hm, hb0]

private lemma sum_range_binary_split (w : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ Finset.range (2 ^ (w + 1)), f m) =
      ∑ m ∈ Finset.range (2 ^ w), (f (0 + 2 * m) + f (1 + 2 * m)) := by
  have split :
      (∑ m ∈ Finset.range (2 ^ (w + 1)), f m) =
        ∑ p ∈ Finset.range (2 ^ w) ×ˢ Finset.range 2, f (p.2 + 2 * p.1) := by
    refine Finset.sum_bij (fun m _ => (m / 2, m % 2)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      rw [Finset.mem_range, pow_succ] at hm
      omega
    · intro a _ b _ hab
      have hq := congrArg Prod.fst hab
      have hr := congrArg Prod.snd hab
      omega
    · intro p hp
      rcases p with ⟨a, b⟩
      simp only [Finset.mem_product, Finset.mem_range] at hp
      refine ⟨b + 2 * a, Finset.mem_range.mpr ?_, Prod.ext ?_ ?_⟩
      · rw [pow_succ]
        omega
      · simpa using (show (b + 2 * a) / 2 = a by omega)
      · simpa using (show (b + 2 * a) % 2 = b by omega)
    · intro m _
      congr 1
      omega
  rw [split, Finset.sum_product]
  simp [Finset.sum_range_succ]

/-- Give each zero in a width-`w` binary word two choices and each one a single choice. -/
private lemma sum_binary_zero_weights (w : ℕ) :
    (∑ m ∈ Finset.range (2 ^ w), 2 ^ (w - (Nat.digits 2 m).count 1)) = 3 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
      rw [sum_range_binary_split, pow_succ]
      calc
        (∑ m ∈ Finset.range (2 ^ w),
          (2 ^ (w + 1 - (Nat.digits 2 (0 + 2 * m)).count 1) +
            2 ^ (w + 1 - (Nat.digits 2 (1 + 2 * m)).count 1))) =
            ∑ m ∈ Finset.range (2 ^ w), 2 ^ (w - (Nat.digits 2 m).count 1) * 3 := by
          refine Finset.sum_congr rfl ?_
          intro m hm
          have hcount : (Nat.digits 2 m).count 1 ≤ w :=
            List.count_le_length.trans
              ((Nat.digits_length_le_iff (by decide : 1 < 2) m).mpr (Finset.mem_range.mp hm))
          rw [binary_count_append_bit m 0 (by decide), binary_count_append_bit m 1 (by decide)]
          simp only [add_zero]
          rw [show w + 1 - (Nat.digits 2 m).count 1 = w - (Nat.digits 2 m).count 1 + 1 by omega,
            show w + 1 - ((Nat.digits 2 m).count 1 + 1) = w - (Nat.digits 2 m).count 1 by omega,
            pow_succ]
          omega
        _ = 3 ^ w * 3 := by rw [← Finset.sum_mul, ih]

theorem few_low_weight (s : ℕ) :
    4 ^ s * ((Finset.range (2 ^ (3 * s))).filter (fun m => (Nat.digits 2 m).count 1 < s)).card ≤
      27 ^ s := by
  let low := (Finset.range (2 ^ (3 * s))).filter (fun m => (Nat.digits 2 m).count 1 < s)
  change 4 ^ s * low.card ≤ 27 ^ s
  calc
    4 ^ s * low.card = ∑ _m ∈ low, 4 ^ s := by simp [mul_comm]
    _ ≤ ∑ m ∈ low, 2 ^ (3 * s - (Nat.digits 2 m).count 1) := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hlow := (Finset.mem_filter.mp hm).2
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ m ∈ Finset.range (2 ^ (3 * s)), 2 ^ (3 * s - (Nat.digits 2 m).count 1) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; exact Nat.zero_le _)
    _ = 27 ^ s := by rw [sum_binary_zero_weights, pow_mul]; rfl

theorem block_value_lt (s m : ℕ) (hm : m < 2 ^ (3 * s)) :
    2 ^ (2 * s) * m + (2 ^ (2 * s) - 1) < 2 ^ (5 * s) := by
  have hpos : 0 < (2 : ℕ) ^ (2 * s) := by positivity
  calc
    _ < 2 ^ (2 * s) * (m + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ 2 ^ (2 * s) * 2 ^ (3 * s) := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem prime_count_lower (s : ℕ)
    (hweight : (8 : ℝ) ^ s ≤ 2 * ∑ m ∈ (range (2 ^ (3 * s))).filter
        (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime),
      Real.log ((2 ^ (2 * s) * m + (2 ^ (2 * s) - 1) : ℕ) : ℝ)) :
    8 ^ s ≤ (10 * s) * ((range (2 ^ (3 * s))).filter
      (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime)).card := by
  let P := (range (2 ^ (3 * s))).filter
    (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime)
  have hlog (m : ℕ) (hm : m ∈ P) :
      Real.log ((2 ^ (2 * s) * m + (2 ^ (2 * s) - 1) : ℕ) : ℝ) ≤ 5 * (s : ℝ) := by
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hm
    have hlt := block_value_lt s m (Finset.mem_range.mp hr)
    have hlogtwo : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (5 * s)) :=
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hlt.le)
      _ = (5 * s : ℕ) * Real.log 2 := Real.log_pow ..
      _ ≤ _ := by push_cast; nlinarith [mul_nonneg (by positivity : 0 ≤ (s : ℝ)) (sub_nonneg.mpr hlogtwo)]
  have hsum := Finset.sum_le_sum hlog
  change (8 : ℝ) ^ s ≤ 2 * ∑ m ∈ P, _ at hweight
  change 8 ^ s ≤ 10 * s * P.card
  have hreal : (8 : ℝ) ^ s ≤ 10 * (s : ℝ) * (P.card : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  exact_mod_cast hreal

theorem exponential_gap (s : ℕ) (hs : 64 ≤ s) : 10 * s * 27 ^ s < 32 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    calc
      10 * (s + 1) * 27 ^ (s + 1) = (10 * (27 * (s + 1))) * 27 ^ s := by rw [pow_succ]; ring
      _ ≤ (10 * (32 * s)) * 27 ^ s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 (show 27 * (s + 1) ≤ 32 * s by omega))
      _ = (10 * s * 27 ^ s) * 32 := by ring
      _ < 32 ^ (s + 1) := by simpa [pow_succ] using Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 32)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350577.main := by
  rintro ⟨S, hprime⟩ hbad
  apply Set.infinite_of_forall_exists_gt
  intro B
  let s := max S B + 64
  have hB : B < s := by dsimp [s]; omega
  have hS : S ≤ s := by dsimp [s]; omega
  have hs : 64 ≤ s := by dsimp [s]; omega
  let P := (range (2 ^ (3 * s))).filter
    (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime)
  let E := (range (2 ^ (3 * s))).filter (fun m : ℕ => (Nat.digits 2 m).count 1 < s)
  have hP : 8 ^ s ≤ 10 * s * P.card := prime_count_lower s (hprime s hS)
  have hE : 4 ^ s * E.card ≤ 27 ^ s := hbad s
  have hcard : E.card < P.card := by
    by_contra! h
    have hle : 32 ^ s ≤ 10 * s * 27 ^ s := calc
      32 ^ s = 4 ^ s * 8 ^ s := by rw [← mul_pow]; norm_num
      _ ≤ 4 ^ s * (10 * s * P.card) := Nat.mul_le_mul_left _ hP
      _ = 10 * s * (4 ^ s * P.card) := by ring
      _ ≤ 10 * s * (4 ^ s * E.card) := by gcongr
      _ ≤ _ := Nat.mul_le_mul_left _ hE
    exact (Nat.not_le_of_gt (exponential_gap s hs)) hle
  obtain ⟨m, hm, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hm
  have hw : s ≤ (Nat.digits 2 m).count 1 := by
    by_contra! hx
    exact hnot (Finset.mem_filter.mpr ⟨hr, hx⟩)
  refine ⟨_, ⟨hp, good_block s m (Finset.mem_range.mp hr) hw⟩, ?_⟩
  have hh : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
  omega

/-- The published prime estimate suffices on its own. -/
theorem of_prime_estimate (hp : H1) : type_of% @OMA.S_oeis_a350577.main :=
  main hp few_low_weight

end OMA.R_oeis_a350577_R1
