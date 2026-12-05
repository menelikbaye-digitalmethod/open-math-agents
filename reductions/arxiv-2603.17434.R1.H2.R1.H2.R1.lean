import OMAReductions.R_arxiv_2603_17434_R1_H2_R1
import Mathlib

/-! Reduce the full quadratic collision case to square-term classifications
for Lehmer sequences at odd bases and Pell recurrences at even bases.
Exclude collisions at a two-to-one index ratio and between bases that are
traces of powers of one real unit. -/

namespace OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1

open Polynomial.Chebyshev

private noncomputable def second (x i : ℤ) : ℤ := (S ℤ i).eval x

private noncomputable def first (x i : ℤ) : ℤ := (C ℤ i).eval x

private noncomputable def difference (x : ℤ) (m : ℕ) : ℤ :=
  second x m - second x ((m : ℤ) - 1)

private def sharedPowers (a b : ℕ) : Prop :=
  ∃ q : ℝ, 2 ≤ q ∧ ∃ r s : ℕ, 0 < r ∧ r < s ∧
    (a : ℝ) = q ^ r + (q ^ r)⁻¹ ∧ (b : ℝ) = q ^ s + (q ^ s)⁻¹

private noncomputable def geometricFactor (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + t * geometricFactor t n

def H1 : Prop :=
  (∀ x m : ℕ, 3 ≤ x → x % 2 = 1 → 3 ≤ m → ∀ z : ℤ, difference x m ≠ z ^ 2) ∧
  (∀ x m : ℕ, 3 ≤ x → x % 2 = 1 → 2 ≤ m → ∀ z : ℤ, first x (2 * (m : ℤ) + 1) ≠ x * z ^ 2)

def H2 : Prop :=
  (∀ u m : ℕ, 2 ≤ u → 5 ≤ m → ∀ z : ℤ,
    second (2 * (u : ℤ)) ((m : ℤ) + 1) + second (2 * (u : ℤ)) m ≠ z ^ 2) ∧
  (∀ u m : ℕ, 2 ≤ u → 3 ≤ m → ∀ z : ℤ, second ((2 * (u : ℤ)) ^ 2 - 2) m ≠ z ^ 2)

def H3 : Prop := ∀ a b i j : ℕ, 3 ≤ a → a < b → 3 ≤ j → j < i → i ≠ 2 * j → ¬ sharedPowers a b →
  (S ℤ (i : ℤ)).eval (a : ℤ) = (S ℤ (j : ℤ)).eval (b : ℤ) →
  ∃ p e : ℕ, p.Prime ∧ 2 < p ∧ (S ℤ (i : ℤ)).eval (a : ℤ) = (p : ℤ) ^ e

section

private theorem second_next (x i : ℤ) :
    second x (i + 1) = x * second x i - second x (i - 1) := by
  simpa only [second, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    using congrArg (Polynomial.eval x) (S_add_one ℤ i)

private theorem second_plus_two (x i : ℤ) :
    second x (i + 2) = x * second x (i + 1) - second x i := by
  simpa only [second, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    using congrArg (Polynomial.eval x) (S_add_two ℤ i)

private theorem second_stride (x i : ℤ) :
    second x (i + 4) = (x ^ 2 - 2) * second x (i + 2) - second x i := by
  have h₁ := second_plus_two x i
  have h₂ := second_plus_two x (i + 1)
  have h₃ := second_plus_two x (i + 2)
  rw [show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring] at h₂
  rw [show i + 2 + 2 = i + 4 by ring, show i + 2 + 1 = i + 3 by ring] at h₃
  linear_combination h₃ + x * h₂ + h₁

private theorem second_add (x i : ℤ) (j : ℕ) :
    second x (i + j) = second x i * second x j - second x (i - 1) * second x ((j : ℤ) - 1) ∧
    second x (i + j - 1) = second x i * second x ((j : ℤ) - 1) -
      second x (i - 1) * second x ((j : ℤ) - 2) := by
  induction j with
  | zero => norm_num [second]
  | succ j ih =>
    simp only [Nat.cast_succ]
    rcases ih with ⟨h, hp⟩
    have h₀ : (j : ℤ) + 1 - 1 = j := by omega
    have h₁ : (j : ℤ) + 1 - 2 = (j : ℤ) - 1 := by omega
    rw [h₀, h₁, show i + ((j : ℤ) + 1) - 1 = i + j by ring]
    refine ⟨?_, h⟩
    rw [show i + ((j : ℤ) + 1) = (i + j) + 1 by ring,
      second_next x (i + j), h, hp, second_next x j]
    have recurrence := second_next x ((j : ℤ) - 1)
    rw [show (j : ℤ) - 1 + 1 = j by omega,
      show (j : ℤ) - 1 - 1 = (j : ℤ) - 2 by omega] at recurrence
    linear_combination second x (i - 1) * recurrence

private theorem second_invariant (x i : ℤ) :
    second x (i - 1) ^ 2 + second x i ^ 2 - x * second x (i - 1) * second x i = 1 := by
  have h := congrArg (Polynomial.eval x) (S_sq_add_S_sq ℤ (i - 1))
  rw [show i - 1 + 1 = i by ring] at h
  simpa only [second, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] using h

private theorem second_coprime_consecutive (x i : ℤ) :
    IsCoprime (second x i) (second x (i - 1)) := by
  refine ⟨second x i, second x (i - 1) - x * second x i, ?_⟩
  linear_combination second_invariant x i

private theorem first_eq (x i : ℤ) :
    first x i = 2 * second x i - x * second x (i - 1) := by
  simpa only [first, second, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat] using congrArg (Polynomial.eval x) (C_eq_S_sub_X_mul_S ℤ i)

private theorem second_double (x : ℤ) (i : ℕ) :
    second x ((i : ℤ) + i) + 1 = second x i * first x i := by
  rw [(second_add x i i).1, first_eq]
  linear_combination -(second_invariant x i)

private theorem first_double (x i : ℤ) : first x (i + i) = first x i ^ 2 - 2 := by
  have h := congrArg (Polynomial.eval x) (C_mul_C ℤ i i)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, sub_self, C_zero,
    Polynomial.eval_ofNat] at h
  unfold first
  linear_combination -h

private theorem second_positive (x : ℤ) (hx : 2 ≤ x) (i : ℕ) :
    0 < second x i ∧ second x i ≤ second x ((i : ℤ) + 1) := by
  induction i with
  | zero => simpa [second] using (show (0 : ℤ) < 1 ∧ 1 ≤ x by omega)
  | succ i ih =>
    simp only [Nat.cast_succ]
    have hp : 0 < second x ((i : ℤ) + 1) := ih.1.trans_le ih.2
    refine ⟨hp, ?_⟩
    rw [second_next x ((i : ℤ) + 1), show (i : ℤ) + 1 - 1 = i by omega]
    have hm := mul_nonneg (show 0 ≤ x - 2 by omega) hp.le
    linarith [ih.2]

private theorem second_gap_step {a b : ℤ} (ha : 2 ≤ a) (hab : a < b) (n : ℕ) :
    0 ≤ second b n - second a n ∧
    second b n - second a n < second b ((n : ℤ) + 1) - second a ((n : ℤ) + 1) := by
  let gap (i : ℕ) := second b i - second a i
  have adjacent (i : ℕ) : 0 ≤ gap i ∧ gap i < gap (i + 1) := by
    induction i with
    | zero =>
      refine ⟨by simp [gap, second], ?_⟩
      simpa [gap, second] using sub_pos.mpr hab
    | succ i ih =>
      have positive : 0 < gap (i + 1) := ih.1.trans_lt ih.2
      have recurrence : gap (i.succ + 1) = b * gap (i + 1) - gap i +
          (b - a) * second a ((i : ℤ) + 1) := by
        unfold gap
        push_cast
        rw [second_next b ((i : ℤ) + 1), second_next a ((i : ℤ) + 1),
          show (i : ℤ) + 1 - 1 = i by ring]
        ring
      refine ⟨positive.le, ?_⟩
      rw [recurrence]
      have extra : 0 < (b - a) * second a ((i : ℤ) + 1) := by
        exact mul_pos (sub_pos.mpr hab) (by simpa only [Nat.cast_succ] using (second_positive a ha (i + 1)).1)
      have increase := mul_nonneg (show 0 ≤ b - 2 by omega) positive.le
      linarith [ih.2]
  simpa only [gap, Nat.cast_add, Nat.cast_one] using adjacent n

private theorem second_strict_base {a b : ℤ} (ha : 2 ≤ a) (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    second a n < second b n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have h := second_gap_step ha hab m
  simpa only [Nat.cast_add, Nat.cast_one] using sub_pos.mp (h.1.trans_lt h.2)

private theorem second_even_composition (x : ℤ) (m : ℕ) :
    second x (2 * (m : ℤ)) = second (x ^ 2 - 2) m + second (x ^ 2 - 2) ((m : ℤ) - 1) := by
  have pairs (n : ℕ) :
      second x (2 * (n : ℤ)) = second (x ^ 2 - 2) n + second (x ^ 2 - 2) ((n : ℤ) - 1) ∧
      second x (2 * ((n : ℤ) + 1)) = second (x ^ 2 - 2) ((n : ℤ) + 1) + second (x ^ 2 - 2) n := by
    induction n with
    | zero =>
      norm_num [second, S_two] <;> ring
    | succ n ih =>
      simp only [Nat.cast_succ]
      refine ⟨?_, ?_⟩
      · simpa only [add_sub_cancel_right] using ih.2
      · have h := second_stride x (2 * (n : ℤ))
        rw [show 2 * (n : ℤ) + 4 = 2 * ((n : ℤ) + 1 + 1) by ring,
          show 2 * (n : ℤ) + 2 = 2 * ((n : ℤ) + 1) by ring] at h
        rw [h, ih.1, ih.2, show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring]
        linear_combination -(second_next (x ^ 2 - 2) n) - (second_plus_two (x ^ 2 - 2) n)
  exact (pairs m).1

private theorem second_gap_adjacent {c : ℤ} (hc : 2 ≤ c) (m : ℕ) :
    second c ((m : ℤ) + 1) <
      second (c + 1) ((m : ℤ) + 2) - second c ((m : ℤ) + 2) := by
  have g := second_gap_step hc (by omega : c < c + 1) m
  have h := mul_nonneg (show 0 ≤ c by omega) (g.1.trans g.2.le)
  rw [second_plus_two (c + 1) m, second_plus_two c m]
  nlinarith only [g.2, h]

private theorem no_double_index {a b : ℤ} (ha : 3 ≤ a) (hb : 2 ≤ b) (j : ℕ) (hj : 2 ≤ j) :
    second a (2 * (j : ℤ)) ≠ second b j := by
  let c := a ^ 2 - 2
  have hc : 2 ≤ c := by
    dsimp [c]
    nlinarith [mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ a + 3 by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 2 := ⟨j - 2, by omega⟩
  have hn : 1 ≤ m + 2 := by omega
  rw [second_even_composition]
  change second c ((m + 2 : ℕ) : ℤ) + second c (((m + 2 : ℕ) : ℤ) - 1) ≠ second b (m + 2 : ℕ)
  have hi : (((m + 2 : ℕ) : ℤ) - 1) = (m : ℤ) + 1 := by push_cast; ring
  rw [hi]
  by_cases le : b ≤ c
  · have cmp : second b (m + 2 : ℕ) ≤ second c (m + 2 : ℕ) := by
      rcases lt_or_eq_of_le le with lt | eq
      · exact (second_strict_base hb lt (m + 2) hn).le
      · rw [eq]
    have positive : 0 < second c ((m : ℤ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (second_positive c hc (m + 1)).1
    exact ne_of_gt (by linarith only [cmp, positive])
  · have cmp : second (c + 1) (m + 2 : ℕ) ≤ second b (m + 2 : ℕ) := by
      rcases lt_or_eq_of_le (show c + 1 ≤ b by omega) with lt | eq
      · exact (second_strict_base (by omega) lt (m + 2) hn).le
      · rw [eq]
    have hgap := second_gap_adjacent hc m
    push_cast at cmp ⊢
    exact ne_of_lt (by linarith only [cmp, hgap])

private theorem ordered_indices {a b : ℤ} (ha : 2 ≤ a) (hab : a < b) {i j : ℕ}
    (hj : 1 ≤ j) (equal : second a i = second b j) : j < i := by
  by_contra! wrong
  have mono : Monotone (fun n : ℕ => second a n) := by
    apply monotone_nat_of_le_succ
    intro n
    simpa only [Nat.cast_succ] using (second_positive a ha n).2
  exact (ne_of_lt ((mono wrong).trans_lt (second_strict_base ha hab j hj))) equal

private theorem factor_one_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : 1 ≤ geometricFactor t n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact le_add_of_nonneg_right (mul_nonneg ht ((by norm_num : (0 : ℝ) ≤ 1).trans ih))

private theorem factor_lt_two (t : ℝ) (ht : 0 ≤ t) (hsmall : t ≤ 1 / 4) (n : ℕ) :
    geometricFactor t n < 2 := by
  induction n with
  | zero => norm_num [geometricFactor]
  | succ n ih =>
    have hnonneg := (by norm_num : (0 : ℝ) ≤ 1).trans (factor_one_le t ht n)
    have hprod := mul_le_mul hsmall ih.le hnonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
    change 1 + t * geometricFactor t n < 2
    linarith

private theorem factor_mono_index (t : ℝ) (ht : 0 ≤ t) : Monotone (geometricFactor t) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simpa [geometricFactor] using ht
  | succ n ih =>
    change 1 + t * geometricFactor t n ≤ 1 + t * geometricFactor t (n + 1)
    linarith only [mul_le_mul_of_nonneg_left ih ht]

private theorem factor_mono_parameter {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    geometricFactor s n ≤ geometricFactor t n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change 1 + s * geometricFactor s n ≤ 1 + t * geometricFactor t n
    have hpos := (by norm_num : (0 : ℝ) ≤ 1).trans (factor_one_le s hs n)
    linarith only [mul_le_mul hst ih hpos (hs.trans hst)]

private theorem factor_strict_parameter {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {n : ℕ} (hn : 0 < n) : geometricFactor s n < geometricFactor t n := by
  cases n with
  | zero => omega
  | succ n =>
    change 1 + s * geometricFactor s n < 1 + t * geometricFactor t n
    have hpos := (by norm_num : (0 : ℝ) < 1).trans_le (factor_one_le t (hs.trans hst.le) n)
    have h₁ := mul_le_mul_of_nonneg_left (factor_mono_parameter hs hst.le n) hs
    have h₂ := mul_lt_mul_of_pos_right hst hpos
    linarith only [h₁.trans_lt h₂]

private theorem real_trace_formula (v : ℝ) (hv : 0 < v) (n : ℕ) :
    (S ℝ (n : ℤ)).eval (v + v⁻¹) = v ^ n * geometricFactor ((v⁻¹) ^ 2) n := by
  let term (j : ℕ) := v ^ j * geometricFactor ((v⁻¹) ^ 2) j
  have cancel : v * v⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hv)
  have forward (j : ℕ) : term (j + 1) = v ^ (j + 1) + v⁻¹ * term j := by
    calc
      term (j + 1) = v ^ (j + 1) + v⁻¹ * term j * (v * v⁻¹) := by
        unfold term
        rw [geometricFactor, pow_succ v j]
        ring
      _ = _ := by rw [cancel, mul_one]
  have nextTerm (j : ℕ) : term (j + 2) = (v + v⁻¹) * term (j + 1) - term j := by
    have shift : v * term (j + 1) = v ^ (j + 2) + term j := by
      rw [forward j, pow_succ v (j + 1)]
      linear_combination term j * cancel
    rw [show j + 2 = (j + 1) + 1 by omega, forward (j + 1)]
    linear_combination -shift
  let evalS (j : ℕ) := (S ℝ (j : ℤ)).eval (v + v⁻¹)
  have nextEval (j : ℕ) : evalS (j + 2) = (v + v⁻¹) * evalS (j + 1) - evalS j := by
    simpa only [evalS, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X]
      using congrArg (Polynomial.eval (v + v⁻¹)) (S_add_two ℝ (j : ℤ))
  have pair (j : ℕ) : evalS j = term j ∧ evalS (j + 1) = term (j + 1) := by
    induction j with
    | zero =>
      exact ⟨by simp [evalS, term, geometricFactor], by
        simpa only [evalS, Nat.zero_add, Nat.cast_one, S_one, Polynomial.eval_X, pow_one,
          show term 0 = 1 by simp [term, geometricFactor], mul_one] using (forward 0).symm⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [show j.succ + 1 = j + 2 by omega, nextEval, nextTerm, ih.1, ih.2]
  exact (pair n).1

private theorem no_shared_powers {a b i j : ℕ} (hj : 0 < j) (order : j < i)
    (shared : sharedPowers a b) : second (a : ℤ) i ≠ second (b : ℤ) j := by
  intro equality
  obtain ⟨q, hq, r, s, hr, hrs, ha, hb⟩ := shared
  have qPos : 0 < q := by linarith
  have qOne : 1 ≤ q := by linarith
  let t (u : ℕ) := (((q ^ u)⁻¹ : ℝ) ^ 2)
  have tSmall (u : ℕ) (hu : 0 < u) : t u ≤ 1 / 4 := by
    have atLeastTwo : (2 : ℝ) ≤ q ^ u := by
      calc
        2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ _ := pow_le_pow_right₀ qOne (by omega)
    have invPos : 0 < (q ^ u)⁻¹ := inv_pos.mpr (pow_pos qPos u)
    have product := mul_le_mul_of_nonneg_right atLeastTwo invPos.le
    rw [mul_inv_cancel₀ (ne_of_gt (pow_pos qPos u))] at product
    have bound : (q ^ u)⁻¹ ≤ 1 / 2 := by linarith
    unfold t
    exact le_trans (pow_le_pow_left₀ invPos.le bound 2) (by norm_num)
  have tNonnegative (u : ℕ) : 0 ≤ t u := sq_nonneg _
  have factorEval (x : ℕ) (u n : ℕ) (h : (x : ℝ) = q ^ u + (q ^ u)⁻¹) :
      (second (x : ℤ) n : ℝ) = q ^ (u * n) * geometricFactor (t u) n := by
    have mapped : (second (x : ℤ) n : ℝ) = (S ℝ (n : ℤ)).eval (x : ℝ) := by
      simpa [second] using (algebraMap_eval_S (R' := ℝ) (x : ℤ) (n : ℤ))
    rw [mapped, h, real_trace_formula _ (pow_pos qPos u), pow_mul]
  have eqReal : q ^ (r * i) * geometricFactor (t r) i =
      q ^ (s * j) * geometricFactor (t s) j := by
    rw [← factorEval a r i ha, ← factorEval b s j hb, equality]
  have interval (u n : ℕ) (hu : 0 < u) :
      q ^ (u * n) ≤ q ^ (u * n) * geometricFactor (t u) n ∧
      q ^ (u * n) * geometricFactor (t u) n < 2 * q ^ (u * n) := by
    have hpos := pow_pos qPos (u * n)
    refine ⟨?_, ?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (factor_one_le (t u) (tNonnegative u) n) hpos.le
    · rw [mul_comm (2 : ℝ)]
      exact mul_lt_mul_of_pos_left (factor_lt_two (t u) (tNonnegative u) (tSmall u hu) n) hpos
  have gap {m n : ℕ} (hn : m < n) : 2 * q ^ m ≤ q ^ n := by
    calc
      _ ≤ q * q ^ m := mul_le_mul_of_nonneg_right hq (pow_pos qPos m).le
      _ = q ^ (m + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ qOne (by omega)
  have hs : 0 < s := by omega
  have leading : r * i = s * j := by
    by_contra! ne
    rcases lt_or_gt_of_ne ne with low | high
    · exact (ne_of_lt ((interval r i hr).2.trans_le ((gap low).trans (interval s j hs).1))) eqReal
    · exact (ne_of_lt ((interval s j hs).2.trans_le ((gap high).trans (interval r i hr).1))) eqReal.symm
  have inverse : (q ^ s)⁻¹ < (q ^ r)⁻¹ :=
    (inv_lt_inv₀ (pow_pos qPos s) (pow_pos qPos r)).mpr (pow_lt_pow_right₀ (by linarith) hrs)
  have tlt : t s < t r := pow_lt_pow_left₀ inverse (inv_nonneg.mpr (pow_pos qPos s).le) (by decide)
  have strict : geometricFactor (t s) j < geometricFactor (t r) i :=
    (factor_strict_parameter (tNonnegative s) tlt hj).trans_le (factor_mono_index (t r) (tNonnegative r) order.le)
  rw [leading] at eqReal
  exact (ne_of_gt strict) (mul_left_cancel₀ (ne_of_gt (pow_pos qPos (s * j))) eqReal)

private theorem coprime_even (x : ℤ) (m : ℕ) : IsCoprime (second x (2 * (m : ℤ))) x := by
  induction m with
  | zero => exact ⟨1, 0, by simp [second]⟩
  | succ m ih =>
    obtain ⟨u, v, huv⟩ := ih
    refine ⟨-u, v + u * second x (2 * (m : ℤ) + 1), ?_⟩
    simp only [Nat.cast_succ]
    rw [show 2 * ((m : ℤ) + 1) = (2 * (m : ℤ) + 1) + 1 by ring, second_next,
      show 2 * (m : ℤ) + 1 - 1 = 2 * (m : ℤ) by ring]
    linear_combination huv

private theorem coprime_trace (x : ℤ) (m : ℕ) :
    IsCoprime (first x (2 * (m : ℤ))) (second x (2 * (m : ℤ))) := by
  let i : ℤ := 2 * (m : ℤ)
  have hconsecutive := second_coprime_consecutive x i
  obtain ⟨u, v, huv⟩ := (coprime_even x m).mul_right hconsecutive
  change u * second x i + v * (x * second x (i - 1)) = 1 at huv
  change IsCoprime (first x i) (second x i)
  refine ⟨-v, u + 2 * v, ?_⟩
  rw [first_eq]
  linear_combination huv

private theorem not_square_trace (y z : ℤ) : y ^ 2 - 2 ≠ z ^ 2 := by
  intro h
  have hm := congrArg (fun t : ℤ => t % 4) (show y ^ 2 = z ^ 2 + 2 by linarith)
  change y ^ 2 % 4 = (z ^ 2 + 2) % 4 at hm
  rw [Int.add_emod] at hm
  have squareResidue (w : ℤ) : w ^ 2 % 4 = 0 ∨ w ^ 2 % 4 = 1 := by
    rw [pow_two, Int.mul_emod]
    have hw : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
    rcases hw with hw | hw | hw | hw <;> norm_num [hw]
  rcases squareResidue y with hy | hy <;> rcases squareResidue z with hz | hz <;>
    norm_num [hy, hz] at hm

private theorem no_multiple_of_four (x b : ℤ) (hx : 2 ≤ x) (m : ℕ) :
    second x (4 * (m : ℤ)) + 1 ≠ b ^ 2 := by
  intro h
  have hd := second_double x (2 * m)
  push_cast at hd
  rw [show 2 * (m : ℤ) + 2 * (m : ℤ) = 4 * (m : ℤ) by ring, h] at hd
  have hp := (second_positive x hx (2 * m)).1
  push_cast at hp
  have hc : 0 ≤ first x (2 * (m : ℤ)) := by
    by_contra! hneg
    have hmul := mul_neg_of_pos_of_neg hp hneg
    linarith [sq_nonneg b]
  have heq : first x (2 * (m : ℤ)) * second x (2 * (m : ℤ)) = b ^ 2 := by
    rw [mul_comm, ← hd]
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime (coprime_trace x m) heq
  · rw [show 2 * (m : ℤ) = (m : ℤ) + m by ring, first_double] at hz
    exact not_square_trace _ _ hz
  · have hz0 : z ^ 2 = 0 := by nlinarith [sq_nonneg z]
    have hc0 : first x (2 * (m : ℤ)) = 0 := by linarith
    rw [show 2 * (m : ℤ) = (m : ℤ) + m by ring, first_double] at hc0
    exact not_square_trace _ 0 (by simpa using hc0)

private theorem no_three (x b : ℤ) (hx : 3 ≤ x) : second x 3 + 1 ≠ b ^ 2 := by
  intro h
  have h₃ : second x 3 = x * (x ^ 2 - 1) - x := by
    simpa [second, S_two] using second_next x 2
  have heq : (x ^ 2 + x - 1) * (x - 1) = b ^ 2 := by rw [← h, h₃]; ring
  have hg : IsCoprime (x ^ 2 + x - 1) (x - 1) := ⟨1, -(x + 2), by ring⟩
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime hg heq
  · have hn := abs_nonneg z
    rw [← sq_abs z] at hz
    by_cases hl : |z| ≤ x
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ x + |z| by omega)]
    · have hu : x + 1 ≤ |z| := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ |z| + (x + 1) by omega)]
  · nlinarith [sq_nonneg z, sq_nonneg x]

private theorem cancel_square_factor {x b value : ℤ} (hx : x ≠ 0)
    (h : b ^ 2 = x ^ 2 * value) : ∃ w : ℤ, value = w ^ 2 := by
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨value, h⟩
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero 2 hx) ?_⟩
  rw [← h, hw, mul_pow]

private theorem square_of_nonneg_coprime {u v b : ℤ} (hu : 0 ≤ u)
    (hc : IsCoprime u v) (h : u * v = b ^ 2) : ∃ w : ℤ, u = w ^ 2 := by
  obtain ⟨w, hw | hw⟩ := Int.sq_of_isCoprime hc h
  · exact ⟨w, hw⟩
  · exact ⟨0, by nlinarith [sq_nonneg w]⟩

private theorem no_six (x b : ℤ) (hx : 3 ≤ x) : second x 6 + 1 ≠ b ^ 2 := by
  intro hb
  have factor : second x 6 + 1 = x ^ 2 * ((x ^ 2 - 2) * (x ^ 2 - 3)) := by
    have atThree := second_next x 2
    have atFour := second_next x 3
    have atFive := second_next x 4
    have atSix := second_next x 5
    norm_num at atThree atFour atFive atSix
    rw [atSix, atFive, atFour, atThree]
    simp [second, S_two]
    ring
  obtain ⟨w, hw⟩ := cancel_square_factor (by omega : x ≠ 0) (hb.symm.trans factor)
  have hc : IsCoprime (x ^ 2 - 2) (x ^ 2 - 3) := ⟨1, -1, by ring⟩
  have positive : 0 ≤ x ^ 2 - 2 := by
    nlinarith [mul_nonneg (show 0 ≤ x - 3 by omega) (show 0 ≤ x + 3 by omega)]
  obtain ⟨z, hz⟩ := square_of_nonneg_coprime positive hc hw
  exact not_square_trace x z hz

private theorem difference_coprime (x : ℤ) (m : ℕ) : IsCoprime (difference x m) x := by
  have next (j : ℕ) : difference x (j + 2) = x * difference x (j + 1) - difference x j := by
    have h₀ := second_next x j
    have h₁ := second_next x ((j : ℤ) + 1)
    rw [show (j : ℤ) + 1 - 1 = j by ring] at h₁
    unfold difference
    push_cast
    rw [show (j : ℤ) + 2 = (j : ℤ) + 1 + 1 by ring,
      show (j : ℤ) + 1 + 1 - 1 = (j : ℤ) + 1 by ring,
      show (j : ℤ) + 1 - 1 = j by ring]
    linear_combination h₁ - h₀
  have pairs (j : ℕ) : IsCoprime (difference x j) x ∧ IsCoprime (difference x (j + 1)) x := by
    induction j with
    | zero =>
      exact ⟨⟨1, 0, by simp [difference, second]⟩,
        ⟨-1, 1, by simp [difference, second] <;> ring⟩⟩
    | succ j ih =>
      obtain ⟨u, v, huv⟩ := ih.1
      refine ⟨ih.2, ⟨-u, v + u * difference x (j + 1), ?_⟩⟩
      rw [show j.succ + 1 = j + 2 by omega, next]
      linear_combination huv
  exact (pairs m).1

private theorem odd_index_square_factors (x b : ℤ) (hx : 3 ≤ x) (m : ℕ) (hm : 1 ≤ m)
    (h : second x (2 * (m : ℤ) + 1) + 1 = b ^ 2) :
    (∃ z : ℤ, difference x m = z ^ 2) ∧
    (∃ z : ℤ, second x ((m : ℤ) + 1) + second x m = z ^ 2) := by
  let tail := second x ((m : ℤ) + 1) + second x m
  have tailEq : tail = difference x m + x * second x m := by
    unfold tail difference
    rw [second_next x m]
    ring
  have split : second x (2 * (m : ℤ) + 1) =
      second x m * second x ((m : ℤ) + 1) - second x ((m : ℤ) - 1) * second x m := by
    simpa only [Nat.cast_succ, show (m : ℤ) + 1 - 1 = m by ring,
      show (m : ℤ) + ((m : ℤ) + 1) = 2 * (m : ℤ) + 1 by ring]
      using (second_add x m (m + 1)).1
  have cassini : second x m ^ 2 - second x ((m : ℤ) + 1) * second x ((m : ℤ) - 1) = 1 := by
    rw [second_next x m]
    linear_combination second_invariant x (m : ℤ)
  have product : difference x m * tail = b ^ 2 := by
    rw [← h, split]
    unfold difference tail
    linear_combination cassini
  have hc : IsCoprime (difference x m) (second x m) := by
    obtain ⟨u, v, huv⟩ := second_coprime_consecutive x m
    refine ⟨-v, u + v, ?_⟩
    unfold difference
    linear_combination huv
  have htail : IsCoprime (difference x m) tail := by
    obtain ⟨u, v, huv⟩ := (difference_coprime x m).mul_right hc
    refine ⟨u - v, v, ?_⟩
    rw [tailEq]
    linear_combination huv
  have prev : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have monotone := (second_positive x (by omega) (m - 1)).2
  rw [prev, show (m : ℤ) - 1 + 1 = m by ring] at monotone
  refine ⟨square_of_nonneg_coprime (sub_nonneg.mpr monotone) htail product, ?_⟩
  have positive := second_positive x (by omega) m
  have tailNonnegative : 0 ≤ tail := add_nonneg (positive.1.le.trans positive.2) positive.1.le
  apply square_of_nonneg_coprime (b := b) tailNonnegative htail.symm
  rwa [mul_comm tail (difference x m)]

private theorem no_five (x b : ℤ) (hx : 3 ≤ x) : second x 5 + 1 ≠ b ^ 2 := by
  intro hb
  obtain ⟨z, hz⟩ := (odd_index_square_factors x b hx 2 (by decide) (by simpa using hb)).1
  norm_num [difference, second, S_two] at hz
  rw [← sq_abs z] at hz
  have hn := abs_nonneg z
  by_cases above : x ≤ |z|
  · nlinarith [mul_nonneg (sub_nonneg.mpr above) (show 0 ≤ |z| + x by omega)]
  · have below : |z| ≤ x - 1 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr below) (show 0 ≤ (x - 1) + |z| by omega)]

private theorem no_square_between {p q z : ℤ} (hq : 0 ≤ q) (hl : q ^ 2 < p)
    (hu : p < (q + 1) ^ 2) : p ≠ z ^ 2 := by
  intro he
  rw [← sq_abs z] at he
  have hz := abs_nonneg z
  by_cases above : q + 1 ≤ |z|
  · nlinarith [mul_nonneg (sub_nonneg.mpr above) (show 0 ≤ |z| + (q + 1) by omega)]
  · have below : |z| ≤ q := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr below) (show 0 ≤ q + |z| by omega)]

private theorem second_three_value (x : ℤ) : second x 3 = x ^ 3 - 2 * x := by
  calc
    second x 3 = x * second x 2 - second x 1 := by simpa using second_next x 2
    _ = _ := by simp [second, S_two] <;> ring

private theorem second_four_value (x : ℤ) : second x 4 = x ^ 4 - 3 * x ^ 2 + 1 := by
  calc
    second x 4 = x * second x 3 - second x 2 := by simpa using second_next x 3
    _ = _ := by rw [second_three_value]; simp [second, S_two] <;> ring

private theorem second_odd_composition (x : ℤ) (m : ℕ) :
    second x (2 * (m : ℤ) + 1) = x * second (x ^ 2 - 2) m := by
  have pairs (j : ℕ) : second x (2 * (j : ℤ) + 1) = x * second (x ^ 2 - 2) j ∧
      second x (2 * (j : ℤ) + 3) = x * second (x ^ 2 - 2) ((j : ℤ) + 1) := by
    induction j with
    | zero =>
      constructor
      · simp [second]
      · norm_num
        rw [second_three_value]
        simp [second] <;> ring
    | succ j ih =>
      simp only [Nat.cast_succ]
      constructor
      · simpa only [show 2 * ((j : ℤ) + 1) + 1 = 2 * (j : ℤ) + 3 by ring] using ih.2
      · rw [show 2 * ((j : ℤ) + 1) + 3 = (2 * (j : ℤ) + 1) + 4 by ring,
          second_stride, show (2 * (j : ℤ) + 1) + 2 = 2 * (j : ℤ) + 3 by ring,
          ih.1, ih.2, show (j : ℤ) + 1 + 1 = (j : ℤ) + 2 by ring, second_plus_two]
        ring
  exact (pairs m).1

private theorem quartic_at_even_base (u z : ℤ) (hu : 2 ≤ |u|) :
    (2 * u) ^ 4 + (2 * u) ^ 3 - 3 * (2 * u) ^ 2 - 2 * (2 * u) + 1 ≠ z ^ 2 := by
  have su : 4 ≤ u ^ 2 := by
    rw [← sq_abs u]
    nlinarith [mul_nonneg (show 0 ≤ |u| - 2 by omega) (show 0 ≤ |u| + 2 by omega)]
  let q := (2 * u) ^ 2 + u - 2
  apply no_square_between (q := q)
  · dsimp [q]
    nlinarith [sq_nonneg (2 * u + 1)]
  · dsimp [q]
    nlinarith only [su]
  · dsimp [q]
    nlinarith only [su, sq_nonneg (u + 1)]

private theorem no_seven_even (u b : ℤ) (hu : 2 ≤ u) : second (2 * u) 7 + 1 ≠ b ^ 2 := by
  intro h
  obtain ⟨z, hz⟩ := (odd_index_square_factors (2 * u) b (by omega) 3 (by decide) (by simpa using h)).2
  change second (2 * u) 4 + second (2 * u) 3 = z ^ 2 at hz
  rw [second_four_value, second_three_value] at hz
  have hAbs : 2 ≤ |u| := by rwa [abs_of_nonneg (by omega : 0 ≤ u)]
  exact quartic_at_even_base u z hAbs (by linear_combination hz)

private theorem no_nine_even (u b : ℤ) (hu : 2 ≤ u) : second (2 * u) 9 + 1 ≠ b ^ 2 := by
  intro h
  obtain ⟨z, hz⟩ := (odd_index_square_factors (2 * u) b (by omega) 4 (by decide) (by simpa using h)).1
  change second (2 * u) 4 - second (2 * u) 3 = z ^ 2 at hz
  rw [second_four_value, second_three_value] at hz
  have hAbs : 2 ≤ |-u| := by rwa [abs_neg, abs_of_nonneg (by omega : 0 ≤ u)]
  exact quartic_at_even_base (-u) z hAbs (by linear_combination hz)

private theorem odd_second_dvd (x : ℤ) (m : ℕ) : x ∣ second x (2 * (m : ℤ) + 1) := by
  induction m with
  | zero => simp [second]
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨second x (2 * (m : ℤ) + 2) - u, ?_⟩
    simp only [Nat.cast_succ]
    rw [show 2 * ((m : ℤ) + 1) + 1 = (2 * (m : ℤ) + 2) + 1 by ring, second_next,
      show (2 * (m : ℤ) + 2) - 1 = 2 * (m : ℤ) + 1 by ring, hu]
    ring

private theorem doubled_odd_square_factors (x b : ℤ) (hx : 3 ≤ x) (m : ℕ)
    (h : second x (2 * (2 * (m : ℤ) + 1)) + 1 = b ^ 2) :
    (∃ z : ℤ, first x (2 * (m : ℤ) + 1) = x * z ^ 2) ∧
    (∃ z : ℤ, second x (2 * (m : ℤ) + 1) = x * z ^ 2) := by
  let i := 2 * (m : ℤ) + 1
  have castIndex : ((2 * m + 1 : ℕ) : ℤ) = i := by simp [i]
  obtain ⟨u, hu⟩ := odd_second_dvd x m
  change second x i = x * u at hu
  let v := 2 * u - second x (i - 1)
  have hv : first x i = x * v := by
    rw [first_eq, hu]
    unfold v
    ring
  have doubleEq : second x (2 * i) + 1 = second x i * first x i := by
    rw [show 2 * i = i + i by ring]
    simpa only [castIndex] using second_double x (2 * m + 1)
  have square : b ^ 2 = x ^ 2 * (v * u) := by
    change second x (2 * i) + 1 = b ^ 2 at h
    rw [← h, doubleEq, hu, hv]
    ring
  obtain ⟨w, hw⟩ := cancel_square_factor (by omega : x ≠ 0) square
  have hc : IsCoprime v u := by
    obtain ⟨a, c, hac⟩ := second_coprime_consecutive x i
    rw [hu] at hac
    refine ⟨-c, a * x + 2 * c, ?_⟩
    unfold v
    linear_combination hac
  have huPos : 0 < u := by
    have positive := (second_positive x (by omega) (2 * m + 1)).1
    rw [castIndex, hu] at positive
    by_contra! huNonpos
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ x) huNonpos)) positive
  have hvNonneg : 0 ≤ v := by
    by_contra! hvNeg
    linarith [mul_neg_of_neg_of_pos hvNeg huPos, sq_nonneg w]
  obtain ⟨z, hz⟩ := square_of_nonneg_coprime hvNonneg hc hw
  refine ⟨⟨z, hv.trans (congrArg (fun y : ℤ => x * y) hz)⟩, ?_⟩
  have product : u * v = w ^ 2 := (mul_comm u v).trans hw
  obtain ⟨t, ht⟩ := square_of_nonneg_coprime huPos.le hc.symm product
  exact ⟨t, hu.trans (congrArg (fun y : ℤ => x * y) ht)⟩

private theorem no_ten (x b : ℤ) (hx : 3 ≤ x) : second x 10 + 1 ≠ b ^ 2 := by
  intro h
  obtain ⟨z, hz⟩ := (doubled_odd_square_factors x b hx 2 (by simpa using h)).1
  change first x 5 = x * z ^ 2 at hz
  have atFive : second x 5 = x * second x 4 - second x 3 := by simpa using second_next x 4
  have trace : first x 5 = x * (x ^ 4 - 5 * x ^ 2 + 5) := by
    rw [first_eq, atFive, show (5 : ℤ) - 1 = 4 by decide, second_four_value, second_three_value]
    ring
  have squareValue : x ^ 4 - 5 * x ^ 2 + 5 = z ^ 2 := by
    apply mul_left_cancel₀ (by omega : x ≠ 0)
    exact trace.symm.trans hz
  have sx : 9 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ x - 3 by omega) (show 0 ≤ x + 3 by omega)]
  exact no_square_between (q := x ^ 2 - 3) (by omega) (by nlinarith only [sx])
    (by nlinarith only [sx]) squareValue

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_17434_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ a b i j ha hab hi hj heq
  by_cases hj' : j = 2
  · subst j
    have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
    have hab' : (a : ℤ) < b := by exact_mod_cast hab
    have hs : second (a : ℤ) (i : ℤ) + 1 = (b : ℤ) ^ 2 := by
      change second (a : ℤ) (i : ℤ) = second (b : ℤ) 2 at heq
      rw [heq]
      simp [second, S_two]
    have hn2 : i ≠ 2 := by
      intro h
      subst i
      norm_num [second, S_two] at hs
      nlinarith [mul_pos (show (0 : ℤ) < b - a by omega) (show (0 : ℤ) < b + a by omega)]
    have hn3 : i ≠ 3 := by
      intro h
      subst i
      exact no_three a b ha' hs
    have hn5 : i ≠ 5 := by
      intro h
      subst i
      exact no_five a b ha' hs
    have hn6 : i ≠ 6 := by
      intro h
      subst i
      exact no_six a b ha' hs
    have hn10 : i ≠ 10 := by
      intro h
      subst i
      exact no_ten a b ha' hs
    have hm : i % 4 ≠ 0 := by
      intro h
      have hi' : i = 4 * (i / 4) := by omega
      have hz : (i : ℤ) = 4 * ((i / 4 : ℕ) : ℤ) := by exact_mod_cast hi'
      rw [hz] at hs
      exact no_multiple_of_four a b (by omega) (i / 4) hs
    by_cases even : a % 2 = 0
    · have castBase : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by
        exact_mod_cast (show a = 2 * (a / 2) by omega)
      have halfGe : (2 : ℤ) ≤ ((a / 2 : ℕ) : ℤ) := by
        exact_mod_cast (show 2 ≤ a / 2 by omega)
      have hn7 : i ≠ 7 := by
        intro h
        subst i
        rw [castBase] at hs
        exact no_seven_even (a / 2 : ℕ) b halfGe hs
      have hn9 : i ≠ 9 := by
        intro h
        subst i
        rw [castBase] at hs
        exact no_nine_even (a / 2 : ℕ) b halfGe hs
      have large : 10 < i := by omega
      have halfNat : 2 ≤ a / 2 := by omega
      by_cases indexEven : i % 2 = 0
      · have index : i = 2 * (2 * (i / 4) + 1) := by omega
        have castIndex : (i : ℤ) = 2 * (2 * ((i / 4 : ℕ) : ℤ) + 1) := by exact_mod_cast index
        rw [castIndex] at hs
        obtain ⟨z, hz⟩ := (doubled_odd_square_factors a b ha' (i / 4) hs).2
        rw [second_odd_composition] at hz
        have squareValue := mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) hz
        exact (h₂.2 (a / 2) (i / 4) halfNat (by omega) z (by simpa only [← castBase] using squareValue)).elim
      · have index : i = 2 * (i / 2) + 1 := by omega
        have castIndex : (i : ℤ) = 2 * ((i / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast index
        rw [castIndex] at hs
        obtain ⟨z, hz⟩ := (odd_index_square_factors a b ha' (i / 2) (by omega) hs).2
        exact (h₂.1 (a / 2) (i / 2) halfNat (by omega) z (by simpa only [← castBase] using hz)).elim
    · have odd : a % 2 = 1 := by omega
      by_cases indexEven : i % 2 = 0
      · have index : i = 2 * (2 * (i / 4) + 1) := by omega
        have castIndex : (i : ℤ) = 2 * (2 * ((i / 4 : ℕ) : ℤ) + 1) := by exact_mod_cast index
        rw [castIndex] at hs
        obtain ⟨z, hz⟩ := (doubled_odd_square_factors a b ha' (i / 4) hs).1
        exact (h₁.2 a (i / 4) ha odd (by omega) z hz).elim
      · have index : i = 2 * (i / 2) + 1 := by omega
        have castIndex : (i : ℤ) = 2 * ((i / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast index
        rw [castIndex] at hs
        obtain ⟨z, hz⟩ := (odd_index_square_factors a b ha' (i / 2) (by omega) hs).1
        exact (h₁.1 a (i / 2) ha odd (by omega) z hz).elim
  · have hEq : second (a : ℤ) i = second (b : ℤ) j := heq
    have hOrder : j < i := ordered_indices (by omega) (by exact_mod_cast hab) (by omega) hEq
    have hIndex : i ≠ 2 * j := by
      intro h
      subst i
      push_cast at hEq
      exact no_double_index (by omega) (by omega) j (by omega) hEq
    have hDifferent : ¬ sharedPowers a b := fun shared => no_shared_powers (by omega) hOrder shared hEq
    exact h₃ a b i j ha hab (by omega) hOrder hIndex hDifferent heq

end OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1
