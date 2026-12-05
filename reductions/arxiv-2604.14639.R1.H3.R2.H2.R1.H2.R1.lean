import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1
import Mathlib

/-!
# Reduction of arxiv-2604.14639.R1.H3.R2.H2.R1.H2 (the a = 1 window no-tie step)

Target: for `l ≥ 1`, `a = 1`, `m ≥ 2`, and `r ∈ {c - 1, c}` where `c = (m + 3) / 3`,
prove `x m l (1 : ℝ) r ≠ x m l (1 : ℝ) (r + 1)`.

Proved completely in this reduction:
* `nat_of_x_eq`: clears denominators and converts `x m l 1 r = x m l 1 (r + 1)` into a
  pure natural-number identity.
* Left boundary `r = c - 1` with `m % 3 = 2` (all `l ≥ 1`): strict ascent via
  `OMA.R_arxiv_2604_14639_R1_H3_R2.ascent`.
* Left boundary `r = c - 1` with `m % 3 = 1` and `l = 1` (all `m = 3k + 1 ≥ 4`):
  strict ascent via the exact geometric prefix bound
  `(k + 2) * ∑ i < k, C(3k + 1, i) < k * C(3k + 1, k)`.

Remaining pure-`ℕ` hypotheses:
* `H1`: strict descent at the right boundary `r = c = (m + 3) / 3` for all `l ≥ 1`, `m ≥ 2`.
* `H2`: no tie at the left boundary `r = k`, `m = 3k` for all `l ≥ 1`, `k ≥ 1`.
* `H3`: no tie at the left boundary `r = k`, `m = 3k + 1` for all `l ≥ 2`, `k ≥ 1`.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ l m : ℕ, 0 < l → 2 ≤ m →
  (∑ i ∈ Finset.range ((m + 3) / 3 + 2), (m.choose i) ^ l) *
      (∑ i ∈ Finset.range ((m + 3) / 3 + 1), (((m + 3) / 3).choose i) ^ l) <
    (∑ i ∈ Finset.range ((m + 3) / 3 + 1), (m.choose i) ^ l) *
      (∑ i ∈ Finset.range ((m + 3) / 3 + 2), (((m + 3) / 3 + 1).choose i) ^ l)

def H2 : Prop := ∀ l k : ℕ, 0 < l → 1 ≤ k →
  (∑ i ∈ Finset.range (k + 1), ((3 * k).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ Finset.range (k + 2), ((3 * k).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l)

def H3 : Prop := ∀ l k : ℕ, 2 ≤ l → 1 ≤ k →
  (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l)

lemma nat_of_x_eq (m l r : ℕ) (h : x m l (1 : ℝ) r = x m l (1 : ℝ) (r + 1)) :
    (∑ i ∈ Finset.range (r + 1), (m.choose i) ^ l) *
        (∑ i ∈ Finset.range (r + 2), ((r + 1).choose i) ^ l) =
      (∑ i ∈ Finset.range (r + 2), (m.choose i) ^ l) *
        (∑ i ∈ Finset.range (r + 1), (r.choose i) ^ l) := by
  have hD1 : (0 : ℝ) < ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
    OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l r
  have hD2 : (0 : ℝ) < ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
    OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l (r + 1)
  unfold x at h
  rw [div_eq_div_iff hD1.ne' hD2.ne'] at h
  simp only [one_pow, mul_one] at h
  exact_mod_cast h

lemma choose_prefix_bound (k : ℕ) (hk : 1 ≤ k) : ∀ j : ℕ, j ≤ k →
    (k + 2) * ∑ i ∈ Finset.range j, (3 * k + 1).choose i < k * (3 * k + 1).choose j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.choose_zero_right, mul_one]
    omega
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    rw [Finset.sum_range_succ, mul_add]
    have hstep : (2 * k + 2) * (3 * k + 1).choose j ≤ k * (3 * k + 1).choose (j + 1) := by
      have hch := Nat.choose_succ_right_eq (3 * k + 1) j
      have hsub : 2 * k + 2 ≤ 3 * k + 1 - j := by omega
      have h1 : (2 * k + 2) * (j + 1) ≤ k * (3 * k + 1 - j) := by nlinarith
      have h2 : (2 * k + 2) * (3 * k + 1).choose j * (j + 1) ≤
          k * (3 * k + 1).choose (j + 1) * (j + 1) := by
        calc (2 * k + 2) * (3 * k + 1).choose j * (j + 1)
            = (2 * k + 2) * (j + 1) * (3 * k + 1).choose j := by ring
          _ ≤ k * (3 * k + 1 - j) * (3 * k + 1).choose j := Nat.mul_le_mul_right _ h1
          _ = k * ((3 * k + 1).choose j * (3 * k + 1 - j)) := by ring
          _ = k * ((3 * k + 1).choose (j + 1) * (j + 1)) := by rw [← hch]
          _ = k * (3 * k + 1).choose (j + 1) * (j + 1) := by ring
      exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos j)
    linarith

lemma choose_sum_lt_mod1 (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1), (3 * k + 1).choose i < (3 * k + 1).choose (k + 1) := by
  have hpre := choose_prefix_bound k hk k le_rfl
  rw [Finset.sum_range_succ]
  have h1 : (k + 2) * (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k) <
      (2 * k + 2) * (3 * k + 1).choose k := by
    rw [mul_add]; linarith
  have hch := Nat.choose_succ_right_eq (3 * k + 1) k
  have hsub : 3 * k + 1 - k = 2 * k + 1 := by omega
  rw [hsub] at hch
  have hpos : 0 < (3 * k + 1).choose k := Nat.choose_pos (by omega)
  have h2 : (2 * k + 2) * (k + 1) < (2 * k + 1) * (k + 2) := by nlinarith
  have h3 : (k + 2) * (k + 1) *
        (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k) <
      (k + 2) * (k + 1) * (3 * k + 1).choose (k + 1) := by
    calc (k + 2) * (k + 1) *
            (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k)
        = (k + 1) * ((k + 2) *
            (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k)) := by ring
      _ < (k + 1) * ((2 * k + 2) * (3 * k + 1).choose k) :=
          Nat.mul_lt_mul_of_pos_left h1 (Nat.succ_pos k)
      _ = (2 * k + 2) * (k + 1) * (3 * k + 1).choose k := by ring
      _ < (2 * k + 1) * (k + 2) * (3 * k + 1).choose k := Nat.mul_lt_mul_of_pos_right h2 hpos
      _ = (k + 2) * ((3 * k + 1).choose k * (2 * k + 1)) := by ring
      _ = (k + 2) * ((3 * k + 1).choose (k + 1) * (k + 1)) := by rw [← hch]
      _ = (k + 2) * (k + 1) * (3 * k + 1).choose (k + 1) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

lemma no_tie_l1_mod1 (k : ℕ) (hk : 1 ≤ k) :
    x (3 * k + 1) 1 (1 : ℝ) k ≠ x (3 * k + 1) 1 (1 : ℝ) (k + 1) := by
  intro heq
  have hnat := nat_of_x_eq (3 * k + 1) 1 k heq
  simp only [pow_one] at hnat
  rw [Nat.sum_range_choose, Nat.sum_range_choose, Finset.sum_range_succ _ (k + 1)] at hnat
  have hlt := choose_sum_lt_mod1 k hk
  have hpow : 0 < 2 ^ k := by positivity
  rw [pow_succ] at hnat
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 h3 l a m r hl ha hm hr1 hr2
  subst ha
  simp only [one_mul, mul_one, show (1 : ℕ) + 2 = 3 by rfl, Nat.cast_one] at hr1 hr2 ⊢
  by_cases hrc : r = (m + 3) / 3
  · subst hrc
    intro heq
    have hnat := nat_of_x_eq m l ((m + 3) / 3) heq
    have hlt := h1 l m hl hm
    omega
  · have hrm : r + 1 = (m + 3) / 3 := by omega
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · have hk1 : 1 ≤ r := by omega
      have hmeq : m = 3 * r := by omega
      subst hmeq
      intro heq
      exact h2 l r hl hk1 (nat_of_x_eq (3 * r) l r heq)
    · have hk1 : 1 ≤ r := by omega
      have hmeq : m = 3 * r + 1 := by omega
      subst hmeq
      by_cases hl1 : l = 1
      · subst hl1
        exact no_tie_l1_mod1 r hk1
      · intro heq
        exact h3 l r (by omega) hk1 (nat_of_x_eq (3 * r + 1) l r heq)
    · have hlt := OMA.R_arxiv_2604_14639_R1_H3_R2.ascent l 1 m r hl one_pos (by omega)
      simp only [Nat.cast_one] at hlt
      exact hlt.ne

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1
