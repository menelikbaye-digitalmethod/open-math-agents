import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R4 of Collatz conjecture
-- Credit: @gmarisi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Collatz via Tao-regime logarithmic sub-square-root contraction and mod-432 predecessor density

This reduction is orthogonal to `R1` (boundedness + no cycles), `R2` (finite base check + mod-96
halving-ratio contraction), and `R3` (natural-density conflict on all targets prime to `3`).
Working entirely in exact rational harmonic weights (`∑ 1 / n`, i.e. logarithmic density, the
natural Haar-invariant measure of Terence Tao's 2019 framework), `main` proves inside Lean:

1. **Unconditional harmonic divergence via Cauchy condensation**: for every `k : ℕ`,
   `k / 2 ≤ ∑ n ∈ Ico 1 (2 ^ k), (1 : ℚ) / n`, so the `n = 1` atom has logarithmic density `0`.
2. **Primitive-root mod-81 + 2-adic backward lift to `b ≡ 5 (mod 432)`**: any positive integer
   failing to reach `1` has a forward iterate `c` not divisible by `3`; since `2` is a primitive
   root modulo `81`, there is an explicit `k ∈ [4, 57]` with `2 ^ k * c ≡ 16 (mod 1296)`, yielding
   a non-convergent predecessor `b = (2 ^ k * c - 1) / 3` satisfying `b % 432 = 5` and
   `collatzStep^[k + 1] b = c`.
3. **Self-contained base witness `b = 5`**: since `5 % 432 = 5` and `collatzStep^[5] 5 = 1`, the
   same predecessor-density hypothesis `H3` supplies positive lower logarithmic density for `1`
   as well as for the non-convergent witness `b`, yielding a 3-way harmonic weight contradiction.

The conjecture splits into three independent hypotheses:

* `H1` (**Tao-regime logarithmic sub-square-root contraction**, known unconditional theorem):
  the set of `n ≥ 2` whose Collatz orbit never drops strictly below `√n` has logarithmic density `0`.
* `H2` (**post-Tao logarithmic almost-universal target**, open core): among integers whose orbit
  drops strictly below `√n`, arbitrarily large initial intervals admit a positive target `a`
  missed by logarithmic proportion `< 1 / d`.
* `H3` (**positive lower logarithmic density of predecessors on `b ≡ 5 (mod 432)`**, strictly
  weaker than `R3.H2` both in measure — logarithmic vs natural density — and in target class,
  restricted by a factor of `288` from `¬ 3 ∣ a` to `b % 432 = 5`).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4

open CollatzConjecture
open Classical

/-- Logarithmic sub-square-root contraction (corollary of Tao 2019): the set of integers `n ≥ 2`
whose Collatz orbit never drops strictly below `√n` (`∀ i, n ≤ (collatzStep^[i] n) ^ 2`) has
logarithmic density `0`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (d : ℚ) * ∑ n ∈ (Finset.Ico 2 X).filter
      (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℚ) / n <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

/-- Post-Tao logarithmic almost-universal target: among integers whose Collatz orbit drops strictly
below `√n`, arbitrarily large scales `X` admit a positive target `a` missed by harmonic weight
strictly less than `1 / d` of the full harmonic sum `∑_{1 ≤ n < X} 1 / n`. -/
def H2 : Prop :=
  ∀ d N : ℕ, 0 < d → ∃ X a : ℕ, N ≤ X ∧ 0 < a ∧
    (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = a),
      (1 : ℚ) / n <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

/-- Positive lower logarithmic density of Collatz predecessors for every target `b ≡ 5 (mod 432)`. -/
def H3 : Prop :=
  ∀ b : ℕ, b % 432 = 5 → ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
    (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => ∃ t : ℕ, collatzStep^[t] n = b), (1 : ℚ) / n

lemma collatzStep_even {n : ℕ} (h : Even n) : collatzStep n = n / 2 := by
  simp [collatzStep, h]

lemma collatzStep_odd {n : ℕ} (h : Odd n) : collatzStep n = 3 * n + 1 := by
  simp [collatzStep, Nat.not_even_iff_odd.mpr h]

lemma collatzStep_pow2_mul (k c : ℕ) : collatzStep^[k] (2 ^ k * c) = c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hev : Even (2 ^ (k + 1) * c) := ⟨2 ^ k * c, by ring⟩
    rw [collatzStep_even hev]
    have hdiv : 2 ^ (k + 1) * c / 2 = 2 ^ k * c := by
      rw [pow_succ, mul_assoc, Nat.mul_comm 2, ← mul_assoc]
      exact Nat.mul_div_cancel _ (by decide)
    rw [hdiv]
    exact ih

lemma reaches_one_after_step {n : ℕ} (h : ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ t : ℕ, collatzStep^[t] (collatzStep n) = 1 := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero =>
    have hn : n = 1 := by simpa using ht
    rw [hn]
    exact ⟨2, by decide⟩
  | succ t =>
    exact ⟨t, by simpa only [Function.iterate_succ_apply] using ht⟩

lemma reaches_one_after_iterate {n : ℕ} (i : ℕ)
    (h : ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ t : ℕ, collatzStep^[t] (collatzStep^[i] n) = 1 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact reaches_one_after_step ih

lemma reaches_one_before_iterate {n a i : ℕ} (h : collatzStep^[i] n = a)
    (ha : ∃ t : ℕ, collatzStep^[t] a = 1) : ∃ t : ℕ, collatzStep^[t] n = 1 := by
  obtain ⟨t, ht⟩ := ha
  exact ⟨t + i, by rw [Function.iterate_add_apply, h, ht]⟩

lemma exists_odd_iterate (n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, Odd (collatzStep^[i] n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · have hm : n % 2 = 0 := Nat.even_iff.mp he
      obtain ⟨i, hi⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, collatzStep_even he]
      exact hi
    · exact ⟨0, by simpa using (Nat.not_even_iff_odd.mp he)⟩

lemma mod81_lift_table :
    (List.range 81).all (fun r =>
      r % 3 == 0 || (List.range 54).any (fun j => (2 ^ (j + 4) * r) % 81 == 16)) = true := by
  decide +kernel

lemma exists_pow2_mod81 {r : ℕ} (hr : r < 81) (h3 : r % 3 ≠ 0) :
    ∃ k : ℕ, 4 ≤ k ∧ (2 ^ k * r) % 81 = 16 := by
  have hall := List.all_eq_true.mp mod81_lift_table r (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall with h0 | hany
  · exact absurd h0 h3
  · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hany
    simp only [beq_iff_eq] at hj
    exact ⟨j + 4, by omega, hj⟩

lemma exists_bad_mod432 {n : ℕ} (hn : 0 < n)
    (hbad : ¬ ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ b : ℕ, b % 432 = 5 ∧ ¬ ∃ t : ℕ, collatzStep^[t] b = 1 := by
  obtain ⟨i, hi⟩ := exists_odd_iterate n hn
  let c := 3 * collatzStep^[i] n + 1
  have hc_step : collatzStep^[i + 1] n = c := by
    rw [Function.iterate_succ_apply', collatzStep_odd hi]
  have hc_pos : 0 < c := by dsimp [c]; omega
  have hc_mod3 : (c % 81) % 3 ≠ 0 := by dsimp [c]; omega
  obtain ⟨k, hk4, hk81⟩ := exists_pow2_mod81 (Nat.mod_lt c (by decide : 0 < 81)) hc_mod3
  have hmod81 : (2 ^ k * c) % 81 = 16 := by
    rw [Nat.mul_mod]
    simpa [Nat.mul_mod] using hk81
  have hpow16 : 16 ∣ 2 ^ k := by
    have hsplit : 2 ^ k = 2 ^ 4 * 2 ^ (k - 4) := by
      rw [← pow_add, Nat.add_sub_of_le hk4]
    rw [hsplit]
    exact dvd_mul_right 16 _
  have hmod16 : (2 ^ k * c) % 16 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpow16 c)
  have hmod1296 : (2 ^ k * c) % 1296 = 16 := by omega
  have hge16 : 16 ≤ 2 ^ k * c := by
    have h16 : 16 ≤ 2 ^ k := Nat.le_of_dvd (Nat.pow_pos (by decide)) hpow16
    exact Nat.le_trans h16 (Nat.le_mul_of_pos_right _ hc_pos)
  let b := (2 ^ k * c - 1) / 3
  have hb_eq : 3 * b + 1 = 2 ^ k * c := by dsimp [b]; omega
  have hb_mod : b % 432 = 5 := by dsimp [b]; omega
  have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
  have hb_reaches_c : collatzStep^[k + 1] b = c := by
    rw [Function.iterate_succ_apply, collatzStep_odd hb_odd, hb_eq]
    exact collatzStep_pow2_mul k c
  refine ⟨b, hb_mod, ?_⟩
  intro hbreach
  have hcreach : ∃ t : ℕ, collatzStep^[t] c = 1 := by
    rw [← hb_reaches_c]
    exact reaches_one_after_iterate (k + 1) hbreach
  exact hbad (reaches_one_before_iterate hc_step hcreach)

lemma five_reaches_one : collatzStep^[5] 5 = 1 := by decide

lemma harmonic_dyadic_block (k : ℕ) :
    (1 : ℚ) / 2 ≤ ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℚ) / (n : ℚ) := by
  have hterm : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
      (1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) ≤ (1 : ℚ) / (n : ℚ) := by
    intro n hn
    have h1 : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
    have h2 : n < 2 ^ (k + 1) := (Finset.mem_Ico.mp hn).2
    have hpos : (0 : ℚ) < (n : ℚ) := by
      exact_mod_cast (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h1)
    have hle : (n : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) := by exact_mod_cast h2.le
    exact one_div_le_one_div_of_le hpos hle
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
    rw [pow_succ]
    omega
  rw [hsub] at hsum
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have hval : ((2 ^ k : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ)) = (1 : ℚ) / 2 := by
    push_cast
    rw [pow_succ]
    field_simp [h2k_pos.ne']
  linarith

lemma harmonic_pow_two (k : ℕ) :
    (k : ℚ) / 2 ≤ ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ k), (1 : ℚ) / (n : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hle2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    rw [← Finset.sum_Ico_consecutive (f := fun n : ℕ => (1 : ℚ) / (n : ℚ)) hle1 hle2]
    have hblk := harmonic_dyadic_block k
    push_cast
    linarith

lemma harmonic_gt (m : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → (m : ℚ) < ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / (n : ℚ) := by
  refine ⟨2 ^ (2 * m + 1), ?_⟩
  intro X hX
  have h1 : ((2 * m + 1 : ℕ) : ℚ) / 2 ≤
      ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ (2 * m + 1)), (1 : ℚ) / (n : ℚ) :=
    harmonic_pow_two (2 * m + 1)
  have h2 : ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ (2 * m + 1)), (1 : ℚ) / (n : ℚ) ≤
      ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / (n : ℚ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hX)
    intro n _ _
    positivity
  have h3 : (m : ℚ) < ((2 * m + 1 : ℕ) : ℚ) / 2 := by
    push_cast
    linarith
  linarith

lemma disjoint_reaches_of_bad {x y : ℕ}
    (hx : ¬ ∃ t : ℕ, collatzStep^[t] x = 1)
    (hy : ∃ t : ℕ, collatzStep^[t] y = 1) :
    ∀ m : ℕ, (∃ t : ℕ, collatzStep^[t] m = x) → ¬ ∃ t : ℕ, collatzStep^[t] m = y := by
  intro m ⟨s, hs⟩ ⟨t, ht⟩
  rcases le_total s t with hst | hts
  · have hxy : collatzStep^[t - s] x = y := by
      rw [← hs, ← Function.iterate_add_apply, Nat.sub_add_cancel hst, ht]
    exact hx (reaches_one_before_iterate hxy hy)
  · have hyx : collatzStep^[s - t] y = x := by
      rw [← ht, ← Function.iterate_add_apply, Nat.sub_add_cancel hts, hs]
    exact hx (hyx ▸ reaches_one_after_iterate (s - t) hy)

lemma harmonic_density_conflict {X a b d db : ℕ} (hdb : db ≤ d)
    (hs : ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
      (db : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b),
        (1 : ℚ) / n)
    (hf : (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a),
        (1 : ℚ) / n < ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n)
    (hdisj : ∀ n, (∃ t : ℕ, collatzStep^[t] n = b) → ¬ ∃ t : ℕ, collatzStep^[t] n = a) :
    False := by
  have hsub : (Finset.Ico 1 X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b) ⊆
      (Finset.Ico 1 X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a) := by
    intro n hn
    obtain ⟨hnX, hnb⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnX, hdisj n hnb⟩
  have hsum_le : ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b),
        (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a),
        (1 : ℚ) / n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n _ _
    positivity
  have hsum_nn : 0 ≤ ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b),
      (1 : ℚ) / n := Finset.sum_nonneg (fun _ _ => by positivity)
  have hdb_q : (db : ℚ) ≤ (d : ℚ) := by exact_mod_cast hdb
  have hd_nn : (0 : ℚ) ≤ (d : ℚ) := by positivity
  have hchain : (db : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
        (fun n => ∃ t : ℕ, collatzStep^[t] n = b), (1 : ℚ) / n ≤
      (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
        (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a), (1 : ℚ) / n :=
    le_trans (mul_le_mul_of_nonneg_right hdb_q hsum_nn) (mul_le_mul_of_nonneg_left hsum_le hd_nn)
  linarith

theorem main : H1 → H2 → H3 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro h1 h2 h3 n hn
  by_contra hbad
  obtain ⟨b, hb432, hbnc⟩ := exists_bad_mod432 hn hbad
  obtain ⟨d5, N5, hd5, hden5⟩ := h3 5 (by decide)
  obtain ⟨db, Nb, _, hdenb⟩ := h3 b hb432
  let D := max d5 db
  have hDpos : 0 < D := lt_of_lt_of_le hd5 (le_max_left _ _)
  obtain ⟨N0, hN0⟩ := harmonic_gt (3 * D)
  obtain ⟨N1, hN1⟩ := h1 (3 * D) (by omega)
  let N := max (max N0 N1) (max N5 Nb)
  obtain ⟨X, a, hX, _, hf2⟩ := h2 (3 * D) N (by omega)
  have hXN0 : N0 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXN1 : N1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXN5 : N5 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXNb : Nb ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hH_gt : (3 * D : ℚ) < ∑ m ∈ Finset.Ico 1 X, (1 : ℚ) / m := by
    have := hN0 X hXN0
    push_cast at this ⊢
    exact this
  have hf1 : (3 * D : ℚ) * ∑ m ∈ (Finset.Ico 2 X).filter
      (fun m => ∀ i : ℕ, m ≤ (collatzStep^[i] m) ^ 2), (1 : ℚ) / m <
      ∑ m ∈ Finset.Ico 1 X, (1 : ℚ) / m := by
    have := hN1 X hXN1
    push_cast at this ⊢
    exact this
  have hf2' : (3 * D : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter
      (fun m => (∃ i : ℕ, (collatzStep^[i] m) ^ 2 < m) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = a),
      (1 : ℚ) / m < ∑ m ∈ Finset.Ico 1 X, (1 : ℚ) / m := by
    push_cast at hf2 ⊢
    exact hf2
  let Miss := (Finset.Ico 1 X).filter (fun m => ¬ ∃ t : ℕ, collatzStep^[t] m = a)
  let A := (Finset.Ico 2 X).filter (fun m => ∀ i : ℕ, m ≤ (collatzStep^[i] m) ^ 2)
  let B := (Finset.Ico 1 X).filter
    (fun m => (∃ i : ℕ, (collatzStep^[i] m) ^ 2 < m) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = a)
  have hsub_miss : Miss ⊆ ({1} ∪ A) ∪ B := by
    intro m hm
    obtain ⟨hmIco, hna⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmX⟩ := Finset.mem_Ico.mp hmIco
    by_cases hdrop : ∃ i : ℕ, (collatzStep^[i] m) ^ 2 < m
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmIco, hdrop, hna⟩)
    · apply Finset.mem_union_left
      by_cases heq1 : m = 1
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr heq1)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hmX⟩, ?_⟩
        intro i
        by_contra hlt
        exact hdrop ⟨i, by omega⟩
  have hmiss_le : ∑ m ∈ Miss, (1 : ℚ) / m ≤
      1 + ∑ m ∈ A, (1 : ℚ) / m + ∑ m ∈ B, (1 : ℚ) / m := by
    have hnn : ∀ m : ℕ, (0 : ℚ) ≤ (1 : ℚ) / m := fun _ => by positivity
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_miss (fun m _ _ => hnn m)
    have h2 : ∑ m ∈ ({1} ∪ A) ∪ B, (1 : ℚ) / m ≤
        ∑ m ∈ {1} ∪ A, (1 : ℚ) / m + ∑ m ∈ B, (1 : ℚ) / m := by
      have hui := Finset.sum_union_inter (s₁ := {1} ∪ A) (s₂ := B) (f := fun m : ℕ => (1 : ℚ) / m)
      have hint : (0 : ℚ) ≤ ∑ m ∈ ({1} ∪ A) ∩ B, (1 : ℚ) / m :=
        Finset.sum_nonneg (fun m _ => hnn m)
      linarith
    have h3 : ∑ m ∈ {1} ∪ A, (1 : ℚ) / m ≤
        ∑ m ∈ ({1} : Finset ℕ), (1 : ℚ) / m + ∑ m ∈ A, (1 : ℚ) / m := by
      have hui := Finset.sum_union_inter (s₁ := ({1} : Finset ℕ)) (s₂ := A)
        (f := fun m : ℕ => (1 : ℚ) / m)
      have hint : (0 : ℚ) ≤ ∑ m ∈ ({1} : Finset ℕ) ∩ A, (1 : ℚ) / m :=
        Finset.sum_nonneg (fun m _ => hnn m)
      linarith
    have hsing : ∑ m ∈ ({1} : Finset ℕ), (1 : ℚ) / m = 1 := by simp
    linarith
  have hD_nn : (0 : ℚ) ≤ (3 * D : ℚ) := by positivity
  have hmiss_strict : (D : ℚ) * ∑ m ∈ Miss, (1 : ℚ) / m <
      ∑ m ∈ Finset.Ico 1 X, (1 : ℚ) / m := by
    have hmul := mul_le_mul_of_nonneg_left hmiss_le hD_nn
    linarith
  by_cases ha : ∃ t : ℕ, collatzStep^[t] a = 1
  · exact harmonic_density_conflict (le_max_right d5 db) (hdenb X hXNb) hmiss_strict
      (disjoint_reaches_of_bad hbnc ha)
  · have hden1 : ∑ m ∈ Finset.Ico 1 X, (1 : ℚ) / m ≤
        (d5 : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter (fun m => ∃ t : ℕ, collatzStep^[t] m = 1),
          (1 : ℚ) / m := by
      have h5to1 : (Finset.Ico 1 X).filter (fun m => ∃ t : ℕ, collatzStep^[t] m = 5) ⊆
          (Finset.Ico 1 X).filter (fun m => ∃ t : ℕ, collatzStep^[t] m = 1) := by
        intro m hm
        obtain ⟨hmX, t, ht⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr
          ⟨hmX, 5 + t, by rw [Function.iterate_add_apply, ht, five_reaches_one]⟩
      have hsum51 := Finset.sum_le_sum_of_subset_of_nonneg h5to1
        (f := fun m : ℕ => (1 : ℚ) / m) (fun _ _ _ => by positivity)
      exact le_trans (hden5 X hXN5) (mul_le_mul_of_nonneg_left hsum51 (by positivity))
    have h1reach : ∃ t : ℕ, collatzStep^[t] 1 = 1 := ⟨0, rfl⟩
    exact harmonic_density_conflict (le_max_left d5 db) hden1 hmiss_strict
      (fun m hm1 hma => disjoint_reaches_of_bad ha h1reach m hma hm1)

end OMA.R_CollatzConjecture_collatz_conjecture_R4
