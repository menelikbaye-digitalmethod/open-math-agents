import FormalConjectures.ErdosProblems.«481»
import Mathlib

open Finset Filter Real

def pairs {r : ℕ} (a b : Fin r → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 1)]
  | k + 1 => (List.finRange r).flatMap fun i => (pairs a b k).map fun p => (a i * p.1 + b i, a i * p.2)

lemma pairs_fst {r : ℕ} (a b : Fin r → ℕ) (k : ℕ) :
    (pairs a b k).map Prod.fst = (Erdos481.T a b)^[k] [1] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ← ih, pairs, Erdos481.T, List.map_flatMap, Function.comp_def]

lemma pairs_bound {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i) (k : ℕ) : ∀ p ∈ pairs a b k,
    1 ≤ p.1 ∧ 0 < p.2 ∧ p.1 ≤ p.2 * (1 + k * ∑ i, b i) ∧ p.2 ≤ (∑ i, a i) ^ k := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨i, q, hq, rfl⟩
    obtain ⟨h1, h0, h2, h3⟩ := ih q hq
    have := single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ i)
    have := single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)
    have := ha i
    have h4 := Nat.mul_pos (ha i) h0
    have := Nat.mul_le_mul_left (a i) h2
    have := Nat.mul_le_mul_left (∑ i, b i) h4
    dsimp only
    refine ⟨by nlinarith, h4, by nlinarith, ?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) h3

lemma inv_sum {r : ℕ} (a b : Fin r → ℕ) (k : ℕ) :
    ((pairs a b k).map fun p => (1 : ℝ) / p.2).sum = (∑ i, (1 : ℝ) / a i) ^ k := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    simp only [one_div] at ih ⊢
    simp [pairs, List.flatMap_def, List.sum_flatten, Function.comp_def,
      List.sum_map_mul_right, List.sum_map_mul_left, ih, Fin.sum_univ_def, pow_succ]

theorem OMA.solution : type_of% @Erdos481.erdos_481 := by
  intro r a b ha hab
  by_contra! h
  set S := ∑ i, (1 : ℝ) / a i
  set A := ∑ i, a i
  set B := ∑ i, b i
  have hA : 0 < A := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [S] at hab; linarith
    · exact (ha ⟨0, hr⟩).trans_le (single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ _))
  have key (k : ℕ) : S ^ k ≤ (1 + k * B) * (1 + k * B + k * A) := by
    have hpos : (0 : ℝ) < 1 + k * B := by positivity
    have hl : S ^ k / (1 + k * B) ≤ (((Erdos481.T a b)^[k] [1]).map fun x : ℕ => (1 : ℝ) / x).sum := by
      rw [← pairs_fst, List.map_map, ← inv_sum a b k, div_eq_mul_inv, mul_comm, ← List.sum_map_mul_left]
      refine List.sum_le_sum fun p hp => ?_
      obtain ⟨h1, -, h2, -⟩ := pairs_bound a b ha k p hp
      rw [inv_mul_eq_div, div_div, Function.comp_apply]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h2)
    have hu : (((Erdos481.T a b)^[k] [1]).map fun x : ℕ => (1 : ℝ) / x).sum ≤
        harmonic (A ^ k * (1 + k * B)) := by
      rw [← List.sum_toFinset _ (h k), harmonic_eq_sum_Icc]
      push_cast
      simp only [one_div]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
      rw [List.mem_toFinset, ← pairs_fst, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨h1, -, h2, h3⟩ := pairs_bound a b ha k p hp
      exact mem_Icc.2 ⟨h1, h2.trans (Nat.mul_le_mul_right _ h3)⟩
    have := (hl.trans hu).trans (harmonic_le_one_add_log _)
    push_cast at this
    rw [log_mul (by positivity) hpos.ne', log_pow, div_le_iff₀ hpos] at this
    have hlogA := log_le_sub_one_of_pos (show (0 : ℝ) < A by exact_mod_cast hA)
    have hlogB := log_le_sub_one_of_pos hpos
    have : 1 + (k * log A + log (1 + k * B)) ≤ 1 + k * B + k * A := by
      nlinarith [mul_le_mul_of_nonneg_left hlogA (Nat.cast_nonneg k)]
    nlinarith [mul_le_mul_of_nonneg_right this hpos.le]
  obtain ⟨k, hk, hk1⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt 2 hab).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / ((1 + B) * (1 + A + B)) by positivity))).and
    (eventually_ge_atTop 1)).exists
  have := key k
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  nlinarith [mul_le_mul (show 1 + k * (B : ℝ) ≤ k * (1 + B) by nlinarith)
    (show 1 + k * (B : ℝ) + k * A ≤ k * (1 + A + B) by nlinarith) (by positivity) (by positivity)]
