import OMAStatements.S_oeis_a212855
import Mathlib

/-!
Proof of the empirical column recurrences of OEIS A212855 for k = 1..5.

Method: by inclusion-exclusion over the set t of adjacent column pairs j, j+1 forced to be increasing in
every row, T(n, k) = Σ_t (-1)^|t| N(k, t)^n, where N(k, t) is the number of permutations of 0..k-1
increasing at every pair of t (the rows are independent). Each N(k, t) is a root of the characteristic
polynomial of the stated recurrence (checked by evaluation), so T(n, k) satisfies the recurrence.
-/

namespace OMA.Helpers_a212855

open Finset OMA.S_oeis_a212855

/-- the permutation `π` is increasing at the pair `j, j + 1` -/
def asc {k : ℕ} (π : Equiv.Perm (Fin k)) (j : ℕ) : Prop :=
  if hj : j + 1 < k then π ⟨j, by omega⟩ < π ⟨j + 1, hj⟩ else False

instance {k : ℕ} (π : Equiv.Perm (Fin k)) (j : ℕ) : Decidable (asc π j) := by
  unfold asc; split_ifs <;> infer_instance

/-- the arrays all of whose rows are increasing at the pair `j, j + 1` -/
def SA (n k : ℕ) (j : ℕ) : Finset (Fin n → Equiv.Perm (Fin k)) := univ.filter fun x => ∀ i, asc (x i) j

/-- the number of permutations increasing at every pair of `t` -/
def N (k : ℕ) (t : Finset ℕ) : ℕ := (univ.filter fun π : Equiv.Perm (Fin k) => ∀ j ∈ t, asc π j).card

theorem T_eq_card (n k : ℕ) : T n k = ((range (k - 1)).inf fun j => (SA n k j)ᶜ).card := by
  classical
  unfold T
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_inf, mem_range, mem_compl, SA]
  constructor
  · intro h j hj hall
    exact h j (by omega) fun i => by have := hall i; unfold asc at this; rwa [dif_pos (by omega)] at this
  · intro h j hj hall
    exact h j (by omega) fun i => by unfold asc; rw [dif_pos hj]; exact hall i

theorem card_inter (n k : ℕ) (t : Finset ℕ) : (t.inf (SA n k)).card = N k t ^ n := by
  have e : t.inf (SA n k) = Fintype.piFinset fun _ : Fin n =>
      univ.filter fun π : Equiv.Perm (Fin k) => ∀ j ∈ t, asc π j := by
    ext x
    simp only [mem_inf, SA, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h i j hj => h j hj i, fun h j hj i => h i j hj⟩
  rw [e, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  rfl

theorem T_formula (n k : ℕ) :
    (T n k : ℤ) = ∑ t ∈ (range (k - 1)).powerset, (-1 : ℤ) ^ t.card * (N k t : ℤ) ^ n := by
  rw [T_eq_card, inclusion_exclusion_card_inf_compl]
  refine sum_congr rfl fun t _ => ?_
  rw [card_inter]; push_cast; ring

theorem rec_gen (k d : ℕ) (c : ℕ → ℤ)
    (hroot : ∀ t ∈ (range (k - 1)).powerset, (N k t : ℤ) ^ d = ∑ i ∈ range d, c i * (N k t : ℤ) ^ (d - 1 - i))
    (m : ℕ) : (T (m + d) k : ℤ) = ∑ i ∈ range d, c i * T (m + d - 1 - i) k := by
  simp only [T_formula, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [pow_add, hroot t ht, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  rw [show m + d - 1 - i = m + (d - 1 - i) by omega, pow_add]
  ring

theorem root1 : ∀ t ∈ (range (1 - 1)).powerset, (N 1 t : ℤ) ^ 1 = ∑ i ∈ range 1, ([1] : List ℤ).getD i 0 *
    (N 1 t : ℤ) ^ (1 - 1 - i) := by decide +kernel

theorem root2 : ∀ t ∈ (range (2 - 1)).powerset, (N 2 t : ℤ) ^ 2 = ∑ i ∈ range 2, ([3, -2] : List ℤ).getD i 0 *
    (N 2 t : ℤ) ^ (2 - 1 - i) := by decide +kernel

theorem root3 : ∀ t ∈ (range (3 - 1)).powerset, (N 3 t : ℤ) ^ 3 = ∑ i ∈ range 3, ([10, -27, 18] : List ℤ).getD i 0 *
    (N 3 t : ℤ) ^ (3 - 1 - i) := by decide +kernel

theorem root4 : ∀ t ∈ (range (4 - 1)).powerset, (N 4 t : ℤ) ^ 5 =
    ∑ i ∈ range 5, ([47, -718, 4416, -10656, 6912] : List ℤ).getD i 0 * (N 4 t : ℤ) ^ (5 - 1 - i) := by decide +kernel

theorem root5 : ∀ t ∈ (range (5 - 1)).powerset, (N 5 t : ℤ) ^ 7 =
    ∑ i ∈ range 7, ([246, -20545, 751800, -12911500, 100380000, -304200000, 216000000] : List ℤ).getD i 0 *
      (N 5 t : ℤ) ^ (7 - 1 - i) := by decide +kernel







end OMA.Helpers_a212855

open OMA.Helpers_a212855 in
theorem OMA.solution : type_of% @OMA.S_oeis_a212855.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := rec_gen 1 1 _ root1 m
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_succ, List.getD_cons_zero,
      show m + 1 - 1 - 0 = m + 0 by omega] at h
    simp only [Nat.reduceSubDiff]
    linear_combination h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := rec_gen 2 2 _ root2 m
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_succ, List.getD_cons_zero,
      show m + 2 - 1 - 0 = m + 1 by omega, show m + 2 - 1 - 1 = m + 0 by omega] at h
    simp only [Nat.reduceSubDiff]
    linear_combination h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h := rec_gen 3 3 _ root3 m
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_succ, List.getD_cons_zero,
      show m + 3 - 1 - 0 = m + 2 by omega, show m + 3 - 1 - 1 = m + 1 by omega, show m + 3 - 1 - 2 = m + 0 by omega] at h
    simp only [Nat.reduceSubDiff]
    linear_combination h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := rec_gen 4 5 _ root4 m
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_succ, List.getD_cons_zero,
      show m + 5 - 1 - 0 = m + 4 by omega, show m + 5 - 1 - 1 = m + 3 by omega, show m + 5 - 1 - 2 = m + 2 by omega, show m + 5 - 1 - 3 = m + 1 by omega, show m + 5 - 1 - 4 = m + 0 by omega] at h
    simp only [Nat.reduceSubDiff]
    linear_combination h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have h := rec_gen 5 7 _ root5 m
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_succ, List.getD_cons_zero,
      show m + 7 - 1 - 0 = m + 6 by omega, show m + 7 - 1 - 1 = m + 5 by omega, show m + 7 - 1 - 2 = m + 4 by omega, show m + 7 - 1 - 3 = m + 3 by omega, show m + 7 - 1 - 4 = m + 2 by omega, show m + 7 - 1 - 5 = m + 1 by omega, show m + 7 - 1 - 6 = m + 0 by omega] at h
    simp only [Nat.reduceSubDiff]
    linear_combination h
