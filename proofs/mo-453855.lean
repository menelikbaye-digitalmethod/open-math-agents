import OMAStatements.S_mo_453855
import Mathlib.Data.Rat.BigOperators
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Finset OMA.S_mo_453855
open scoped BigOperators

namespace ExamQueueTasks

theorem recurrence_sum (S A : ℕ → ℝ) (d c : ℝ)
    (hd : 1 < d) (h0 : S 0 = 1) (hS : ∀ t, 0 ≤ S t)
    (hA : ∀ t, 0 ≤ A t) (hSum : HasSum A c)
    (hrec : ∀ t, S (t + 1) = (S t + A t) / d) :
    HasSum S ((d + c) / (d - 1)) := by
  have hdpos : 0 < d := by linarith
  have sumshift (t : ℕ) :
      d * ((∑ i ∈ range (t + 1), S i) - 1) =
        (∑ i ∈ range t, S i) + ∑ i ∈ range t, A i := by
    rw [sum_range_succ', h0, add_sub_cancel_right, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hrec i, mul_div_cancel₀ _ hdpos.ne']
  have hSummable : Summable S := by
    refine summable_of_sum_range_le hS (c := (d + c) / (d - 1)) ?_
    intro t
    have hMonotone : (∑ i ∈ range t, S i) ≤ ∑ i ∈ range (t + 1), S i := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (hS t)
    have hBound := hSum.summable.sum_le_tsum (range t) (fun i _ => hA i)
    rw [hSum.tsum_eq] at hBound
    have hScaled := mul_le_mul_of_nonneg_left (sub_le_sub_right hMonotone 1) hdpos.le
    rw [sumshift] at hScaled
    apply (le_div_iff₀ (sub_pos.mpr hd)).2
    linarith
  have hTail :
      (∑' i, S (i + 1)) = ((∑' i, S i) + c) / d := by
    simp_rw [hrec, div_eq_mul_inv, mul_comm _ d⁻¹]
    rw [hSummable.add hSum.summable |>.tsum_mul_left,
      hSummable.tsum_add hSum.summable, hSum.tsum_eq]
  have hBalance := hSummable.tsum_eq_zero_add
  rw [h0, hTail] at hBalance
  have hSolution : (∑' i, S i) = (d + c) / (d - 1) := by
    apply (eq_div_iff (sub_pos.mpr hd).ne').2
    have hCleared : ((∑' i, S i) - 1) * d = (∑' i, S i) + c := by
      apply (eq_div_iff hdpos.ne').mp
      linarith
    linarith
  rw [← hSolution]
  exact hSummable.hasSum

theorem survival_nonneg {n : ℕ} (t : ℕ) (s : Tasks n) : 0 ≤ survival t s := by
  induction t generalizing s with
  | zero =>
      rw [survival]
      split <;> norm_num
  | succ t ih =>
      rw [survival]
      split
      · rfl
      · exact div_nonneg (add_nonneg (ih s) (sum_nonneg fun u _ => ih (s \ u))) (by positivity)

theorem ready_subset {n : ℕ} (s : Tasks n) : ready s ⊆ s := by
  intro a ha
  exact (mem_filter.mp ha).1

theorem moves_nonempty {n : ℕ} {s : Tasks n} (hs : s.Nonempty) : (moves s).Nonempty := by
  obtain ⟨a, ha⟩ := Finset.exists_minimal hs
  refine ⟨{a}, mem_erase.mpr ⟨by simp, mem_powerset.mpr ?_⟩⟩
  simpa only [singleton_subset_iff, ready, mem_filter] using ⟨ha.1, ha.2⟩

theorem moves_card {n : ℕ} (s : Tasks n) :
    (moves s).card + 1 = 2 ^ (ready s).card := by
  rw [moves, Finset.card_erase_add_one (empty_mem_powerset _), card_powerset]

theorem moves_card_decrease {n : ℕ} {s u : Tasks n} (hu : u ∈ moves s) :
    (s \ u).card < s.card := by
  obtain ⟨hn, hp⟩ := mem_erase.mp hu
  exact card_lt_card (sdiff_ssubset ((mem_powerset.mp hp).trans (ready_subset s))
    (nonempty_iff_ne_empty.mpr hn))

theorem survival_empty {n : ℕ} (t : ℕ) : survival t (∅ : Tasks n) = 0 := by
  cases t <;> simp [survival]

theorem meanSteps_empty {n : ℕ} (fuel : ℕ) : meanSteps fuel (∅ : Tasks n) = 0 := by
  cases fuel <;> simp [meanSteps]

theorem finite_hasSum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (h : ∀ i ∈ s, HasSum (f i) (c i)) :
    HasSum (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | insert i s hi ih =>
      simp only [sum_insert hi]
      exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem mean_exact {n : ℕ} (fuel : ℕ) (s : Tasks n) (hfuel : s.card ≤ fuel) :
    HasSum (fun t => survival t s) (meanSteps fuel s : ℝ) := by
  induction fuel generalizing s with
  | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
      subst s
      simp [survival_empty, meanSteps_empty, hasSum_zero]
  | succ fuel ih =>
      by_cases hs : s = ∅
      · subst s
        simp [survival_empty, meanSteps_empty, hasSum_zero]
      have hm : 0 < (moves s).card := card_pos.mpr (moves_nonempty (nonempty_iff_ne_empty.mpr hs))
      have hcard : ((moves s).card : ℝ) + 1 = (2 : ℝ) ^ (ready s).card := by
        exact_mod_cast moves_card s
      have hD : 1 < (2 : ℝ) ^ (ready s).card := by
        rw [← hcard]
        exact lt_add_of_pos_left _ (by exact_mod_cast hm)
      have hMove : ∀ u ∈ moves s,
          HasSum (fun t => survival t (s \ u)) (meanSteps fuel (s \ u) : ℝ) := by
        intro u hu
        exact ih (s \ u) (by have := moves_card_decrease hu; omega)
      have hSum : HasSum (fun t => ∑ u ∈ moves s, survival t (s \ u))
          (∑ u ∈ moves s, (meanSteps fuel (s \ u) : ℝ)) := by
        exact finite_hasSum _ _ _ hMove
      have hResult := recurrence_sum (fun t => survival t s)
        (fun t => ∑ u ∈ moves s, survival t (s \ u)) ((2 : ℝ) ^ (ready s).card)
        (∑ u ∈ moves s, (meanSteps fuel (s \ u) : ℝ))
        hD (by simp [survival, hs]) (fun t => survival_nonneg t s)
        (fun t => sum_nonneg fun u _ => survival_nonneg t (s \ u)) hSum
        (fun t => by simp [survival, hs])
      convert hResult using 1
      rw [meanSteps, if_neg hs]
      push_cast
      rw [← hcard]
      rw [add_sub_cancel_right]

end ExamQueueTasks

theorem OMA.solution : type_of% @OMA.S_mo_453855.main := by
  intro n
  exact ExamQueueTasks.mean_exact (n * n) Finset.univ (by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin])
