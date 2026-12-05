import FormalConjectures.ErdosProblems.«295»

/-! Start with the first crossing of 1 by a shifted harmonic sum, then use
finite numerator descent for the remaining rational, including the zero case.
Original formalization by @eitanteperman (#343); previous shortening by
@jacklarmer. SPDX-License-Identifier: Apache-2.0. -/

open Finset Filter

private theorem egypt (a : ℕ) : ∀ b K : ℕ, 0 < K → a * K < b →
    ∃ S : Finset ℕ, (∀ s ∈ S, K < s) ∧ ∑ s ∈ S, (1 / s : ℚ) = a / b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b K hK hab
    by_cases ha : a = 0
    · exact ⟨∅, by simp [ha]⟩
    have hmod := Nat.div_add_mod (b + a - 1) a
    have hrem := Nat.mod_lt (b + a - 1) (by omega : 0 < a)
    have hab' := Nat.le_mul_of_pos_right a hK
    set d := (b + a - 1) / a
    have hKd : K < d := by
      by_contra! h
      have := Nat.mul_le_mul_left a h
      omega
    obtain ⟨S, hS, hs⟩ := ih (a * d - b) (by omega) (b * d) d (by omega)
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    refine ⟨insert d S, ?_, ?_⟩
    · simp only [mem_insert, forall_eq_or_imp]; exact ⟨hKd, fun s h => hKd.trans (hS s h)⟩
    · rw [sum_insert fun h => lt_irrefl d (hS d h), hs, Nat.cast_sub (by omega)]
      have hb : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
      have hd : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      push_cast
      field_simp; ring

private theorem egypt_unit (N : ℕ) (hN : 2 ≤ N) :
    ∃ S : Finset ℕ, (∀ n ∈ S, N ≤ n) ∧ ∑ n ∈ S, (1 / n : ℚ) = 1 := by
  classical
  let p (m : ℕ) : ℚ := ∑ i ∈ range m, 1 / ((i + N : ℕ) : ℚ)
  have ht : Tendsto (fun m => ∑ i ∈ range m, (1 / ((i + N : ℕ) : ℝ))) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)).1
      (fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff N).1 h))
  obtain ⟨m, hm⟩ := (tendsto_atTop.1 (ht.comp (tendsto_add_atTop_nat 1)) 1).exists
  have h : ∃ k, 1 ≤ p (k + 1) := ⟨m, by
    apply (Rat.cast_le (K := ℝ)).1
    simpa [p, Function.comp_def, Rat.cast_sum] using hm⟩
  have hs := Nat.find_spec h
  set k := Nat.find h
  have hk : p k < 1 := by
    by_cases h0 : k = 0
    · simp [p, h0]
    have hmin := Nat.find_min h (show k - 1 < k by omega)
    change ¬ 1 ≤ p (k - 1 + 1) at hmin
    rwa [show k - 1 + 1 = k by omega, not_le] at hmin
  have hstep : p (k + 1) = p k + 1 / ((k + N : ℕ) : ℚ) := sum_range_succ _ _
  let r := 1 - p k
  have hnum : 0 < r.num := Rat.num_pos.2 (sub_pos.2 hk)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have hr : r = (a : ℚ) / r.den := by simpa [r, ha] using (Rat.num_div_den r).symm
  have hb : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hle : a * (k + N) ≤ r.den := by
    have hh : r ≤ 1 / ((k + N : ℕ) : ℚ) := by dsimp [r]; linarith
    rw [hr, div_le_div_iff₀ hb (by positivity), one_mul] at hh
    exact_mod_cast hh
  obtain ⟨S, hS, hsum⟩ := egypt a r.den (k + N - 1) (by omega) (by
    have := r.den_pos
    rw [Nat.mul_sub_one]
    omega)
  refine ⟨Ico N (k + N) ∪ S, ?_, ?_⟩
  · intro n hn
    rcases mem_union.1 hn with hn | hn
    · exact (mem_Ico.1 hn).1
    · have := hS n hn; omega
  · rw [sum_union (disjoint_left.2 fun n hn hn' => by
      have := (mem_Ico.1 hn).2; have := hS n hn'; omega), hsum, ← hr, sum_Ico_eq_sum_range]
    simp [p, r, add_comm]

theorem OMA.solution : type_of% @Erdos295.exists_k := by
  intro N
  obtain ⟨S, hS, hsum⟩ := egypt_unit (max N 2) (le_max_right _ _)
  let e := S.orderIsoOfFin rfl
  refine ⟨S.card, fun i => e i, fun i => (le_max_left _ _).trans (hS _ (e i).2), e.strictMono, ?_⟩
  have hreal : ∑ s ∈ S, (1 / s : ℝ) = 1 := by simpa using congrArg (Rat.cast : ℚ → ℝ) hsum
  refine Eq.trans ?_ hreal
  rw [← sum_coe_sort S]
  exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
