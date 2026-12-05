import OMAReductions.R_Erdos1210_erdos_1210_R1
import Mathlib

-- Step Erdos1210.erdos_1210.R1.H1: hypothesis H1 of reduction Erdos1210.erdos_1210.R1
-- Credit: @shenxicao
-- Given pairwise coprime A in [1, n), split off a = n - 1 (contributing at most 1). The rest maps
-- injectively by a -> n - a onto B in [2, n) with n - b = a pairwise coprime, and
-- sum 1/(n - a) = sum over B of 1/b, which the hypothesis bounds (in Q, cast to R) by the prime sum + C.
-- Hence the constant C + 1 works; Prime and Nat.Prime agree on N.

open Finset

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C + 1, fun n A hA hcop => ?_⟩
  have hfilt : (range n).filter Prime = (range n).filter Nat.Prime :=
    Finset.filter_congr (fun p _ => Nat.prime_iff.symm)
  rw [hfilt]
  set A' := A.filter (fun a => a < n - 1) with hA'
  set B := A'.image (fun a => n - a) with hB
  have hinj : Set.InjOn (fun a => n - a) (A' : Set ℕ) := by
    intro x hx y hy hxy
    simp only [hA', coe_filter, Set.mem_ofPred_eq] at hx hy
    have := (hA x hx.1).2; have := (hA y hy.1).2
    simp only at hxy; omega
  have hBmem : ∀ b ∈ B, 2 ≤ b ∧ b < n := by
    intro b hb
    rw [hB, mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    rw [hA', mem_filter] at ha
    have := hA a ha.1
    omega
  have hBcop : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y) := by
    intro x hx y hy hxy
    rw [hB, mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [hA', mem_filter] at ha hb
    have h1 := hA a ha.1; have h2 := hA b hb.1
    rw [show n - (n - a) = a by omega, show n - (n - b) = b by omega]
    exact hcop a ha.1 b hb.1 (fun h => hxy (by rw [h]))
  have hq := hC n B hBmem hBcop
  have hqR : ∑ b ∈ B, (1 : ℝ) / (b : ℝ) ≤
      (∑ p ∈ (range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + (C : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at h
    exact h
  have hsumB : ∑ a ∈ A', (1 / ((n : ℝ) - a)) = ∑ b ∈ B, (1 : ℝ) / (b : ℝ) := by
    rw [hB, sum_image hinj]
    apply sum_congr rfl
    intro a ha
    rw [hA', mem_filter] at ha
    have := (hA a ha.1).2
    rw [Nat.cast_sub this.le]
  have hrest : ∑ a ∈ A.filter (fun a => ¬ a < n - 1), (1 / ((n : ℝ) - a)) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : A.filter (fun a => ¬ a < 0 - 1) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro a ha; have := hA a ha; omega
      rw [this, sum_empty]; norm_num
    · have hsub : A.filter (fun a => ¬ a < n - 1) ⊆ {n - 1} := by
        intro a ha
        rw [mem_filter] at ha
        have := hA a ha.1
        rw [mem_singleton]; omega
      calc ∑ a ∈ A.filter (fun a => ¬ a < n - 1), (1 / ((n : ℝ) - a))
          ≤ ∑ a ∈ ({n - 1} : Finset ℕ), (1 / ((n : ℝ) - a)) := by
            apply sum_le_sum_of_subset_of_nonneg hsub
            intro a _ _
            rw [mem_singleton] at *
            subst_vars
            rw [Nat.cast_sub (by omega)]; norm_num
        _ = 1 := by rw [sum_singleton, Nat.cast_sub (by omega)]; norm_num
  rw [← sum_filter_add_sum_filter_not A (fun a => a < n - 1)]
  rw [← hA'] at *
  linarith
