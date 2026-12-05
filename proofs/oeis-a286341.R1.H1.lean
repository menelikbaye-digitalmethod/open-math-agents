import OMAReductions.R_oeis_a286341_R1

-- Credit: @SaveEnergy. The adjacent-pair argument was outlined by
-- @2894638479 in the desk notes.
-- uses note #909420
open OMA.S_oeis_a286341

namespace A286341Gap

lemma aligned_pair (q : ℕ) : tm (2*q) = 1 ∨ tm (2*q+1) = 1 := by
  by_cases h : q = 0
  · subst q
    decide
  unfold tm
  rw [Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero h),
    Nat.add_comm (2*q) 1, Nat.digits_add 2 (by decide) 1 q (by decide) (Or.inl (by decide))]
  simp only [List.count_cons_self, List.count_cons_of_ne (by decide : (0 : ℕ) ≠ 1)]
  omega

lemma input_hit (s : ℕ) : tm s = 1 ∨ tm (s+1) = 1 ∨ tm (s+2) = 1 := by
  by_cases even : s % 2 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, s = 2*q := ⟨s/2, by omega⟩
    exact (aligned_pair q).imp_right Or.inl
  · obtain ⟨q, hq⟩ : ∃ q, s+1 = 2*q := ⟨(s+1)/2, by omega⟩
    apply Or.inr
    change tm (s+1) = 1 ∨ tm ((s+1)+1) = 1
    rw [hq]
    exact aligned_pair q

lemma letter (i : ℕ) : w i = tm (pos i) := by
  unfold w
  split
  · next h => exact h.1.symm
  · rfl

lemma advance {i : ℕ} (h : w i ≠ 1) : pos (i+1) = pos i + 1 := by
  rw [letter] at h
  simp [pos, h]

lemma output_hit (i : ℕ) : ∃ j, i ≤ j ∧ j ≤ i+2 ∧ w j = 1 := by
  by_cases h : w i = 1
  · exact ⟨i, le_rfl, by omega, h⟩
  by_cases h' : w (i+1) = 1
  · exact ⟨i+1, by omega, by omega, h'⟩
  refine ⟨i+2, by omega, le_rfl, ?_⟩
  have h₁ := advance h
  have h₂ := advance h'
  rw [letter] at h h' ⊢
  rw [h₁] at h' h₂
  rw [h₂]
  exact ((input_hit (pos i)).resolve_left h).resolve_left h'

end A286341Gap

theorem OMA.solution : OMA.R_oeis_a286341_R1.H1 := by
  let P := fun i => w i = 1
  have inf : (Set.ofPred P).Infinite := by
    apply Set.infinite_iff_exists_gt.mpr
    intro m
    obtain ⟨j, hj, _, hit⟩ := A286341Gap.output_hit (m+1)
    exact ⟨j, hit, by omega⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  change Nat.nth P (k+1) + 1 - (Nat.nth P k + 1) = 1 ∨
    Nat.nth P (k+1) + 1 - (Nat.nth P k + 1) = 2 ∨
    Nat.nth P (k+1) + 1 - (Nat.nth P k + 1) = 3
  have lt : Nat.nth P k < Nat.nth P (k+1) := Nat.nth_strictMono inf (Nat.lt_succ_self k)
  obtain ⟨j, hj, bound, hit⟩ := A286341Gap.output_hit (Nat.nth P k + 1)
  have le : Nat.nth P (k+1) ≤ j := by
    by_contra! h
    have := Nat.le_nth_of_lt_nth_succ h (show P j from hit)
    omega
  omega
