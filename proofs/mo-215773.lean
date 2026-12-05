import OMAStatements.S_mo_215773
import Mathlib
open OMA.S_mo_215773 Finset
private lemma onehot {α : Type*} [Fintype α] [DecidableEq α] (z : α → ℤ) (h : ∀ t, 0 ≤ z t ∧ z t ≤ 1) (hs : ∑ t, z t = 1) : ∃ s, ∀ t, z t = if s = t then 1 else 0 := by
  have he : ∃ s, z s ≠ 0 := by
    by_contra! H
    simp [H] at hs
  obtain ⟨s,hz⟩ := he
  have h1 := h s
  have hv : z s = 1 := by omega
  refine ⟨s, fun t => ?_⟩
  split_ifs with ht
  · simpa [← ht] using hv
  · have hh : ({s,t} : Finset α) ⊆ univ := subset_univ _
    have H := sum_le_sum_of_subset_of_nonneg (f := z) hh (fun i _ _ => (h i).1)
    simp [ht,hv,hs] at H
    exact le_antisymm H (h t).1

theorem OMA.solution : type_of% @OMA.S_mo_215773.main := by
  classical
  intro n hn a b rhs X Y
  constructor
  · rintro ⟨s,hs⟩
    choose k hk using hs
    refine ⟨fun i t => if s i = t then 1 else 0, fun i j t u => if s i = t then (if s j = u then 1 else 0) else 0, k, ?_, ?_, ?_, ?_⟩
    · intros; dsimp only; split_ifs <;> norm_num
    · intro i; simp
    · intro i j t u; dsimp only; split_ifs <;> norm_num
    · intro i; simpa [mul_ite] using hk i
  · rintro ⟨z,w,k,hz,hs,hw,hk⟩
    choose s h using fun i => onehot (z i) (hz i) (hs i)
    have W (i j : Fin n) (t : C i) (u : C j) : w i j t u = if s i = t then (if s j = u then 1 else 0) else 0 := by
      have H := hw i j t u
      rw [h i t,h j u] at H
      split_ifs at * <;> omega
    refine ⟨s, fun i => ⟨k i, ?_⟩⟩
    simpa [W,h,mul_ite] using hk i
