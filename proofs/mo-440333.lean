import OMAStatements.S_mo_440333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  set f : ℕ → ℝ := fun n => if n = 0 then 1 else 0 with hf
  have hfin : (Function.support f).Finite := by
    apply (Set.finite_singleton 0).subset
    intro n hn
    simp only [Function.mem_support, hf] at hn
    simp only [Set.mem_singleton_iff]
    by_contra h
    exact hn (if_neg h)
  have hH : OMA.S_mo_440333.H f = f := by
    funext s
    unfold OMA.S_mo_440333.H
    rw [tsum_eq_single 0]
    · simp [hf]
    · intro n hn
      simp [hf]
      omega
  have hit : ∀ k, (OMA.S_mo_440333.H)^[k] f = f := fun k => Function.iterate_fixed hH k
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h f hfin 3 (by norm_num) 0
    rw [hit] at this
    rw [tsum_eq_single 0] at this
    · simp [hf] at this
    · intro n hn; simp [hf, hn]
  · have := h f hfin
    rw [hit, hit, hH] at this
    have h0 : (∑' n : ℕ, (n : ℝ) ^ 2 * f n) = 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [hf, hn]
    rw [h0] at this
    simp [hf] at this
