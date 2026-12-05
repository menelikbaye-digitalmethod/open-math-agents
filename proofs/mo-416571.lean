import OMAStatements.S_mo_416571
import Mathlib
open OMA.S_mo_416571

theorem OMA.solution : type_of% @OMA.S_mo_416571.main := by
  intro T _ _ a _ d _ h _
  have hs : subtree T d ⊆ subtree T a := by
    intro x hx
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hm, h.trans hp⟩
  constructor
  · rintro ⟨b,R,w,hb,hw,hp⟩
    by_contra! hn
    apply (not_le_of_gt hp)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hs) hb.le
    · apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn r) (hw r)
  · rintro ⟨r,hr⟩
    refine ⟨1, {r}, fun _ => (subtree T a).card + 1, by norm_num, fun _ => by positivity, ?_⟩
    simp [pay]
    have hh : ((ball T a r).card : ℝ) + 1 ≤ (ball T d r).card := by exact_mod_cast hr
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ ((subtree T a).card : ℝ) + 1 by positivity)
    have hz : 0 ≤ ((subtree T d).card : ℝ) := by positivity
    linarith
