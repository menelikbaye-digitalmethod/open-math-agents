import OMAStatements.S_mo_82721
import Mathlib

open OMA.S_mo_82721

theorem OMA.solution : type_of% @OMA.S_mo_82721.main := by
  refine ⟨⟨1, 1, 1, -1, rfl⟩, fun a b c d h => ?_⟩
  have mem : ∀ x : ℤ, x ∈ ({a, b, c, d} : Multiset ℤ) → x = 1 ∨ x = -1 := by
    intro x hx
    rw [h] at hx
    simpa using hx
  have ha := mem a (by simp)
  have hb := mem b (by simp)
  have hc := mem c (by simp)
  have hd := mem d (by simp)
  rw [Matrix.det_fin_two_of]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> first | (exfalso; have hc := congrArg Multiset.sum h; norm_num at hc; done) | norm_num
