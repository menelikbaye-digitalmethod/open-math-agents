import OMAStatements.S_mo_331339
import Mathlib
open OMA.S_mo_331339
private def equivPts (t : ℂ) : Points t ≃ Option (PLift (t = 0)) where
 toFun p := match h : p.val with
 | none => some ⟨by have hp := p.property; simp [h] at hp; exact hp⟩
 | some _ => none
 invFun p := match p with
 | none => ⟨some 0, by simp⟩
 | some h => ⟨none, by simp [h.down]⟩
 left_inv := by
  rintro ⟨_ | z,h⟩
  · rfl
  · have hz : z = 0 := by simpa using h.1
    subst z
    rfl
 right_inv := by rintro (_ | ⟨h⟩) <;> rfl
private theorem dim (t : ℂ) : Module.finrank ℚ (Points t → ℚ) = if t = 0 then 2 else 1 := by
 classical
 letI := Fintype.ofEquiv _ (equivPts t).symm
 rw [Module.finrank_pi, Fintype.card_congr (equivPts t), Fintype.card_option]
 split_ifs with h <;> simp [h]
theorem OMA.solution : type_of% @OMA.S_mo_331339.main := by
 rintro ⟨A,h,c⟩
 let q : ℕ → ℚ := fun _ => 0
 have hz : Name q 0 := by intro n; simp [q]
 obtain ⟨N,H⟩ := h q 0 hz
 let v : ℚ := (1/2)^N
 let r : ℕ → ℚ := fun i => if i < N then 0 else v
 have hv : (v : ℂ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by dsimp [v]; positivity)
 have hn : ‖(v : ℂ)‖ = (1/2 : ℝ)^N := by
  push_cast [v]
  rw [norm_pow]
  congr 1
  norm_num [norm_div]
 have hr : Name r v := by
  intro i
  by_cases hi : i < N
  · simp only [r, if_pos hi, Rat.cast_zero, zero_sub, norm_neg, hn]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hi.le
  · simp [r,hi]
 have e := H r v hr (by intro i hi; simp [r,q,hi])
 rw [c r v hr,c q 0 hz,dim,dim] at e
 simp [hv] at e
