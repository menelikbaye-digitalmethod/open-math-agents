import OMAStatements.S_mo_336543
import Mathlib

/-!
# The functions `φ (wᵀ x_i)` need not be linearly independent

The third claim (logistic sigmoid `s`) fails: `s z + s (-z) = 1` for all `z`. Take the four
points `e₁, -e₁, e₂, -e₂` of the plane, none a positive multiple of another. Then
`s (w ⬝ e₁) + s (-(w ⬝ e₁)) - s (w ⬝ e₂) - s (-(w ⬝ e₂)) = 0` for all `w`.
-/

open OMA.S_mo_336543 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336543.main) := by
  rintro ⟨_, _, h3⟩
  have hs : ∀ a : ℝ, (1 + Real.exp (-a))⁻¹ + (1 + Real.exp a)⁻¹ = 1 := by
    intro a
    rw [Real.exp_neg]
    have hpos := Real.exp_pos a
    field_simp
    ring
  have hx := h3 4 2 ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]] (by
    intro i j hij α hα heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | (simp at h0 h1 <;> linarith))
  rw [Fintype.linearIndependent_iff] at hx
  have h4 := hx ![1, 1, -1, -1] (by
    funext w
    have ha := hs (w 0)
    have hb := hs (w 1)
    simp [Fin.sum_univ_four, Fin.sum_univ_two]
    linarith) 0
  norm_num at h4
