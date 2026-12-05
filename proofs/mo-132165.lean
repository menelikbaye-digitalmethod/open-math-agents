import OMAStatements.S_mo_132165
import Mathlib
open OMA.S_mo_132165 MeasureTheory
private abbrev V := Fin 2 → ℝ
private noncomputable def squareMap (r : ℝ) (hr : r ≠ 0) : V ≃ₗ[ℝ] V where
 toFun x := ![r*(x 0+x 1), r*(x 0-x 1)]
 invFun y := ![(y 0+y 1)/(2*r), (y 0-y 1)/(2*r)]
 left_inv x := by ext i; fin_cases i <;> simp <;> field_simp [hr] <;> ring
 right_inv x := by ext i; fin_cases i <;> simp <;> field_simp [hr] <;> ring
 map_add' x y := by ext i; fin_cases i <;> simp <;> ring
 map_smul' a x := by ext i; fin_cases i <;> simp <;> ring
private theorem box (r : ℝ) (hr : 0 < r) : squareMap r hr.ne' '' ball 2 = Set.Icc (fun _ => -r) (fun _ => r) := by
 ext y
 rw [LinearEquiv.image_eq_preimage_symm]
 change (∑ i, |(squareMap r hr.ne').symm y i|) ≤ 1 ↔ _
 rw [Fin.sum_univ_two]
 change |(y 0+y 1)/(2*r)| + |(y 0-y 1)/(2*r)| ≤ 1 ↔ _
 rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < 2*r), ← add_div, div_le_iff₀ (by positivity)]
 constructor
 · intro h
   constructor <;> intro i <;> fin_cases i <;> dsimp <;> cases le_total 0 (y 0+y 1) <;> cases le_total 0 (y 0-y 1) <;> simp_all only [abs_of_nonneg, abs_of_nonpos] <;> linarith
 · rintro ⟨hl, hu⟩
   have h₀ := hl 0; have h₁ := hl 1; have h₂ := hu 0; have h₃ := hu 1
   dsimp at h₀ h₁ h₂ h₃
   cases le_total 0 (y 0+y 1) <;> cases le_total 0 (y 0-y 1) <;> simp_all only [abs_of_nonneg, abs_of_nonpos] <;> linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132165.main) := by
 intro H
 obtain ⟨c,hc,hlt,h⟩ := H 2 (by decide)
 norm_num at hlt
 let r := Real.sqrt c / 2
 have hr : 0 < r := by dsimp [r]; positivity
 have hs := Real.sq_sqrt hc.le
 have hr1 : r < 1 := by dsimp [r]; nlinarith
 specialize h (squareMap r hr.ne')
 rw [box r hr] at h
 obtain ⟨z,hz,hl,hu⟩ := h (by rw [Real.volume_Icc_pi, Fin.prod_univ_two, ENNReal.toReal_mul]; simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ r - -r)]; dsimp [r]; nlinarith)
 apply hz
 ext i
 have a := hl i; have b := hu i
 dsimp at a b ⊢
 have l : (-1:ℝ) < z i := by linarith
 have u : (z i : ℝ) < 1 := by linarith
 have l' : (-1:ℤ) < z i := by exact_mod_cast l
 have u' : z i < (1:ℤ) := by exact_mod_cast u
 omega
