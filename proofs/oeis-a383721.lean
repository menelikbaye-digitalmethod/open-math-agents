import OMAStatements.S_oeis_a383721
import Mathlib

/-!
OEIS A383721: the statement as formalised is false. For `n = 1` the function
`area 1 x = 2 (4 - x) sqrt (x ^ 2 + 8)` is continuous, exceeds `5` at `x = 3` (it is `2 sqrt 17`)
and vanishes at `x = 4`, so it takes the value `5` at some `x` strictly between `3` and `4`,
which is not a natural number.
-/

open OMA.S_oeis_a383721 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383721.main) := by
  intro h
  have harea : ∀ x : ℝ, area 1 x = 2 * (4 - x) * Real.sqrt (x ^ 2 + 8) := by
    intro x
    unfold area
    norm_num
  have hcont : ContinuousOn (fun x : ℝ => area 1 x) (Set.Icc 3 4) := by
    simp only [harea]
    fun_prop
  have harea3 : area 1 3 = 2 * Real.sqrt 17 := by
    rw [harea]
    norm_num
  have hs : (5 / 2 : ℝ) < Real.sqrt 17 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3 : (5 : ℝ) < area 1 3 := by
    rw [harea3]
    linarith
  have h4 : area 1 4 = 0 := by
    rw [harea]
    norm_num
  obtain ⟨x, hx, hxa⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4) hcont
    (show (5 : ℝ) ∈ Set.Icc (area 1 4) (area 1 3) from ⟨by rw [h4]; norm_num, h3.le⟩)
  have hxa' : area 1 x = 5 := hxa
  have hx3 : x ≠ 3 := by
    rintro rfl
    linarith
  have hx4 : x ≠ 4 := by
    rintro rfl
    rw [h4] at hxa'
    norm_num at hxa'
  have hlt3 : 3 < x := lt_of_le_of_ne hx.1 (Ne.symm hx3)
  have hlt4 : x < 4 := lt_of_le_of_ne hx.2 hx4
  obtain ⟨m, _, hxm⟩ := h 1 (by norm_num) x (by linarith) (by norm_num; linarith) 5
    (by rw [hxa']; norm_num)
  rw [hxm] at hlt3 hlt4
  have h1 : 3 < m := by exact_mod_cast hlt3
  have h2 : m < 4 := by exact_mod_cast hlt4
  omega
