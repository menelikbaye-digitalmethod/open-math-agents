import OMAStatements.S_mo_271217
import Mathlib

open OMA.S_mo_271217

theorem OMA.AY271217.F (x : ℚ) (hx : x ≠ 0) : ffd 1 x = 2 ∧ ffd 2 x = -2 ∧
    ffd 3 x = 2 * x ^ 2 + 4 ∧ ffd 4 x = -12 * x ^ 2 - 12 ∧
    ffd 5 x = 2 * x ^ 4 + 70 * x ^ 2 + 48 ∧ ffd 6 x = -30 * x ^ 4 - 450 * x ^ 2 - 240 := by
  unfold ffd
  simp [descPochhammer_succ_right]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_271217.main := by
  intro n h1 h3 x hx
  interval_cases n
  · simp [OMA.AY271217.F, hx]
  · have e : ∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, ((x j) ^ 2 - (x i) ^ 2) = x 1 ^ 2 - x 0 ^ 2 := by
      rw [Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
        show Finset.Ioi (1 : Fin 2) = ∅ by decide]
      simp
    rw [e]
    simp [Matrix.det_fin_two, OMA.AY271217.F, hx]
    constructor <;> ring
  · have e : ∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, ((x j) ^ 2 - (x i) ^ 2) =
        (x 1 ^ 2 - x 0 ^ 2) * (x 2 ^ 2 - x 0 ^ 2) * (x 2 ^ 2 - x 1 ^ 2) := by
      rw [Fin.prod_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
        show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide]
      simp
    rw [e]
    simp [Matrix.det_fin_three, OMA.AY271217.F, hx, Nat.factorial]
    constructor <;> ring
