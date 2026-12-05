import OMAStatements.S_mo_283197
import Mathlib

namespace OMA.S_mo_283197
private def big : SimpleGraph (Fin 4) where
  Adj i j := i.val % 2 ≠ j.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩
private def small : SimpleGraph (Fin 4) where
  Adj i j := big.Adj i j ∧ ¬ (i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0)
  symm := ⟨by
    intro i j h
    exact ⟨Ne.symm h.1, by tauto⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩
private def vec : Fin 4 → Fin 2 → ℝ := ![![1,0], ![0,1], ![-1,0], ![0,-1]]
end OMA.S_mo_283197
open OMA.S_mo_283197

theorem OMA.solution : type_of% @OMA.S_mo_283197.main := by
  refine ⟨4, 2, big, small, ?_, ⟨vec, ?_, ?_⟩, ?_⟩
  · intro i j h
    exact h.1
  · intro i h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> norm_num [vec] at *
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [big, vec, Fin.sum_univ_two] at *
  · rintro ⟨v, hn, hf⟩
    have e01 : small.Adj 0 1 := by dsimp [small, big]; decide
    have e21 : small.Adj 2 1 := by dsimp [small, big]; decide
    have e23 : small.Adj 2 3 := by dsimp [small, big]; decide
    have ne03 : ¬ small.Adj 0 3 := by dsimp [small, big]; decide
    have h01 := (hf 0 1 (by decide)).mp e01
    have h21 := (hf 2 1 (by decide)).mp e21
    have h23 := (hf 2 3 (by decide)).mp e23
    apply ne03
    apply (hf 0 3 (by decide)).mpr
    simp only [Fin.sum_univ_two] at h01 h21 h23 ⊢
    let D := v 0 0 * v 2 1 - v 0 1 * v 2 0
    have h0 : D * v 1 0 = 0 := by
      dsimp [D]
      linear_combination v 2 1 * h01 - v 0 1 * h21
    have h1 : D * v 1 1 = 0 := by
      dsimp [D]
      linear_combination v 0 0 * h21 - v 2 0 * h01
    have hd : D = 0 := by
      by_contra h
      apply hn 1
      ext k
      fin_cases k
      · exact (mul_eq_zero.mp h0).resolve_left h
      · exact (mul_eq_zero.mp h1).resolve_left h
    dsimp [D] at hd
    by_contra hdot
    apply hn 2
    ext k
    fin_cases k
    · apply Or.resolve_left _ hdot
      apply mul_eq_zero.mp
      change (v 0 0 * v 3 0 + v 0 1 * v 3 1) * v 2 0 = 0
      linear_combination v 0 0 * h23 - v 3 1 * hd
    · apply Or.resolve_left _ hdot
      apply mul_eq_zero.mp
      change (v 0 0 * v 3 0 + v 0 1 * v 3 1) * v 2 1 = 0
      linear_combination v 0 1 * h23 + v 3 0 * hd
