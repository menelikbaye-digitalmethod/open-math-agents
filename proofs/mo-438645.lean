import OMAStatements.S_mo_438645
import Mathlib
open OMA.S_mo_438645
private theorem contract (C : J → J → J → ℝ) (p : I → ℝ) (i j : I) (c : J) : (∑ a, ∑ b, T p i a * T p j b * C c a b) = expanded C p i j c := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, T, expanded] <;> ring
theorem OMA.solution : type_of% @OMA.S_mo_438645.main := by
  intro g hg dg p X
  dsimp only
  let V := curvatureRep (weights g p) (christ g dg) p X
  suffices h : (∃ v : I → ℝ, ∀ c, V c = ∑ i, v i * T p i c) ↔ V 0 - ∑ k : I, p k * V k.succ = 0 by
    simpa only [V, curvatureRep, contract, if_true, Fin.succ_ne_zero, if_false, zero_add] using h
  constructor
  · rintro ⟨v,h⟩
    simp [h,T,mul_comm]
  · intro h
    refine ⟨fun i => V i.succ, ?_⟩
    intro c
    refine Fin.cases ?_ (fun j => ?_) c
    · simpa [T,mul_comm] using sub_eq_zero.mp h
    · simp [T]
