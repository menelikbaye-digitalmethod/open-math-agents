import OMAStatements.S_mo_185157
import Mathlib

open OMA.S_mo_185157

lemma atomMass_half (z : ℤ) :
    atomMass (fun _ : Bool => (1/2 : ℝ)) (fun ω : Bool => if ω then (1 : ℤ) else 0) z
      ≤ 1/2 := by
  unfold atomMass
  rw [Fintype.sum_bool]
  by_cases h1 : z = 1 <;> by_cases h0 : z = 0 <;> simp [h1, h0] <;> norm_num <;>
    (try (split_ifs <;> norm_num)) <;> omega

lemma atomMass_one :
    atomMass (fun _ : Bool => (1/2 : ℝ)) (fun ω : Bool => if ω then (1 : ℤ) else 0) 1
      = 1/2 := by
  unfold atomMass
  rw [Fintype.sum_bool]
  simp

lemma sumMass_one :
    sumMass (fun _ : Fin 2 => fun _ : Bool => (1/2 : ℝ))
      (fun _ : Fin 2 => fun ω : Bool => if ω then (1 : ℤ) else 0) 1 = 1/2 := by
  unfold sumMass
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool) _ (fun p : Bool × Bool =>
    if (if p.1 then (1:ℤ) else 0) + (if p.2 then 1 else 0) = 1 then (1/2 : ℝ) * (1/2) else 0)
    (fun ω => by simp only [Fin.sum_univ_two, Fin.prod_univ_two, finTwoArrowEquiv]; rfl)]
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185157.main) := by
  intro h
  have := h 2 Bool (fun _ _ => (1/2 : ℝ)) (fun _ ω => if ω then (1 : ℤ) else 0)
    (fun _ => 1/2) ?_ ?_ 1
  · rw [sumMass_one] at this
    norm_num at this
  · intro i
    refine ⟨fun _ => by norm_num, ?_⟩
    simp [Fintype.sum_bool]
  · intro i
    exact ⟨atomMass_half, 1, atomMass_one⟩
