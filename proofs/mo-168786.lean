import OMAStatements.S_mo_168786
import Mathlib
open OMA.S_mo_168786
open scoped unitInterval
private noncomputable def count : Z →ₗ[ℝ] ℝ := Finsupp.lsum ℝ (fun x => if x.1 = false then LinearMap.id else 0)
private theorem evalPt (x : W) (r : ℝ) : count (Finsupp.single x r) = if x.1 = false then r else 0 := by
  simp only [count, Finsupp.lsum_single]
  split <;> rfl
private theorem vanishes (Y : C(I,W) →₀ ℝ) : count (boundary Y) = 0 := by
  classical
  unfold boundary
  rw [Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  have h : (p 1).1 = (p 0).1 := PreconnectedSpace.constant (f := fun t : I => (p t).1) (x := 1) (y := 0) inferInstance p.continuous.fst
  simp [map_smul, bd, evalPt, h]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168786.main) := by
  rintro (h | ⟨Y,h⟩)
  · obtain ⟨d,Y,e⟩ := h (fun _ => 1)
    have q := congrArg count e
    norm_num [vanishes, incl, evalPt] at q
  · have q := congrArg count h
    norm_num [vanishes, incl, evalPt] at q
