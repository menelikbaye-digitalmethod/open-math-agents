import OMAStatements.S_mo_341479
import Mathlib
open OMA.S_mo_341479
private def p : R := ⟨fun x => max x 0, continuous_id.max continuous_const⟩
private def m : R := ⟨fun x => max (-x) 0, continuous_neg.max continuous_const⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341479.main) := by
  intro H
  let f : Hom 1 1 := fun _ _ => p
  obtain ⟨n,q,hq,U⟩ := H f
  have hp (i : Fin n) : q i 0 * p = 0 := by
    have e : (q * f) i 0 = 0 := congrFun (congrFun hq i) 0
    rw [Matrix.mul_apply, Fintype.sum_unique] at e
    exact e
  let d : Hom n n := p • (1 : Hom n n)
  have hd : d * q = 0 := by
    rw [show d = p • (1 : Hom n n) from rfl, Matrix.smul_mul, Matrix.one_mul]
    apply Matrix.ext
    intro i j
    fin_cases j
    change p * q i 0 = 0
    rw [mul_comm]
    exact hp i
  obtain ⟨u,_,hu⟩ := U n 0 (by simp)
  have dz : d = 0 := (hu d hd).trans (hu 0 (by simp)).symm
  have empty : IsEmpty (Fin n) := ⟨fun i => by
    have e := congrArg (fun A : Hom n n => A i i (1:ℝ)) dz
    norm_num [d, Matrix.one_apply, p] at e⟩
  letI := empty
  let g : Hom 1 1 := fun _ _ => m
  have hg : g * f = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    apply ContinuousMap.ext
    intro x
    change max (-x) 0 * max x 0 = 0
    rcases le_total x 0 with hx|hx
    · simp [max_eq_right hx]
    · simp [max_eq_right (neg_nonpos.mpr hx)]
  obtain ⟨h,hh,_⟩ := U 1 g hg
  have e := congrArg (fun A : Hom 1 1 => A 0 0 (-1:ℝ)) hh
  norm_num [Matrix.mul_apply,g,m] at e
