import OMAStatements.S_mo_292654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292654.main := by
  intro R _ _
  have form (f : R ≃ₗ[R] R) (x : R) : f x = x * f 1 := by
    simpa using f.map_smul x (1 : R)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f
    have h : f 1 * f.symm 1 = 1 := by simpa using (form f.symm (f 1)).symm
    let u : Rˣ := ⟨f 1, f.symm 1, h, by rwa [mul_comm]⟩
    refine ⟨u, fun x => (form f x).trans (mul_comm ..), ?_⟩
    intro v hv
    apply Units.ext
    simpa [u] using (hv 1).symm
  · intro u
    exact ⟨{ toFun := fun x => (u : R) * x, invFun := fun x => (↑u⁻¹ : R) * x, left_inv := by intro x; change (↑u⁻¹ : R) * (↑u * x) = x; simp [← mul_assoc], right_inv := by intro x; change (u : R) * ((↑u⁻¹ : R) * x) = x; simp [← mul_assoc], map_add' := mul_add _, map_smul' := by intros; simp [mul_left_comm] }, fun _ => rfl⟩
  · intro f
    constructor
    · intro h
      refine ⟨f 0, fun x => by simpa using h x 0, fun b hb => ?_⟩
      simpa using (hb 0).symm
    · rintro ⟨b, hb, -⟩ a x
      simp [hb, add_assoc]
  · intro f
    constructor
    · intro h x
      simpa using h x 0
    · intro h a x
      simp [h]
  · exact ⟨Equiv.addRight (1 : R), by intros; simp [add_assoc], by simp⟩
