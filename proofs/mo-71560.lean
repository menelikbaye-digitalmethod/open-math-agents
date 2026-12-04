import OMAStatements.S_mo_71560

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_71560

private abbrev S3 := Equiv.Perm (Fin 3)

private def rightAction : S3ᵐᵒᵖ →* Equiv.Perm S3 := MulAction.toPermHom _ _

private def zeroTangent : associatedTangent rightAction ≃ PointTangent where
  toFun _ := 0
  invFun _ := Quot.mk _ ((1 : S3), (0 : PointTangent))
  left_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ x =>
      apply Quot.sound
      exact ⟨x.1, one_mul _, Subsingleton.elim _ _⟩
  right_inv _ := Subsingleton.elim _ _

private def regular : EquivariantPointStructure S3 S3 S3 where
  left := MulAction.toPermHom _ _
  right := rightAction
  torsor := ⟨inferInstance, fun p q => by
    change ∃! h, p * h = q
    exact ⟨p⁻¹ * q, by simp, fun h hh => by rw [← hh]; simp⟩⟩
  commutes g h p := (mul_assoc g p h).symm
  tangentIso := zeroTangent
  tangentEquivariant _ _ _ := rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro claim
  obtain ⟨ρ, hρ⟩ := claim S3 S3 S3 regular
  have comm (g p : S3) : g * p = p * g := by
    have hg := hρ g 1
    change g * 1 = 1 * (ρ g : S3) at hg
    simp only [mul_one, one_mul] at hg
    have hp := hρ g p
    change g * p = p * (ρ g : S3) at hp
    rwa [← hg] at hp
  let a : S3 := Equiv.swap 0 1
  let b : S3 := Equiv.swap 1 2
  exact (by decide : a * b ≠ b * a) (comm a b)
