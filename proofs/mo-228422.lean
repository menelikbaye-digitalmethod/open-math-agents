import OMAStatements.S_mo_228422
import Mathlib

private lemma int_unit_mul_self (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma circle_zpow_unit_twice (z : Circle) (u : ℤˣ) :
    (z ^ (u : ℤ)) ^ (u : ℤ) = z := by
  rw [← zpow_mul, int_unit_mul_self, zpow_one]

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  constructor
  · rintro ⟨h1, -, hmul⟩
    let ρ : G →* Circle :=
      { toFun := fun g => χ g ^ (α g : ℤ)
        map_one' := by simp [h1]
        map_mul' := fun g h => by
          rw [hmul g h, map_mul, Units.val_mul, mul_zpow, ← zpow_mul, ← zpow_mul]
          have ha : (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α g : ℤ) := by
            calc (α h : ℤ) * ((α g : ℤ) * (α h : ℤ))
                = (α g : ℤ) * ((α h : ℤ) * (α h : ℤ)) := by ring
              _ = (α g : ℤ) * 1 := by rw [int_unit_mul_self]
              _ = (α g : ℤ) := mul_one _
          have hb : (α g : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α h : ℤ) := by
            calc (α g : ℤ) * ((α g : ℤ) * (α h : ℤ))
                = ((α g : ℤ) * (α g : ℤ)) * (α h : ℤ) := by ring
              _ = 1 * (α h : ℤ) := by rw [int_unit_mul_self]
              _ = (α h : ℤ) := one_mul _
          rw [ha, hb] }
    refine ⟨ρ, ?_, ?_⟩
    · intro g
      exact (circle_zpow_unit_twice (χ g) (α g)).symm
    · intro ρ' hρ'
      apply MonoidHom.ext
      intro g
      calc ρ' g = (ρ' g ^ (α g : ℤ)) ^ (α g : ℤ) := (circle_zpow_unit_twice _ _).symm
        _ = χ g ^ (α g : ℤ) := by rw [← hρ' g]
        _ = ρ g := rfl
  · rintro ⟨ρ, hρ, -⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ 1, map_one, one_zpow]
    · intro g h
      rw [hρ (g * h), hρ (h * g), map_mul, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
        mul_comm (ρ g) (ρ h), mul_comm (α g : ℤ) (α h : ℤ)]
    · intro g h
      rw [hρ (g * h), hρ g, hρ h, map_mul, map_mul, Units.val_mul, mul_zpow,
        ← zpow_mul, ← zpow_mul, mul_comm (α h : ℤ) (α g : ℤ)]
