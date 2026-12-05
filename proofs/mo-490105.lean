import OMAStatements.S_mo_490105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_490105.main := by
  intro A inst ω hω huniq α a
  let τ : A →ₗ[ℂ] ℂ :=
    { toFun := fun x => ω (α x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hτ : OMA.S_mo_490105.IsTracialState τ := by
    refine ⟨?_, ?_, ?_⟩
    · change ω (α 1) = 1
      simpa using hω.1
    · intro x
      change 0 ≤ (ω (α (star x * x))).re ∧ (ω (α (star x * x))).im = 0
      simpa only [map_mul, map_star] using hω.2.1 (α x)
    · intro x y
      change ω (α (x * y)) = ω (α (y * x))
      simpa only [map_mul] using hω.2.2 (α x) (α y)
  have heq := huniq τ hτ
  exact congrArg (fun f : A →ₗ[ℂ] ℂ => f a) heq
