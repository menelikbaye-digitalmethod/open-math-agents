import OMAStatements.S_mo_361580
import Mathlib

/-!
Proof for mo-361580. A cocycle φ gives the section g ↦ (y ↦ φ g (g⁻¹ • y), g), which is a
homomorphism by the cocycle identity at x = (g k)⁻¹ • y. Conversely the left component of
s (g k) = s g * s k at the point g k • x is the cocycle identity.
-/

open OMA.S_mo_361580

theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  constructor
  · intro hφ
    have h1 : ∀ x, φ 1 x = 1 := by
      intro x
      have := hφ 1 1 x
      simp only [mul_one, one_smul] at this
      exact (mul_eq_left.1 this.symm)
    refine ⟨{ toFun := fun g => ⟨fun y => φ g (g⁻¹ • y), g⟩, map_one' := ?_, map_mul' := ?_ },
      fun g => rfl, fun g x => ?_⟩
    · ext y
      · simp [h1]
      · rfl
    · intro g k
      ext y
      · simp only [SemidirectProduct.mul_left, Pi.mul_apply]
        show φ (g * k) ((g * k)⁻¹ • y) = φ g (g⁻¹ • y) * φ k (k⁻¹ • (g⁻¹ • y))
        rw [hφ, mul_inv_rev, mul_smul, smul_inv_smul]
      · rfl
    · show φ g (g⁻¹ • g • x) = φ g x
      rw [inv_smul_smul]
  · rintro ⟨s, hr, hl⟩ g k x
    have hm := congrArg (fun z => z.left ((g * k) • x)) (map_mul s g k)
    simp only [SemidirectProduct.mul_left, Pi.mul_apply] at hm
    rw [hl] at hm
    rw [hm]
    have e1 : (s g).left ((g * k) • x) = φ g (k • x) := by
      rw [mul_smul, hl]
    have e2 : ((onFunctions G X H) (s g).right (s k).left) ((g * k) • x) = φ k x := by
      rw [hr]
      show (s k).left (g⁻¹ • (g * k) • x) = φ k x
      rw [mul_smul, inv_smul_smul, hl]
    rw [e1, e2]
