import OMAStatements.S_mo_450820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450820.main := by
  intro A _ _ J hJ G hG
  let L : G → (J →ₗ[ℝ] J) := fun g =>
    { toFun := fun x => ⟨(g.val : A) * x, hJ _ _ x.property⟩
      map_add' := by intros; apply Subtype.ext; simp [mul_add]
      map_smul' := by
        intros c x
        apply Subtype.ext
        change (g.val : A) * (c • (x : A)) = c • ((g.val : A) * (x : A))
        exact mul_smul_comm _ _ _ }
  let F : G → (J →ᵃ[ℝ] J) := fun g =>
    { toFun := fun x => ⟨(g.val : A) - 1 + (g.val : A) * x,
                         J.add_mem (hG g) (hJ _ _ x.property)⟩
      linear := L g
      map_vadd' := by
        intro p v
        apply Subtype.ext
        change (g.val : A) - 1 + (g.val : A) * ((v : A) + p) =
          (g.val : A) * v + ((g.val : A) - 1 + (g.val : A) * p)
        noncomm_ring }
  have hone : ∀ x, F 1 x = x := by
    intro x; apply Subtype.ext; change (1 : A) - 1 + 1 * (x : A) = x; simp
  have hmul : ∀ g h x, F (g * h) x = F g (F h x) := by
    intro g h x; apply Subtype.ext
    change (g.val : A) * (h.val : A) - 1 + ((g.val : A) * (h.val : A)) * (x : A) =
      (g.val : A) - 1 + (g.val : A) * ((h.val : A) - 1 + (h.val : A) * (x : A))
    noncomm_ring
  refine ⟨F, ?_, hone, hmul, ?_, ?_, ?_⟩
  · intros; rfl
  · intro g h he
    have hz := congrArg (fun f : J →ᵃ[ℝ] J => (f 0 : A)) he
    change (g.val : A) - 1 + (g.val : A) * 0 = (h.val : A) - 1 + (h.val : A) * 0 at hz
    simp only [mul_zero, add_zero] at hz
    apply Subtype.ext
    apply Units.ext
    exact sub_left_injective hz
  · intro g
    have hi : Function.LeftInverse (F g⁻¹) (F g) := by
      intro x; rw [← hmul, inv_mul_cancel, hone]
    have hj : Function.RightInverse (F g⁻¹) (F g) := by
      intro x; rw [← hmul, mul_inv_cancel, hone]
    exact ⟨hi.injective, hj.surjective⟩
  · intro g k x hx
    change (g.val : A) * (x : A) - (x : A) ∈ J ^ (k + 1)
    rw [show (g.val : A) * (x : A) - (x : A) = ((g.val : A) - 1) * (x : A) by noncomm_ring]
    rw [pow_succ']
    exact Submodule.mul_mem_mul (hG g) hx
