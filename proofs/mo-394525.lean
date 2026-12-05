import OMAStatements.S_mo_394525
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := by
  intro X G K _ _ _ _
  classical
  let R : X → Quotient (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X))) :=
    fun x => Quotient.mk _ (Quotient.mk (MulAction.orbitRel G X) x)
  let H : Subgroup (Equiv.Perm X) :=
    { carrier := {σ : Equiv.Perm X | ∀ x, R (σ x) = R x},
      one_mem' := fun x => rfl,
      mul_mem' := by
        intro a b ha hb x
        show R (a (b x)) = R x
        rw [ha (b x), hb x],
      inv_mem' := by
        intro a ha x
        have := ha (a⁻¹ x)
        rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at this
        exact this.symm }
  refine ⟨H, ?_⟩
  intro x y
  constructor
  · rintro ⟨⟨h, hh⟩, rfl⟩
    exact (hh x).symm
  · intro hxy
    refine ⟨⟨Equiv.swap x y, ?_⟩, ?_⟩
    · intro z
      show R (Equiv.swap x y z) = R z
      by_cases h1 : z = x
      · subst h1; rw [Equiv.swap_apply_left]; exact hxy.symm
      · by_cases h2 : z = y
        · subst h2; rw [Equiv.swap_apply_right]; exact hxy
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · show Equiv.swap x y x = y
      exact Equiv.swap_apply_left x y
