import OMAStatements.S_mo_342046
import Mathlib
open OMA.S_mo_342046
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342046.main) := by
  intro h
  obtain ⟨e⟩ := h (-1) (neg_ne_zero.mpr one_ne_zero)
  have hb : IntermediateField.adjoin K (coords (-1)) = ⊥ := by
    apply le_antisymm _ bot_le
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨x, y, he, hy, hz⟩
    subst y
    rcases hz with hz | hz
    · rw [hz]
      have hx : x * (x - 1) * (x + 1) = 0 := by
        push_cast at he
        linear_combination -he
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · rw [hx]; exact zero_mem _
        · rw [sub_eq_zero.mp hx]; exact one_mem _
      · have hx' : x = -1 := by linear_combination hx
        rw [hx']; exact neg_mem (one_mem _)
    · rw [hz]; exact zero_mem _
  let i : GaussianInt := ⟨0, 1⟩
  let f := Ideal.Quotient.mk (Ideal.span ({(2 : GaussianInt)} : Set GaussianInt))
  have hi : i * i = -1 := by decide
  have hu : IsUnit (f i) := by
    refine ⟨⟨f i, f (-i), ?_, ?_⟩, rfl⟩
    · rw [← map_mul, mul_neg, hi, neg_neg, map_one]
    · rw [← map_mul, neg_mul, hi, neg_neg, map_one]
  obtain ⟨u, huu⟩ := hu
  have he : ∀ g : IntermediateField.adjoin K (coords (-1)) ≃ₐ[K]
      IntermediateField.adjoin K (coords (-1)), g = 1 := by
    rw [hb]
    intro g
    ext x
    obtain ⟨y, hy⟩ := (IntermediateField.mem_bot.mp x.property)
    have hh : algebraMap K (⊥ : IntermediateField K ℂ) y = x := Subtype.ext hy
    rw [← hh, g.commutes]
    rfl
  have h1 : u = 1 := by
    calc
      u = e (e.symm u) := (e.apply_symm_apply u).symm
      _ = e 1 := congrArg e (he (e.symm u))
      _ = 1 := map_one e
  have hh : f i = f 1 := by rw [← huu, h1, Units.val_one, map_one]
  have hd : (2 : GaussianInt) ∣ i - 1 := by
    apply (Ideal.mem_span_singleton).mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, hh, sub_self]
  obtain ⟨c, hc⟩ := hd
  have hc' := congrArg Zsqrtd.im hc
  simp [i, Zsqrtd.im_mul] at hc'
  omega
