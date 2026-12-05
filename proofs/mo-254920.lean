import OMAStatements.S_mo_254920
import Mathlib
open OMA.S_mo_254920 Matrix
private lemma de {K : Type*} [Field K] (g : G K) (i j : Fin 2) : entry (dual g) i j = entry g⁻¹ ((Equiv.swap 0 1) j) ((Equiv.swap 0 1) i) := by rfl
private lemma bor {K : Type*} [Field K] (g : G K) (h : entry g 1 0 = 0) : entry (dual g) 0 0 = (entry g 1 1)⁻¹ ∧ entry (dual g) 1 0 = 0 := by
  have z (j : Fin 2) := congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 1 j) g.mul_inv
  have zz := z 1
  have zo := z 0
  unfold entry at h
  simp [Matrix.mul_apply, Fin.sum_univ_two, h] at zz zo
  rw [de g 0 0, de g 1 0]
  simpa [entry] using And.intro (inv_eq_of_mul_eq_one_right zz).symm (zo.resolve_left (left_ne_zero_of_mul_eq_one zz))

theorem OMA.solution : type_of% @OMA.S_mo_254920.main := by
  intro K _ _ _ c d _ _
  let e : U K ≃* G K := { toFun := fun g => g.val.1, invFun := fun g => ⟨(g,dual g),rfl⟩, left_inv := fun g => Subtype.ext (Prod.ext rfl g.property), right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  have h₁ : Continuous e := continuous_fst.comp continuous_subtype_val
  have hd : Continuous (dual (K := K)) := by
    apply Units.continuous_iff.mpr
    constructor
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      change Continuous (fun g : G K => entry (dual g) i j)
      simp_rw [de]; exact (Units.continuous_val.comp continuous_inv).matrix_elem _ _
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      change Continuous (fun g : G K => entry (dual g)⁻¹ i j)
      simp_rw [← map_inv, de, inv_inv]; exact Units.continuous_val.matrix_elem _ _
  have h₂ : Continuous e.symm := (continuous_id.prodMk hd).subtype_mk _
  refine ⟨e, fun _ => rfl, h₁, h₂, ?_, fun f g x => congrArg f (map_mul e x g)⟩
  intro f
  constructor
  · rintro ⟨lc,h⟩
    refine ⟨lc.comp_continuous h₁, ?_⟩
    intro b hb _ x
    have hdiag := (bor b.val.1 hb).1
    rw [show dual b.val.1 = b.val.2 from b.property] at hdiag
    simpa [e, Function.comp_def, hdiag, div_eq_mul_inv] using h b.val.1 hb x.val.1
  · rintro ⟨lc,h⟩
    refine ⟨?_, ?_⟩
    · simpa [Function.comp_assoc] using lc.comp_continuous h₂
    · intro b hb x
      have hh := h (e.symm b) hb (bor b hb).2 (e.symm x)
      simpa [Function.comp_def,e,(bor b hb).1,div_eq_mul_inv] using hh
