import OMAStatements.S_mo_335971
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335971.main := by
  intro B A _ _ _ I hI n r P h
  let J := I.map (algebraMap B A)
  have hj : J ^ 2 = ⊥ := by simp [J, ← Ideal.map_pow, hI]
  change IsUnit (Ideal.Quotient.mk J P.jacobian) at h
  have hu : IsUnit P.jacobian := by
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
    have hm : 1 - P.jacobian*x ∈ J := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      simp [hv]
    have hn : IsNilpotent (1-P.jacobian*x) := by
      refine ⟨2, ?_⟩
      have ht := Ideal.pow_mem_pow hm 2
      rwa [hj, Submodule.mem_bot] at ht
    have ht := hn.isUnit_one_sub
    simp only [sub_sub_cancel] at ht
    exact isUnit_of_mul_isUnit_left ht
  let Q : Algebra.SubmersivePresentation B A (Fin n) (Fin r) := ⟨P, hu⟩
  haveI : Algebra.IsStandardSmooth B A := by
    first | exact Q.isStandardSmooth | exact ⟨_, _, _, _, ⟨Q⟩⟩ | exact ⟨_, _, Q⟩ | exact ⟨_, _, ⟨Q⟩⟩ | constructor <;> solve_by_elim
  exact (inferInstance : Algebra.Smooth B A).flat
