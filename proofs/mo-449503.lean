import OMAStatements.S_mo_449503
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449503.main) := by
  intro h
  obtain ⟨I, _, huniq⟩ := h
  let J : Ideal ℤ := Ideal.span ({2} : Set ℤ)
  let K : Ideal ℤ := Ideal.span ({4} : Set ℤ)
  have hJ : J = I := huniq J ⟨Submodule.fg_span (Set.finite_singleton _), le_rfl,
    fun _ _ hle => hle⟩
  have hK : K = I := huniq K (by
    refine ⟨Submodule.fg_span (Set.finite_singleton _), ?_, ?_⟩
    · exact Ideal.span_singleton_le_span_singleton.mpr (by norm_num)
    · intro P hp hle
      apply Ideal.span_le.mpr
      intro x hx
      have hx' : x = 2 := Set.mem_singleton_iff.mp hx
      subst x
      have h4 : (4 : ℤ) ∈ P := hle (Ideal.subset_span (Set.mem_singleton _))
      have h22 : (2 : ℤ) * 2 ∈ P := by norm_num; exact h4
      exact (hp.mem_or_mem h22).elim id id)
  have hJK : J = K := hJ.trans hK.symm
  have h2 : (2 : ℤ) ∈ J := Ideal.subset_span (Set.mem_singleton _)
  have hk : (2 : ℤ) ∈ K := hJK ▸ h2
  have hd : (4 : ℤ) ∣ 2 := Ideal.mem_span_singleton.mp hk
  norm_num at hd
