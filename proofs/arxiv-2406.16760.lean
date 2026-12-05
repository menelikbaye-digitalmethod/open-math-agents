import OMAStatements.S_arxiv_2406_16760
import Mathlib

open OMA.S_arxiv_2406_16760

namespace OMA.P_arxiv_2406_16760
end OMA.P_arxiv_2406_16760

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_16760.main := by
  intro V W _ _ _ _ _ _ U hVW hinj
  rw [hVW]
  suffices h : Module.finrank ℂ U ≤ 1 by omega
  by_cases hU : ∃ u ∈ U, u ≠ 0
  · obtain ⟨u₀, hu₀U, hu₀⟩ := hU
    have hi : Function.Injective u₀ := hinj u₀ hu₀U hu₀
    have hs : Function.Surjective u₀ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hVW).mp hi
    let e : V ≃ₗ[ℂ] W := LinearEquiv.ofBijective u₀ ⟨hi, hs⟩
    have hnt : Nontrivial V := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hu₀ (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply])
    refine finrank_le_one (⟨u₀, hu₀U⟩ : U) fun w => ?_
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((e.symm : W →ₗ[ℂ] V) ∘ₗ (w : V →ₗ[ℂ] W))
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hwv : (w : V →ₗ[ℂ] W) v = c • u₀ v := by
      have h1 := hv.apply_eq_smul
      have h2 : e ((e.symm : W →ₗ[ℂ] V) ((w : V →ₗ[ℂ] W) v)) = e (c • v) := by
        simpa using congrArg e h1
      have h3 : e v = u₀ v := rfl
      simpa [h3] using h2
    have hmem : (w : V →ₗ[ℂ] W) - c • u₀ ∈ U := U.sub_mem w.2 (U.smul_mem c hu₀U)
    have hzero : (w : V →ₗ[ℂ] W) - c • u₀ = 0 := by
      by_contra hne
      have hinj' := hinj _ hmem hne
      have : ((w : V →ₗ[ℂ] W) - c • u₀) v = ((w : V →ₗ[ℂ] W) - c • u₀) 0 := by
        simp [hwv]
      exact hv.2 (hinj' this)
    refine ⟨c, Subtype.ext ?_⟩
    simp only [SetLike.mk_smul_mk]
    exact (sub_eq_zero.mp hzero).symm
  · push Not at hU
    have : U = ⊥ := (Submodule.eq_bot_iff U).mpr hU
    subst this
    simp
