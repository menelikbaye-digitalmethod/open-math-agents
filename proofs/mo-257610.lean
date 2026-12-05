import OMAStatements.S_mo_257610
import Mathlib
open OMA.S_mo_257610 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_257610.main := by
  intro l hl
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v w h
    funext i
    simpa using DFunLike.congr_fun h (X i)
  · intro f
    refine ⟨fun i => f (X i), ?_⟩
    apply MvPolynomial.algHom_ext
    simp
  · intro v i
    simp
  · intro M _ _
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      refine ⟨Module.mem_support_iff.mpr hv, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 ?_⟩
      apply RingHom.ker_isMaximal_of_surjective (aeval v : R l →ₐ[ℂ] ℂ).toRingHom
      intro z
      exact ⟨C z, by simp⟩
    · intro v _ w _ h
      funext i
      have hm : X i - C (v i) ∈ (point v).asIdeal := by
        change aeval v (X i - C (v i)) = 0
        simp
      rw [h] at hm
      change aeval w (X i - C (v i)) = 0 at hm
      simpa [sub_eq_zero, eq_comm] using hm
    · intro p hp
      have hmax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 hp.2
      have hn : (zeroLocus ℂ p.asIdeal).Nonempty := by
        by_contra hn
        have h := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) p.asIdeal
        rw [Set.not_nonempty_iff_eq_empty.mp hn, vanishingIdeal_empty, p.isPrime.radical] at h
        exact p.isPrime.ne_top h.symm
      obtain ⟨v, hv⟩ := hn
      have he : p = point v := PrimeSpectrum.ext (hmax.eq_of_le (point v).isPrime.ne_top hv)
      subst p
      exact ⟨v, Module.mem_support_iff.mp hp.1, rfl⟩
  · let p : PrimeSpectrum (R l) := ⟨⊥, inferInstance⟩
    refine ⟨p, ?_, ?_⟩
    · rw [Module.support_eq_zeroLocus]
      simp
      intro x hx
      have hz := Module.mem_annihilator.mp hx (1 : R l)
      simpa [p, smul_eq_mul] using hz
    · intro v h
      let i : Fin l := ⟨0, hl⟩
      have hm : X i - C (v i) ∈ (point v).asIdeal := by
        change aeval v (X i - C (v i)) = 0
        simp
      rw [← h] at hm
      change X i - C (v i) = 0 at hm
      have hh := congrArg (aeval (fun j : Fin l => v j + 1) : R l →ₐ[ℂ] ℂ) hm
      simp at hh
