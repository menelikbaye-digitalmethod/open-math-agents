import OMAStatements.S_mo_322164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322164.main := by
  intro K _ x
  obtain ⟨R, P, hP⟩ := x
  constructor
  · intro hmax
    haveI := hP
    let L : LocalSubring K := LocalSubring.ofPrime R P
    have hmem : ∀ r : R, (Subring.inclusion (LocalSubring.le_ofPrime R P) r) ∈
        IsLocalRing.maximalIdeal L.toSubring ↔ r ∈ P := fun r =>
      IsLocalization.AtPrime.to_map_mem_maximal_iff L.toSubring P r
    have hcomap : (IsLocalRing.maximalIdeal L.toSubring).comap
        (Subring.inclusion (LocalSubring.le_ofPrime R P)) = P := by
      ext r; exact hmem r
    have hLR : L.toSubring ≤ R := by
      obtain ⟨h, _⟩ := hmax ⟨L.toSubring, IsLocalRing.maximalIdeal L.toSubring, inferInstance⟩
        ⟨LocalSubring.le_ofPrime R P, hcomap⟩
      exact h
    have hRL : R ≤ L.toSubring := LocalSubring.le_ofPrime R P
    have hLReq : L.toSubring = R := le_antisymm hLR hRL
    have hmaxL : IsMax L := by
      intro S hS
      obtain ⟨hh, hloc⟩ := hS
      have hle : (⟨R, P, hP⟩ : OMA.S_mo_322164.Pair K).le
          ⟨S.toSubring, IsLocalRing.maximalIdeal S.toSubring, inferInstance⟩ := by
        refine ⟨hRL.trans hh, ?_⟩
        ext r
        rw [Ideal.mem_comap]
        rw [← hmem r]
        simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_iff_not]
        exact (isUnit_map_iff (Subring.inclusion hh)
          (Subring.inclusion (LocalSubring.le_ofPrime R P) r))
      obtain ⟨h2, _⟩ := hmax _ hle
      have : S = L := LocalSubring.toSubring_injective (le_antisymm (h2.trans hLReq.symm.le) hh)
      rw [this]
    obtain ⟨B, hB⟩ := LocalSubring.exists_valuationRing_of_isMax hmaxL
    have key : ∀ (B : ValuationSubring K) (L : LocalSubring K), B.toLocalSubring = L →
        ∀ (z : K) (hz : z ∈ L.toSubring),
          (⟨z, hz⟩ : L.toSubring) ∈ IsLocalRing.maximalIdeal L.toSubring ↔ z ∈ B.nonunits := by
      intro B L h
      subst h
      intro z hz
      exact (B.coe_mem_nonunits_iff (a := ⟨z, hz⟩)).symm
    refine ⟨B, (congrArg LocalSubring.toSubring hB).trans hLReq, fun r => ?_⟩
    rw [← hmem r]
    exact key B L hB r.1 (hRL r.2)
  · rintro ⟨A, hA, hnon⟩ y ⟨h, hy⟩
    obtain ⟨S, Q, hQ⟩ := y
    simp only at hA hnon h hy
    have hSR : S ≤ R := by
      intro z hz
      by_contra hzR
      have hzA : z ∉ A := fun hh => hzR (hA ▸ hh)
      have hz0 : z ≠ 0 := fun e => hzR (e ▸ R.zero_mem)
      have hinv : z⁻¹ ∈ A.nonunits := A.inv_mem_nonunits_iff.mpr (Or.inr hzA)
      have hinvA : z⁻¹ ∈ A := A.nonunits_subset hinv
      have hinvR : z⁻¹ ∈ R := hA ▸ hinvA
      have hmem : (⟨z⁻¹, hinvR⟩ : R) ∈ P := (hnon ⟨z⁻¹, hinvR⟩).mpr hinv
      have h1 : (⟨z⁻¹, h hinvR⟩ : S) ∈ Q := by
        rw [← hy] at hmem
        exact hmem
      have : (1 : S) ∈ Q := by
        have := Q.mul_mem_left (⟨z, hz⟩ : S) h1
        convert this using 1
        apply Subtype.ext
        simp [hz0]
      exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    refine ⟨hSR, ?_⟩
    ext z
    rw [Ideal.mem_comap]
    have := congrArg (fun I => (⟨z.1, hSR z.2⟩ : R) ∈ I) hy
    simp only [Ideal.mem_comap] at this
    exact Iff.of_eq this.symm
