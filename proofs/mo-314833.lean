import OMAStatements.S_mo_314833
import Mathlib
open OMA.S_mo_314833 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_314833.main := by
  intro k _ f g _
  let I := Ideal.span (equations f g)
  constructor
  · intro B _ _ v
    constructor
    · intro hv
      have hi : I ≤ RingHom.ker (aeval v : R k →ₐ[k] B) := Ideal.span_le.mpr hv
      let φ := Ideal.Quotient.liftₐ I (aeval v) (fun a ha => hi ha)
      refine ⟨φ, fun j => aeval_X v j, ?_⟩
      intro ψ hψ
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro j
      exact (hψ j).trans (aeval_X v j).symm
    · rintro ⟨φ, hφ, _⟩ h hh
      have he : φ.comp (Ideal.Quotient.mkₐ k I) = aeval v := by
        apply MvPolynomial.algHom_ext
        intro j
        exact (hφ j).trans (aeval_X v j).symm
      rw [← he]
      change φ (Ideal.Quotient.mk I h) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hh), map_zero]
  · refine ⟨RingHom.ker (restrictCharts I), ?_, ⟨RingHom.quotientKerEquivRange _⟩⟩
    intro p
    rw [RingHom.mem_ker, funext_iff]
    apply forall_congr'
    intro c
    let q := Ideal.Quotient.mk I
    let m := q (chartMon c)
    change algebraMap _ (Localization.Away m) (q p) = 0 ↔ _
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers m)]
    constructor
    · rintro ⟨⟨x,hx⟩, h⟩
      obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
      refine ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
      simpa only [map_mul, map_pow] using h
    · rintro ⟨n,hn⟩
      refine ⟨⟨m^n, (Submonoid.mem_powers_iff _ _).mpr ⟨n,rfl⟩⟩, ?_⟩
      simpa only [map_mul, map_pow] using Ideal.Quotient.eq_zero_iff_mem.mpr hn
