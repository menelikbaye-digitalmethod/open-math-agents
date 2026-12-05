-- Credit: @zhibuzhibu
import OMAStatements.S_mo_441508

namespace OMA.Work

theorem exists_base_element_in_ideal
    {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    (φ : R →+* S)
    (hIntegral : ∀ a : S, ∃ p : Polynomial R, p.Monic ∧ p.eval₂ φ a = 0)
    {I : Ideal S} (hI : I ≠ ⊥) :
    ∃ f : R, f ≠ 0 ∧ φ f ∈ I := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨p, hp, hpa⟩ := hIntegral a
  obtain ⟨i, hi0, hiI⟩ :=
    Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem
      (f := φ) ha0 haI hp.ne_zero hpa
  exact ⟨p.coeff i, hi0, hiI⟩

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_441508.main := by
  intro K _ _ n A _ _ _ _ π _ hIntegral hPoints I hI
  obtain ⟨f, hf0, hfI⟩ :=
    OMA.Work.exists_base_element_in_ideal π.toRingHom hIntegral hI
  obtain ⟨x, hx⟩ := hPoints f hf0
  refine ⟨x, ?_⟩
  intro hVanish
  exact hx (hVanish (π f) hfI)
