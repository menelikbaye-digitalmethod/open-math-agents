import OMAStatements.S_mo_497537
import Mathlib

open OMA.S_mo_497537

theorem OMA.solution : type_of% @OMA.S_mo_497537.main := by
  intro G _ _ s ⟨e⟩
  have : Subsingleton (intersections G ⊥ ⊥) := by
    constructor
    rintro ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
    exact Subtype.ext (by simp)
  have := e.subsingleton_congr.mp (inferInstance : Subsingleton (Quotient s))
  let q := G ⧸ (⊥ : Subgroup G)
  let π : q → MulAction.orbitRel.Quotient (⊥ : Subgroup G) q := Quotient.mk _
  have inj : Function.Injective π := by
    intro x y h
    obtain ⟨g, hg⟩ := Quotient.exact h
    have hg1 : g = 1 := Subsingleton.elim _ _
    simpa [hg1] using hg.symm
  have : Subsingleton q := inj.subsingleton
  have : Subsingleton G := (QuotientGroup.quotientBot (G := G)).toEquiv.subsingleton_congr.mp inferInstance
  exact not_nontrivial_iff_subsingleton.mpr ‹Subsingleton G› ‹Nontrivial G›

