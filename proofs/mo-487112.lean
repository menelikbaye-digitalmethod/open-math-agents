import OMAStatements.S_mo_487112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487112.main := by
  intro p hp hp2 hfac
  haveI := Fact.mk hp
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2x : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hw : Int.ModEq (p : ℤ) ((p - 1).factorial : ℤ) (-1) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact ZMod.wilsons_lemma (p := p)
  apply Nat.sInf_le
  refine ⟨by omega, ?_⟩
  rw [h2x]
  exact hfac.trans hw.symm
