import OMAStatements.S_mo_63636
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_63636.main) := by
  intro h
  let a := LinearEquiv.ofRankEq (R := ℚ) ℝ ℂ (Real.rank_rat_real.trans Complex.rank_rat_complex.symm)
  obtain ⟨e, he, _⟩ := h ℝ ℂ ℝ ℂ ⟨a.toAddEquiv⟩
  let l := e.toAddMonoidHom.toRealLinearMap he
  have hs : Function.Surjective l := e.surjective
  have hi := LinearMap.finrank_le_finrank_of_surjective hs
  simpa [Complex.finrank_real_complex] using hi
