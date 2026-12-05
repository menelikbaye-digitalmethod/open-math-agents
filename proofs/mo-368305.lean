import OMAStatements.S_mo_368305
import Mathlib
open OMA.S_mo_368305 AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368305.main) := by
  intro h
  have hc := h (ZMod 2) (Multiplicative ℤ) (by
    intro U ho hU
    exact Set.Finite.isCompact (Set.toFinite _))
  let f := fun _ : Multiplicative ℤ => pt (ZMod 2)
  let e := TopCat.homeoOfIso ((PreservesCoproduct.iso Scheme.forgetToTop f) ≪≫
    TopCat.sigmaIsoSigma (fun i => Scheme.forgetToTop.obj (f i)))
  letI : CompactSpace (Scheme.forgetToTop.obj (∐ f)) := hc
  haveI : CompactSpace (Σ i, (f i).carrier) := e.compactSpace
  have hs : Continuous (Sigma.fst : (Σ i, (f i).carrier) → Multiplicative ℤ) :=
    continuous_sigma (fun _ => continuous_const)
  have hr := isCompact_range hs
  rw [Set.range_eq_univ.mpr Sigma.fst_surjective] at hr
  exact Set.infinite_univ (isCompact_iff_finite.mp hr)
