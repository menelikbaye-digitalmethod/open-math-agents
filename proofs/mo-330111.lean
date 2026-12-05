import OMAStatements.S_mo_330111
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330111.main := by
  constructor
  · intro R A _ _ _ _ _
    exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  · intro R A _ _ _ _ _
    have : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
    have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finitePresentation R A
    exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
