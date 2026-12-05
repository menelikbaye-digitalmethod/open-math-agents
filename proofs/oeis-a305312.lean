import OMAStatements.S_oeis_a305312
import Mathlib

open OMA.S_oeis_a305312

theorem OMA.solution : type_of% @OMA.S_oeis_a305312.main := by
  intro x y m _ _ _ h
  dsimp [form, disc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h]
  · linarith only [h]
  · ring
  · ring
  · intro u v hv
    linarith only [hv]
