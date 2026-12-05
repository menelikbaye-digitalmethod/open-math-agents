import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R11.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R11
-- Credit: @futurum-dev

/-! The reduction file proves this hypothesis itself as the theorem supported_extraction (anchor core extraction with
the pencil and point-deletion bounds). -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11.H1 :=
  OMA.R_Erdos101_erdos_101_R3_H2_R11.supported_extraction
