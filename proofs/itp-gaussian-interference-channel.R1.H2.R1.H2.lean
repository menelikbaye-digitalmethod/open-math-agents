import OMAReductions.R_itp_gaussian_interference_channel_R1_H2_R1
import Mathlib

/-!
# itp-gaussian-interference-channel.R1.H2.R1.H2

The reduction file itself proves this hypothesis as `bridge`.
-/

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R1_H2_R1.H2 :=
  OMA.R_itp_gaussian_interference_channel_R1_H2_R1.bridge
