import OMAStatements.S_mse_123994
import Mathlib

open OMA.S_mse_123994

theorem OMA.solution : type_of% @OMA.S_mse_123994.main := by
  refine ⟨fun p hp => ⟨?_, ?_⟩, fun a => ⟨by ring, ?_, ?_, ?_⟩⟩
  · rw [hp.neg_one_pow]; norm_num
  · unfold primitive; norm_num
  · exact Dvd.intro _ rfl
  · exact ⟨3 * a ^ 2, by ring⟩
  · exact ⟨8575 * a ^ 7, by ring⟩
