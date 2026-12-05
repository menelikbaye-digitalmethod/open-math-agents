import OMAStatements.S_mse_4238053

open OMA.S_mse_4238053

theorem OMA.solution : type_of% @OMA.S_mse_4238053.main := by
  intro t ht
  unfold Decomposes
  have htc : 0 < (t : ℚ) := by exact_mod_cast ht
  refine ⟨⟨by positivity, by positivity, by positivity, ?_⟩,
    ⟨by positivity, by positivity, by positivity, ?_⟩,
    ⟨by positivity, by positivity, by positivity, ?_⟩,
    ⟨by positivity, by positivity, by positivity, ?_⟩,
    ⟨by positivity, by positivity, by positivity, ?_⟩, fun k =>
    ⟨by positivity, by positivity, by positivity, ?_⟩⟩ <;>
      push_cast <;> field_simp <;> ring