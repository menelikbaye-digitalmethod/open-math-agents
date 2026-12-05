import OMAStatements.S_mo_423520

/-!
Proof of `mo-423520`: independent sign-change involutions preserve the three
defining quadrics, with an explicit witness at `x = 1, y = 0, z = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423520.main := by
  intro x y z w t s a b c ha hb hc h1 h2 h3
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · linear_combination h1 - w ^ 2 * ha
  · linear_combination h2 - t ^ 2 * hb
  · linear_combination h3 - s ^ 2 * hc
  · linear_combination w * ha
  · linear_combination t * hb
  · linear_combination s * hc
  · norm_num
