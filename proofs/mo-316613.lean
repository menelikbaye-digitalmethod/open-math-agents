import OMAStatements.S_mo_316613

/-!
Proof of `mo-316613`: polynomial identity and inequality comparing `good` and `total`
for the three-cluster acute-triangle count for `m ≥ 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316613.main := by
  intro m hm good total
  have hid : 9 * good - 5 * total = 9 * m ^ 2 - 5 * m := by
    dsimp [good, total]
    ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ 9 * m ^ 2 - 5 * m := by nlinarith
  linarith
