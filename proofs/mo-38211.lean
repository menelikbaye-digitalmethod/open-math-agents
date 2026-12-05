import OMAStatements.S_mo_38211

/-!
For every `k`, with `n = 4 k⁴ + 4 k² = (2 k²)² + (2 k)²` we have `n + 1 = (2 k² + 1)² + 0²` and
`n + 2 = (2 k² + 1)² + 1²`, and `k ↦ 4 k⁴ + 4 k²` is injective.
-/

open OMA.S_mo_38211 in
theorem OMA.solution : type_of% @OMA.S_mo_38211.main := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 4 * k ^ 4 + 4 * k ^ 2)
  · apply StrictMono.injective
    intro a b hab
    have h4 : a ^ 4 < b ^ 4 := Nat.pow_lt_pow_left hab (by norm_num)
    have h2 : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by norm_num)
    show 4 * a ^ 4 + 4 * a ^ 2 < 4 * b ^ 4 + 4 * b ^ 2
    omega
  · intro k
    refine ⟨⟨2 * k ^ 2, 2 * k, by ring⟩, ⟨2 * k ^ 2 + 1, 0, by ring⟩, ⟨2 * k ^ 2 + 1, 1, by ring⟩⟩
