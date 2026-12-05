import OMAStatements.S_mo_286306

/-!
Proof of `mo-286306`: in a torsion-free chain complex over an integral domain,
`d₁ c = r • b` with `r ≠ 0` implies `d₀ b = 0`, and shifting `c` by `r • u`
shifts `b` by `d₁ u`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286306.main := by
  intro R A B C _ _ _ _ _ _ _ _ _ _ d₁ d₀ r hr chain c c' u b b' h h' hc
  constructor
  · have hzero : r • d₀ b = 0 := by
      rw [← map_smul, ← h, chain c]
    exact (smul_eq_zero.mp hzero).resolve_left hr
  · have hmul : r • b' = r • (b + d₁ u) := by
      calc
        r • b' = d₁ c' := h'.symm
        _ = d₁ (c + r • u) := by rw [hc]
        _ = d₁ c + r • d₁ u := by rw [map_add, map_smul]
        _ = r • b + r • d₁ u := by rw [h]
        _ = r • (b + d₁ u) := (smul_add r b (d₁ u)).symm
    exact smul_right_injective B hr hmul
