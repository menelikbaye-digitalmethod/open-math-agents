import OMAStatements.S_mo_341856

theorem OMA.solution : type_of% @OMA.S_mo_341856.main := by
  constructor
  · intro A _ a b x ha hb h
    exact fuglede_putnam_rosenblum ⟨ha⟩ ⟨hb⟩ h
  · intro R _ _ hBaer S _
    obtain ⟨e, he, hann⟩ := hBaer S
    -- The annihilator is eR, so its generating projection annihilates S on the right.
    have heAnn : ∀ p ∈ S, p * e = 0 :=
      (hann e).2 ⟨1, (mul_one e).symm⟩
    refine ⟨1 - e, he.one_sub, ?_, ?_⟩
    · intro p hp
      rw [mul_sub, mul_one, heAnn p hp, sub_zero]
    · intro r _ hr
      -- For every upper bound r, its complement lies in eR.
      obtain ⟨y, hy⟩ := (hann (1 - r)).1 (by
        intro p hp
        rw [mul_sub, mul_one, hr p hp, sub_self])
      have hzero : (1 - e) * (1 - r) = 0 := by
        rw [hy, ← mul_assoc, he.one_sub_mul_self, zero_mul]
      rw [mul_sub, mul_one, sub_eq_zero] at hzero
      exact hzero.symm
