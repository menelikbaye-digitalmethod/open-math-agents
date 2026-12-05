import OMAStatements.S_mo_498138

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_498138.main := by
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h (x + 1)
    refine ⟨x + 1 + y, by omega, Nat.prime_def_lt'.2 ⟨by nlinarith, ?_⟩⟩
    rintro m hm hlt ⟨k, hk⟩
    have hk' : 2 ≤ k := by nlinarith
    apply hy (m - 2) (k - 2)
    rwa [Nat.sub_add_cancel hm, Nat.sub_add_cancel hk']
  · intro h x
    obtain ⟨n, hn, hp⟩ := h x
    refine ⟨n - x, fun u v e => ?_⟩
    rw [Nat.add_sub_of_le hn] at e
    exact Nat.not_prime_mul (by omega) (by omega) (e ▸ hp)
