import OMAStatements.S_mo_320714

-- forward: a prime avoiding the submonoid of all (1+i)*x^n, if it missed 0, would contradict h
theorem OMA.solution : type_of% @OMA.S_mo_320714.main := fun R _ I J _ _ =>
  ⟨fun h x hx => not_not.1 fun h0 =>
    let ⟨p, hp, _, hd⟩ := Ideal.exists_le_prime_disjoint ⊥ ⟨⟨{z | ∃ i ∈ I, ∃ n, (1 + i) * x ^ n = z},
      fun ⟨i, hi, n, h⟩ ⟨j, hj, m, h'⟩ => ⟨i+j*(1+i), I.add_mem hi (I.mul_mem_right _ hj), n+m, h ▸ h' ▸ by ring⟩⟩,
      0, I.zero_mem, 0, by simp⟩ (by simpa using h0)
    hd.le_bot ⟨h p hp (fun i hi h1 => hd.le_bot ⟨h1, i, hi, 0, by simp⟩) hx, 0, I.zero_mem, 1, by simp⟩,
  fun h p hp hn x hx => let ⟨i, hi, n, he⟩ := h x hx
    hp.mem_of_pow_mem n ((hp.mem_or_mem (he ▸ p.zero_mem)).resolve_left (hn i hi))⟩
