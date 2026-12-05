import OMAReductions.R_oeis_a306431_R1

theorem OMA.solution : OMA.R_oeis_a306431_R1.H1 := by
  intro x hx hs hd
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hp, m, rfl⟩ := hs
  have := Fact.mk hp
  have h : ∀ n, ∑ k ∈ Finset.range (n * p), (k : ZMod p) ^ (p * p * m - 1) =
      n * ∑ j ∈ Finset.range p, (j : ZMod p) ^ (p * p * m - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [add_mul, Finset.sum_range_add, ih]
  have h0 := (ZMod.natCast_eq_zero_iff _ p).2 ((dvd_mul_right p p).mul_right m |>.trans hd)
  push_cast [OMA.S_oeis_a306431.G, Finset.sum_Ico_eq_sub _ hx.le] at h0
  have := Nat.sub_ne_zero_of_lt hx
  simp_all [zero_pow, show p * p * m = p * m * p by ring]
