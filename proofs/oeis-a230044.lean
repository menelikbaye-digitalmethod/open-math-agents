import OMAStatements.S_oeis_a230044

open OMA.S_oeis_a230044

-- The Pell step used in the existing proof preserves the difference between
-- the triangular number and the square while increasing the square root.
theorem OMA.solution : type_of% @OMA.S_oeis_a230044.main := by
  funext k
  apply propext
  constructor
  · intro h
    have grow (b : Nat) : ∃ s m, b ≤ s ∧ k + s ^ 2 = T m := by
      induction b with
      | zero =>
        obtain ⟨s, m, e⟩ := h
        exact ⟨s, m, Nat.zero_le _, e⟩
      | succ b ih =>
        obtain ⟨s, m, hs, e⟩ := ih
        refine ⟨2*m + 3*s + 1, 3*m + 4*s + 1, by omega, ?_⟩
        have twice (v : Nat) : 2 * T v = v * (v + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self v).two_dvd
        have := twice m
        have := twice (3*m + 4*s + 1)
        grind
    obtain ⟨s, m, hs, e⟩ := grow (k + 1)
    refine ⟨m, ?_, ?_⟩
    · cases m <;> simp_all [T] <;> omega
    · rw [A064784, ← e, Nat.add_comm k, Nat.sqrt_add_eq' s (by omega)]
      omega
  · intro ⟨m, _, e⟩
    refine ⟨Nat.sqrt (T m), m, ?_⟩
    have := Nat.sqrt_le (T m)
    simp only [A064784] at e
    rw [Nat.pow_two] at *
    omega
