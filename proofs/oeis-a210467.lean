import OMAStatements.S_oeis_a210467
open OMA.S_oeis_a210467
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210467.main) := fun h => by
  have u := Nat.nth_count (p := P32) (n := 2) (by decide)
  have v := Nat.nth_count (p := P32) (n := 5) (by decide)
  rw [show Nat.count P32 2 = 0 by decide] at u
  rw [show Nat.count P32 5 = 1 by decide] at v
  have e : a 2 = 2 := by
    rw [a, Nat.sInf_eq_zero.2 (.inl (show cnt (p32 0 * 2) (p32 (0 + 1) * 2) = 1 by rw [p32, p32, u, v]; decide))]
    exact u
  have : nextPrime 2 ≤ 3 := Nat.sInf_le ⟨Nat.prime_three, by norm_num⟩
  have := h.1 2 le_rfl
  rw [e] at this
  omega
