import OMAStatements.S_oeis_a198291
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

theorem OMA.solution : type_of% @OMA.S_oeis_a198291.main := by
  intro D n _
  obtain ⟨r, h, p⟩ := Nat.exists_infinite_primes (2 ^ (n + 1) + 1)
  have := Nat.one_le_two_pow (n := n)
  have t : ∀ x ∈ Finset.Icc 1 n, 2 ^ x < 2 ^ (n + 1) ∧ 1 ≤ 2 ^ x ∧ 2 ∣ 2 ^ x := fun x hx => by
    simp at hx; exact ⟨Nat.pow_lt_pow_right (by norm_num) (by omega), Nat.one_le_two_pow,
      dvd_pow_self 2 (by omega)⟩
  refine (D ((Finset.Icc 1 n).image fun x => (2 * r, 2 ^ (n + 1) + 3 * r - 2 ^ x))
    (by simp; omega) fun q hq => ?_).elim fun m hm =>
      ⟨2 * r * m + (2 ^ (n + 1) + 3 * r), fun x hx => ?_, ?_⟩
  any_goals rw [← Nat.cast_two (R := ℤ), ← Nat.cast_pow]
  · have := Fact.mk hq
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ZMod q) = -(2 ^ (n + 1) + 3 * r) / (2 * r) :=
      ⟨_, ZMod.natCast_zmod_val _⟩
    refine ⟨z, ?_⟩
    simp only [Finset.forall_mem_image]
    intro x hx d
    have := t x hx
    by_cases c : q ∣ 2 * r
    · rcases hq.dvd_mul.1 c with c | c
      · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 c] at d
        have := mul_assoc 2 r z
        have := p.eq_two_or_odd
        omega
      · rw [(Nat.prime_dvd_prime_iff_eq hq p).1 c] at d
        have := Nat.le_of_dvd (by omega)
          (Nat.dvd_sub d (⟨2 * z + 3, by ring⟩ : r ∣ 2 * r * z + 3 * r))
        omega
    · have e : q ∣ 2 * r * z + (2 ^ (n + 1) + 3 * r) := by
        rw [← ZMod.natCast_eq_zero_iff] at c ⊢
        push_cast at c ⊢
        rw [hz, mul_div_cancel₀ _ c, neg_add_cancel]
      exact c ((hq.dvd_of_dvd_pow ((Nat.dvd_add_right d (c := 2 ^ x)).1 (by convert e using 1; omega))).mul_right r)
  · have := t x hx
    convert hm (2 * r, _) (Finset.mem_image_of_mem _ hx) using 2
    dsimp only
    omega
  · have : r * (2 * m + 3) = 2 * r * m + 3 * r := by ring
    rw [show ((2 ^ (n + 1) : ℕ) - (↑(2 * r * m + (2 ^ (n + 1) + 3 * r)) : ℤ)).natAbs
        = r * (2 * m + 3) by omega]
    exact ⟨by omega, Nat.not_prime_mul (by omega) (by omega)⟩
