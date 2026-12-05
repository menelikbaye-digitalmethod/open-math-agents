import OMAStatements.S_oeis_a092506

open Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a092506.main := by
  have E (r : ℕ) (hr : 0 < r) : (2 * r).totient ≤ r ∧ ((2 * r).totient = r → ∃ j, 2 * r + 1 = 2 ^ j + 1) := by
    induction r using Nat.strong_induction_on with | _ r ih =>
    rcases even_or_odd' r with ⟨s, rfl | rfl⟩
    · rw [totient_two_mul_of_even (even_two_mul s)]
      have ⟨b, e⟩ := ih s (by omega) (by omega)
      exact ⟨by omega, fun h => let ⟨j, hj⟩ := e (by omega); ⟨j + 1, by rw [pow_succ]; omega⟩⟩
    · rw [totient_two_mul_of_odd (odd_two_mul_add_one s)]
      exact ⟨totient_le _, fun _ => ⟨1, by have := totient_lt (2 * s + 1); omega⟩⟩
  ext x
  refine ⟨fun ⟨hx, h⟩ => ?_, ?_⟩
  · rcases lt_or_ge x 3 with hs | hs
    · interval_cases x
      · simp at h
      · exact ⟨prime_two, 0, rfl⟩
    rcases even_or_odd' x with ⟨r, rfl | rfl⟩
    · have := E r (by omega); have := totient_lt (2 * r - 1); omega
    · have ⟨b, e⟩ := E r (by omega); simp at h; have := totient_lt (2 * r + 1)
      exact ⟨(totient_eq_iff_prime (by omega)).1 (by omega), e (by omega)⟩
  · rintro ⟨hp, _ | j, rfl⟩
    · decide
    exact ⟨by simp, by rw [totient_prime hp, Nat.add_sub_cancel, totient_prime_pow_succ prime_two, pow_succ]; omega⟩
