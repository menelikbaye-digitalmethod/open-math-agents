import OMAStatements.S_oeis_a308040

open OMA.S_oeis_a308040

/-- The predecessor and all competing primes lie strictly below k - 1. -/
private theorem predecessor (k : ℕ) : A308040 k ↔
    ∃ p < k - 1, p.Prime ∧ (∀ q < k - 1, q.Prime → q ≤ p) ∧ (k - p).Prime := by
  unfold A308040 IsPrevPrime
  grind

private theorem primePair (k : ℕ) : A014091 k ↔ ∃ p ≤ k, p.Prime ∧ (k - p).Prime := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨p, by omega, hp, by simpa using hq⟩
  · rintro ⟨p, h, hp, hq⟩
    exact ⟨p, k - p, hp, hq, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308040.main := by
  refine ⟨fun _ k hk => ?_, ?_, ?_, rfl, by decide, ?_⟩
  · constructor
    · rintro ⟨p, hp, hq⟩
      exact ⟨p, hp, hk, k - p, hp.1, hq, by have := hp.2.1; omega⟩
    · rintro ⟨p, hp, _, q, _, hq, rfl⟩
      exact ⟨p, hp, by simpa using hq⟩
  · simp only [predecessor, primePair]
    decide
  · unfold IsPrevPrime
    decide
  · rw [predecessor]
    decide
