import OMAReductions.R_oeis_a341658_R2

/-!
The reduction tests 13 and 17. Their squared predecessors have 16 and
18 positive divisors, respectively. The original set contains 29, 43,
and 53. A sufficient condition for further members comes from the
factorization (24k+5)²−1 = 2³ · 3 · (6k+1) · (4k+1).
-/

namespace A341658Correction

theorem proposed_counts :
    ((13 : ℕ)^2 - 1).divisors.card = 16 ∧ ((17 : ℕ)^2 - 1).divisors.card = 18 := by decide

set_option maxRecDepth 16000 in
theorem actual_members :
    ∀ p ∈ ({29, 43, 53} : Finset ℕ), p.Prime ∧ (p^2 - 1).divisors.card = 32 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- A triple of primes gives the divisor pattern (3,1,1,1). -/
theorem linear_forms {k : ℕ} (hk : 0 < k)
    (hp : (24*k+5).Prime) (hq : (6*k+1).Prime) (hr : (4*k+1).Prime) :
    (24*k+5).Prime ∧ ((24*k+5)^2 - 1).divisors.card = 32 := by
  refine ⟨hp, ?_⟩
  let q := 6*k+1
  let r := 4*k+1
  have cq : Nat.Coprime 24 q := by
    rw [show 24 = 2^3 * 3 by decide]
    apply Nat.Coprime.mul_left
    · exact ((Nat.coprime_primes (by decide) hq).mpr (by dsimp [q]; omega)).pow_left _
    · exact (Nat.coprime_primes (by decide) hq).mpr (by dsimp [q]; omega)
  have cr : Nat.Coprime 24 r := by
    rw [show 24 = 2^3 * 3 by decide]
    apply Nat.Coprime.mul_left
    · exact ((Nat.coprime_primes (by decide) hr).mpr (by dsimp [r]; omega)).pow_left _
    · exact (Nat.coprime_primes (by decide) hr).mpr (by dsimp [r]; omega)
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (by dsimp [q,r]; omega)
  have fac : (24*k+5)^2 - 1 = (24*q)*r := by
    dsimp [q,r]
    apply Nat.sub_eq_of_eq_add
    ring
  have card_prime (p : ℕ) (hp : p.Prime) : p.divisors.card = 2 := by
    rw [← ArithmeticFunction.sigma_zero_apply]
    simpa using (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
  rw [fac, (cr.mul_left cqr).card_divisors_mul, cq.card_divisors_mul,
    card_prime q hq, card_prime r hr, show (24 : ℕ).divisors.card = 8 by decide]

end A341658Correction

theorem OMA.solution : OMA.R_oeis_a341658_R2.H1 := by
  intro k hk hp hq hr
  exact (A341658Correction.linear_forms hk hp hq hr).2
