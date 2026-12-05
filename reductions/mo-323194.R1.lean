import OMAStatements.S_mo_323194

/-!
Reduction mo-323194.R1 of MathOverflow 323194: iterating `s(Q) = Q ∑_{p ∣ Q} 1/p` from any `Q`
reaches `0`.
Credit: @loopstudioapp

Descent on `Q`. If `Q > 0` and `∑_{p ∣ Q} 1/p < 1`, then `s(Q) = Q ∑_{p ∣ Q} 1/p < Q`, so the orbit
of `Q` reaches `0` once the orbit of the smaller number `s(Q)` does (strong induction). `Q = 0` is
already `0`. What is left are the `Q` whose prime reciprocals sum to at least `1`, given the claim
for every smaller number: `H1` is the case `30 ∣ Q` (the primes `2, 3, 5` alone give a sum above
`1`), and `H2` is the case `¬ 30 ∣ Q`, which needs a larger set of primes such as `2, 3, 7, 43`.
-/

namespace OMA.R_mo_323194_R1

open OMA.S_mo_323194

/-- Orbits through multiples of `30` with prime reciprocal sum at least `1`. -/
def H1 : Prop := ∀ Q : ℕ, 30 ∣ Q → 1 ≤ ∑ p ∈ Q.primeFactors, (1 / (p : ℚ)) →
  (∀ m < Q, ∃ n : ℕ, s^[n] m = 0) → ∃ n : ℕ, s^[n] Q = 0

/-- Orbits through non-multiples of `30` with prime reciprocal sum at least `1`. -/
def H2 : Prop := ∀ Q : ℕ, ¬ 30 ∣ Q → 1 ≤ ∑ p ∈ Q.primeFactors, (1 / (p : ℚ)) →
  (∀ m < Q, ∃ n : ℕ, s^[n] m = 0) → ∃ n : ℕ, s^[n] Q = 0

theorem s_cast (Q : ℕ) :
    ((s Q : ℕ) : ℚ) = (Q : ℚ) * ∑ p ∈ Q.primeFactors, (1 / (p : ℚ)) := by
  simp only [s]
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpd : p ∣ Q := Nat.dvd_of_mem_primeFactors hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [Nat.cast_div hpd hp0]
  field_simp

theorem s_lt {Q : ℕ} (hQ : Q ≠ 0) (h : ∑ p ∈ Q.primeFactors, (1 / (p : ℚ)) < 1) : s Q < Q := by
  have hQpos : (0 : ℚ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ
  have hlt : ((s Q : ℕ) : ℚ) < Q := by
    rw [s_cast]
    nlinarith
  exact_mod_cast hlt

theorem main : H1 → H2 → type_of% @OMA.S_mo_323194.main := by
  intro h1 h2 Q
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    by_cases hQ : Q = 0
    · exact ⟨0, by simp [hQ]⟩
    by_cases hsum : 1 ≤ ∑ p ∈ Q.primeFactors, (1 / (p : ℚ))
    · by_cases h30 : 30 ∣ Q
      · exact h1 Q h30 hsum ih
      · exact h2 Q h30 hsum ih
    · rw [not_le] at hsum
      obtain ⟨n, hn⟩ := ih (s Q) (s_lt hQ hsum)
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

end OMA.R_mo_323194_R1
