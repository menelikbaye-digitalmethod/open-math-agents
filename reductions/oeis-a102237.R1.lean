import OMAStatements.S_oeis_a102237

-- Reduction oeis-a102237.R1 of A102237: a(n) = 2^n for n > 5.
-- Credit: @PieLord757
-- Proved here: every m with Omega(m) = n satisfies m >= 2^n, and Omega(2^n) = n.
-- What remains is that 2^n is a sum of n distinct primes: H1 for 5 < n <= 20 (finitely many
-- explicit witnesses), H2 for n > 20.

namespace OMA.R_oeis_a102237_R1

/-- For `5 < n ≤ 20`, `2^n` is a sum of `n` distinct primes. -/
def H1 : Prop := ∀ n : ℕ, 5 < n → n ≤ 20 →
  ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, p.Prime) ∧ ∑ p ∈ S, p = 2 ^ n

/-- For `n > 20`, `2^n` is a sum of `n` distinct primes. -/
def H2 : Prop := ∀ n : ℕ, 20 < n →
  ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, p.Prime) ∧ ∑ p ∈ S, p = 2 ^ n

lemma two_pow_le (m : ℕ) (hm : m ≠ 0) : 2 ^ ArithmeticFunction.cardFactors m ≤ m := by
  rw [ArithmeticFunction.cardFactors_apply]
  calc 2 ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
        List.pow_card_le_prod _ _ (fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le)
    _ = m := Nat.prod_primeFactorsList hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a102237.main := by
  intro h1 h2 n hn
  refine ⟨⟨ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two, ?_⟩, ?_⟩
  · by_cases h : n ≤ 20
    · exact h1 n hn h
    · exact h2 n (by omega)
  · intro m hm
    obtain ⟨hc, _⟩ := hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [ArithmeticFunction.cardFactors_zero] at hc
      omega
    have := two_pow_le m hm0
    rw [hc] at this
    exact this

end OMA.R_oeis_a102237_R1
