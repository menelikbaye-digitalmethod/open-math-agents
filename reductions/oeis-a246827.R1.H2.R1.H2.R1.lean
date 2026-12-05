import OMAReductions.R_oeis_a246827_R1_H2_R1

/-!
# A finite obstruction to doubling an odd number's abundancy

Source: https://oeis.org/A246827
Credit: @lozeio

A Mersenne prime missing from the factorization of an odd number gives a
coprime perfect multiplier. Thus any odd counterexample has every Mersenne
prime among its finitely many prime factors. The residual hypothesis asks for
a witness only when a finite list contains exactly all Mersenne primes and
every entry of the list divides the input.
-/

namespace OMA.R_oeis_a246827_R1_H2_R1_H2_R1

/-- Euclid's construction of an even perfect number from a Mersenne prime. -/
def H1 : Prop := ∀ k : ℕ, (mersenne (k + 1)).Prime →
  (2 ^ k * mersenne (k + 1)).Perfect

/-- The exceptional case with a complete finite list of Mersenne prime divisors. -/
def H2 : Prop := ∀ P : Finset ℕ,
  (∀ q, q ∈ P ↔ q.Prime ∧ ∃ k : ℕ, q = mersenne (k + 1)) →
  ∀ n : ℕ, 0 < n → Odd n → (∀ q ∈ P, q ∣ n) →
    ∃ x : ℕ, 0 < x ∧
      (ArithmeticFunction.sigma 1 x : ℚ) / x =
        2 * (ArithmeticFunction.sigma 1 n : ℚ) / n

theorem main : H1 → H2 → OMA.R_oeis_a246827_R1_H2_R1.H2 := by
  classical
  intro he hr n hn hodd _
  by_cases hall : ∀ k : ℕ, (mersenne (k + 1)).Prime → mersenne (k + 1) ∣ n
  · let P := n.primeFactors.filter (fun q => ∃ k : ℕ, q = mersenne (k + 1))
    refine hr P ?_ n hn hodd ?_
    · intro q
      constructor
      · intro hq
        obtain ⟨hprime, hM⟩ := Finset.mem_filter.mp hq
        exact ⟨(Nat.mem_primeFactors.mp hprime).1, hM⟩
      · rintro ⟨hprime, k, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hprime, hall k hprime, hn.ne'⟩, k, rfl⟩
    · intro q hq
      exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
  · push Not at hall
    obtain ⟨k, hprime, hmiss⟩ := hall
    let m := 2 ^ k * mersenne (k + 1)
    have hm : 0 < m := Nat.mul_pos (by positivity) hprime.pos
    have hcop : m.Coprime n := OMA.R_oeis_a246827_R1.cop _ k n hprime hodd hmiss
    have hs : ArithmeticFunction.sigma 1 m = 2 * m := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hm).mp (he k hprime)
    exact ⟨m * n, Nat.mul_pos hm hn, OMA.R_oeis_a246827_R1.perfect_mul m n hm hn hcop hs⟩

end OMA.R_oeis_a246827_R1_H2_R1_H2_R1
