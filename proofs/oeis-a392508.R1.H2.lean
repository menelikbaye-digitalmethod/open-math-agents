import OMAReductions.R_oeis_a392508_R1

/-! The proposed three-times-a-prime branch would give a prime strictly between
a prime and its immediate successor. The same exclusion holds starting at any natural number. -/

namespace PrimeGap392508

open OMA.S_oeis_a392508

theorem average_not_prime (p : ℕ) (mod3 : (2*p+nextPrime p)%3=0) :
    ¬ ((2*p+nextPrime p)/3).Prime := by
  intro prime
  let q := nextPrime p
  let r := (2*p+q)/3
  have above := (OMA.R_oeis_a392508_R1.np_spec p).1
  change p+1 ≤ q at above
  change (2*p+q)%3=0 at mod3
  change r.Prime at prime
  have mid : p < r ∧ r < q := by dsimp [r]; omega
  have min : q ≤ r := Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨by omega, prime⟩
  omega

end PrimeGap392508

theorem OMA.solution : OMA.R_oeis_a392508_R1.H2 := by
  intro p _ mod3 prime
  exact (PrimeGap392508.average_not_prime p mod3 prime).elim
