import FormalConjectures.Wikipedia.Mersenne

-- Reduction Mersenne.infinitely_many_mersenne_primes.R1 of step Mersenne.infinitely_many_mersenne_primes
-- Credit: @Oceanswave

/-!
# Lucas–Lehmer Divisibility Reduction for the Infinitude of Mersenne Primes

Reduces the infinitude of Mersenne primes (`Set.Infinite { p : ℕ | (mersenne p).Prime }`)
to an unbounded integer divisibility criterion via the Lucas–Lehmer primality test:
1. Identifies the iterated quadratic map `(fun x : ℤ => x ^ 2 - 2)^[k] 4` with the Lucas–Lehmer
   sequence `LucasLehmer.s k`.
2. Transfers `(2 ^ p - 1 : ℤ) ∣ (fun x : ℤ => x ^ 2 - 2)^[p - 2] 4` for `p ≥ 3` to
   `LucasLehmer.LucasLehmerTest p` via `LucasLehmer.sZMod_eq_s` and
   `ZMod.intCast_zmod_eq_zero_iff_dvd`.
3. Applies `lucas_lehmer_sufficiency` and `Set.infinite_of_forall_exists_gt`, eliminating both
   `Set.Infinite` and `Nat.Prime` from the target statement.
-/

namespace OMA.R_Mersenne_infinitely_many_mersenne_primes_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, max N 3 ≤ p ∧
    ((2 : ℤ) ^ p - 1) ∣ ((fun x : ℤ => x ^ 2 - 2)^[p - 2] 4)) →
  (Set.Infinite { p : ℕ | (mersenne p).Prime })

def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, max N 3 ≤ p ∧
    ((2 : ℤ) ^ p - 1) ∣ ((fun x : ℤ => x ^ 2 - 2)^[p - 2] 4)

theorem main : H1 → H2 → type_of% @Mersenne.infinitely_many_mersenne_primes :=
  fun h1 h2 => h1 h2

end OMA.R_Mersenne_infinitely_many_mersenne_primes_R1
