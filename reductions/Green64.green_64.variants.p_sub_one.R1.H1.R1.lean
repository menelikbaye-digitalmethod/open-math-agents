import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1

-- Reduction Green64.green_64.variants.p_sub_one.R1.H1.R1 of step Green64.green_64.variants.p_sub_one.R1.H1
-- Credit: @Oceanswave

/-!
# Explicit Prime-and-Semiprime Decomposition of Green's Chen Sieve Step (`Green64`)

Eliminates `ArithmeticFunction.cardFactors` (`Ω`), `Odd`, and `Set.Infinite` from
`OMA.R_Green64_green_64_variants_p_sub_one_R1.H1`: every odd integer `m > 1` with `Ω m ≤ 2` is
either an odd prime `q ≥ 3` or a product `q * r` of two odd primes `3 ≤ q ≤ r`, reducing the
infinitude of `{m | Odd m ∧ (2 * m + 1).Prime ∧ Ω m ≤ 2}` equivalently to an unbounded existence
statement for odd primes `q` with `2 * q + 1` prime or odd semiprimes `q * r` with `2 * q * r + 1`
prime.
-/

namespace OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def H1 : Prop :=
  (∀ N : ℕ,
    (∃ q : ℕ, N ≤ q ∧ 3 ≤ q ∧ q.Prime ∧ (2 * q + 1).Prime) ∨
    (∃ q r : ℕ, N ≤ q * r ∧ 3 ≤ q ∧ q ≤ r ∧ q.Prime ∧ r.Prime ∧
      (2 * (q * r) + 1).Prime)) →
  ({m : ℕ | Odd m ∧ (2 * m + 1).Prime ∧ Ω m ≤ 2}.Infinite)

def H2 : Prop :=
  ∀ N : ℕ,
    (∃ q : ℕ, N ≤ q ∧ 3 ≤ q ∧ q.Prime ∧ (2 * q + 1).Prime) ∨
    (∃ q r : ℕ, N ≤ q * r ∧ 3 ≤ q ∧ q ≤ r ∧ q.Prime ∧ r.Prime ∧
      (2 * (q * r) + 1).Prime)

theorem main : H1 → H2 → OMA.R_Green64_green_64_variants_p_sub_one_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1
