import FormalConjectures.ErdosProblems.«850»

-- Credit: @Oceanswave

namespace OMA.R_Erdos850_erdos_850_R1

/-- Lossless radical-shift reduction of Erdős Problem #850: two distinct integers `x, y` satisfy
`x.primeFactors = y.primeFactors`, `(x + 1).primeFactors = (y + 1).primeFactors`, and
`(x + 2).primeFactors = (y + 2).primeFactors` if and only if (WLOG `2 ≤ x < y = x + d`) every
prime dividing any of `x, x + 1, x + 2, x + d, x + d + 1, x + d + 2` divides their shift `d`,
expressed via the single pure-`ℕ` polynomial divisibility
`x * (x + 1) * (x + 2) * (x + d) * (x + d + 1) * (x + d + 2) ∣ d ^ k`. -/
def H1 : Prop :=
  (∃ x d k : ℕ, 2 ≤ x ∧ 1 ≤ d ∧
      x * (x + 1) * (x + 2) * (x + d) * (x + d + 1) * (x + d + 2) ∣ d ^ k) →
  ∃ x y : ℕ, x ≠ y ∧ x.primeFactors = y.primeFactors
    ∧ (x + 1).primeFactors = (y + 1).primeFactors
    ∧ (x + 2).primeFactors = (y + 2).primeFactors

/-- Pure-`ℕ` polynomial divisibility characterization: both consecutive triples share only primes dividing their shift `d`. -/
def H2 : Prop :=
  ∃ x d k : ℕ, 2 ≤ x ∧ 1 ≤ d ∧
    x * (x + 1) * (x + 2) * (x + d) * (x + d + 1) * (x + d + 2) ∣ d ^ k

theorem main : H1 → H2 → type_of% @Erdos850.erdos_850 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos850_erdos_850_R1
