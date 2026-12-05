import Mathlib

namespace OMA.S_mo_293034

open Polynomial

/-- A binomial–trinomial resultant in the case where the two positive
exponents of the trinomial are congruent to one and zero, respectively,
modulo the degree of the binomial. -/
theorem main :
    ∀ (a b c : ℂ) (n u v : ℕ), 0 < n →
      let d := (-a)^u
      let e := b * (-a)^v + c
      (X^n + C a).resultant (X^(n*u+1) + C b * X^(n*v) + C c) =
        e^n + (-1)^n * a * d^n := by
  sorry

end OMA.S_mo_293034
