import FormalConjectures.ErdosProblems.«307»

namespace OMA.R_Erdos307_erdos_307_R1

/-- Clearing denominators via `∑_{p ∈ P} p⁻¹ = (∑_{p ∈ P} ∏_{r ∈ P.erase p} r) / (∏_{p ∈ P} p)`
eliminates `ℚ` and reciprocals, reducing Erdős Problem 307 to a pure-`ℕ` finite-prime-set
product identity. -/
def H1 : Prop :=
  (∃ P Q : Finset ℕ, P.Nonempty ∧ Q.Nonempty ∧
      (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
      (∏ p ∈ P, p) * (∏ q ∈ Q, q) =
        (∑ p ∈ P, ∏ r ∈ P.erase p, r) * (∑ q ∈ Q, ∏ s ∈ Q.erase q, s)) →
  ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)

/-- There exist nonempty finite sets of primes `P, Q` satisfying the pure-`ℕ` identity
`(∏ p ∈ P, p) * (∏ q ∈ Q, q) = (∑ p ∈ P, ∏ r ∈ P.erase p, r) * (∑ q ∈ Q, ∏ s ∈ Q.erase q, s)`. -/
def H2 : Prop :=
  ∃ P Q : Finset ℕ, P.Nonempty ∧ Q.Nonempty ∧
    (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    (∏ p ∈ P, p) * (∏ q ∈ Q, q) =
      (∑ p ∈ P, ∏ r ∈ P.erase p, r) * (∑ q ∈ Q, ∏ s ∈ Q.erase q, s)

theorem main : H1 → H2 → type_of% @Erdos307.erdos_307 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos307_erdos_307_R1
