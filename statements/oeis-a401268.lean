import Mathlib

/-!
# A401268: a(n) = q - (7*p+4)/3, where p = A001359(n) and q is the least term of A001359 that is >= (7*p+4)/3.

Source: https://oeis.org/A401268
Credit: @Aryan-Poonacha

Formalized claim (first comment on the OEIS page): let p be a lesser twin prime > 3,
p = 3*m-1, so that m = (p+1)/3 is an integer. Then (7*p+4)/3 = m + 3*m + (3*m-1) = 7*m-1,
the sum of m, p+1 and p. Here a(n) is the distance from this sum up to the next lesser twin
prime (a(n) = 0 when the sum is itself a lesser twin prime). All terms are even. The
definition requires a lesser twin prime q >= (7*p+4)/3 for every n, so a(n) is defined for
all n if and only if there are infinitely many twin primes.

Reading: A001359 lists the lesser twin primes p (p and p+2 prime). The offset is 2, so the
indices n run over the lesser twin primes p > 3. The term for p is q - (7*p+4)/3 with q the
least lesser twin prime >= (7*p+4)/3. There are infinitely many twin primes exactly when
there are infinitely many lesser twin primes.

Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a401268

/-- p is a lesser twin prime (a term of A001359). -/
def LesserTwin (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

theorem main :
    (∀ p, LesserTwin p → 3 < p →
      3 * ((p + 1) / 3) = p + 1 ∧ p = 3 * ((p + 1) / 3) - 1 ∧
      3 * ((7 * p + 4) / 3) = 7 * p + 4 ∧
      (7 * p + 4) / 3 = (p + 1) / 3 + 3 * ((p + 1) / 3) + (3 * ((p + 1) / 3) - 1) ∧
      (7 * p + 4) / 3 = 7 * ((p + 1) / 3) - 1 ∧
      (7 * p + 4) / 3 = (p + 1) / 3 + (p + 1) + p) ∧
    (∀ p, LesserTwin p → 3 < p → LesserTwin ((7 * p + 4) / 3) →
      IsLeast {q | LesserTwin q ∧ (7 * p + 4) / 3 ≤ q} ((7 * p + 4) / 3)) ∧
    (∀ p q, LesserTwin p → 3 < p → IsLeast {q | LesserTwin q ∧ (7 * p + 4) / 3 ≤ q} q →
      Even (q - (7 * p + 4) / 3)) ∧
    ((∀ p, LesserTwin p → 3 < p → ∃ q, LesserTwin q ∧ (7 * p + 4) / 3 ≤ q) ↔
      {p | LesserTwin p}.Infinite) := by
  sorry

end OMA.S_oeis_a401268
