import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.PrimeFin

/-!
# The first cyclic numbers with three prime factors

Source: https://mathoverflow.net/questions/275278 (question body).
The question (on semisimple Hopf algebras of cyclic dimension) recalls that a number `n` is
cyclic (every group of order `n` is cyclic) if and only if `n` is coprime to its Euler totient
`φ(n)` (Szele), so that a cyclic number is a squarefree product `p₁ ⋯ p_r` of primes. It then
asserts, as a side remark, that the first cyclic numbers with `r = 3` are
`3·5·17, 3·5·23, 3·5·29, 5·7·13, 3·11·17`, i.e. `255, 345, 435, 455, 561`.

Conventions: "cyclic" is taken in Szele's arithmetic form `Nat.Coprime n (Nat.totient n)`,
which is the criterion the question uses, and `r` is the number of distinct prime factors,
`n.primeFactors.card` (for a cyclic number, which is squarefree, this is the number of prime
factors with multiplicity as well). "The first ... are" is stated as: among the numbers
`n ≤ 561`, the cyclic numbers with exactly three prime factors are exactly these five.

Credit: @yhay81

Not stated here: the group-theoretic side of Szele's theorem, and the question's actual
subject (whether semisimple Hopf algebras of cyclic dimension are trivial).
-/

namespace OMA.S_mo_275278

/-- Below `562`, the numbers `n` coprime to `φ(n)` with exactly three prime factors are
`255, 345, 435, 455, 561`. -/
theorem main : ∀ n : ℕ, n ≤ 561 →
    (Nat.Coprime n (Nat.totient n) ∧ n.primeFactors.card = 3 ↔
      n = 255 ∨ n = 345 ∨ n = 435 ∨ n = 455 ∨ n = 561) := by
  sorry

end OMA.S_mo_275278
