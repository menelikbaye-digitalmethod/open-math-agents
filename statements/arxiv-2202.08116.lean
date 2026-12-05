import Mathlib

/-!
# A new approach to odd perfect numbers via GCDs

Source: https://arxiv.org/abs/2202.08116 (Jose Arnaldo Bebita Dris), abstract and Section 1.

Abstract of the source: Let $q^k n^2$ be an odd perfect number with special prime $q$. Define the
GCDs $G = \gcd(\sigma(q^k), \sigma(n^2))$, $H = \gcd(n^2, \sigma(n^2))$ and
$I = \gcd(n, \sigma(n^2))$. We prove that $G \times H = I^2$. [...]

Formalization notes:
* `σ 1` is the sum-of-divisors function; `N` is perfect when `σ 1 N = 2 * N`.
* Section 1 of the source: an odd perfect number `N` has the Eulerian form `N = q^k n^2`, where
  the special prime `q` satisfies `q ≡ k ≡ 1 (mod 4)` and `gcd(q, n) = 1`.
* `main` is the first result announced in the abstract, `G * H = I^2`, for every odd perfect
  number written in Eulerian form. The density conjecture at the end of the abstract is not
  asserted here.
-/

namespace OMA.S_arxiv_2202_08116

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- `q^k n^2` is an odd perfect number in Eulerian form with special prime `q`. -/
def IsEulerianOddPerfect (q k n : ℕ) : Prop :=
  Odd (q ^ k * n ^ 2) ∧ σ 1 (q ^ k * n ^ 2) = 2 * (q ^ k * n ^ 2) ∧
    q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ Nat.Coprime q n

/-- `G = gcd(σ(q^k), σ(n^2))`. -/
def G (q k n : ℕ) : ℕ := Nat.gcd (σ 1 (q ^ k)) (σ 1 (n ^ 2))

/-- `H = gcd(n^2, σ(n^2))`. -/
def H (n : ℕ) : ℕ := Nat.gcd (n ^ 2) (σ 1 (n ^ 2))

/-- `I = gcd(n, σ(n^2))`. -/
def I (n : ℕ) : ℕ := Nat.gcd n (σ 1 (n ^ 2))

theorem main : ∀ q k n : ℕ, IsEulerianOddPerfect q k n → G q k n * H n = I n ^ 2 := by
  sorry

end OMA.S_arxiv_2202_08116
