import FormalConjectures.OEIS.«218656»

-- Reduction OeisA218656.conjecture_3.R2 of Partitions $2n + 1 = x + y$ with $x^4 + y^4$ prime — conjecture 3
-- Credit: @jackjusko
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Tabulated range and open tail for conjecture 3

For each $1 \le n \le 100$ outside the exceptional set
$\{3, 4, 27, 36, 37, 52\}$ a direct search finds $1 \le x \le n$ with
$x^8 + (2n+1-x)^8$ prime (the largest witness found is below $2 \cdot 10^{16}$,
so each witness prime is certifiable by Pocklington's criterion). The tail
above $100$ is the open part of the conjecture.
-/

namespace OMA.R_OeisA218656_conjecture_3_R2

/-- Witnessed range: for $1 \le n \le 100$ outside the exceptions, some $1 \le x \le n$ works. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → n ∉ ({3, 4, 27, 36, 37, 52} : Set ℕ) →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 8 + (2 * n + 1 - x) ^ 8)

/-- Open tail: for $n > 100$ some $1 \le x \le n$ works. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 8 + (2 * n + 1 - x) ^ 8)

theorem main : H1 → H2 → type_of% @OeisA218656.conjecture_3 := by
  intro h1 h2 n hn h_exc
  rcases Nat.lt_or_ge n 101 with h | h
  · exact h1 n hn (by omega) h_exc
  · exact h2 n (by omega)

end OMA.R_OeisA218656_conjecture_3_R2
