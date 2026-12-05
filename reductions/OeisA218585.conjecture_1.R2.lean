import FormalConjectures.OEIS.«218585»

-- Reduction OeisA218585.conjecture_1.R2 of Partitions $n = x + y$ with $x^2 + xy + y^2$ prime — conjecture 1
-- Credit: @jackjusko
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Tabulated range and open tail for conjecture 1

For each $2 \le n \le 100$ with $n \ne 8$ the sum $a(n)$ counts the partitions
$n = x + y$, $1 \le x \le n/2$, with $x^2 + xy + y^2$ prime; a direct search
shows $a(n) > 0$ throughout this range (each term tested by trial division
below $\sqrt{3n^2/4} \le 87$). The tail above $100$ is the open part.
-/

namespace OMA.R_OeisA218585_conjecture_1_R2

/-- Witnessed range: $a(n) > 0$ for $2 \le n \le 100$, $n \ne 8$. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 100 → n ≠ 8 → 0 < OeisA218585.a n

/-- Open tail: $a(n) > 0$ for $n > 100$. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 0 < OeisA218585.a n

theorem main : H1 → H2 → type_of% @OeisA218585.conjecture_1 := by
  intro h1 h2 n hn h8
  rcases Nat.lt_or_ge n 101 with h | h
  · exact h1 n hn (by omega) h8
  · exact h2 n (by omega)

end OMA.R_OeisA218585_conjecture_1_R2
