import OMAReductions.R_oeis_a215486_R1
import Mathlib

/-!
# Step `oeis-a215486.R1.H2`: odd squarefree composite `n`, split by the number of prime factors
The step is the core of Lehmer's totient problem: no odd squarefree composite `n` has `φ(n) ∣ n - 1`.
We split on `ω(n) = n.primeFactors.card`. An odd squarefree composite `n ≥ 3` has `ω(n) ≥ 2`, since
`ω(n) ≤ 1` would make `n` equal to `1` or a prime.
* `H1`: two or three prime factors. These are the classical small cases of Lehmer
  (D. H. Lehmer, On Euler's totient function, Bull. Amer. Math. Soc. 38 (1932) 745-751).
  With `a = p - 1`, `b = q - 1`: `n - 1 = ab + (a + b)` and `0 < a + b < ab`. With three primes and
  `a < b < c` even: `n - 1 = abc + S`, `S = ab + bc + ca + a + b + c`, `0 < S < 2abc`, and `S = abc` only
  for `(a, b, c) = (2, 4, 14)`, which is excluded because `15` is not prime.
* `H2`: four or more prime factors (the open core). Lehmer showed a counterexample needs at least seven
  prime factors, and Cohen and Hagis (Nieuw Arch. Wisk. 28 (1980) 177-185) raised this to fourteen, but
  the problem is open.
-/
-- Credit: @givanse

namespace OMA.R_oeis_a215486_R1_H2_R1

/-- Two or three prime factors: `φ(n) ∤ n - 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n → n.primeFactors.card ≤ 3 →
    (n - 1) % Nat.totient n ≠ 0

/-- At least four prime factors: `φ(n) ∤ n - 1` (the open core of Lehmer's totient problem). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n → 4 ≤ n.primeFactors.card →
    (n - 1) % Nat.totient n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a215486_R1.H2 := by
  intro h1 h2 n hn ho hnp hsq
  rcases le_or_gt n.primeFactors.card 3 with hc | hc
  · exact h1 n hn ho hnp hsq hc
  · exact h2 n hn ho hnp hsq hc

end OMA.R_oeis_a215486_R1_H2_R1
