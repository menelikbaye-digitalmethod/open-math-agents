import Mathlib

/-!
# A polynomial counting packings in Z/NZ (cases n = 2 and n = 3)
For N > n(n+1)/2, alpha_n(N) is the number of tuples (x_1, ..., x_n) in (Z/NZ)^n such
that the 2n residues x_1, x_1+1, x_2, x_2+2, ..., x_n, x_n+n are pairwise distinct.
The question asks for a formula for the polynomial alpha_n(N). Here residues mod N are
represented by the numbers 0, ..., N-1 (tuples in Fin n -> Fin N, second element of the
i-th pair is (x_i + i) mod N, with i = 1, ..., n). This file formalizes the finite
special cases: for n = 2 and 4 <= N <= 11, alpha_2(N) = N^2 - 4N; for n = 3 and
7 <= N <= 11, alpha_3(N) = N^3 - 12 N^2 + 38 N (polynomials found by interpolation;
only these finite ranges are claimed). The general formula is NOT formalized.

Source: https://mathoverflow.net/questions/47413
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_47413

/-- Number of `(x_1,…,x_n)` in `(ℤ/Nℤ)^n` (residues `0..N-1`) such that the `2n` residues
`x_i`, `x_i + i` (`i = 1..n`) are pairwise distinct. -/
def alpha (n N : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Fin N =>
    (List.ofFn fun i : Fin n => [(x i : ℕ), ((x i : ℕ) + ((i : ℕ) + 1)) % N]).flatten.Nodup).card

theorem main :
    (∀ N : ℕ, 4 ≤ N → N ≤ 11 → (alpha 2 N : ℤ) = (N : ℤ) ^ 2 - 4 * N) ∧
    (∀ N : ℕ, 7 ≤ N → N ≤ 11 → (alpha 3 N : ℤ) = (N : ℤ) ^ 3 - 12 * (N : ℤ) ^ 2 + 38 * N) := by
  sorry

end OMA.S_mo_47413
