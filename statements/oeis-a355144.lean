import Mathlib

/-!
# OEIS A355144: set partitions of [n] with exactly k blocks of size at least three

Source: https://oeis.org/A355144
Credit: Sudharsan Rajendiran

A355144 is the triangle `T(n, k)`, `n ≥ 0`, `0 ≤ k ≤ floor(n/3)`, where `T(n, k)` is the number of
partitions of `[n]` having exactly `k` blocks of size at least three. Per W. Alexandersson (Sep 2026)
conjectured that each row gives the coefficients of a polynomial with only real zeros. We state: for
every `n`, all complex roots of `P_n(x) = Sum_{k=0..floor(n/3)} T(n, k) x^k` are real.

Conventions: a partition of `[n]` is a `Finpartition` of `Finset.univ : Finset (Fin n)`; `P_n` is a
real polynomial (nonzero, as `T(n, 0) ≥ 1`), and its zeros are taken in `ℂ` via `Polynomial.aeval`.
-/

namespace OMA.S_oeis_a355144

/-- `T(n, k)`: the number of partitions of `[n]` with exactly `k` blocks of size at least three. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
    (fun P => (P.parts.filter (fun b => 3 ≤ b.card)).card = k)).card

/-- The row polynomial `P_n(x) = Sum_{k=0..floor(n/3)} T(n, k) x^k`. -/
noncomputable def P (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n / 3 + 1), Polynomial.C (T n k : ℝ) * Polynomial.X ^ k

theorem main : ∀ n : ℕ, ∀ z : ℂ, Polynomial.aeval z (P n) = 0 → z.im = 0 := by
  sorry

end OMA.S_oeis_a355144
