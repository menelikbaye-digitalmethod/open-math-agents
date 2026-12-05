import Mathlib

/-!
# A226435: e.g.f. of permutations with fewer than two interior "between" entries

Source: https://oeis.org/A226435 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

`a(n)` is the number of permutations of `{1..n}` with fewer than `2` interior elements whose
value lies strictly between the values of its two neighbors. We model a permutation of `{1..n}`
as `σ : Equiv.Perm (Fin n)` read as the word `σ 0, σ 1, ..., σ (n-1)`. Position `i` is interior
with neighbors `j = i - 1` and `k = i + 1`, and its value lies between theirs iff
`σ j < σ i < σ k` or `σ k < σ i < σ j`. The offset is `0`, and `a(0) = a(1) = 1`.

Conjecture (Peter Bala, Feb 19 2026):
the e.g.f. is `1 + x + (sec(x) + tan(x) - 1)^2`.
We write `sec(x) + tan(x) = (1 + sin(x)) / cos(x)` with Mathlib's formal power series
`PowerSeries.sin` and `PowerSeries.cos` over `ℚ`, and compare `n!` times the `x^n` coefficients.
(The entry's older e.g.f. `S - S^2 + S^3` with `S = sec(x) + tan(x)` is the derivative of this
one, so it gives `a(n+1)` rather than `a(n)`.)
-/

namespace OMA.S_oeis_a226435

open PowerSeries Nat

/-- The interior positions `i` of `σ` whose value lies strictly between the values of the
neighbors at positions `i - 1` and `i + 1`. -/
def betweenSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ j k : Fin n, j.val + 1 = i.val ∧ i.val + 1 = k.val ∧
    ((σ j < σ i ∧ σ i < σ k) ∨ (σ k < σ i ∧ σ i < σ j)))

/-- Number of permutations of `{1..n}` with fewer than two such interior positions. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (betweenSet σ).card < 2)).card

theorem main : ∀ n : ℕ, (a n : ℚ) =
    (n ! : ℚ) * coeff n (1 + X + ((1 + sin ℚ) * (cos ℚ)⁻¹ - 1) ^ 2 : PowerSeries ℚ) := by
  sorry

end OMA.S_oeis_a226435
