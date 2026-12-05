import Mathlib

/-!
# A307985: Number of integer-sided triangles with perimeter n and sides a, b, and c such that a <= b <= c and b|n.

Status: known result (conjectures of Colin Barker, May 15 2019; proved by Jianing Song, Oct 23 2022, as noted in
the entry).

Source: https://oeis.org/A307985

Wesley Ivan Hurt's sequence (offset 1, data 0, 0, 1, 0, 0, 1, 0, 0, 2, ...). A triangle is a triple (a, b, c) of
positive integers with a ≤ b ≤ c and c < a + b (with a ≤ b ≤ c this is the triangle inequality, nondegenerate
triangles only); its perimeter is a + b + c. The sides are at most n, so the triples range over [1, n]^3.

Conjectures from Colin Barker, May 15 2019, stated below as one conjunction:
* G.f.: x^3 / ((1 - x)^2*(1 + x)*(1 - x + x^2)*(1 + x + x^2)^2) (of Sum_(n ≥ 1) a(n) x^n, a power series over ℚ;
  the definition below gives a(0) = 0, so the sum may start at n = 0).
* a(n) = a(n-3) + a(n-6) - a(n-9) for n > 9.
-/

namespace OMA.S_oeis_a307985

open PowerSeries

/-- a(n): the number of triples (a, b, c) in [1, n]^3 with a ≤ b ≤ c, a + b + c = n, c < a + b and b ∣ n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun t : ℕ × ℕ × ℕ =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 < t.1 + t.2.1 ∧ t.2.1 ∣ n)).card

theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) =
      X ^ 3 * ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2)⁻¹ ∧
    (∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 3) + a (n - 6) - a (n - 9)) := by
  sorry

end OMA.S_oeis_a307985
