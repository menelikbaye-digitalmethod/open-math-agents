import Mathlib

/-!
# OEIS A193168: Andrew Howroyd's conjectures on king paths on the n X 3 grid

Source: https://oeis.org/A193168, revision 20 (November 6, 2019), entry by Matías Benzo
(July 17, 2011); the recurrence and the generating function below are conjectures of Andrew Howroyd
(November 5, 2019). a(n) is the number of simple paths (self-avoiding walks) from (1, 1) to (n, 3)
on the n X 3 grid with king moves allowed, a path being the list of its vertices; a(0) = 0.
The entry conjectures that
a(n) = 12*a(n-1) + 6*a(n-2) + 50*a(n-3) + 300*a(n-4) - 194*a(n-5) - 833*a(n-6) + 352*a(n-7)
  + 661*a(n-8) - 84*a(n-9) - 219*a(n-10) + 72*a(n-11) + 54*a(n-12) for n > 12,
and that the generating function sum_(n >= 1) a(n) x^n equals
x*(1 + 12*x - 59*x^2 - 92*x^3 + 195*x^4 + 280*x^5 + 102*x^6 - 178*x^7 - 67*x^8 + 109*x^9
  - 75*x^10 - 54*x^11)/((1 + x + 9*x^2 + 24*x^3 + 9*x^4)*(1 - 13*x - 2*x^2 + 45*x^3 - 24*x^4
  - 22*x^5 + 9*x^6 + 8*x^7 - 6*x^8)), as formal power series over the rationals.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Sol and other OpenAI models, formalized and checked with Claude.
-/

open PowerSeries

namespace OMA.S_oeis_a193168

/-- King moves on the grid: two distinct vertices whose coordinates each differ by at most one. -/
def KingAdj (u v : ℕ × ℕ) : Prop :=
  u ≠ v ∧ u.1 ≤ v.1 + 1 ∧ v.1 ≤ u.1 + 1 ∧ u.2 ≤ v.2 + 1 ∧ v.2 ≤ u.2 + 1

/-- The vertex `(x, y)` lies on the `n X 3` grid: `1 ≤ x ≤ n` and `1 ≤ y ≤ 3`. -/
def InGrid (n : ℕ) (v : ℕ × ℕ) : Prop :=
  1 ≤ v.1 ∧ v.1 ≤ n ∧ 1 ≤ v.2 ∧ v.2 ≤ 3

/-- `p` lists the vertices of a simple path (a self-avoiding walk) from `(1, 1)` to `(n, 3)` on
the `n X 3` grid in which every step is a king move. -/
def IsKingPath (n : ℕ) (p : List (ℕ × ℕ)) : Prop :=
  p.head? = some (1, 1) ∧ p.getLast? = some (n, 3) ∧ p.Nodup ∧ (∀ v ∈ p, InGrid n v) ∧
    p.IsChain KingAdj

/-- The number of such paths, the term `a(n)` of A193168. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {p : List (ℕ × ℕ) | IsKingPath n p}

theorem main :
    (∀ n > 12, (a n : ℤ) = 12 * a (n - 1) + 6 * a (n - 2) + 50 * a (n - 3) + 300 * a (n - 4)
      - 194 * a (n - 5) - 833 * a (n - 6) + 352 * a (n - 7) + 661 * a (n - 8)
      - 84 * a (n - 9) - 219 * a (n - 10) + 72 * a (n - 11) + 54 * a (n - 12)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) =
      X * (1 + 12 * X - 59 * X ^ 2 - 92 * X ^ 3 + 195 * X ^ 4 + 280 * X ^ 5 + 102 * X ^ 6
        - 178 * X ^ 7 - 67 * X ^ 8 + 109 * X ^ 9 - 75 * X ^ 10 - 54 * X ^ 11) *
      ((1 + X + 9 * X ^ 2 + 24 * X ^ 3 + 9 * X ^ 4) *
        (1 - 13 * X - 2 * X ^ 2 + 45 * X ^ 3 - 24 * X ^ 4 - 22 * X ^ 5 + 9 * X ^ 6 + 8 * X ^ 7
          - 6 * X ^ 8))⁻¹ := by
  sorry

end OMA.S_oeis_a193168
