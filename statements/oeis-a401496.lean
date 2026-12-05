import Mathlib

/-!
# A401496: Number of labeled Riordan graphs of order n whose complement is also a labeled Riordan graph

Source: https://oeis.org/A401496
Offset: 1,2

By A401493 (https://oeis.org/A401493), a labeled Riordan graph of order `n` is a simple graph on
vertices `0, ..., n - 1` (1-based `1..n`) whose strictly lower-triangular adjacency entries
satisfy `A(i, j) = [t^(i - 1)] (g(t) * f(t)^j)` over `GF(2)` for `0 <= j < i < n`, for some
formal power series `g, f in GF(2)[[t]]` with `f(0) = 0`.

A401496(n) counts the labeled Riordan graphs of order `n` whose complement (with the same vertex
labeling) is also a labeled Riordan graph (`1, 2, 4, 12, 28, 92, 220, 732, 1756, 5852, ...`).

Conjectures from A401496:
1. `a(n) = 8*a(n-2) - 4` for `n >= 3`.
2. `a(n+1) - a(n) = 2^floor(3*(n-1)/2)`, so `a(n) = 1 + Sum_{k=1..n-1} 2^floor(3*(k-1)/2)`.
3. `a(n) = A113836(n-1) + 1`, where `A113836(m) = Sum_{i=1..m} 2^(A001651(i) - 1)` and
   `A001651` is the sequence of positive integers not divisible by 3.
4. `a(2*k) = (10*8^(k-1) + 4)/7` (for `k >= 1`) and `a(2*k+1) = (3*8^k + 4)/7` (for `k >= 0`)
   (the OEIS text omits the multiplication sign in `10*8^(k-1)` and `3*8^k`, verified against
   all 14 OEIS DATA terms).
5. `G.f.: x*(1 - 2*x)*(1 + 3*x) / ((1 - x)*(1 - 8*x^2))`.

`main` is the conjunction of all five conjectures.
-/

namespace OMA.S_oeis_a401496

/-- A simple graph `G` on `Fin n` is a labeled Riordan graph (OEIS A401493) if its strictly
lower-triangular adjacency matrix agrees with `[t^(i - 1)] (g(t) * f(t)^j)` over `ZMod 2`
for some formal power series `g, f : PowerSeries (ZMod 2)` with `f(0) = 0`. -/
def IsRiordanGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ g f : PowerSeries (ZMod 2), PowerSeries.constantCoeff f = 0 ∧
    ∀ i j : Fin n, j.1 < i.1 →
      (G.Adj i j ↔ PowerSeries.coeff (i.1 - 1) (g * f ^ j.1) = 1)

/-- OEIS A401496 (offset 1, with `a401496 0 = 0`): number of labeled Riordan graphs on `n`
vertices whose complement `Gᶜ` is also a labeled Riordan graph. -/
noncomputable def a401496 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else by classical exact Fintype.card {G : SimpleGraph (Fin n) // IsRiordanGraph G ∧ IsRiordanGraph Gᶜ}

/-- OEIS A001651 (offset 1): the `i`-th positive integer not divisible by 3 (`1, 2, 4, 5, 7, 8, ...`). -/
def a001651 (i : ℕ) : ℕ :=
  if i = 0 then 0 else (3 * (i - 1)) / 2 + 1

/-- OEIS A113836 (offset 1, with `a113836 0 = 0`): `Sum_{i=1..m} 2^(A001651(i) - 1)`. -/
def a113836 (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 m, 2 ^ (a001651 i - 1)

/-- Ordinary generating function `Sum_{n >= 1} a401496(n) * X^n` in `PowerSeries ℤ`. -/
noncomputable def gf : PowerSeries ℤ :=
  PowerSeries.mk fun n => (a401496 n : ℤ)

theorem main :
    (∀ n : ℕ, 3 ≤ n → a401496 n = 8 * a401496 (n - 2) - 4) ∧
    (∀ n : ℕ, 1 ≤ n → a401496 (n + 1) - a401496 n = 2 ^ (3 * (n - 1) / 2)) ∧
    (∀ n : ℕ, 1 ≤ n → a401496 n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ (3 * (k - 1) / 2)) ∧
    (∀ n : ℕ, 1 ≤ n → a401496 n = a113836 (n - 1) + 1) ∧
    (∀ k : ℕ, 1 ≤ k → (a401496 (2 * k) : ℚ) = (10 * (8 : ℚ) ^ (k - 1) + 4) / 7) ∧
    (∀ k : ℕ, (a401496 (2 * k + 1) : ℚ) = (3 * (8 : ℚ) ^ k + 4) / 7) ∧
    gf * ((1 - PowerSeries.X) * (1 - 8 * PowerSeries.X ^ 2)) =
      PowerSeries.X * (1 - 2 * PowerSeries.X) * (1 + 3 * PowerSeries.X) := by
  sorry

end OMA.S_oeis_a401496
