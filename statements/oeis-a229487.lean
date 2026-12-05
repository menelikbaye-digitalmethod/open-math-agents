import Mathlib

/-!
# OEIS A229487: greatest number converging to prime(n) under x -> phi(x) + 1

Source: https://oeis.org/A229487
Credit: Sudharsan Rajendiran

A229487(n) is the conjectured greatest number that converges to `prime(n)` under the iteration
`x -> phi(x) + 1`, where `phi` is Euler's totient function (offset 1). Since `phi(x) + 1 ≤ x` for
`x ≥ 2`, with equality exactly when `x` is prime, every trajectory ends at a prime fixed point; the
entry explains, e.g., that `138` (trajectory `138, 45, 25, 21, 13`) is conjecturally the last
number that terminates with `13 = prime(6)`, so `a(6) = 138`. The listed values are conjectural. We
state the conjecture for the 53 listed data terms: for `n = 1, ..., 53`, the listed value `v(n)` is
the greatest element of the set of numbers `x` whose trajectory reaches `prime(n)`. In particular
this asserts that this set is finite (bounded above).

Conventions: `f x = φ(x) + 1` with `Nat.totient`; `x` converges to `p` if `f^[k] x = p` for some
`k ≥ 0`. (Mathlib has `φ(0) = 0`, so `0` and `1` both converge to `2`; this does not affect the
greatest elements.) `prime(n)` is `Nat.nth Nat.Prime (n - 1)`. `vals` lists `v(1), ..., v(53)`, and
`vals.getD i 0` is `v(i+1)`, which is claimed for `prime(i+1) = Nat.nth Nat.Prime i`.
-/

namespace OMA.S_oeis_a229487

/-- The map `x -> φ(x) + 1`. -/
def f (x : ℕ) : ℕ := Nat.totient x + 1

/-- The 53 listed data terms `A229487(1), ..., A229487(53)`. -/
def vals : List ℕ :=
  [2, 6, 12, 30, 22, 138, 60, 54, 46, 58, 62, 174, 498, 510, 94, 106, 118, 4314, 134, 142,
    1038, 158, 166, 276, 420, 250, 206, 214, 750, 1758, 254, 262, 274, 278, 298, 302, 1182, 486,
    334, 346, 358, 6360, 382, 1614, 394, 398, 422, 446, 454, 458, 5898, 478, 54582]

/-- Conjecture: for `n = 1, ..., 53`, the listed value is the greatest number whose trajectory
under `x -> φ(x) + 1` reaches `prime(n)`. -/
theorem main :
    ∀ i : ℕ, i < vals.length →
      IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime i} (vals.getD i 0) := by
  sorry

end OMA.S_oeis_a229487
