import Mathlib

/-!
# OEIS A394750: Integers k such that x^2 + x - k attains a record Hardy-Littlewood constant

Source: https://oeis.org/A394750

For a positive integer `k`, consider the quadratic polynomial `Q_k(x) = x^2 + x - k`
(i.e. `P_{-k}(x)` where `P_m(x) = x^2 + x + m`, with discriminant `D = 1 + 4k`).
Its Hardy-Littlewood constant is the Euler product

  `C(k) = ∏_{p prime} (1 - w_p(k) / p) / (1 - 1 / p)`

taken as the limit of partial products over primes `p ≤ N`, where `w_p(k)` is the number
of solutions of `x^2 + x - k ≡ 0 (mod p)`. For even `k`, `w_2(k) = 2` so `C(k) = 0`; for
odd `k`, `w_2(k) = 0` (local factor `2`) and `D = 1 + 4k ≡ 5 (mod 8)` is never a square,
so the ordered Euler product converges to a positive real number.

A394750 lists the positive integers `k ≥ 1` at which `C(k)` attains a strict record:
`1, 43, 73, 109, 283, 619, 2293, 6163, 7759, 23929, 42739, 56269, 82009, 90073, 153409,
169933, 211999, 249439, 321889, 328063, 349513, 501229` (offset 1, `a(1)..a(22)`).
Hugo Pfoertner (Apr 02 2026) noted that the candidates for the next two terms `a(23)` and
`a(24)` that still need confirmation are `752293` and `1354363`. We state this as
`a 23 = 752293 ∧ a 24 = 1354363`.
-/

namespace OMA.S_oeis_a394750

/-- Number of solutions `x ∈ ZMod p` of `x^2 + x - k = 0`. -/
def solCount (k p : ℕ) : ℕ :=
  match p with
  | 0 => 0
  | n + 1 =>
    (Finset.univ.filter fun x : ZMod (n + 1) => x ^ 2 + x - (k : ZMod (n + 1)) = 0).card

/-- Partial Euler product of the Hardy-Littlewood constant of `x^2 + x - k` over primes `p ≤ N`. -/
noncomputable def partialProduct (k N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
    (1 - (solCount k p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ))

/-- The Hardy-Littlewood constant `C(k)` for `x^2 + x - k`, defined as the limit of the
ordered partial Euler products over primes `p ≤ N` as `N → ∞`. -/
noncomputable def hardyLittlewoodConst (k : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (partialProduct k)

/-- `k ≥ 1` attains a strict record Hardy-Littlewood constant for `x^2 + x - k`. -/
def IsRecord (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → hardyLittlewoodConst j < hardyLittlewoodConst k

/-- The `n`-th term of OEIS A394750 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsRecord (n - 1)

/-- Conjectured next two terms of OEIS A394750: `a(23) = 752293` and `a(24) = 1354363`. -/
theorem main : a 23 = 752293 ∧ a 24 = 1354363 := by
  sorry

end OMA.S_oeis_a394750
