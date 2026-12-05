import Mathlib

/-!
# OEIS A223541: Array T(m,n) = nim-product(2^m, 2^n) and Piesk's conjecture

Source: https://oeis.org/A223541

Array `T(m, n) = nimMul (2 ^ m) (2 ^ n)` (`m >= 0, n >= 0`) read by antidiagonals.

Tilman Piesk conjectured (2013), and Roberto Blanco Gomez proved (2026), that on the `N`-th
antidiagonal `m + n = N`:
1. The number of distinct values of `T(m, n)` equals `A002487(N + 1)` (Stern's diatomic
   sequence `fusc`).
2. Each value `T(m, n)` occurs `2 ^ k` times on that antidiagonal, where `k` is the number of
   `1` bits in the binary expansion of `m ^^^ n`.
-/

namespace OMA.S_oeis_a223541

/-- Minimum excluded natural number of a finite set. -/
noncomputable def mex (s : Finset ℕ) : ℕ :=
  sInf {n : ℕ | n ∉ s}

/-- Conway's nim-product on natural numbers, defined recursively via `mex` and bitwise XOR. -/
noncomputable def nimMul (a b : ℕ) : ℕ :=
  mex (((Finset.range a) ×ˢ (Finset.range b)).attach.image fun ⟨p, _⟩ =>
    (nimMul p.1 b) ^^^ (nimMul a p.2) ^^^ (nimMul p.1 p.2))
termination_by a + b
decreasing_by
  all_goals
    rename_i hmem
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    omega

/-- Antidiagonal array entry `T(m, n) = nim-product(2^m, 2^n)`. -/
noncomputable def T (m n : ℕ) : ℕ :=
  nimMul (2 ^ m) (2 ^ n)

/-- Stern's diatomic sequence (A002487): `fusc(0) = 0`, `fusc(1) = 1`, `fusc(2k) = fusc(k)`,
`fusc(2k+1) = fusc(k) + fusc(k+1)`. -/
def fusc : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then fusc ((n + 2) / 2)
    else fusc ((n + 2) / 2) + fusc ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- Number of `1` bits in the binary expansion of a natural number. -/
def bitCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bitCount ((n + 1) / 2)
decreasing_by omega

/-- Piesk's conjecture (proved by Blanco Gomez): on antidiagonal `m + n = N`, there are
`fusc(N + 1)` distinct values of `T(m, n)`, and `T(m, n)` occurs `2 ^ bitCount(m ^^^ n)` times. -/
theorem main :
    ∀ N : ℕ,
      ((Finset.range (N + 1)).image fun m => T m (N - m)).card = fusc (N + 1) ∧
      ∀ m n : ℕ, m + n = N →
        ((Finset.range (N + 1)).filter fun m' => T m' (N - m') = T m n).card =
          2 ^ bitCount (m ^^^ n) := by
  sorry

end OMA.S_oeis_a223541
