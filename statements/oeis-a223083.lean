import Mathlib

/-!
# OEIS A223083: Trajectory of 64 under the map n -> A006369(n)

Source: https://oeis.org/A223083
Credit: Sudharsan Rajendiran

A006369 is Collatz's 1932 map: `n ↦ 2n/3` if `3 ∣ n`, `(4n - 1)/3` if `n ≡ 1 (mod 3)`,
`(4n + 1)/3` if `n ≡ 2 (mod 3)` (i.e. round(4n/3) when `3 ∤ n`). A223083 is the trajectory of 64
under this map (offset 1, `a(1) = 64`). It is conjectured that this trajectory does not close on
itself.

Conventions: does not close on itself means the trajectory never repeats a value, i.e. the
iterates `f^[i] 64` are pairwise distinct (equivalently, it is not eventually periodic).
-/

namespace OMA.S_oeis_a223083

/-- The map A006369. -/
def f (n : ℕ) : ℕ :=
  if n % 3 = 0 then 2 * n / 3 else if n % 3 = 1 then (4 * n - 1) / 3 else (4 * n + 1) / 3

/-- A223083(n), offset 1: the trajectory of 64 under `f`. -/
def a (n : ℕ) : ℕ := f^[n - 1] 64

theorem main : ∀ i j : ℕ, i < j → f^[i] 64 ≠ f^[j] 64 := by
  sorry

end OMA.S_oeis_a223083
