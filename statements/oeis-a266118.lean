import Mathlib

/-!
# OEIS A266118: index of n in A266117

Source: https://oeis.org/A266118
Credit: Sudharsan Rajendiran

A266118(n) is the index of `n` in A266117, or 0 if `n` is not present there. A266117 (offset 1) is
the lexicographically first injection of positive integers beginning with `a(1) = 1` such that
`a(n) * a(n+1)` is a term of A265349, i.e. has no multiple occurrences of any nonzero digit when
written in factorial base: after `a(1) = 1`, `a(n+1)` is the least unused `k` such that the
factorial base representation of `a(n) * k` shows no nonzero digit twice. The entry conjectures
that A266117 is not just injective but also surjective on the positive integers (a permutation),
so that A266118 never needs zero values. We state that A266117 is a permutation of the positive
integers.

Conventions: the factorial base digits of `m` (least significant first) are computed by repeated
division by `2, 3, 4, ...` (`fdigAux`; fuel `m` suffices since the number at least halves at each
step). `terms k = [a (k+1), ..., a 1]` (newest first), `terms 0 = [1]`, and
`a n = (terms (n - 1)).headD 0` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a266118

/-- Factorial base digits of `n`, least significant first, starting at base `b`, with fuel. -/
def fdigAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, b, n => if n = 0 then [] else (n % b) :: fdigAux f (b + 1) (n / b)

/-- Factorial base digits of `n` (A007623), least significant first. -/
def fdig (n : ℕ) : List ℕ := fdigAux n 2 n

/-- `m` is in A265349: no nonzero digit occurs twice in its factorial base representation. -/
def Good (m : ℕ) : Prop := ∀ d : ℕ, d ≠ 0 → (fdig m).count d ≤ 1

/-- The next term of A266117 after the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ := sInf {k | 0 < k ∧ k ∉ l ∧ Good (l.headD 0 * k)}

/-- `terms k = [a (k+1), ..., a 1]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A266117(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a266118
