import Mathlib

/-!
# OEIS A352931: a(n) = A093714(n) - n

Source: https://oeis.org/A352931
Credit: Sudharsan Rajendiran

A093714 (offset 1) is defined by `A093714(1) = 1` and, for `n ≥ 2`, `A093714(n)` is the smallest
positive number coprime to `A093714(n-1)`, not equal to `A093714(n-1) + 1`, and not occurring
earlier. A352931(n) = A093714(n) - n (offset 1).

Michael De Vlieger conjectured (May 04 2022) that the last parity change of A352931 begins with
`a(1036044) = -9`. We state it as: `a(1036043)` is even, `a(1036044) = -9`, and `a(n)` is odd for
every `n ≥ 1036044` (so the parity never changes again). N. J. A. Sloane's rival conjecture (the
parity changes infinitely often) is the negation; we state De Vlieger's version.

Conventions: `terms n` is the list `[A093714(1), ..., A093714(n)]`; the smallest admissible value
is an `sInf` over a nonempty set (all large primes qualify).
-/

namespace OMA.S_oeis_a352931

/-- The next term of A093714 after the list `L` of earlier terms (last term `L.getLastD 0`). -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ∉ L ∧ Nat.Coprime m (L.getLastD 0) ∧ m ≠ L.getLastD 0 + 1}

/-- `terms n = [A093714(1), ..., A093714(n)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [if n = 0 then 1 else next (terms n)]

/-- A093714(n) for `n ≥ 1`. -/
noncomputable def A093714 (n : ℕ) : ℕ := (terms n).getLastD 0

/-- A352931(n) = A093714(n) - n for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℤ := (A093714 n : ℤ) - n

theorem main :
    Even (a 1036043) ∧ a 1036044 = -9 ∧ ∀ n : ℕ, 1036044 ≤ n → Odd (a n) := by
  sorry

end OMA.S_oeis_a352931
