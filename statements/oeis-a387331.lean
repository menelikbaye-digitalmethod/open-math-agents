import Mathlib

/-!
# OEIS A387331: least k such that n*k + 1 is a prime with 2 as a primitive root

Source: https://oeis.org/A387331
Credit: Sudharsan Rajendiran

A387331(n) (offset 1) is the least `k` such that `n*k + 1` is a prime `p > 2` having `2` as a
primitive root, and `a(n) = 0` if no such `k` exists. Pablo Cadena-Urzúa (Aug 2025) reports that
computations show `a(n) > 0` for all `1 ≤ n ≤ 2000` with `8 ∤ n` (in agreement with Artin's
conjecture). We state this finite claim.

Conventions: `2` is a primitive root modulo the prime `p` iff `orderOf (2 : ZMod p) = p - 1`;
here `p - 1 = n * k`. Since `k = 0` gives `p = 1`, which is not prime, every admissible `k` is
positive, so `0 < a n` is equivalent to the existence of an admissible `k`.
-/

namespace OMA.S_oeis_a387331

/-- `k` is admissible for `n`: `p = n*k + 1` is a prime `> 2` and `2` is a primitive root mod `p`. -/
def Good (n k : ℕ) : Prop :=
  (n * k + 1).Prime ∧ 2 < n * k + 1 ∧ orderOf (2 : ZMod (n * k + 1)) = n * k

open Classical in
/-- A387331(n): the least admissible `k`, or `0` if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ k, Good n k then Nat.find h else 0

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 2000 → ¬ 8 ∣ n → 0 < a n := by
  sorry

end OMA.S_oeis_a387331
