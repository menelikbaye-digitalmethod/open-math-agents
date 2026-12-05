import Mathlib

/-!
# OEIS A339607: least unused number containing the binary weight of the previous term

Source: https://oeis.org/A339607
Credit: Sudharsan Rajendiran

A339607 is defined by `a(1) = 1`, and for `n ≥ 2`, `a(n)` is the least `m` not already in the
sequence that contains the binary expansion of the binary weight of `a(n-1)` anywhere within its own
binary expansion (offset 1). The entry states the conjecture that the sequence is a permutation of
the natural numbers (a comment by Michael S. Branicky sketches why this holds). We state that `a`
is a bijection from the positive integers onto the positive integers: it is injective on `n ≥ 1`,
and every `k ≥ 1` equals some `a(n)` with `n ≥ 1`.

Conventions: the binary weight of `k` is the sum of its binary digits `(Nat.digits 2 k).sum`.
Containment of binary expansions is `List.IsInfix` of the little-endian digit lists
`Nat.digits 2`, which is equivalent to containment of the usual big-endian strings (reverse both).
`terms n` is the list `[a(1), ..., a(n+1)]`, each new term being the least `m > 0` not in the
list with the required property (such `m` always exist, so `sInf` is the least one).
-/

namespace OMA.S_oeis_a339607

/-- The binary weight (number of 1 bits) of `k`. -/
def wt (k : ℕ) : ℕ := (Nat.digits 2 k).sum

/-- The next term after the list `L` of previous terms: the least `m > 0` not in `L` whose binary
expansion contains the binary expansion of the weight of the last term of `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.digits 2 (wt (L.getLastD 0)) <:+: Nat.digits 2 m}

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => terms n ++ [next (terms n)]

/-- A339607(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

/-- Conjecture: `a` is a permutation of the positive integers. -/
theorem main :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k) := by
  sorry

end OMA.S_oeis_a339607
