import Mathlib

/-!
# OEIS A178127: lesser of twin Ramanujan primes

Source: https://oeis.org/A178127
Credit: Sudharsan Rajendiran

A178127 lists the primes `p` such that `p` and `p + 2` are both Ramanujan primes (A104272)
(data 149, 179, 227, 239, 347, 431, 569, 599, ...). The entry (Sondow et al.) conjectures that for
all `n > 570`, more than 1/4 of the twin prime pairs below `n` are both Ramanujan primes.

Conventions: the k-th Ramanujan prime `R k` (k ≥ 1) is the least `N` such that
`π(x) - π(x/2) ≥ k` for all `x ≥ N`; it suffices to take natural `x`, since for real `x` both
`π(x)` and `π(x/2)` depend only on `⌊x⌋` (as `⌊x/2⌋ = ⌊⌊x⌋/2⌋`). A twin prime pair `(p, p+2)` is
counted as being below `n` when its lesser member satisfies `p < n`. (With this convention the
last failure is at `n = 569`, consistent with the bound 570; numerically checked up to 2 * 10^6.
Counting pairs with `p + 2 < n` instead would fail at `n = 571`.)
-/

namespace OMA.S_oeis_a178127

/-- The k-th Ramanujan prime: least `N` with `π(x) - π(x/2) ≥ k` for all `x ≥ N`. -/
noncomputable def R (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ x : ℕ, N ≤ x → k ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}

/-- `p` is a Ramanujan prime (a term of A104272). -/
def IsRamanujanPrime (p : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ R k = p

/-- The number of twin prime pairs `(p, p+2)` with `p < n`. -/
noncomputable def twins (n : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p < n ∧ p.Prime ∧ (p + 2).Prime}

/-- The number of twin prime pairs `(p, p+2)` with `p < n` and both members Ramanujan primes. -/
noncomputable def ramTwins (n : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p < n ∧ IsRamanujanPrime p ∧ IsRamanujanPrime (p + 2)}

theorem main : ∀ n : ℕ, 570 < n → twins n < 4 * ramTwins n := by
  sorry

end OMA.S_oeis_a178127
