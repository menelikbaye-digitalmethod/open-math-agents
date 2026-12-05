import Mathlib

/-!
# For n=4, p^k, 2p^k, does there always exist a primitive root that is a prime number?

Source: https://mathoverflow.net/questions/495190
Credit: @JeremyDevs

Question (MathOverflow 495190, 2025). For `n = 4, p^k, 2p^k` (where `p` is an odd prime) the
multiplicative group `(ℤ/nℤ)^×` is cyclic, i.e. there exist primitive roots modulo `n`. For such
`n`, does there always exist a primitive root `< n` that is a prime number?

`main` states the affirmative answer.

Conventions:
* `k ≥ 1`. A primitive root modulo `n` is an integer whose multiplicative order modulo `n`
  is `φ(n)`, stated as `orderOf (q : ZMod n) = Nat.totient n` (a positive order forces `q` to be
  a unit).
-/

namespace OMA.S_mo_495190

/-- For `n = 4`, `p^k` or `2p^k` with `p` an odd prime, some prime `q < n` is a primitive root
modulo `n`. -/
theorem main : ∀ n : ℕ,
    (n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ (n = p ^ k ∨ n = 2 * p ^ k)) →
    ∃ q : ℕ, q.Prime ∧ q < n ∧ orderOf (q : ZMod n) = Nat.totient n := by
  sorry

end OMA.S_mo_495190
