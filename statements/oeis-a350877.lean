import Mathlib

/-!
# A350877: the Sisyphus sequence

Source: https://oeis.org/A350877
Credit: @jarrettbranch

The Sisyphus sequence starts with `a(1) = 1`. It is extended with `a(n)/2` when `a(n)` is even,
and otherwise with `a(n)` plus the smallest prime not yet added:
`1, 3, 6, 3, 8, 4, 2, 1, 8, 4, 2, 1, 12, ...`. The entry asks *Will every positive integer appear
in S?* and records (Allan C. Wechsler): *Conjecture: On naive probabilistic grounds, all integers
should eventually appear.*

Conventions:
* The state is the pair `(a(n), k)`, where `k` is the number of primes added so far. Each up-step
  adds the smallest prime not yet added, so the primes are added in increasing order. After `k`
  up-steps the primes added are exactly the first `k` primes, and the smallest one not yet added is
  `Nat.nth Nat.Prime k` (the `(k+1)`-th prime; `Nat.nth Nat.Prime 0 = 2`).
* `sisyphus n` is `a(n+1)`: `sisyphus 0 = a(1) = 1`.
-/

namespace OMA.S_oeis_a350877

/-- One step of the Sisyphus sequence on the state `(current term, number of primes added)`. -/
noncomputable def step (s : ℕ × ℕ) : ℕ × ℕ :=
  if Even s.1 then (s.1 / 2, s.2) else (s.1 + Nat.nth Nat.Prime s.2, s.2 + 1)

/-- `sisyphus n = a(n+1)`, the `(n+1)`-th term of A350877. -/
noncomputable def sisyphus (n : ℕ) : ℕ := (step^[n] (1, 0)).1

/-- OEIS A350877 conjecture: every positive integer appears in the Sisyphus sequence. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, sisyphus n = m := by
  sorry

end OMA.S_oeis_a350877
