import Mathlib

/-!
# OEIS A364581: numbers with equal psi(phi)- and phi(psi)-iteration counts

Source: https://oeis.org/A364581
Credit: Sudharsan Rajendiran

A364581 lists the numbers `k` such that the number of iterations of `x ↦ psi(phi(x))` starting at
`x = k` and terminating when `psi(phi(x)) = x` (with `k` counted; `-1` if this never happens) equals
the same count for `x ↦ phi(psi(x))`. Here `phi` is Euler's totient and `psi` is the Dedekind psi
function `psi(n) = n * prod_{p | n} (1 + 1/p)` (with `psi(1) = 1`). Equivalently, `A364631(k) = A364642(k)`.

Two conjectures are stated in the OEIS entry: for each term `a(n)` with `n > 1` (that is, each term
`k > 1`, since `a(1) = 1`), `7 * a(n)` is also a term; and for each even term `a(n)`, `2 * a(n)` is
also a term. We state both, as a conjunction, about the defining property `IsTerm`.

Conventions: `iterCount f k` is `i + 1` for the least `i` with `f^[i+1] k = f^[i] k`, i.e. the
number of iterations in the OEIS program (`k` counted), and `-1` if no such `i` exists.
-/

namespace OMA.S_oeis_a364581

/-- The Dedekind psi function: `psi n = n * prod_{p | n} (p + 1) / p`, written as
`(n / rad n) * prod_{p | n} (p + 1)` (the division is exact); `psi 1 = 1`. -/
def psi (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p + 1)

open Classical in
/-- The number of iterations of `f` starting at `k` until a fixed point is reached (`k` counted):
`i + 1` for the least `i` with `f^[i+1] k = f^[i] k`, or `-1` if there is none. -/
noncomputable def iterCount (f : ℕ → ℕ) (k : ℕ) : ℤ :=
  if h : ∃ i, f^[i + 1] k = f^[i] k then (Nat.find h : ℤ) + 1 else -1

/-- `k` is a term of A364581: `k ≥ 1` and the iteration counts of `psi ∘ phi` and `phi ∘ psi`
starting at `k` agree. -/
def IsTerm (k : ℕ) : Prop :=
  0 < k ∧ iterCount (fun x => psi (Nat.totient x)) k = iterCount (fun x => Nat.totient (psi x)) k

theorem main :
    (∀ k : ℕ, IsTerm k → 1 < k → IsTerm (7 * k)) ∧
      (∀ k : ℕ, IsTerm k → Even k → IsTerm (2 * k)) := by
  sorry

end OMA.S_oeis_a364581
