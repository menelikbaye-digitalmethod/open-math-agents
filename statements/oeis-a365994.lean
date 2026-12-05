import Mathlib

/-!
# OEIS A365994: last term of the multiply-with-zero trajectory of n

Source: https://oeis.org/A365994
Credit: Sudharsan Rajendiran

A365994(n) is the last term of the trajectory of `n` under the multiply-with-zero rules of
A365993: from a term `k`, the next term is the smallest number of the form `d 0 e` (decimal
concatenation of `d`, a digit `0`, and `e`) with `d * e = k`, where `d` and `e` contain no digit `0`
(so the new term contains exactly one zero); the trajectory stops when no such factorization exists.
The entry conjectures that all trajectories stop (quite rapidly). We state the precise part: for
every `n ≥ 1` the trajectory reaches, after finitely many steps, a term with no successor. (How
rapidly this happens is not formalized.)

Conventions: decimal digits via `Nat.digits 10`; the concatenation `d 0 e` is the number
`d * 10 ^ (len e + 1) + e`, where `len e` is the number of decimal digits of `e`. The definitions
follow the Python program of the entry.
-/

namespace OMA.S_oeis_a365994

/-- `m` has no decimal digit `0`. -/
def zeroFree (m : ℕ) : Prop := 0 ∉ Nat.digits 10 m

instance (m : ℕ) : Decidable (zeroFree m) := by unfold zeroFree; infer_instance

/-- The possible successors of `k`: all `d 0 e` with `d * e = k` and `d`, `e` zero-free. -/
def succs (k : ℕ) : Finset ℕ :=
  (k.divisors.filter (fun d => zeroFree d ∧ zeroFree (k / d))).image
    (fun d => d * 10 ^ ((Nat.digits 10 (k / d)).length + 1) + k / d)

/-- One step of the trajectory: the least successor (or `k` itself if there is none). -/
def step (k : ℕ) : ℕ :=
  if h : (succs k).Nonempty then (succs k).min' h else k

/-- Conjecture (A365994): every trajectory stops, i.e. for every `n ≥ 1` some iterate of `step`
starting from `n` has no successor. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, succs (step^[m] n) = ∅ := by
  sorry

end OMA.S_oeis_a365994
