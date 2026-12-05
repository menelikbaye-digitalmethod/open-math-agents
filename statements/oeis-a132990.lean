import Mathlib

/-!
# OEIS A132990: Trajectory of 11 under map n -> A132988(n)

Source: https://oeis.org/A132990
Credit: Sudharsan Rajendiran

A132990 (offset 0) is the trajectory of 11 under the map `n ↦ A132988(n)`, where
A132988(n) = the smallest k not occurring earlier such that k divides prime(n)+1. Data: 11, 16, 18, 31, 32, 33, ...
The entry conjectures that the sequence is not periodic. We state: there is no period `p > 0`
with `t (k + p) = t k` for all `k`.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)`; `terms j` lists `f(j), ..., f(1)` newest first (so the next index is `l.length + 1`, whose prime is `Nat.nth Nat.Prime l.length`), and `f n = (terms n).headD 0`.
The trajectory is `t k = f^[k] 11` (offset 0).
-/

namespace OMA.S_oeis_a132990

/-- The next term of A132988 after the terms `l` (newest first); its index is `l.length + 1`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ∉ l ∧ k ∣ Nat.nth Nat.Prime l.length + 1}

/-- `terms j = [f(j), ..., f(1)]` (newest first). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | j + 1 => next (terms j) :: terms j

/-- A132988(n) for `n ≥ 1`: smallest k not occurring earlier such that k divides prime(n)+1. -/
noncomputable def f (n : ℕ) : ℕ := (terms n).headD 0

/-- The starting value. -/
def s0 : ℕ := 11

/-- The trajectory: `t k = f^[k] s0`. -/
noncomputable def t (k : ℕ) : ℕ := f^[k] s0

theorem main : ¬ ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ, t (k + p) = t k := by
  sorry

end OMA.S_oeis_a132990
