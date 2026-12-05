import Mathlib

/-!
# OEIS A132947: Retrograde trajectory of 13 under map n -> A132948(n)

Source: https://oeis.org/A132947
Credit: Sudharsan Rajendiran

A132947 (offset 0) is the retrograde trajectory (iterating the inverse map) of 13 under the map `n ↦ A132948(n)`, where
A132948(n) = the smallest k not occurring earlier such that k divides prime(n)-1. Data: 13, 16, 25, 26, 22, 19, ...
The entry conjectures that the sequence is not periodic. We state: there is no period `p > 0`
with `t (k + p) = t k` for all `k`.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)`; `terms j` lists `f(j), ..., f(1)` newest first (so the next index is `l.length + 1`, whose prime is `Nat.nth Nat.Prime l.length`), and `f n = (terms n).headD 0`.
The retrograde trajectory is `t 0 = 13`, `t (k+1)` = the preimage of `t k` under `f`, taken as the least `m ≥ 1` with `f m = t k`. A132948 is a permutation of the positive integers (as stated in the entry), so each value has a unique preimage.
-/

namespace OMA.S_oeis_a132947

/-- The next term of A132948 after the terms `l` (newest first); its index is `l.length + 1`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ∉ l ∧ k ∣ Nat.nth Nat.Prime l.length - 1}

/-- `terms j = [f(j), ..., f(1)]` (newest first). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | j + 1 => next (terms j) :: terms j

/-- A132948(n) for `n ≥ 1`: smallest k not occurring earlier such that k divides prime(n)-1. -/
noncomputable def f (n : ℕ) : ℕ := (terms n).headD 0

/-- The starting value. -/
def s0 : ℕ := 13

/-- The preimage of `x` under the permutation `f` (least `m ≥ 1` with `f m = x`). -/
noncomputable def finv (x : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ f m = x}

/-- The retrograde trajectory: `t 0 = s0`, `t (k+1) = finv (t k)`. -/
noncomputable def t : ℕ → ℕ
  | 0 => s0
  | k + 1 => finv (t k)

theorem main : ¬ ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ, t (k + p) = t k := by
  sorry

end OMA.S_oeis_a132947
