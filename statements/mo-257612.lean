import Mathlib

/-!
# Is a ring with stable range 2 2-Hermite?

Source: https://mathoverflow.net/questions/257612
Credit: @Andyi955

Let `R` be a (possibly noncommutative) unital ring. The left stable range `sr_l(R)` of `R` is the
smallest natural number `n` such that every left unimodular row of length `> n` is left reducible.
By Vaserstein's theorem, left stable range equals right stable range, so it is simply called the
stable range `sr(R)` of `R`. A ring `R` is called `n`-Hermite if every stably free left `R`-module
of rank `n` is free of rank `n`. The question asks whether every ring `R` with `sr(R) = 2` is
`2`-Hermite.

## Encoding

* `IsLeftUnimodular a` states that the row `a : Fin m → R` generates `R` as a left ideal:
  `∃ c : Fin m → R, ∑ i : Fin m, c i * a i = 1`.
* `IsLeftReducible a` states that for `a : Fin (m + 1) → R`, there exists `t : Fin m → R` such
  that `fun i => a i.castSucc + t i * a (Fin.last m)` is left unimodular.
* `HasLeftStableRangeLe R n` states that every left unimodular row of length `m + 1 > n`
  (i.e. `n ≤ m`) is left reducible, and `HasLeftStableRange R n` states that `n` is the smallest
  such natural number.
* `IsNHermite R n` states that for every left `R`-module `P` and `k : ℕ`, if
  `(P × (Fin k → R)) ≃ₗ[R] (Fin (k + n) → R)` then `P ≃ₗ[R] (Fin n → R)`. Taking `P` in the same
  universe `Type` as `R` loses no generality since any such `P` embeds into `Fin (k + n) → R`.
-/

namespace OMA.S_mo_257612

/-- A row `a : Fin m → R` is left unimodular if it generates `R` as a left ideal. -/
def IsLeftUnimodular {R : Type*} [Ring R] {m : ℕ} (a : Fin m → R) : Prop :=
  ∃ c : Fin m → R, ∑ i : Fin m, c i * a i = 1

/-- A row `a : Fin (m + 1) → R` is left reducible if adding left multiples of its last entry to
its first `m` entries produces a left unimodular row of length `m`. -/
def IsLeftReducible {R : Type*} [Ring R] {m : ℕ} (a : Fin (m + 1) → R) : Prop :=
  ∃ t : Fin m → R, IsLeftUnimodular (fun i : Fin m => a i.castSucc + t i * a (Fin.last m))

/-- `HasLeftStableRangeLe R n` means every left unimodular row over `R` of length strictly greater
than `n` is left reducible. -/
def HasLeftStableRangeLe (R : Type*) [Ring R] (n : ℕ) : Prop :=
  ∀ m : ℕ, n ≤ m → ∀ a : Fin (m + 1) → R, IsLeftUnimodular a → IsLeftReducible a

/-- `HasLeftStableRange R n` means `n` is the smallest natural number such that every left
unimodular row over `R` of length strictly greater than `n` is left reducible. -/
def HasLeftStableRange (R : Type*) [Ring R] (n : ℕ) : Prop :=
  HasLeftStableRangeLe R n ∧ ∀ k < n, ¬ HasLeftStableRangeLe R k

/-- A ring `R` is `n`-Hermite if every rank-`n` stably free left `R`-module is free of rank `n`. -/
def IsNHermite (R : Type) [Ring R] (n : ℕ) : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module R P] (k : ℕ),
    Nonempty ((P × (Fin k → R)) ≃ₗ[R] (Fin (k + n) → R)) →
    Nonempty (P ≃ₗ[R] (Fin n → R))

/-- Every ring of stable range `2` is `2`-Hermite. -/
theorem main :
    ∀ (R : Type) [Ring R], HasLeftStableRange R 2 → IsNHermite R 2 := by
  sorry

end OMA.S_mo_257612
