import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Finset.Interval

/-!
# OEIS A195825

Square array `T(n, k)` (`n ≥ 0`, `k ≥ 1`) arising from a generalization of Euler's
Pentagonal Number Theorem, where column `k` satisfies the recurrence
`T(0, k) = 1`, `T(n, k) = ∑_{j ≥ 1, g(j, k) ≤ n} A057077(j - 1) * T(n - g(j, k), k)`
with `g(j, k) = A195152(j, k)` the generalized `(k + 4)`-gonal numbers.

Conjecture (Omar E. Pol, Jun 21 2012):
If `k` is odd then column `k` contains `(k + 1) / 2` plateaus whose levels are the
first `(k + 1) / 2` terms of `A210843` (partial sums of `A000716`, the 3-colored
partition numbers) and whose lengths are `k + 1, k - 1, k - 3, ..., 2`.
Otherwise, if `k` is even then column `k` contains `k / 2` plateaus whose levels are
the first `k / 2` terms of `A210843` and whose lengths are `k + 1, k - 1, k - 3, ..., 3`.

https://oeis.org/A195825
-/

namespace OMA.S_oeis_a195825

/-- Generalized `(k + 4)`-gonal numbers `A195152(j, k)` for `j ≥ 1`, `k ≥ 1`:
for `r = (j + 1) / 2`, `r * ((k + 2) * r - k) / 2` if `j` is odd and
`r * ((k + 2) * r + k) / 2` if `j` is even. -/
def genPolygonal (j k : ℕ) : ℕ :=
  let r := (j + 1) / 2
  if j % 2 = 1 then r * ((k + 2) * r - k) / 2
  else r * ((k + 2) * r + k) / 2

/-- Periodic sign sequence `A057077`: `1, 1, -1, -1, 1, 1, -1, -1, ...`. -/
def signSeq (i : ℕ) : ℤ :=
  (-1 : ℤ) ^ (i / 2)

/-- Square array `A195825(n, k)` (`n ≥ 0`, `k ≥ 1`), defined by the generalized
pentagonal number recurrence using `A195152` and `A057077`. -/
def T (n k : ℕ) : ℤ :=
  if n = 0 then 1
  else
    ∑ j ∈ (Finset.Icc 1 n).attach,
      let g := genPolygonal j.1 k
      if _h : g ≤ n ∧ 1 ≤ g then
        signSeq (j.1 - 1) * T (n - g) k
      else 0
termination_by n
decreasing_by omega

/-- `A000716(w)`: number of partitions of `w` into parts of 3 kinds (3-colored partitions). -/
noncomputable def a000716 (w : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (w + 1),
    ∑ b ∈ Finset.range (w + 1 - a),
      Fintype.card (Nat.Partition a) *
      Fintype.card (Nat.Partition b) *
      Fintype.card (Nat.Partition (w - a - b))

/-- `A210843` (0-indexed: `1, 4, 13, 35, 86, ...`): partial sums of `A000716`. -/
noncomputable def a210843 (r : ℕ) : ℕ :=
  ∑ w ∈ Finset.range (r + 1), a000716 w

/-- A maximal plateau (maximal constant run of length at least 2) `[a, b]` of `f : ℕ → ℤ`. -/
def isPlateau (f : ℕ → ℤ) (a b : ℕ) : Prop :=
  a < b ∧
  (∀ n, a ≤ n → n ≤ b → f n = f a) ∧
  (a = 0 ∨ f (a - 1) ≠ f a) ∧
  f (b + 1) ≠ f b

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      let m := if k % 2 = 1 then (k + 1) / 2 else k / 2
      ∃ ps : Fin m → ℕ × ℕ,
        (∀ i j : Fin m, i < j → (ps i).2 < (ps j).1) ∧
        (∀ a b : ℕ, isPlateau (fun n => T n k) a b ↔ ∃ i : Fin m, ps i = (a, b)) ∧
        (∀ i : Fin m, (ps i).2 - (ps i).1 + 1 = k + 1 - 2 * i.val) ∧
        (∀ i : Fin m, T (ps i).1 k = (a210843 i.val : ℤ)) := by
  sorry

end OMA.S_oeis_a195825
