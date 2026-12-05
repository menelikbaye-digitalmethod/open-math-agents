import Mathlib

/-!
# OEIS A085376

Ratio-dependent insertion sequence `I(0.36704)`.

Starting from `[1, 1]`, each stage simultaneously inserts `a + b` between every
adjacent pair `(a, b)` satisfying `0.36704 * b <= a` (equivalently `36704 * b <= 100000 * a`).
The sequence `A085376` (offset 1) is the stabilizing prefix `1, 3, 11, 30, 109, 297, 1079, 2940, ...`.

OEIS formula conjecture:
> It is conjectured that `a(n) = 10*a(n-2) - a(n-4)`.
-/

namespace OMA.S_oeis_a085376

/-- One simultaneous ratio-determined insertion step with ratio `k = 0.36704 = 36704 / 100000`:
between each adjacent pair `(a, b)`, insert `a + b` iff `36704 * b <= 100000 * a`. -/
def rdisStep : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | a :: b :: rest =>
      if 36704 * b ≤ 100000 * a then
        a :: (a + b) :: rdisStep (b :: rest)
      else
        a :: rdisStep (b :: rest)

/-- The `t`-th stage of the ratio-determined insertion process `I(0.36704)`, starting from `[1, 1]`. -/
def rdisStage : ℕ → List ℕ
  | 0 => [1, 1]
  | t + 1 => rdisStep (rdisStage t)

/-- `IsRdisLimit n v` holds when the `n`-th term (1-indexed) of `rdisStage t` stabilizes at `v`
for all sufficiently large stages `t`. -/
def IsRdisLimit (n v : ℕ) : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, (rdisStage t)[n - 1]? = some v

open Classical in
/-- The `n`-th term (1-indexed) of OEIS A085376 (`I(0.36704)`). -/
noncomputable def a085376 (n : ℕ) : ℕ :=
  if h : ∃ v, IsRdisLimit n v then Classical.choose h else 0

/-- OEIS A085376 conjecture: the RDIS `I(0.36704)` converges at every position `n >= 1`
and satisfies `a(n) = 10 * a(n - 2) - a(n - 4)` for all `n >= 5`. -/
theorem main :
    (∀ n ≥ 1, ∃ v, IsRdisLimit n v) ∧
    (∀ n ≥ 5, (a085376 n : ℤ) = 10 * (a085376 (n - 2) : ℤ) - (a085376 (n - 4) : ℤ)) := by
  sorry

end OMA.S_oeis_a085376
