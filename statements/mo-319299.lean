import Mathlib

/-!
# Phase ratios for the greedy nested-square-root sequence

Wolfgang's question concerns the self-similar appearance of OEIS A323635.
We use the convention that Wolfgang cites from Rosie F. A phase ends when
the next value drops by exactly one. The other landmarks are the highest
entries preceding these changes. Rosie F conjectures the same successive
ratio for the indices and the values of both kinds of landmark.

Source: https://mathoverflow.net/questions/319299
Phase convention: https://math.stackexchange.com/a/2483954
Sequence: https://oeis.org/A323635
Credit: @masmt555
-/

namespace OMA.S_mo_319299

/-- The least positive unused term making the new radicand a square.
There are always candidates, since arbitrarily large squares minus
the previous root exceed every element of the finite set. -/
noncomputable def nextTerm (root : ℕ) (used : Finset ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ used ∧ IsSquare (k + root)}

/-- The root of the nested radical and the set of terms used after n steps.
The empty radical has value zero, so the first summand and first root are one. -/
noncomputable def state : ℕ → ℕ × Finset ℕ
  | 0 => (0, ∅)
  | n + 1 =>
    let (root, used) := state n
    let k := nextTerm root used
    (Nat.sqrt (k + root), insert k used)

/-- The one-indexed sequence of summands, with a dummy value at zero. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => nextTerm (state n).1 (state n).2

/-- Successive ratios converge to the proposed scale factor. -/
def hasPhaseRatio (u : ℕ → ℕ) : Prop :=
  Filter.Tendsto (fun n => (u (n + 1) : ℝ) / (u n : ℝ))
    Filter.atTop (nhds ((1 + Real.sqrt 2) ^ 2))

/-- The change indices begin 3, 5, 19, 112. The corresponding earlier
high points occur at 2, 4, 10, 48. Both index sequences and both sequences
of summands have the proposed limiting ratio. -/
theorem main :
    ∃ change peak : ℕ → ℕ,
      StrictMono change ∧
      Set.range change = {i : ℕ | 2 ≤ i ∧ a (i - 1) = a i + 1} ∧
      (∀ n, 1 ≤ peak n ∧ peak n < change n ∧
        ∀ i, 1 ≤ i → i < change n → a i ≤ a (peak n)) ∧
      hasPhaseRatio change ∧ hasPhaseRatio (a ∘ change) ∧
      hasPhaseRatio peak ∧ hasPhaseRatio (a ∘ peak) := by
  sorry

end OMA.S_mo_319299
