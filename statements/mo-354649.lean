import Mathlib

/-!
# MathOverflow 354649: A possible generalization of Solomonoff's theorem

Source: https://mathoverflow.net/questions/354649
Credit: @YevhenDiachenko0

`P` and `Q` are probability distributions on the binary tree: nonnegative functions on finite
binary words with `P(empty) = 1` and `P(x) = P(x0) + P(x1)`. Suppose that on a set `T` of words
both `Q(x) ≥ c P(x)` and `P(x) ≥ c Q(x)` hold. The question: is
`∑_{x ∈ T} P(x) (P(0|x) - Q(0|x))^2 = O(-ln c)`?

Conventions. Words are lists of booleans, `x0 = x ++ [false]`, `x1 = x ++ [true]`, and
`P(0|x) = P(x0) / P(x)` (division by zero is `0` in Lean; the summand is then multiplied by
`P(x) = 0`). The sum over `T` is an infinite sum of nonnegative terms, stated as summability
together with a bound on `∑'`. The `O` constant is absolute (independent of `P`, `Q`, `T`).
As in Solomonoff's theorem the estimate is for small `c`, so the first part states the bound for
all `0 < c < c₀`. The second part records that the bound cannot be uniform over all `0 < c < 1`
(the right side tends to `0` as `c → 1`), so that both readings of the `O` are settled.
-/

namespace OMA.S_mo_354649

/-- A probability distribution on the binary tree. -/
def IsTreeMeasure (P : List Bool → ℝ) : Prop :=
  P [] = 1 ∧ (∀ x, 0 ≤ P x) ∧ ∀ x, P x = P (x ++ [false]) + P (x ++ [true])

/-- The summand `P(x) (P(0|x) - Q(0|x))^2`. -/
noncomputable def term (P Q : List Bool → ℝ) (x : List Bool) : ℝ :=
  P x * (P (x ++ [false]) / P x - Q (x ++ [false]) / Q x) ^ 2

/-- The bound `∑_{x ∈ T} P(x) (P(0|x) - Q(0|x))^2 ≤ C (-ln c)` for all `P`, `Q`, `T` with
`Q ≥ c P` and `P ≥ c Q` on `T`. -/
def Bound (C c : ℝ) : Prop :=
  ∀ (P Q : List Bool → ℝ) (T : Set (List Bool)), IsTreeMeasure P → IsTreeMeasure Q →
    (∀ x ∈ T, c * P x ≤ Q x ∧ c * Q x ≤ P x) →
    Summable (fun x : T => term P Q x) ∧ ∑' x : T, term P Q x ≤ C * (-Real.log c)

theorem main :
    (∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ → Bound C c) ∧
    ¬ (∃ C : ℝ, ∀ c : ℝ, 0 < c → c < 1 → Bound C c) := by
  sorry

end OMA.S_mo_354649
