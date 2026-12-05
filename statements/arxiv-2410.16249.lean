import Mathlib

/-!
# Elementary properties of the join rates for composable stepsize schedules

Source: https://arxiv.org/abs/2410.16249, Lemma 4, together with the rate computation in the proof
of Lemma 6 (Benjamin Grimmer, Kevin Shu and Alex L. Wang, "Composing Optimized Stepsize Schedules
for Gradient Descent")

The paper composes stepsize schedules for gradient descent by three join operations. On the level
of convergence rates they act on positive reals by

* the s-join `α ⋈ β = 2αβ / (α + β + √(α² + 6αβ + β²))`,
* the f-join `α ▷ β = 2αβ / (α + 4β + √(α² + 8αβ))`,

and the g-join `β ◁ α` is given by the same expression as `α ▷ β`.

Lemma 4 lists the basic properties of these rates, for all `α, β > 0`:
the joins are homogeneous of degree one, they are strictly increasing in each argument, the s-join
is commutative, `α ⋈ α = α / (1 + √2)`, `α ⋈ 1 < α` and `1 ▷ α = α ◁ 1 < α`.

The second part is the computation carried out in the proof of Lemma 6 (the silver stepsize
schedules are basic): at the silver rate `η_k = (1 + √2)^(-k)` the middle stepsize of the s-join
of two schedules of rate `η_k`, namely `1 + (√(α² + 6αβ + β²) - (α + β)) / (2αβ)` at
`α = β = η_k`, equals the silver stepsize `1 + (1 + √2)^(k - 1)`, and the joined rate is
`η_k ⋈ η_k = η_(k+1)`.

Modelling notes: the rates are real numbers and the g-join is not given a separate definition,
since `β ◁ α` is literally `fJoin α β`. Only this scalar content is stated: the statement of
Lemma 6 that the silver schedules are s-composable (a statement about gradient descent on all
smooth convex functions) is not formalized here, and neither is the minimax optimality conjecture
of the paper.
-/

namespace OMA.S_arxiv_2410_16249

/-- The s-join of two rates, `α ⋈ β`. -/
noncomputable def sJoin (a b : ℝ) : ℝ :=
  2 * a * b / (a + b + Real.sqrt (a ^ 2 + 6 * a * b + b ^ 2))

/-- The f-join of two rates, `α ▷ β`; the g-join `β ◁ α` is the same number. -/
noncomputable def fJoin (a b : ℝ) : ℝ :=
  2 * a * b / (a + 4 * b + Real.sqrt (a ^ 2 + 8 * a * b))

/-- The middle stepsize `μ` of the s-join of two schedules with rates `α` and `β`. -/
noncomputable def sMid (a b : ℝ) : ℝ :=
  1 + (Real.sqrt (a ^ 2 + 6 * a * b + b ^ 2) - (a + b)) / (2 * a * b)

theorem main :
    (∀ a b : ℝ, 0 < a → 0 < b →
      (∀ r : ℝ, 0 < r →
        sJoin (r * a) (r * b) = r * sJoin a b ∧ fJoin (r * a) (r * b) = r * fJoin a b) ∧
      (∀ a' : ℝ, a < a' → sJoin a b < sJoin a' b ∧ fJoin a b < fJoin a' b) ∧
      (∀ b' : ℝ, b < b' → sJoin a b < sJoin a b' ∧ fJoin a b < fJoin a b') ∧
      sJoin a b = sJoin b a ∧
      sJoin a a = a / (1 + Real.sqrt 2) ∧
      sJoin a 1 < a ∧
      fJoin 1 a < a) ∧
    (∀ k : ℕ,
      sMid ((1 + Real.sqrt 2) ^ (-(k : ℤ))) ((1 + Real.sqrt 2) ^ (-(k : ℤ))) =
        1 + (1 + Real.sqrt 2) ^ ((k : ℤ) - 1) ∧
      sJoin ((1 + Real.sqrt 2) ^ (-(k : ℤ))) ((1 + Real.sqrt 2) ^ (-(k : ℤ))) =
        (1 + Real.sqrt 2) ^ (-((k : ℤ) + 1))) := by
  sorry

end OMA.S_arxiv_2410_16249
