import Mathlib

/-!
# Do there exist 4th+ order ODEs whose solutions are closed under composition?

Source: https://math.stackexchange.com/questions/4968637/do-there-exist-4th-order-odes-whose-solutions-are-closed-under-composition
Credit: @yigitcaneym

The question (Sidharth Ghoshal): give an ODE of order 4 or more (the post says degree, meaning
order, as in its title) whose collection of solutions is closed under composition and is a
solution set of complex dimension at least 4. The known examples are `y = x` (order 0),
`y' = 1` (order 1, translations), `y'' = 0` (order 2, affine maps) and
`2 y' y''' - 3 y''^2 = 0` (order 3, Moebius maps, which are only defined off a pole).

Reading chosen here, following the post:
* The ODE is autonomous, `H(y, y', ..., y^(n)) = 0`, with `H` a complex polynomial in
  `n + 1` variables; this is the post's own restatement (no explicit `x`, and
  it assumes `H` is a multivariate polynomial). The order is `n`: the variable of
  `y^(n)` occurs in `H`.
* Solutions are local: a solution on an open set `U` is a function holomorphic on `U`
  whose jet satisfies `H = 0` at every point of `U`. Local solutions are needed because
  the order 3 example, the Moebius maps, has a pole.
* Closed under composition: whenever `f` solves the ODE on `U`, `g` solves it on `V`
  and `g` maps `V` into `U`, then `f ∘ g` solves it on `V`. Inverses are not asked for,
  so the solutions need only form a semigroup, not a group.
* Complex dimension at least 4: for some open `U` and points `x₀, x₁, x₂, x₃` of `U`,
  the values `(f x₀, f x₁, f x₂, f x₃)` of the solutions `f` on `U` fill a set with
  nonempty interior in `ℂ⁴`. A family of solutions with `d` essential complex parameters
  satisfies this exactly when `d ≥ 4`.

The theorem states that such an ODE exists. A disproof is a negative answer to the question.
-/

namespace OMA.S_mse_4968637

open MvPolynomial

/-- The jet `(y, y', ..., y^(n))` of `f` at `x`, as a point of `ℂ^(n+1)`. -/
noncomputable def jet (n : ℕ) (f : ℂ → ℂ) (x : ℂ) : Fin (n + 1) → ℂ :=
  fun i => iteratedDeriv i f x

/-- `f` solves the autonomous polynomial ODE `H(y, y', ..., y^(n)) = 0` on the open set `U`. -/
def IsSolutionOn (n : ℕ) (H : MvPolynomial (Fin (n + 1)) ℂ) (U : Set ℂ) (f : ℂ → ℂ) :
    Prop :=
  IsOpen U ∧ DifferentiableOn ℂ f U ∧ ∀ x ∈ U, eval (jet n f x) H = 0

/-- The solutions of `H = 0` are closed under composition (wherever the composite is defined). -/
def ClosedUnderComp (n : ℕ) (H : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  ∀ (U V : Set ℂ) (f g : ℂ → ℂ), IsSolutionOn n H U f → IsSolutionOn n H V g →
    Set.MapsTo g V U → IsSolutionOn n H V (f ∘ g)

/-- The solution set of `H = 0` has complex dimension at least 4: on some open set, the values
of the solutions at four points fill a set with nonempty interior in `ℂ⁴`. -/
def HasDimAtLeastFour (n : ℕ) (H : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  ∃ (U : Set ℂ) (x : Fin 4 → ℂ), (∀ i, x i ∈ U) ∧
    (interior {v : Fin 4 → ℂ | ∃ f : ℂ → ℂ, IsSolutionOn n H U f ∧ ∀ i, f (x i) = v i}).Nonempty

/-- There is a polynomial ODE of order at least 4 whose solutions are closed under composition
and form a solution set of complex dimension at least 4. -/
theorem main : ∃ n : ℕ, 4 ≤ n ∧ ∃ H : MvPolynomial (Fin (n + 1)) ℂ,
    Fin.last n ∈ H.vars ∧ ClosedUnderComp n H ∧ HasDimAtLeastFour n H := by
  sorry

end OMA.S_mse_4968637
