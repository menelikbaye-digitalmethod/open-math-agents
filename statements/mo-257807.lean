import Mathlib

/-!
# Norm in a product vector space induced by a norm in R^d

Source: https://mathoverflow.net/questions/257807
Credit: @Andyi955

Let `N` be a norm on `ℝ^d` and let `(V_i, ‖·‖_i)` (`i : Fin d`) be `d` nontrivial normed
vector spaces. Consider the function `f(v) = N(‖v_0‖_0, ..., ‖v_{d-1}‖_{d-1})` on the
cartesian product vector space `∏_i V_i`.

It is known that if `N` is coordinatewise increasing (nondecreasing) on the nonnegative
orthant `[0, ∞)^d`, i.e., `N x ≤ N y` whenever `0 ≤ x i ≤ y i` for all `i`, then `f` is a
norm on `∏_i V_i`. MathOverflow #257807 asks whether this monotonicity condition is also
necessary.

## Encoding

* A norm on a real vector space `E` is encoded by `IsRealNorm N`: nonnegativity,
  definiteness (`N x = 0 ↔ x = 0`), absolute homogeneity (`N (c • x) = |c| * N x`), and the
  triangle inequality (`N (x + y) ≤ N x + N y`). Using this predicate on `Fin d → ℝ` avoids
  fixing the default `ℓ_∞` norm instance on `Fin d → ℝ`.
* `CoordinateIncreasing N` states that `N x ≤ N y` for all `x, y : Fin d → ℝ` with
  `0 ≤ x i ≤ y i` for every `i : Fin d` (which is equivalent to being nondecreasing in each
  individual coordinate on `[0, ∞)^d`).
* Each factor `V i` is assumed `Nontrivial`: if some `V k` is the zero space `{0}`, then
  the `k`-th coordinate of `inducedNorm N V` is identically `0`, so `inducedNorm N V` can
  be a norm even when `N` fails to be increasing in coordinate `k` (for example,
  `N (x, y) = |x - y| + |y| / 2` on `ℝ^2` with `V 0 = ℝ` and `V 1 = {0}`).
* Complex normed spaces are covered as a special case: restricting scalars from `ℂ` to `ℝ`
  preserves the norm and additive structure, and complex homogeneity of `inducedNorm N V`
  follows automatically from `‖c • v i‖ = ‖c‖ * ‖v i‖` and real homogeneity of `N`.
-/

namespace OMA.S_mo_257807

/-- Predicate expressing that `N : E → ℝ` is a norm on a real vector space `E`. -/
structure IsRealNorm {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ N x
  eq_zero_iff : ∀ x, N x = 0 ↔ x = 0
  smul : ∀ (c : ℝ) (x : E), N (c • x) = |c| * N x
  triangle : ∀ x y, N (x + y) ≤ N x + N y

/-- `N : (Fin d → ℝ) → ℝ` is increasing (nondecreasing) in each coordinate on the
nonnegative orthant `[0, ∞)^d`. -/
def CoordinateIncreasing {d : ℕ} (N : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin d → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ y i) → N x ≤ N y

/-- The function `v ↦ N (‖v 0‖, ..., ‖v (d - 1)‖)` induced on the product vector space
`(i : Fin d) → V i` by `N : (Fin d → ℝ) → ℝ`. -/
def inducedNorm {d : ℕ} (N : (Fin d → ℝ) → ℝ) (V : Fin d → Type)
    [∀ i, Norm (V i)] (v : (i : Fin d) → V i) : ℝ :=
  N (fun i => ‖v i‖)

/-- **MathOverflow #257807**: For any norm `N` on `ℝ^d` and any `d` nontrivial real normed
vector spaces `(V_i, ‖·‖_i)`, the induced function `v ↦ N (‖v_0‖_0, ..., ‖v_{d-1}‖_{d-1})`
is a norm on `∏_i V_i` if and only if `N` is coordinatewise increasing on `[0, ∞)^d`. -/
theorem main :
    ∀ (d : ℕ) (N : (Fin d → ℝ) → ℝ),
      IsRealNorm N →
      ∀ (V : Fin d → Type) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
        [∀ i, Nontrivial (V i)],
        IsRealNorm (inducedNorm N V) ↔ CoordinateIncreasing N := by
  sorry

end OMA.S_mo_257807
