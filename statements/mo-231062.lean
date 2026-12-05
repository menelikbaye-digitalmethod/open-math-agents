import Mathlib

/-!
# Least width of planar unimodal curves with unit diameter

Source: https://mathoverflow.net/questions/231062
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

For a closed convex curve `C` and a point `O` on `C`, consider the radius function of `C` in polar
coordinates centred at `O`, that is, the distance from `O` to the point of `C` as it travels once
around `C` starting from `O`. Call `C` unimodal when, for every `O` on `C`, this function increases
to a maximum and then decreases. The source shows that an ellipse with axes `a ≤ b` is unimodal
exactly when `a / b ≥ 1/√2`, and asks: is `1/√2` the smallest ratio of smallest width to largest
width that a unimodal curve can have, and if not, what is the lower bound? If `1/√2` were the
smallest ratio, every unimodal curve would have width ratio at least `1/√2`. `main` states this
bound, which is implied by the affirmative answer, so a counterexample to `main` refutes it. The
second ask (the exact bound) is not part of `main`.

Conventions.
* A closed convex curve is the boundary `frontier K` of a convex body `K` in the plane (compact,
  convex, nonempty interior), given by a parametrization: `γ : ℝ → ℝ²` continuous and `T`-periodic,
  injective on `[0, T)`, with `γ '' [0, T) = frontier K`. The source does not call the curves convex, but its
  curves (circles, ellipses) are convex. Restricting `main` to convex curves only weakens it, so a
  convex counterexample also refutes the bound for a wider class of curves.
* Travelling once around from `O = γ t₀` gives the function `s ↦ dist (γ t₀) (γ (t₀ + s))` on
  `[0, T]`. This travelling distance is taken as the definition. Away from straight pieces of the
  boundary through `O`, the polar angle seen from `O` moves monotonically along the curve, and it is
  the polar radius function up to a monotone change of variable. Unimodal means it is monotone on
  `[0, m]` and antitone on `[m, T]` for some `m`. The curve is unimodal when this holds
  for every `t₀`, for some parametrization. Unimodality does not depend on the parametrization.
* The width of `K` in a unit direction `u` is `sup ⟪x, u⟫ - inf ⟪x, u⟫` over `x ∈ K`. The smallest
  width is the infimum over unit `u`, and the largest width (the diameter) is the supremum. The
  ratio is unchanged by scaling, so the normalization to unit diameter in the title is not needed.
-/

namespace OMA.S_mo_231062

open scoped RealInnerProductSpace

/-- `γ` parametrizes the boundary of `K` once per period `T`. -/
def IsBoundaryParam (K : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) : Prop :=
  0 < T ∧ Continuous γ ∧ Function.Periodic γ T ∧ Set.InjOn γ (Set.Ico 0 T) ∧
    γ '' Set.Ico 0 T = frontier K

/-- `f` increases to a maximum and then decreases on `[a, b]`. -/
def UnimodalOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ m ∈ Set.Icc a b, MonotoneOn f (Set.Icc a m) ∧ AntitoneOn f (Set.Icc m b)

/-- The boundary of `K` is a unimodal curve. -/
def IsUnimodalCurve (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ γ T, IsBoundaryParam K γ T ∧ ∀ t₀, UnimodalOn (fun s => dist (γ t₀) (γ (t₀ + s))) 0 T

/-- The width of `K` in the direction `u`. -/
noncomputable def width (K : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun x => ⟪x, u⟫) '' K) - sInf ((fun x => ⟪x, u⟫) '' K)

/-- The smallest width. -/
noncomputable def minWidth (K : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, width K u

/-- The largest width (the diameter). -/
noncomputable def maxWidth (K : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, width K u

/-- Every unimodal curve has ratio of smallest to largest width at least `1/√2`. -/
theorem main :
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      IsUnimodalCurve K → maxWidth K / Real.sqrt 2 ≤ minWidth K := by
  sorry

end OMA.S_mo_231062
