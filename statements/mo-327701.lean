import Mathlib

/-!
# MathOverflow 327701: If $X^n$ is a sequence of càdlàg processes whose FDDs converge to a continuous process $X$, does $X^n$ converge to $X$ in the Skorohod topology?

Source: https://mathoverflow.net/questions/327701
Credit: @YevhenDiachenko0

`E` is a complete locally compact separable metric space, `X^n` are `E`-valued càdlàg processes and
`X` an `E`-valued continuous process on a probability space, and for all `k` and all
`0 = t_0 < ... < t_k` the vectors `(X^n_{t_0}, ..., X^n_{t_k})` converge in distribution to
`(X_{t_0}, ..., X_{t_k})`.  Question: does `X^n → X` in distribution for the Skorokhod topology?

Conventions.  Time is `ℝ≥0`; a process is a map from `Ω` to the space `D` of càdlàg paths whose
coordinates `ω ↦ X_t(ω)` are measurable.  Convergence in distribution (of the vectors in
`E^{k+1}`, and of the paths in `D`) means convergence of the expectations of every bounded
continuous real function.  The Skorokhod topology on `D = D_E[0, ∞)` is the topology of the
standard metric of Ethier and Kurtz (Markov Processes, Chapter 3, (5.1)-(5.2)),
`d(x, y) = inf_λ max(γ(λ), ∫_0^∞ e^{-u} sup_t q(x(t ∧ u), y(λ(t) ∧ u)) du)`, `q = min(dist, 1)`,
`γ(λ) = sup_{s > t} |log((λ(s) - λ(t)) / (s - t))|`, the infimum over strictly increasing
surjections `λ` of `[0, ∞)`; it is written with extended nonnegative reals (lower Lebesgue
integral), and a set is open when it contains a `d`-ball around each of its points.
-/

namespace OMA.S_mo_327701

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- Càdlàg paths `[0, ∞) → E`: right continuous everywhere, with left limits at every `t > 0`. -/
def Cadlag {E : Type} [TopologicalSpace E] (x : ℝ≥0 → E) : Prop :=
  (∀ t, ContinuousWithinAt x (Ici t) t) ∧ ∀ t : ℝ≥0, 0 < t → ∃ a : E, Tendsto x (𝓝[<] t) (𝓝 a)

/-- `γ(λ) = sup_{s > t ≥ 0} |log ((λ(s) - λ(t)) / (s - t))|` for a time change `λ`. -/
noncomputable def gam (l : ℝ≥0 → ℝ≥0) : ℝ≥0∞ :=
  ⨆ (s : ℝ≥0) (t : ℝ≥0) (_ : t < s),
    ENNReal.ofReal |Real.log (((l s : ℝ) - (l t : ℝ)) / ((s : ℝ) - (t : ℝ)))|

/-- `d(x, y, λ, u) = sup_{t ≥ 0} q(x(t ∧ u), y(λ(t) ∧ u))` with `q = min(dist, 1)`. -/
noncomputable def dU {E : Type} [MetricSpace E] (x y : ℝ≥0 → E) (l : ℝ≥0 → ℝ≥0) (u : ℝ≥0) :
    ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal (min (dist (x (min t u)) (y (min (l t) u))) 1)

/-- The Skorokhod metric of Ethier and Kurtz on `D_E[0, ∞)`:
`d(x, y) = inf_λ max(γ(λ), ∫_0^∞ e^{-u} d(x, y, λ, u) du)`, the infimum over strictly increasing
maps `λ` of `[0, ∞)` onto itself. -/
noncomputable def skDist {E : Type} [MetricSpace E] (x y : ℝ≥0 → E) : ℝ≥0∞ :=
  ⨅ (l : ℝ≥0 → ℝ≥0) (_ : StrictMono l) (_ : Function.Surjective l),
    max (gam l) (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU x y l u.toNNReal)

/-- The Skorokhod topology on the space of càdlàg paths: the topology of the metric `skDist`
(a set is open when it contains a `skDist`-ball around each of its points). -/
def skorokhodTopology (E : Type) [MetricSpace E] :
    TopologicalSpace {x : ℝ≥0 → E // Cadlag x} where
  IsOpen U := ∀ x ∈ U, ∃ ε : ℝ≥0∞, 0 < ε ∧
    ∀ y : {x : ℝ≥0 → E // Cadlag x}, skDist x.1 y.1 < ε → y ∈ U
  isOpen_univ := fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩
  isOpen_inter := fun _ _ hU hV x hx =>
    let ⟨ε1, h1, H1⟩ := hU x hx.1
    let ⟨ε2, h2, H2⟩ := hV x hx.2
    ⟨min ε1 ε2, lt_min h1 h2, fun y hy =>
      ⟨H1 y (lt_of_lt_of_le hy (min_le_left _ _)), H2 y (lt_of_lt_of_le hy (min_le_right _ _))⟩⟩
  isOpen_sUnion := fun _ hS x hx =>
    let ⟨U, hU, hxU⟩ := hx
    let ⟨ε, h, H⟩ := hS U hU x hxU
    ⟨ε, h, fun y hy => ⟨U, hU, H y hy⟩⟩

theorem main : ∀ (Ω E : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MetricSpace E] [CompleteSpace E] [LocallyCompactSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (Xn : ℕ → Ω → {x : ℝ≥0 → E // Cadlag x}) (X : Ω → {x : ℝ≥0 → E // Cadlag x}),
    (∀ (n : ℕ) (t : ℝ≥0), Measurable fun ω => (Xn n ω).1 t) →
    (∀ t : ℝ≥0, Measurable fun ω => (X ω).1 t) →
    (∀ ω, Continuous (X ω).1) →
    (∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      ∀ φ : BoundedContinuousFunction (Fin (k + 1) → E) ℝ,
        Tendsto (fun n => ∫ ω, φ (fun i => (Xn n ω).1 (t i)) ∂P) atTop
          (𝓝 (∫ ω, φ (fun i => (X ω).1 (t i)) ∂P))) →
    ∀ F : {x : ℝ≥0 → E // Cadlag x} → ℝ, (∃ C : ℝ, ∀ y, |F y| ≤ C) →
      @Continuous _ _ (skorokhodTopology E) _ F →
      Tendsto (fun n => ∫ ω, F (Xn n ω) ∂P) atTop (𝓝 (∫ ω, F (X ω) ∂P)) := by
  sorry

end OMA.S_mo_327701
