import Mathlib

/-!
# Differential equations of a line tangent to confocal caustics (Jacobi–Darboux)

Source: https://mathoverflow.net/questions/35017
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Fix pairwise distinct reals `a₁, …, a_d` and the confocal family of quadrics `𝒬_λ : Q_λ(x) = 1`,
`Q_λ(x) = ∑ᵢ xᵢ² / (aᵢ − λ)`. The elliptic coordinates `λ₁, …, λ_d` of a point `x` are the `d` roots
`λ` of `Q_λ(x) = 1`. A billiard trajectory inside a domain bounded by such quadrics, with caustics
`𝒬_{α₁}, …, 𝒬_{α_{d−1}}`, consists of segments of lines tangent to all the caustics. Put
`P(z) = (a₁ − z)⋯(a_d − z)(α₁ − z)⋯(α_{d−1} − z)`. The source asks why the system

  `∑ₛ λₛʲ dλₛ / √P(λₛ) = 0` for `j = 0, 1, …, d − 2`,

with `√P(λₛ)` taken with the same sign in all the expressions, is a system of differential equations of
a line tangent to all the caustics, and why moreover `∑ₛ λₛ^(d−1) dλₛ / √P(λₛ) = 2 dl`, where `dl` is the
element of length of the line. `main` states both directions of this characterization: the moving point
of every line touching all the caustics satisfies all `d` equations (`JacobiForward`), and every curve
whose elliptic coordinates satisfy the `d − 1` equations runs along one line touching all the caustics
(`JacobiConverse`).

Touching. A line touches the quadric `Q_c = 1` if it is tangent to it at a point (`TangentTo`) or at a
point at infinity: its direction `v` is asymptotic (`Q_c(v) = 0`) and it lies in the polar plane
(`∑ᵢ x₀ᵢ vᵢ / (aᵢ − c) = 0`). The second kind is needed for the converse: in the plane, the two
asymptotes of a hyperbola caustic satisfy the system without touching the hyperbola at a finite point.

`JacobiForward`. Let `ℓ(t) = x₀ + t v` with `v ≠ 0` touch each quadric `Q_{α_k} = 1`. Let
`λ₁(t), …, λ_d(t)` be its elliptic coordinates near a time `t₀`: real functions with
`Q_{λₛ(t)}(ℓ(t)) = 1` for every `t` near `t₀`, pairwise distinct at `t₀` and different from every `aᵢ`
there. Any `d` distinct such roots are all the roots, so these are the elliptic coordinates of `ℓ(t₀)` up
to their order, and the system is symmetric in the order. Suppose every `λₛ` is differentiable at `t₀`
and `P(λₛ(t₀)) ≠ 0` for every `s`. Then there are signs `εₛ ∈ {1, −1}` (the branch of `√P(λₛ)`, the same
in all the equations) such that, with `dλₛ = λₛ'(t₀) dt` and `dl = ‖v‖ dt`, the equations
`∑ₛ λₛʲ λₛ' / (εₛ √P(λₛ)) = 0` (`j ≤ d − 2`) and `∑ₛ λₛ^(d−1) λₛ' / (εₛ √P(λₛ)) = 2 ‖v‖` hold at `t₀`.

`JacobiConverse`. Let `x(t)` be a `C²` curve on an open interval, with nonzero velocity, whose elliptic
coordinates `λₛ(t)` (as above, at every time of the interval: distinct roots, different from the `aᵢ`,
differentiable, with `P(λₛ(t)) > 0` so that the square roots are real and nonzero) satisfy at every time,
for some signs `εₛ = ±1`, the `d − 1` equations `∑ₛ λₛʲ λₛ' / (εₛ √P(λₛ)) = 0` (`j ≤ d − 2`). Then the
whole curve lies on one line `p + ℝ v` (`v ≠ 0`) that touches every caustic. (The length equation is not
assumed here; along such a curve it holds up to the sign of the parametrization.)

What is left out. The reflection law at the boundary of the domain, and the domain itself: the
equations concern the segments between reflections. Times at which some `P(λₛ) = 0`, where
`dλₛ / √P(λₛ)` has the form `0 / 0`, are excluded, as are times at which two coordinates coincide or a
coordinate equals some `aᵢ`.

Conventions.
* `d ≥ 2`. Points and vectors are `Fin d → ℝ`, `‖v‖ = √(∑ᵢ vᵢ²)`, and `√` is `Real.sqrt`.
* The `aᵢ` are pairwise distinct; the caustic parameters `α_k` are pairwise distinct and different from
  every `aᵢ`.
* The source writes the second product in `P` up to `α_d`. There are `d − 1` caustics, so we read it as
  ending at `α_{d−1}`, as in the paper the source quotes (Dragović and Radnović, "Geometry of
  integrable billiards and pencils of quadrics", J. Math. Pures Appl. 2006, Lemma 6 and Section 4.1),
  which also says that for each fixed `s` the square root `√P(λₛ)` is taken with the same sign in all
  the expressions. With an extra factor `α_d − z` the equations fail in general.
* The line is tangent to the quadric `Q_c(x) = 1` when some point `ℓ(τ)` lies on the quadric and `v` is
  tangent to it there: `∑ᵢ ℓᵢ(τ) vᵢ / (aᵢ − c) = 0`, i.e. `v` is orthogonal to the gradient of `Q_c`.
* `λₛ'(t)` is `deriv (lam s) t` and `x'(t)` is `deriv x t`.
-/

namespace OMA.S_mo_35017

/-- `Q_λ(x) = ∑ᵢ xᵢ² / (aᵢ − λ)`. -/
noncomputable def Q {d : ℕ} (a : Fin d → ℝ) (lam : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, x i ^ 2 / (a i - lam)

/-- The polar form `∑ᵢ xᵢ yᵢ / (aᵢ − λ)`; the gradient of `Q_λ` at `x` dotted with `y` is twice it. -/
noncomputable def B {d : ℕ} (a : Fin d → ℝ) (lam : ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑ i, x i * y i / (a i - lam)

/-- `P(z) = (a₁ − z)⋯(a_d − z)(α₁ − z)⋯(α_{d−1} − z)`. -/
noncomputable def P {d : ℕ} (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ) (z : ℝ) : ℝ :=
  (∏ i, (a i - z)) * ∏ k, (α k - z)

/-- The line `t ↦ x₀ + t v` is tangent to the quadric `Q_c(x) = 1` at a point. -/
def TangentTo {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (x₀ v : Fin d → ℝ) : Prop :=
  ∃ τ : ℝ, Q a c (x₀ + τ • v) = 1 ∧ B a c (x₀ + τ • v) v = 0

/-- The line `t ↦ x₀ + t v` touches the quadric `Q_c(x) = 1`: tangent at a point, or at a point at
infinity (asymptotic direction, line in the polar plane). -/
def Touches {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (x₀ v : Fin d → ℝ) : Prop :=
  TangentTo a c x₀ v ∨ (Q a c v = 0 ∧ B a c x₀ v = 0)

/-- The Jacobi–Darboux system at time `t` for coordinates `lam`, signs `ε` and speed `speed`. -/
def JacobiSystem {d : ℕ} (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ) (lam : Fin d → ℝ → ℝ)
    (ε : Fin d → ℝ) (t speed : ℝ) : Prop :=
  (∀ j : ℕ, j + 2 ≤ d →
    ∑ s, lam s t ^ j * deriv (lam s) t / (ε s * Real.sqrt (P a α (lam s t))) = 0) ∧
  ∑ s, lam s t ^ (d - 1) * deriv (lam s) t / (ε s * Real.sqrt (P a α (lam s t))) = 2 * speed

/-- Lines touching the caustics satisfy the system. -/
def JacobiForward : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ),
    Function.Injective a → Function.Injective α → (∀ k i, α k ≠ a i) →
    ∀ (x₀ v : Fin d → ℝ), v ≠ 0 → (∀ k, Touches a (α k) x₀ v) →
    ∀ (lam : Fin d → ℝ → ℝ) (t₀ : ℝ),
      (∀ᶠ t in nhds t₀, ∀ s, Q a (lam s t) (x₀ + t • v) = 1) →
      Function.Injective (fun s => lam s t₀) → (∀ s i, lam s t₀ ≠ a i) →
      (∀ s, DifferentiableAt ℝ (lam s) t₀) → (∀ s, P a α (lam s t₀) ≠ 0) →
      ∃ ε : Fin d → ℝ, (∀ s, ε s = 1 ∨ ε s = -1) ∧
        JacobiSystem a α lam ε t₀ (Real.sqrt (∑ i, v i ^ 2))

/-- Curves whose elliptic coordinates satisfy the system run along one line touching the caustics. -/
def JacobiConverse : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ),
    Function.Injective a → Function.Injective α → (∀ k i, α k ≠ a i) →
    ∀ (x : ℝ → Fin d → ℝ) (lam : Fin d → ℝ → ℝ) (t₁ t₂ : ℝ), t₁ < t₂ →
      ContDiffOn ℝ 2 x (Set.Ioo t₁ t₂) → (∀ t ∈ Set.Ioo t₁ t₂, deriv x t ≠ 0) →
      (∀ t ∈ Set.Ioo t₁ t₂, ∀ s, Q a (lam s t) (x t) = 1) →
      (∀ t ∈ Set.Ioo t₁ t₂, Function.Injective (fun s => lam s t)) →
      (∀ t ∈ Set.Ioo t₁ t₂, ∀ s i, lam s t ≠ a i) →
      (∀ t ∈ Set.Ioo t₁ t₂, ∀ s, DifferentiableAt ℝ (lam s) t) →
      (∀ t ∈ Set.Ioo t₁ t₂, ∀ s, 0 < P a α (lam s t)) →
      (∀ t ∈ Set.Ioo t₁ t₂, ∃ ε : Fin d → ℝ, (∀ s, ε s = 1 ∨ ε s = -1) ∧
        ∀ j : ℕ, j + 2 ≤ d →
          ∑ s, lam s t ^ j * deriv (lam s) t / (ε s * Real.sqrt (P a α (lam s t))) = 0) →
      ∃ p v : Fin d → ℝ, v ≠ 0 ∧ (∀ t ∈ Set.Ioo t₁ t₂, ∃ τ : ℝ, x t = p + τ • v) ∧
        ∀ k, Touches a (α k) p v

theorem main : JacobiForward ∧ JacobiConverse := by
  sorry

end OMA.S_mo_35017
