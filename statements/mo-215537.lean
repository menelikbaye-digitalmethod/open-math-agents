import Mathlib

/-!
# Restriction of a semigroup to a form domain

Source: https://mathoverflow.net/questions/215537 (MathOverflow question 215537, CC BY-SA).

Let `H` be a Hilbert space and `A : D(A) → H` a semibounded (after shifting, nonnegative `A ≥ 0`)
self-adjoint operator generating the strongly continuous contraction semigroup `T(t) = e^{-tA}`
(`t ≥ 0`). The question asks:
1. Can `T(t)` be restricted to the form domain `Q(A) = D((A + I)^{1/2})` so that the restriction
   `T₁(t)` is again a strongly continuous semigroup?
2. How does the generator `A₁` of `T₁(t)` relate to `A`, and is `A₁` self-adjoint with respect to
   the form inner product `(x, y)₁ := ⟪x, A y⟫ + ⟪x, y⟫`?
3. What is the relationship between the form domain `Q(A)` and the fractional Favard space
   `F_{1/2} := {x ∈ H : sup_{t ∈ (0, 1]} t^{-1/2} ‖T(t) x - x‖ < ∞}`?

Formalization via the Spectral Theorem model:
By the spectral theorem, every nonnegative self-adjoint operator on a Hilbert space is unitarily
equivalent to multiplication by a nonnegative measurable function `a : Ω → ℝ` (`∀ ω, 0 ≤ a ω`)
on `H = L²(Ω, μ)` for a measure space `(Ω, μ)`. Working over an arbitrary measure space `(Ω, μ)`
covers both continuous and discrete spectra simultaneously, and taking `(ℕ, Measure.count)` yields
concrete `ℓ²(ℕ)` counterexamples.

We define on `MeasureTheory.Lp ℝ 2 μ`:
- `mulLp μ φ x`: multiplication by `φ : Ω → ℝ` (defined via `MemLp.toLp` when in `L²`, else `0`),
- `semigroup μ a t`: `T(t) x = e^{-t a} x`,
- `domA μ a`, `opA μ a`: operator domain `D(A)` and operator `A x = a x`,
- `formDom μ a`, `formUnitary μ a`: form domain `Q(A) = D((I + A)^{1/2})` and the canonical unitary
  `U x = √(1 + a) x`,
- `formInner μ a x y := ∫ ω, (1 + a ω) * x ω * y ω ∂μ` and `formNorm μ a x := √(formInner μ a x x)`,
- `domA1 μ a := {x | x ∈ domA μ a ∧ opA μ a x ∈ formDom μ a}` (the restricted domain `D(A^{3/2})`),
- `favardHalf μ a`: the fractional Favard space `F_{1/2}`,
- `counterA n := 2 ^ n` on `(ℕ, Measure.count)`.

`theorem main` establishes all five parts of the complete answer:
1. `(Q(A), (·, ·)₁)` is a complete Hilbert space unitarily isomorphic to `H` via `U = (I + A)^{1/2}`,
   with `(x, y)₁ = ⟪x, A y⟫ + ⟪x, y⟫` for `x ∈ Q(A)`, `y ∈ D(A)`; `T(t)` leaves `Q(A)` invariant,
   intertwines with `U`, and restricts to a strongly continuous contraction semigroup `T₁(t)` on
   `(Q(A), ‖·‖₁)`.
2. The generator of `T₁(t)` in `(Q(A), ‖·‖₁)` is precisely `A₁ = A|_{D(A₁)}` with domain
   `D(A₁) = {x ∈ D(A) : A x ∈ Q(A)} = {x ∈ Q(A) : U x ∈ D(A)} = D((I + A)^{3/2})`. Moreover `A₁`
   is nonnegative, symmetric, maximally self-adjoint with respect to `(·, ·)₁`, and
   `A₁ + I : D(A₁) → Q(A)` is bijective.
3. Exact inclusion `Q(A) ⊆ F_{1/2}` with the sharp bound
   `‖T(t) x - x‖² ≤ t ∫ a(ω) x(ω)² dμ` and `‖T(t) x - x‖ ≤ √t ‖x‖₁` for all `x ∈ Q(A)` and `t > 0`.
4. Strict inclusion `Q(A) ⊊ F_{1/2}` in infinite dimensions: on `ℓ²(ℕ)` with `a(n) = 2^n`, there
   exists `x ∈ F_{1/2} \ Q(A)` satisfying `‖T(t) x - x‖ ≤ 2 √t` for all `t > 0`.
5. Bounded-operator collapse: when `a` is bounded above, `Q(A) = F_{1/2} = H`.
-/

namespace OMA.S_mo_215537

universe u

/-- Pointwise multiplication operator `x ↦ φ · x` on `L²(Ω, μ)`, returning `0` outside its
maximal `L²` domain. -/
noncomputable def mulLp {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (φ : Ω → ℝ) (x : MeasureTheory.Lp ℝ 2 μ) : MeasureTheory.Lp ℝ 2 μ := by
  classical
  exact if h : MeasureTheory.MemLp (fun ω => φ ω * x ω) 2 μ then
    h.toLp (fun ω => φ ω * x ω)
  else 0

/-- The contraction semigroup `T(t) = e^{-t A}` acting on `L²(Ω, μ)`. -/
noncomputable def semigroup {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : Ω → ℝ) (t : ℝ) (x : MeasureTheory.Lp ℝ 2 μ) : MeasureTheory.Lp ℝ 2 μ :=
  mulLp μ (fun ω => Real.exp (-t * a ω)) x

/-- The operator domain `D(A) = {x ∈ L²(μ) : a · x ∈ L²(μ)}`. -/
def domA {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : Ω → ℝ) : Set (MeasureTheory.Lp ℝ 2 μ) :=
  {x | MeasureTheory.MemLp (fun ω => a ω * x ω) 2 μ}

/-- The self-adjoint multiplication operator `A x = a · x` on `L²(Ω, μ)`. -/
noncomputable def opA {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : Ω → ℝ) (x : MeasureTheory.Lp ℝ 2 μ) : MeasureTheory.Lp ℝ 2 μ :=
  mulLp μ a x

/-- The form domain `Q(A) = D((I + A)^{1/2}) = {x ∈ L²(μ) : √(1 + a) · x ∈ L²(μ)}`. -/
def formDom {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : Ω → ℝ) : Set (MeasureTheory.Lp ℝ 2 μ) :=
  {x | MeasureTheory.MemLp (fun ω => Real.sqrt (1 + a ω) * x ω) 2 μ}

/-- The canonical unitary isomorphism `U = (I + A)^{1/2} : Q(A) → L²(Ω, μ)`. -/
noncomputable def formUnitary {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : Ω → ℝ) (x : MeasureTheory.Lp ℝ 2 μ) : MeasureTheory.Lp ℝ 2 μ :=
  mulLp μ (fun ω => Real.sqrt (1 + a ω)) x

/-- The form inner product `(x, y)₁ = ∫ (1 + a(ω)) x(ω) y(ω) dμ`, which equals
`⟪x, A y⟫ + ⟪x, y⟫` for `x ∈ Q(A)` and `y ∈ D(A)`. -/
noncomputable def formInner {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : Ω → ℝ) (x y : MeasureTheory.Lp ℝ 2 μ) : ℝ :=
  ∫ ω, (1 + a ω) * x ω * y ω ∂μ

/-- The form norm `‖x‖₁ = √((x, x)₁)`. -/
noncomputable def formNorm {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : Ω → ℝ) (x : MeasureTheory.Lp ℝ 2 μ) : ℝ :=
  Real.sqrt (formInner μ a x x)

/-- The domain `D(A₁) = {x ∈ D(A) : A x ∈ Q(A)}` of the generator restricted to `Q(A)`. -/
def domA1 {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : Ω → ℝ) : Set (MeasureTheory.Lp ℝ 2 μ) :=
  {x | x ∈ domA μ a ∧ opA μ a x ∈ formDom μ a}

/-- The fractional Favard space
`F_{1/2} = {x ∈ H : sup_{t ∈ (0, 1]} t^{-1/2} ‖T(t) x - x‖ < ∞}`. -/
def favardHalf {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : Ω → ℝ) : Set (MeasureTheory.Lp ℝ 2 μ) :=
  {x | ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖semigroup μ a t x - x‖ ≤ C * Real.sqrt t}

/-- The dyadic spectral multiplier `a(n) = 2^n` on `(ℕ, Measure.count)` separating
`Q(A)` from `F_{1/2}`. -/
def counterA (n : ℕ) : ℝ := (2 : ℝ) ^ n

theorem main :
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (a : Ω → ℝ),
      Measurable a → (∀ ω, 0 ≤ a ω) →
      -- Part 1: Unitary isomorphism (Q(A), (·,·)₁) ≅ H and strongly continuous contraction
      -- semigroup restriction T₁(t)
      ((0 ∈ formDom μ a ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ formDom μ a, x + y ∈ formDom μ a) ∧
        (∀ (c : ℝ), ∀ x ∈ formDom μ a, c • x ∈ formDom μ a) ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ formDom μ a,
          formUnitary μ a (x + y) = formUnitary μ a x + formUnitary μ a y) ∧
        (∀ (c : ℝ), ∀ x ∈ formDom μ a,
          formUnitary μ a (c • x) = c • formUnitary μ a x) ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ formDom μ a,
          formInner μ a x y = inner ℝ (formUnitary μ a x) (formUnitary μ a y)) ∧
        (∀ x ∈ formDom μ a, formNorm μ a x = ‖formUnitary μ a x‖) ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ domA μ a,
          formInner μ a x y = inner ℝ x (opA μ a y) + inner ℝ x y) ∧
        Set.BijOn (formUnitary μ a) (formDom μ a) Set.univ ∧
        (∀ u : ℕ → MeasureTheory.Lp ℝ 2 μ, (∀ n, u n ∈ formDom μ a) →
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, formNorm μ a (u m - u n) < ε) →
          ∃ x ∈ formDom μ a,
            Filter.Tendsto (fun n => formNorm μ a (u n - x)) Filter.atTop (nhds 0))) ∧
      ((∀ t : ℝ, 0 ≤ t → ∀ x ∈ formDom μ a,
          semigroup μ a t x ∈ formDom μ a ∧
          formUnitary μ a (semigroup μ a t x) = semigroup μ a t (formUnitary μ a x)) ∧
        (∀ x, semigroup μ a 0 x = x) ∧
        (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → ∀ x,
          semigroup μ a (s + t) x = semigroup μ a s (semigroup μ a t x)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x y,
          semigroup μ a t (x + y) = semigroup μ a t x + semigroup μ a t y) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ (c : ℝ) x,
          semigroup μ a t (c • x) = c • semigroup μ a t x) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x, ‖semigroup μ a t x‖ ≤ ‖x‖) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ formDom μ a,
          formNorm μ a (semigroup μ a t x) ≤ formNorm μ a x) ∧
        (∀ x, Filter.Tendsto (fun t => ‖semigroup μ a t x - x‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (∀ x ∈ formDom μ a, Filter.Tendsto (fun t => formNorm μ a (semigroup μ a t x - x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)))) ∧
      -- Part 2: Exact characterization of the restricted generator A₁ and self-adjointness
      ((∀ x, x ∈ domA1 μ a ↔ x ∈ formDom μ a ∧ formUnitary μ a x ∈ domA μ a) ∧
        (∀ x, x ∈ domA1 μ a ↔
          MeasureTheory.MemLp (fun ω => (1 + a ω) * Real.sqrt (1 + a ω) * x ω) 2 μ) ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ formDom μ a,
          Filter.Tendsto
            (fun t => formNorm μ a (t⁻¹ • (x - semigroup μ a t x) - y))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
          x ∈ domA1 μ a ∧ opA μ a x = y) ∧
        (∀ x ∈ domA1 μ a, ∀ y ∈ domA1 μ a,
          formInner μ a (opA μ a x) y = formInner μ a x (opA μ a y)) ∧
        (∀ x ∈ domA1 μ a, 0 ≤ formInner μ a (opA μ a x) x) ∧
        (∀ y ∈ formDom μ a, ∀ z ∈ formDom μ a,
          (∀ x ∈ domA1 μ a, formInner μ a (opA μ a x) y = formInner μ a x z) ↔
          (y ∈ domA1 μ a ∧ opA μ a y = z)) ∧
        Set.BijOn (fun x => opA μ a x + x) (domA1 μ a) (formDom μ a)) ∧
      -- Part 3: Exact inclusion Q(A) ⊆ F_{1/2} with sharp explicit constant
      ((∀ x ∈ formDom μ a, ∀ t : ℝ, 0 < t →
          ‖semigroup μ a t x - x‖ ^ 2 ≤ t * ∫ ω, a ω * (x ω) ^ 2 ∂μ ∧
          ‖semigroup μ a t x - x‖ ≤ Real.sqrt t * formNorm μ a x) ∧
        formDom μ a ⊆ favardHalf μ a) ∧
      -- Part 5: Bounded-operator collapse
      ((∃ M : ℝ, ∀ ω, a ω ≤ M) →
        formDom μ a = Set.univ ∧ favardHalf μ a = Set.univ)) ∧
    -- Part 4: Strict inclusion Q(A) ⊊ F_{1/2} on ℓ²(ℕ)
    (formDom MeasureTheory.Measure.count counterA ⊂
        favardHalf MeasureTheory.Measure.count counterA ∧
      ∃ x : MeasureTheory.Lp ℝ 2 MeasureTheory.Measure.count,
        x ∉ formDom MeasureTheory.Measure.count counterA ∧
        x ∈ favardHalf MeasureTheory.Measure.count counterA ∧
        ∀ t : ℝ, 0 < t →
          ‖semigroup MeasureTheory.Measure.count counterA t x - x‖ ≤ 2 * Real.sqrt t) := by
  sorry

end OMA.S_mo_215537
