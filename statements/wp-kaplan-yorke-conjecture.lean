import Mathlib

/-!
# Kaplan–Yorke conjecture

Source: https://en.wikipedia.org/wiki/Kaplan–Yorke_conjecture
Credit: @lejean2000

The source (Wikipedia, CC BY-SA 4.0) states: arrange the Lyapunov exponents of an attractor in
order from largest to smallest, `λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ`, and let `j` be the largest index for which
`∑_{i=1}^{j} λᵢ ≥ 0` and `∑_{i=1}^{j+1} λᵢ < 0`. Then the conjecture is that the dimension of the
attractor is
  `D = j + (∑_{i=1}^{j} λᵢ) / |λ_{j+1}|`.
It cites Kaplan–Yorke, *Chaotic behavior of multidimensional difference equations* (LNM 730,
1979) and Frederickson–Kaplan–Yorke–Yorke, *The Lyapunov dimension of strange attractors*
(J. Differential Equations 49, 1983).

## Reading of the source (the page leaves these points implicit; we take the standard reading)

* **Systems.** As in Kaplan–Yorke (1979), Frederickson–Kaplan–Yorke–Yorke (1983), and
  Ledrappier–Young (Ann. of Math. 122, 1985), the system is a `C²` discrete-time dynamical system
  `x ↦ F x` on `ℝⁿ` (here `E n`) that is invertible (a diffeomorphism onto its image) on an open
  neighborhood `U` of the attractor (for non-invertible folding maps, positive folding entropy
  strictly lowers the dimension on open sets of maps; Qian–Xie, Discrete Contin. Dyn. Syst. 21,
  2008). Both examples on the source page (the Hénon map with `b = 0.3` and the time-`t` flow of
  the Lorenz system) are diffeomorphisms.
* **Attractor and its exponents.** In Frederickson–Kaplan–Yorke–Yorke (1983) and
  Farmer–Ott–Yorke (Physica D 7, 1983) the attractor carries its *natural* (or *physical*)
  *measure* `μ`: a probability measure supported on a compact set `K ⊆ U` whose basin `basin F μ`
  (the points `x` whose forward-orbit empirical averages converge weakly to `μ`) has positive
  Lebesgue measure (`IsAttractorNaturalMeasure`; `F`-invariance of `μ` follows). Its Lyapunov
  exponents are the `μ`-a.e. limits `λᵢ = lim_{m→∞} (1/m) log σᵢ(D(Fᵐ)(x))`, where
  `σ₁ ≥ σ₂ ≥ ⋯ ≥ σₙ` are the singular values of the derivative (`LinearMap.singularValues`,
  already sorted in decreasing order and indexed from `0`, so `λ_{i+1}` is `lam i` below).
* **Dimension.** The dimension conjectured to equal `D` is the *information dimension* of the
  natural measure (Frederickson–Kaplan–Yorke–Yorke 1983; Farmer–Ott–Yorke 1983):
  `lim_{ε→0⁺} I(ε) / log(1/ε)`, where `I(ε) = -∑ μ(C) log μ(C)` over the cubes `C` of the grid of
  side `ε` (`HasInformationDimension`: the limit exists and equals `D`).
* **Index `j`.** Since the exponents `lam 0 ≥ lam 1 ≥ ⋯ ≥ lam (n - 1)` are sorted, at most one
  index `j` satisfies both `∑_{i < j} lam i ≥ 0` and `∑_{i < j + 1} lam i < 0`; quantifying over
  every `j` with `1 ≤ j < n` satisfying both inequalities is therefore equivalent to taking the
  largest index `j` as written in the source.
* **Typical systems.** Without a genericity hypothesis the formula fails on product systems
  (e.g. products of lower-dimensional attractors), and Kaplan–Yorke (1979) and
  Frederickson–Kaplan–Yorke–Yorke (1983) state the conjecture for *typical* systems. We formalize
  *typical* by *prevalence* on the Fréchet space `C²(ℝⁿ, ℝⁿ)` equipped with its standard `C²`
  compact-open topology (`C2Map n`), following Hunt–Sauer–Yorke (Bull. AMS 27, 1992; see also
  Gröger–Hunt, Nonlinearity 26, 2013, arXiv:1303.0030): there exists a compactly supported Borel
  probability measure `ν` on `C²(ℝⁿ, ℝⁿ)` such that for every `f ∈ C²(ℝⁿ, ℝⁿ)`, `ν`-almost every
  perturbation `f + h` satisfies the Kaplan–Yorke formula on each of its attractors.
-/

namespace OMA.S_wp_kaplan_yorke_conjecture

open MeasureTheory Filter Topology

/-- The phase space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The space `C²(ℝⁿ, ℝⁿ)` of twice continuously differentiable maps of `ℝⁿ`. -/
structure C2Map (n : ℕ) where
  toFun : E n → E n
  contDiff : ContDiff ℝ (2 : ℕ) toFun

/-- The standard `C²` compact-open (Fréchet) topology on `C²(ℝⁿ, ℝⁿ)`, induced by uniform
convergence on compact sets of `f`, `Df`, and `D²f`. -/
noncomputable instance instTopologicalSpaceC2Map (n : ℕ) : TopologicalSpace (C2Map n) :=
  TopologicalSpace.induced
    (fun (f : C2Map n) (k : Fin 3) =>
      (⟨fun x => iteratedFDeriv ℝ k.1 f.toFun x,
        (contDiff_nat_iff_continuous_differentiable.mp f.contDiff).1 k.1
          (Nat.le_of_lt_succ k.2)⟩ :
        C(E n, ContinuousMultilinearMap ℝ (fun _ : Fin k.1 => E n) (E n))))
    inferInstance

/-- The Borel σ-algebra on `C²(ℝⁿ, ℝⁿ)`. -/
noncomputable instance instMeasurableSpaceC2Map (n : ℕ) : MeasurableSpace (C2Map n) :=
  borel (C2Map n)

/-- Pointwise addition on `C²(ℝⁿ, ℝⁿ)`. -/
instance instAddC2Map (n : ℕ) : Add (C2Map n) where
  add f g := ⟨f.toFun + g.toFun, f.contDiff.add g.contDiff⟩

/-- The `i`-th singular value (indexed from `0`, in decreasing order) of the derivative of the
`m`-th iterate of `F` at `x`. -/
noncomputable def sv {n : ℕ} (F : E n → E n) (m : ℕ) (x : E n) (i : ℕ) : ℝ :=
  ((fderiv ℝ (F^[m]) x : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n).singularValues i

/-- `lam 0 ≥ lam 1 ≥ ⋯ ≥ lam (n - 1)` are the Lyapunov exponents of `F` with respect to `μ`: for
`μ`-almost every `x` and every `i < n`, the singular values `σᵢ(D(Fᵐ)(x))` are positive and
`(1 / m) log σᵢ(D(Fᵐ)(x)) → lam i`. -/
def HasLyapunovSpectrum {n : ℕ} (F : E n → E n) (μ : Measure (E n)) (lam : ℕ → ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∀ i < n, (∀ m : ℕ, 0 < sv F m x i) ∧
    Tendsto (fun m : ℕ => Real.log (sv F m x i) / m) atTop (𝓝 (lam i))

/-- The basin of `μ` under `F`: the set of initial points `x` whose forward-orbit empirical
averages converge weakly to `μ`. -/
def basin {n : ℕ} (F : E n → E n) (μ : Measure (E n)) : Set (E n) :=
  {x : E n | ∀ g : BoundedContinuousFunction (E n) ℝ,
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (F^[k] x)) atTop
      (𝓝 (∫ y, g y ∂μ))}

/-- `μ` is the natural (physical) measure of an attractor of `F`: a probability measure whose basin
has positive Lebesgue measure, supported on a compact set `K` admitting an open neighborhood `U` on
which `F` is injective with invertible derivative. -/
def IsAttractorNaturalMeasure {n : ℕ} (F : E n → E n) (μ : Measure (E n)) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < volume (basin F μ) ∧
    ∃ K U : Set (E n), IsCompact K ∧ μ Kᶜ = 0 ∧ IsOpen U ∧ K ⊆ U ∧
      Set.InjOn F U ∧ ∀ x ∈ U, (fderiv ℝ F x).IsInvertible

/-- The information (Shannon entropy) of `μ` at scale `ε`: `-∑ μ(C) log μ(C)` over the cubes
`C = {x | ∀ i, ⌊xᵢ / ε⌋ = kᵢ}` (`k ∈ ℤⁿ`) of the grid of side `ε`. -/
noncomputable def gridEntropy {n : ℕ} (μ : Measure (E n)) (ε : ℝ) : ℝ :=
  ∑' k : Fin n → ℤ, Real.negMulLog (μ.real {x : E n | ∀ i, ⌊x i / ε⌋ = k i})

/-- `μ` has information dimension `d`: `gridEntropy μ ε / log (1 / ε) → d` as `ε → 0⁺`. -/
def HasInformationDimension {n : ℕ} (μ : Measure (E n)) (d : ℝ) : Prop :=
  Tendsto (fun ε : ℝ => gridEntropy μ ε / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 d)

/-- The Kaplan–Yorke formula holds for every attractor (with its natural measure) of `F`: if the
sorted Lyapunov exponents are `λ₁ ≥ ⋯ ≥ λₙ` (`λ_{i+1} = lam i`) and `1 ≤ j < n` satisfies
`λ₁ + ⋯ + λⱼ ≥ 0` and `λ₁ + ⋯ + λ_{j+1} < 0`, then the information dimension of the natural
measure is `j + (λ₁ + ⋯ + λⱼ) / |λ_{j+1}|`. -/
def KaplanYorkeFormulaHolds {n : ℕ} (F : C2Map n) : Prop :=
  ∀ μ : Measure (E n), IsAttractorNaturalMeasure F.toFun μ →
    ∀ lam : ℕ → ℝ, HasLyapunovSpectrum F.toFun μ lam →
      ∀ j : ℕ, 1 ≤ j → j < n →
        0 ≤ ∑ i ∈ Finset.range j, lam i → ∑ i ∈ Finset.range (j + 1), lam i < 0 →
          HasInformationDimension μ (j + (∑ i ∈ Finset.range j, lam i) / |lam j|)

/-- A property `P` on `C²(ℝⁿ, ℝⁿ)` is *prevalent* (Hunt–Sauer–Yorke): there exists a compactly
supported Borel probability measure `ν` on `C²(ℝⁿ, ℝⁿ)` such that for every `f ∈ C²(ℝⁿ, ℝⁿ)`,
`f + h` satisfies `P` for `ν`-almost every `h`. -/
def IsPrevalent {n : ℕ} (P : C2Map n → Prop) : Prop :=
  ∃ ν : Measure (C2Map n),
    IsProbabilityMeasure ν ∧ (∃ K : Set (C2Map n), IsCompact K ∧ ν Kᶜ = 0) ∧
      ∀ f : C2Map n, ∀ᵐ h ∂ν, P (f + h)

/-- **Kaplan–Yorke conjecture.** For a typical (prevalent) `C²` map of `ℝⁿ`, the dimension
(information dimension of the natural measure) of each of its attractors is given by the
Kaplan–Yorke formula `D = j + (λ₁ + ⋯ + λⱼ) / |λ_{j+1}|` in its Lyapunov exponents. -/
theorem main : ∀ n : ℕ, IsPrevalent (KaplanYorkeFormulaHolds (n := n)) := by
  sorry

end OMA.S_wp_kaplan_yorke_conjecture
