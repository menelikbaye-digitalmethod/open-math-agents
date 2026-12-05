import Mathlib

/-!
# Relate the solid angle and surface measure of a surface

Source: https://mathoverflow.net/questions/350565
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `M ⊆ ℝ³` be a 2-dimensional embedded `C¹` submanifold with a global chart: an open set
`U ⊆ ℝ²` and a `C¹` map `ψ` (the source's `φ⁻¹`) that is an immersion and a topological
embedding of `U` onto `M`. The surface measure of `M` is `σ_M = √g λ²|_U ∘ φ⁻¹`, where
`g = det(JᵀJ)` for the Jacobian `J` of `ψ`, and `ν_M` is the unit normal of `M`. Let
`π(x) = x / |x|` be the projection of `ℝ³ \ {0}` onto the unit sphere `S²`, with the surface
measure `σ_{S²}`. The source asks whether, for a Borel set `B ⊆ M` with `0 ∉ B`, the solid
angle `σ_{S²}(π(B))` can be written as an integral against `σ_M`, and asks for a rigorous
statement of the radiometric relation `dω = |cos θ| dA / r²` (formula (2)) quoted from the
rendering literature. Its guess is formula (4),
`σ_{S²}(π(B)) = ∫_B |⟨ν_M(y), π(y)⟩| / |y|² dσ_M(y)` (which would include `π(B) ∈ 𝓑(S²)`).
In its EDIT and in the comments it asks whether a visibility function is missing, since one
point of the surface can hide another one on the same ray; the answer's comments say the
formula holds on parts of `M` where `π` is one-to-one, and that otherwise the image measure
is a sum over the preimages.

`main` states, for every Borel set `B ⊆ M` with `0 ∉ B`:
1. the relation for all such `B`, with each direction counted as often as `B` meets its ray:
   `∫_{S²} N_B(ω) dσ_{S²}(ω) = ∫_B |⟨ν_M(y), π(y)⟩| / |y|² dσ_M(y)`, where
   `N_B(ω) = #(B ∩ π⁻¹(ω)) ∈ {0, 1, …, ∞}` is the number of points of `B` on the ray in
   direction `ω`;
2. formula (4) itself, together with `π(B) ∈ 𝓑(S²)`, whenever `π` is one-to-one on `B` (no
   point of `B` hides another point of `B`).

Why this reading. The source does not assert (4); it asks whether `σ_{S²}(π(B))` can be written
as an integral against `σ_M`, offers (4) as a guess, and then doubts it ("Isn't there a visibility
function missing?"). (4) cannot hold for every Borel `B`: when a ray meets `B` twice, the right
side counts that direction twice while the left side counts it once (and `π(B)` need not even be
Borel). The answer's comments say the formula holds only "if you restrict to a subset of M where
π is a bijection (for instance, by using your visibility function)", and that otherwise "the image
measure is the sum of several measures obtained by applying the corresponding local bijections".
`main` therefore states the rigorous relation the question asks for: (4), with the Borel claim,
exactly where it holds, and the image-measure form with multiplicity for every Borel `B`. Stating
the unrestricted (4) in order to refute it would record only the asker's discarded guess.

Conventions.
* `ℝ²` and `ℝ³` are `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`; `λ²` is `volume`.
* `σ_{S²}` is Mathlib's surface measure `Measure.toSphere` of `volume` on `Metric.sphere 0 1`
  (for measurable `A`, `σ_{S²}(A) = 3 · vol {t a | a ∈ A, 0 < t < 1}`; total mass `4π`).
  Subsets of `ℝ³` such as `π(B)` are measured through `Subtype.val ⁻¹'`.
* Global chart: `U` is open, `ψ` is `C¹` on `U`, `Dψ(u)` is injective for `u ∈ U`, and the
  restriction of `ψ` to `U` is a topological embedding; `M = ψ(U)`.
* `B ∈ 𝓑(M)` is Borel measurability in the subspace `M` (`Subtype.val ⁻¹' B` is measurable).
* Integrals against `σ_M` are written in the chart, following the source's definition of `σ_M`:
  `∫_B f dσ_M = ∫_{U ∩ ψ⁻¹(B)} f(ψ(u)) √(g(u)) du`, as lower Lebesgue integrals (the integrands
  are nonnegative). `N_B(ω)` is `Set.encard`, read in `[0, ∞]`.
* `ν_M(ψ(u)) = N / |N|` with `N = ∂₁ψ(u) × ∂₂ψ(u)`, the unit normal with `det(Dψ(u), ν) > 0`.
  Only `|⟨ν_M, ·⟩|` enters, so the choice of orientation does not matter.
-/

namespace OMA.S_mo_350565

open MeasureTheory

/-- The projection `π(x) = x / |x|` onto the unit sphere. -/
noncomputable def proj (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x

/-- The partial derivative `∂ᵢψ(u)`. -/
noncomputable def partialDeriv (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ ψ u (EuclideanSpace.single i 1)

/-- The Gram determinant `g(u) = det(J(u)ᵀ J(u))` of the Jacobian of `ψ`. -/
noncomputable def gram (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 2 => inner ℝ (partialDeriv ψ u i) (partialDeriv ψ u j))

/-- The normal vector `N = ∂₁ψ(u) × ∂₂ψ(u)`. -/
noncomputable def normalVec (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let a := partialDeriv ψ u 0
  let b := partialDeriv ψ u 1
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The unit normal `ν_M(ψ(u)) = N / |N|`. -/
noncomputable def unitNormal (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  ‖normalVec ψ u‖⁻¹ • normalVec ψ u

/-- The proposed density `|⟨ν_M(y), π(y)⟩| / |y|²` at `y = ψ(u)`. -/
noncomputable def density (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |inner ℝ (unitNormal ψ u) (proj (ψ u))| / ‖ψ u‖ ^ 2

/-- `U` and `ψ` form a global chart of `M = ψ(U)`: `U` is open, `ψ` is `C¹` on `U`, an
immersion, and a topological embedding of `U`. -/
def IsGlobalChart (U : Set (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 ψ U ∧ (∀ u ∈ U, Function.Injective (fderiv ℝ ψ u)) ∧
    Topology.IsEmbedding (U.domRestrict ψ)

/-- For every Borel `B ⊆ M` with `0 ∉ B`: the solid angle of `B` counted with multiplicity is
`∫_B |⟨ν_M(y), π(y)⟩| / |y|² dσ_M(y)`; if `π` is one-to-one on `B`, then `π(B)` is Borel and
`σ_{S²}(π(B))` equals the same integral. -/
theorem main :
    ∀ (U : Set (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)), IsGlobalChart U ψ →
      ∀ B : Set (EuclideanSpace ℝ (Fin 3)), B ⊆ ψ '' U →
        MeasurableSet ((Subtype.val : ψ '' U → EuclideanSpace ℝ (Fin 3)) ⁻¹' B) →
        (0 : EuclideanSpace ℝ (Fin 3)) ∉ B →
        (∫⁻ ω, ((B ∩ proj ⁻¹' {(ω : EuclideanSpace ℝ (Fin 3))}).encard : ENNReal)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
          ∫⁻ u in U ∩ ψ ⁻¹' B, ENNReal.ofReal (density ψ u * Real.sqrt (gram ψ u))) ∧
        (Set.InjOn proj B →
          MeasurableSet (Subtype.val ⁻¹' (proj '' B) :
            Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Subtype.val ⁻¹' (proj '' B)) =
            ∫⁻ u in U ∩ ψ ⁻¹' B, ENNReal.ofReal (density ψ u * Real.sqrt (gram ψ u))) := by
  sorry

end OMA.S_mo_350565
