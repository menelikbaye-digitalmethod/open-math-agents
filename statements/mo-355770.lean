import Mathlib

/-!
# Rescaling a diffeomorphism of the disk into an area-preserving one

Source: https://mathoverflow.net/questions/355770 (MathOverflow question 355770, CC BY-SA).

The question: let D ⊆ ℝ² be the closed unit disk and f : D → D a diffeomorphism. Does there exist
a smooth h ∈ C^∞(D) such that h·f, defined by (h·f)(x) = h(x) f(x) (a real scalar times a
vector), is an area-preserving diffeomorphism of D? Read as a claim about every diffeomorphism f
of D, which is how the post and its answer treat it.

Reading choices:
- ℝ² is identified with ℂ, D is `Metric.closedBall 0 1`, area is Lebesgue measure `volume`.
- A diffeomorphism of D is a map `f : ℂ → ℂ` that maps D bijectively onto D, is smooth (C^∞,
  as a map of real vector spaces, in Mathlib's sense of `ContDiffOn` on the closed set D) on D,
  and has an inverse on D that is also smooth on D. Values outside D play no role.
- h ∈ C^∞(D) is a function `h : ℂ → ℝ` that is smooth on D.
- A diffeomorphism g of D is area-preserving if `volume (D ∩ g ⁻¹' A) = volume A` for every
  measurable `A ⊆ D`. Orientation is not required; asking in addition for det d(h·f) = 1, as in
  the post, would only make the claim stronger, so the refutation below covers that reading.

Status: the answer (score 2) says not in general: if h·f is area-preserving then f⁻¹ must
preserve the areas of sectors S ⊂ D, which can fail. It gives no explicit f. We refute `main`
with our own example of this kind: the disk automorphism f z = (z + 1/2) / (1 + z/2) (inverse
z ↦ (z - 1/2) / (1 - z/2)). Here h has no zero on D except possibly at -1/2 = f⁻¹(0), hence a
constant sign on D \ {-1/2}; f maps the right half of D into itself and also a small region left
of the imaginary axis into it, so the preimage under h·f of the right half-disk has larger area
(h > 0) or the preimage of the left half-disk has smaller area (h < 0) than it should. The April
2024 Stack Exchange data dump was used; later answers were not seen.

Not stated: the secondary question of the post, whether the PDE det d(h·f) = 1 always has a
solution when the requirement that h·f be a diffeomorphism of D is dropped.
-/

open Set MeasureTheory

namespace OMA.S_mo_355770

/-- The closed unit disk in `ℂ = ℝ²`. -/
def D : Set ℂ := Metric.closedBall 0 1

/-- `f` is a (smooth) diffeomorphism of the closed unit disk. -/
def IsDiffeoDisk (f : ℂ → ℂ) : Prop :=
  MapsTo f D D ∧ InjOn f D ∧ SurjOn f D D ∧ ContDiffOn ℝ ⊤ f D ∧
    ∃ f' : ℂ → ℂ, MapsTo f' D D ∧ (∀ x ∈ D, f' (f x) = x) ∧ (∀ y ∈ D, f (f' y) = y) ∧
      ContDiffOn ℝ ⊤ f' D

/-- `g` preserves area on the disk. -/
def AreaPreserving (g : ℂ → ℂ) : Prop :=
  ∀ A : Set ℂ, MeasurableSet A → A ⊆ D → volume (D ∩ g ⁻¹' A) = volume A

/-- Every diffeomorphism `f` of the closed unit disk can be rescaled by a smooth real function
`h` into an area-preserving diffeomorphism `x ↦ h x • f x` of the disk. -/
theorem main : ∀ f : ℂ → ℂ, IsDiffeoDisk f →
    ∃ h : ℂ → ℝ, ContDiffOn ℝ ⊤ h D ∧ IsDiffeoDisk (fun x => h x • f x) ∧
      AreaPreserving (fun x => h x • f x) := by
  sorry

end OMA.S_mo_355770
