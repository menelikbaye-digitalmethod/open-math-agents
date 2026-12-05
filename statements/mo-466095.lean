import Mathlib

/-!
# MathOverflow 466095: Generating functions in countable commutative monoids

Source: https://mathoverflow.net/questions/466095
Credit: @YevhenDiachenko0

The post defines a generating function system (GFS) `(M, +, ≤, Φ)`: a commutative monoid `M` with a
well order `≤` that is a locally finite poset, and a nonempty set `Φ` of monoid homomorphisms
`M → (ℂ, ·)` such that for every `f : M → ℂ` and every nonempty subset `U` of `Φ` that is open in the
topology of pointwise convergence on `Φ`: if `∑_m f(m) φ(m) = 0` for all `φ ∈ U` then `f = 0`.
The series is the limit of the partial sums taken along the well order, starting at the least element.
`C(f)` is the set of `φ ∈ Φ` at which the series converges. Question 1 is open-ended; Question 2 asks
whether this Proposition holds: for a GFS and any `f`, if the interior of `C(f)` (in `Φ`) is empty,
then `C(f)` is empty or `C(f) = {φ₀}`, where `φ₀(m) = 0` for all `m ≠ e`. `main` is that Proposition.

Conventions. `M` is written multiplicatively (`e = 1`) and is assumed infinite, as in the post's
standing assumption (a claim for all monoids would only be stronger). The partial sum up to `m` is the
finite sum over `{m' | m' ≤ m}`, and the series converges to `s` when these tend to `s` as `m → ∞`
along the order. `Φ` carries the topology induced from the product topology on `M → ℂ`; `C(f)` and its
interior live in the subtype `Φ`. Since `C(f) ⊆ Φ`, the alternative `C(f) = {φ₀}` asks for `φ₀ ∈ Φ`.
-/

namespace OMA.S_mo_466095

open Filter Topology

/-- The partial sum of `∑ f(m) φ(m)` over all `m' ≤ m`. -/
noncomputable def psum {M : Type} [CommMonoid M] [LinearOrder M] (f : M → ℂ) (φ : M →* ℂ) (m : M) : ℂ :=
  ∑ᶠ m' ∈ Set.Iic m, f m' * φ m'

/-- The series `∑ f(m) φ(m)`, summed along the order, converges to `s`. -/
def SeriesTo {M : Type} [CommMonoid M] [LinearOrder M] (f : M → ℂ) (φ : M →* ℂ) (s : ℂ) : Prop :=
  Tendsto (psum f φ) atTop (𝓝 s)

/-- The topology of pointwise convergence on `Φ`. -/
noncomputable def ptTop {M : Type} [CommMonoid M] (Φ : Set (M →* ℂ)) : TopologicalSpace ↥Φ :=
  TopologicalSpace.induced (fun φ : ↥Φ => fun m : M => (φ : M →* ℂ) m) inferInstance

/-- `(M, ·, ≤, Φ)` is a generating function system. -/
def IsGFS {M : Type} [CommMonoid M] [LinearOrder M] (Φ : Set (M →* ℂ)) : Prop :=
  WellFounded (fun a b : M => a < b) ∧ (∀ a b : M, (Set.Icc a b).Finite) ∧ Φ.Nonempty ∧
    ∀ (f : M → ℂ) (U : Set ↥Φ), @IsOpen _ (ptTop Φ) U → U.Nonempty →
      (∀ φ ∈ U, SeriesTo f (φ : M →* ℂ) 0) → f = 0

/-- `C(f)`: the set of `φ ∈ Φ` at which the series converges. -/
def convSet {M : Type} [CommMonoid M] [LinearOrder M] (Φ : Set (M →* ℂ)) (f : M → ℂ) : Set ↥Φ :=
  {φ | ∃ s : ℂ, SeriesTo f (φ : M →* ℂ) s}

theorem main : ∀ (M : Type) [CommMonoid M] [LinearOrder M] [Infinite M] (Φ : Set (M →* ℂ)),
    IsGFS Φ → ∀ f : M → ℂ, @interior _ (ptTop Φ) (convSet Φ f) = ∅ →
      convSet Φ f = ∅ ∨
        ∃ φ₀ : ↥Φ, (∀ m : M, m ≠ 1 → (φ₀ : M →* ℂ) m = 0) ∧ convSet Φ f = {φ₀} := by
  sorry

end OMA.S_mo_466095
