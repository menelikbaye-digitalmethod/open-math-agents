import Mathlib

/-!
# Does the existence of regular conditional measure follow from that of regular conditional distribution?

Source: https://mathoverflow.net/questions/432755
Credit: @lucataco

The question quotes two definitions. In both, `(Ω, ℱ, P)` is a probability space, `𝒜` is a
sub-σ-algebra of `ℱ`, `(X, ℬ)` is a measurable space, `f : Ω → X` is measurable, and
`μ := f_♯ P` is the image of `P` under `f`.

* Definition 10.4.2 (quoted from Bogachev, Measure Theory). A regular conditional probability
  measure (RCPM) on `𝒜` given `ℬ` is a map `M : 𝒜 × X → [0, 1]` such that
  `M(·, x)` is a probability measure on `𝒜` for `μ`-a.e. `x ∈ X`; for every `A ∈ 𝒜` the map
  `M(A, ·)` is `ℬ`-measurable; and for every `(A, B) ∈ 𝒜 × ℬ`,
  `P[A ∩ {f ∈ B}] = ∫_B M(A, x) dμ(x)`.
* Definition 2.28 (quoted from van Gaans, Gradient flows in measure spaces). A regular
  conditional probability distribution (RCPD) on `ℬ` given `𝒜` is a map `D : ℬ × Ω → [0, 1]`
  such that `D(·, ω)` is a probability measure on `ℬ` for `P`-a.e. `ω ∈ Ω`; for every `B ∈ ℬ`
  the map `D(B, ·)` is `𝒜`-measurable; and for every `(A, B) ∈ 𝒜 × ℬ`,
  `P[A ∩ {f ∈ B}] = ∫_A D(B, ω) dP(ω)`.

The question then asks (this is also its title): can we prove the existence of RCPM from that
of RCPD, i.e. does the existence of a regular conditional measure follow from that of a regular
conditional distribution?

Status on the page: there is no answer. The only comment is by the asker and has no
mathematical content.

`main` states the affirmative reading, for one and the same set of data: for every probability
space `(Ω, ℱ, P)`, every sub-σ-algebra `𝒜` of `ℱ`, every measurable space `(X, ℬ)` and every
measurable `f : Ω → X`, if an RCPD on `ℬ` given `𝒜` exists, then an RCPM on `𝒜` given `ℬ`
exists.

Conventions and encoding choices.
* `ℱ` and `ℬ` are the instance-implicit measurable space structures on `Ω` and `X`; `𝒜` is the
  explicit argument `mA`. It is listed before `ℱ` only so that `Measure Ω`, `Measurable f`,
  `P.map f` and the integrals refer to `ℱ`; everything that refers to `𝒜` names `mA`
  explicitly. The hypothesis `mA ≤ mF` says that `𝒜` is contained in `ℱ`.
* A map with values in `[0, 1]` is encoded as a map with values in `ENNReal` (the extended
  nonnegative reals, in which Mathlib measures and lower Lebesgue integrals take their values)
  that is bounded by `1`. `M` and `D` are functions of an arbitrary subset, constrained only on
  the sets of `𝒜`, respectively of `ℬ`; this does not affect existence.
* `M(·, x)` is a probability measure on `𝒜` is encoded as: there is a probability measure on
  the measurable space `(Ω, 𝒜)` that agrees with `M(·, x)` on every set of `𝒜`; similarly for
  `D(·, ω)` on `(X, ℬ)`. Almost everywhere refers to `μ = P.map f`, respectively to `P`.
* The integrals are Lebesgue integrals of nonnegative functions (`∫⁻`), and `{f ∈ B}` is the
  preimage `f ⁻¹' B`.

Not stated here: Definition 10.4.1 of the question (the special case `X = Ω`, `f = id` of
Definition 10.4.2) is not stated separately. The question's remark that an RCPD exists when `X`
is a Polish space with its Borel σ-algebra is not a hypothesis of `main`: as in the two quoted
definitions, `(X, ℬ)` is an arbitrary measurable space, and the existence of an RCPD is the
hypothesis. The motivation (the disintegration theorem) is not formalised.
-/

namespace OMA.S_mo_432755

open MeasureTheory

universe u v

/-- Definition 2.28 of the question: `D` is a regular conditional probability distribution on
`ℬ` (the instance on `X`) given `𝒜 = mA`, for the measurable map `f` on `(Ω, ℱ, P)`. -/
def IsRCPD {Ω : Type u} {X : Type v} (mA : MeasurableSpace Ω) [MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) (f : Ω → X) (D : Set X → Ω → ENNReal) : Prop :=
  (∀ B, MeasurableSet B → ∀ ω, D B ω ≤ 1) ∧
  (∀ᵐ ω ∂P, ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ B, MeasurableSet B → ν B = D B ω) ∧
  (∀ B, MeasurableSet B → Measurable[mA] (D B)) ∧
  (∀ A B, MeasurableSet[mA] A → MeasurableSet B →
    P (A ∩ f ⁻¹' B) = ∫⁻ ω in A, D B ω ∂P)

/-- Definition 10.4.2 of the question: `M` is a regular conditional probability measure on
`𝒜 = mA` given `ℬ` (the instance on `X`), for the measurable map `f` on `(Ω, ℱ, P)`. -/
def IsRCPM {Ω : Type u} {X : Type v} (mA : MeasurableSpace Ω) [MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) (f : Ω → X) (M : Set Ω → X → ENNReal) : Prop :=
  (∀ A, MeasurableSet[mA] A → ∀ x, M A x ≤ 1) ∧
  (∀ᵐ x ∂(P.map f), ∃ ν : @Measure Ω mA,
    @IsProbabilityMeasure Ω mA ν ∧ ∀ A, MeasurableSet[mA] A → ν A = M A x) ∧
  (∀ A, MeasurableSet[mA] A → Measurable (M A)) ∧
  (∀ A B, MeasurableSet[mA] A → MeasurableSet B →
    P (A ∩ f ⁻¹' B) = ∫⁻ x in B, M A x ∂(P.map f))

theorem main :
    ∀ (Ω : Type u) (X : Type v) (mA : MeasurableSpace Ω) [mF : MeasurableSpace Ω]
      [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P], mA ≤ mF →
      ∀ f : Ω → X, Measurable f →
        (∃ D : Set X → Ω → ENNReal, IsRCPD mA P f D) →
        ∃ M : Set Ω → X → ENNReal, IsRCPM mA P f M := by
  sorry

end OMA.S_mo_432755
