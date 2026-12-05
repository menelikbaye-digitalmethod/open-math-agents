import Mathlib

/-!
# Absence of quantitatively critical measure equivalence couplings

Source: https://arxiv.org/abs/2411.07689
Reference: Corentin Correia (2024), answering Question 1.10 of Delabie, Koivisto, Le Maitre,
and Tessera (arXiv:2002.00719).

Question formalized here (positive direction): Do there exist positive integers `k, l` and an
`(L^{k/(k+l)}, L^0)`-integrable measure equivalence coupling from `ℤ^{k+l}` to `ℤ^k`?

Conventions:
- `ℤ^d` is represented as `Fin d → ℤ` with the standard `ℓ^1` word-length metric `l1Norm`.
- A measure equivalence coupling `(Ω, XΓ, XΛ, μ)` consists of a measurable space `(Ω, μ)`
  equipped with commuting, free, measurable, measure-preserving actions of `ℤ^{k+l}` and `ℤ^k`,
  together with measurable fundamental domains `XΓ, XΛ ⊆ Ω` of positive finite measure, each
  meeting every orbit of its group at a unique shift.
- The cocycle `c(γ, x) ∈ ℤ^k` is the unique element satisfying `actΛ (c(γ, x)) (actΓ γ x) ∈ XΛ`.
- Disproving `main` (`OMA.disproof`) proves that no such critical coupling exists for any
  positive integers `k, l`.
-/

namespace OMA.S_arxiv_2411_07689

open MeasureTheory

/-- Standard `ℓ^1` word-length norm on `Fin d → ℤ`. -/
def l1Norm {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (v i).natAbs

/-- A measure equivalence coupling between `ℤ^b` and `ℤ^a` on `(Ω, μ)`. -/
structure MECoupling (b a : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) where
  actΓ : (Fin b → ℤ) → Ω → Ω
  actΛ : (Fin a → ℤ) → Ω → Ω
  actΓ_zero : ∀ ω, actΓ 0 ω = ω
  actΓ_add : ∀ γ₁ γ₂ ω, actΓ (γ₁ + γ₂) ω = actΓ γ₁ (actΓ γ₂ ω)
  actΛ_zero : ∀ ω, actΛ 0 ω = ω
  actΛ_add : ∀ η₁ η₂ ω, actΛ (η₁ + η₂) ω = actΛ η₁ (actΛ η₂ ω)
  comm : ∀ γ η ω, actΓ γ (actΛ η ω) = actΛ η (actΓ γ ω)
  freeΓ : ∀ γ ω, actΓ γ ω = ω → γ = 0
  freeΛ : ∀ η ω, actΛ η ω = ω → η = 0
  mpΓ : ∀ γ, MeasurePreserving (actΓ γ) μ μ
  mpΛ : ∀ η, MeasurePreserving (actΛ η) μ μ
  XΓ : Set Ω
  XΛ : Set Ω
  measurable_XΓ : MeasurableSet XΓ
  measurable_XΛ : MeasurableSet XΛ
  pos_XΓ : 0 < μ XΓ
  lt_top_XΓ : μ XΓ < ⊤
  pos_XΛ : 0 < μ XΛ
  lt_top_XΛ : μ XΛ < ⊤
  domΓ : ∀ ω, ∃! γ, actΓ γ ω ∈ XΓ
  domΛ : ∀ ω, ∃! η, actΛ η ω ∈ XΛ

/-- The measure-equivalence cocycle `c_{Γ,Λ}(γ, ω) ∈ ℤ^a`, uniquely characterized by
`actΛ (cocycle C γ ω) (actΓ γ ω) ∈ C.XΛ`. -/
noncomputable def cocycle {b a : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : MECoupling b a Ω μ) (γ : Fin b → ℤ) (ω : Ω) : Fin a → ℤ :=
  Classical.choose (C.domΛ (C.actΓ γ ω))

/-- `L^p`-integrability of the forward cocycle `c_{Γ,Λ}` on `(C.XΛ, μ|_XΛ)`. -/
def IsLpCocycle {b a : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : MECoupling b a Ω μ) (p : ℝ) : Prop :=
  ∀ γ : Fin b → ℤ, ∃ c : ℝ, 0 < c ∧
    ∫⁻ x in C.XΛ, ENNReal.ofReal (((l1Norm (cocycle C γ x) : ℝ) / c) ^ p) ∂μ < ⊤

/-- DKMT Question 1.10 (positive direction): there exist positive integers `k, l` and an
`(L^{k/(k+l)}, L^0)`-integrable measure equivalence coupling from `ℤ^{k+l}` to `ℤ^k`. -/
theorem main :
    ∃ (k l : ℕ), 0 < k ∧ 0 < l ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (C : MECoupling (k + l) k Ω μ),
        IsLpCocycle C ((k : ℝ) / ((k + l : ℕ) : ℝ)) := by
  sorry

end OMA.S_arxiv_2411_07689
