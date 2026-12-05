import Mathlib

/-!
# Maurey-Pisier Theorem for complex Banach spaces

Source: https://mathoverflow.net/questions/234485
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_234485

open scoped BigOperators

/-- Sign `±1 : ℂ` corresponding to a Boolean value. -/
def signC (b : Bool) : ℂ :=
  if b then 1 else -1

/-- The Rademacher `p`-th moment average `2^{-n} ∑_{ε ∈ {±1}^n} ‖∑_i ε_i x_i‖^p`. -/
noncomputable def rademacherAvg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (p : ℝ) (x : Fin n → X) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, ‖∑ i : Fin n, signC (ε i) • x i‖ ^ p

/-- A complex Banach space `X` has Rademacher type `p` (`1 ≤ p ≤ 2`) if there is `C > 0` such
that `2^{-n} ∑_ε ‖∑_i ε_i x_i‖^p ≤ C^p ∑_i ‖x_i‖^p` for all finite sequences `x_1, ..., x_n ∈ X`. -/
def HasRademacherType (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (p : ℝ) : Prop :=
  1 ≤ p ∧ p ≤ 2 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → X),
      rademacherAvg p x ≤ C ^ p * ∑ i : Fin n, ‖x i‖ ^ p

/-- A complex Banach space `X` has Rademacher cotype `q ∈ [2, ∞]` if either `q = ∞` or `q ≥ 2`
is finite and there is `C > 0` such that `∑_i ‖x_i‖^q ≤ C^q * 2^{-n} ∑_ε ‖∑_i ε_i x_i‖^q` for
all finite sequences `x_1, ..., x_n ∈ X`. -/
def HasRademacherCotype (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (q : ENNReal) : Prop :=
  q = ⊤ ∨
    (2 ≤ q ∧ q ≠ ⊤ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → X),
        ∑ i : Fin n, ‖x i‖ ^ q.toReal ≤ C ^ q.toReal * rademacherAvg q.toReal x)

/-- The supremum `p(X)` of all `p ∈ [1, 2]` such that `X` has Rademacher type `p`. -/
noncomputable def rademacherTypeSup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ENNReal :=
  sSup {p : ENNReal | p ≠ ⊤ ∧ HasRademacherType X p.toReal}

/-- The infimum `q(X)` of all `q ∈ [2, ∞]` such that `X` has Rademacher cotype `q`. -/
noncomputable def rademacherCotypeInf (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ENNReal :=
  sInf {q : ENNReal | HasRademacherCotype X q}

/-- The `ℓ_p^n(ℂ)` norm of `v : Fin n → ℂ` for `p ∈ [1, ∞]`. -/
noncomputable def lpNorm (p : ENNReal) {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  if p = ⊤ then ‖v‖
  else (∑ i : Fin n, ‖v i‖ ^ p.toReal) ^ (1 / p.toReal)

/-- Complex `ℓ_p` (`p ∈ [1, ∞]`) is finitely representable in a complex Banach space `X` if for
every `n` and `ε > 0`, `ℓ_p^n(ℂ)` embeds `(1 + ε)`-isomorphically into `X` via a `ℂ`-linear map. -/
def IsFinitelyRepresentableLp (p : ENNReal)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    ∃ T : (Fin n → ℂ) →ₗ[ℂ] X,
      ∀ v : Fin n → ℂ, lpNorm p v ≤ ‖T v‖ ∧ ‖T v‖ ≤ (1 + ε) * lpNorm p v

/-- Does the Maurey-Pisier theorem hold for complex Banach spaces?
That is, for every infinite-dimensional complex Banach space `X`, are complex `ℓ_a` and `ℓ_b`
finitely representable in `X`, where `a = rademacherTypeSup X` and `b = rademacherCotypeInf X`? -/
theorem main :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      ¬ FiniteDimensional ℂ X →
      IsFinitelyRepresentableLp (rademacherTypeSup X) X ∧
      IsFinitelyRepresentableLp (rademacherCotypeInf X) X := by
  sorry

end OMA.S_mo_234485
