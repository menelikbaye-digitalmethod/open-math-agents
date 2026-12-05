import Mathlib

/-!
# Jets of nonnegative C¹ functions at a point (nonnegative Whitney extension, m = 1)

Source: https://arxiv.org/abs/1912.06327 (Fushuai Jiang, Nonnegative Whitney Extension Problem
for C¹(ℝⁿ), Lemma 3.3)

> If f(x) > 0, then Γ_f(x) = H_f(x). If f(x) = 0, then Γ_f(x) = {0}. In particular, for each
> x ∈ E, Γ_f(x) is a Glaeser fiber [...].

Setting of the paper (Sections 1–3, with m = 1): `E ⊂ ℝⁿ` is compact, `f : E → [0, ∞)`,
`C¹(ℝⁿ)` is the space of continuously differentiable functions whose derivatives up to order one are
bounded and continuous, `C¹₊(ℝⁿ)` its nonnegative elements, `𝒫 = 𝒫¹` the polynomials of degree at
most one on `ℝⁿ`, `J_x F` the first-order Taylor polynomial of `F` at `x`,
`H_f(x) = {P ∈ 𝒫 : P(x) = f(x)}` (eq. (2.1)), and `Γ_f(x)` (Definition 2.3) the set of jets
`P = J_x F` with `F ∈ C¹₊(ℝⁿ)`. The displayed Definition 2.3 does not write the constraint
`P ∈ H_f(x)` (as typeset, `Γ_f(x)` would not depend on `f`); the proof of Lemma 3.3 starts with
“It is clear that Γ_f(x) ⊂ H_f(x)”, so `Γ_f(x)` is read here as the set of `P ∈ H_f(x)` with
`P = J_x F` for some `F ∈ C¹₊(ℝⁿ)` (`F` is not required to agree with `f` on `E`: the proof builds
`F = χ · P`).

What is stated: the first two sentences of the lemma, for every `n`, every compact `E`, every `f`
nonnegative on `E` and every `x ∈ E`. The last sentence (Glaeser fiber) is not stated.

Conventions: `ℝⁿ = EuclideanSpace ℝ (Fin n)`; `f` is a function on `ℝⁿ` whose values off `E` play
no role; polynomials of degree at most one are the functions `y ↦ a + L y` with `L` continuous
linear (`Poly1`); `J_x F = jet1 F x : y ↦ F x + (fderiv ℝ F x) (y − x)`; `C¹₊(ℝⁿ) = C1plus n`
(`ContDiff ℝ 1`, `F` and `fderiv ℝ F` bounded, `F ≥ 0`); `{0}` is the zero polynomial.
-/

namespace OMA.S_arxiv_1912_06327

/-- `𝒫¹`: polynomials of degree at most one on `ℝⁿ`, as functions. -/
def Poly1 (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {P | ∃ (a : ℝ) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ), ∀ y, P y = a + L y}

/-- The first-order Taylor polynomial `J_x F` of `F` at `x`. -/
noncomputable def jet1 {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y => F x + fderiv ℝ F x (y - x)

/-- `H_f(x) = {P ∈ 𝒫¹ : P(x) = f(x)}`. -/
def H {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {P | P ∈ Poly1 n ∧ P x = f x}

/-- `C¹₊(ℝⁿ)`: nonnegative `C¹` functions on `ℝⁿ` whose value and first derivative are bounded. -/
def C1plus (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {F | ContDiff ℝ 1 F ∧ (∃ C : ℝ, ∀ y, |F y| ≤ C) ∧ (∃ C : ℝ, ∀ y, ‖fderiv ℝ F y‖ ≤ C) ∧
    ∀ y, 0 ≤ F y}

/-- `Γ_f(x)`: the jets in `H_f(x)` that are jets at `x` of some `F ∈ C¹₊(ℝⁿ)`. -/
def G {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {P | P ∈ H f x ∧ ∃ F ∈ C1plus n, jet1 F x = P}

theorem main : ∀ (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsCompact E → (∀ y ∈ E, 0 ≤ f y) → ∀ x ∈ E,
      (0 < f x → G f x = H f x) ∧ (f x = 0 → G f x = {0}) := by
  sorry

end OMA.S_arxiv_1912_06327
