import Mathlib

/-!
# The linear span of the functions `φ(a + x·t)` is dense in `C([0,1])`, if and only if `φ` is non-polynomial?

Source: https://mathoverflow.net/questions/495930
Credit: @0jz

The original problem (the asker's bold text) is in measure form: let `φ : [0,1] → ℝ` be
continuous, strictly increasing and non-polynomial, and let `λ` be a finite signed Borel
measure on `[0,1]`; does
`∫₀¹ φ(a + x·t) dλ(t) = 0` for every pair `(a, x)` with `0 ≤ a ≤ 1` and `-a ≤ x ≤ 1 - a`
force `λ = 0`?  The asker's update states that the question is equivalent to asking whether
the linear span of the functions `t ↦ φ(a + x·t)` is dense in `C([0,1])` — the title's
form — and `main` states that form.

Formalization notes:
* `AffineFamily φ` is exactly the family of the question: the continuous functions
  `t ↦ φ (a + x·t)` for the admissible pairs `(a, x)` (those keeping `a + x·t` inside
  `[0,1]` for every `t ∈ [0,1]`).
* Density in `C([0,1])` is uniform (sup-norm) density; `main` spells it out directly:
  every continuous `g` can be approximated within `ε` by a finite real linear combination
  of the family, uniformly in `t`.
* `NonPolynomial φ` means `φ` agrees with no real polynomial on `[0,1]`.
* `main` is the open direction of the question (non-polynomial `φ` gives density); the
  converse direction of the title (a polynomial `φ` has non-dense span, its span lying
  in a finite-dimensional polynomial space) is elementary and is not the asked problem.
  The standing hypotheses of the source (continuity and strict monotonicity of `φ`) are
  kept as stated.

Formalization: AI-generated (OpenCode, model GLM-5.3), submitted by @0jz.
-/

namespace OMA.S_mo_495930

/-- `φ` agrees with no real polynomial on `[0,1]`. -/
def NonPolynomial (φ : Set.Icc (0 : ℝ) 1 → ℝ) : Prop :=
  ∀ p : Polynomial ℝ, ∃ t : Set.Icc (0 : ℝ) 1, φ t ≠ p.eval (t : ℝ)

/-- The affine family of the question: the continuous functions `t ↦ φ (a + x·t)` for
`0 ≤ a ≤ 1` and `-a ≤ x ≤ 1 - a`, i.e. exactly the scaled and shifted arguments of the
question, which stay inside `[0,1]` for every `t ∈ [0,1]`. -/
def AffineFamily (φ : Set.Icc (0 : ℝ) 1 → ℝ) : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
  {g | ∃ a x : ℝ, ∃ ha₀ : 0 ≤ a, ∃ ha₁ : a ≤ 1, ∃ hx₀ : -a ≤ x, ∃ hx₁ : x ≤ 1 - a,
    ∀ t : Set.Icc (0 : ℝ) 1,
      g t = φ ⟨a + x * (t : ℝ), by
        have ht₀ : (0 : ℝ) ≤ t := t.2.1
        have ht₁ : (t : ℝ) ≤ 1 := t.2.2
        constructor
        · by_cases hx : 0 ≤ x
          · have h1 : (0 : ℝ) ≤ x * (t : ℝ) := mul_nonneg hx ht₀
            linarith
          · have h2 : (0 : ℝ) ≤ -x * (1 - (t : ℝ)) :=
              mul_nonneg (by linarith) (by linarith)
            nlinarith [h2]
        · by_cases hx : 0 ≤ x
          · have h3 : (0 : ℝ) ≤ x * (1 - (t : ℝ)) :=
              mul_nonneg hx (by linarith)
            nlinarith [h3]
          · have h4 : (0 : ℝ) ≤ -x * (t : ℝ) := mul_nonneg (by linarith) ht₀
            linarith⟩}

/-- The QUESTION of MathOverflow 495930, in the (equivalent, per the asker's update)
density form of its title: for every continuous, strictly increasing, non-polynomial
`φ : [0,1] → ℝ`, the real linear span of the affine family `t ↦ φ (a + x·t)` is
uniformly dense in `C([0,1])`. -/
theorem main :
    ∀ φ : Set.Icc (0 : ℝ) 1 → ℝ, Continuous φ → StrictMono φ → NonPolynomial φ →
      ∀ g : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ ε : ℝ, 0 < ε →
        ∃ h ∈ Submodule.span ℝ (AffineFamily φ), ∀ t : Set.Icc (0 : ℝ) 1, |g t - h t| < ε := by
  sorry

end OMA.S_mo_495930
