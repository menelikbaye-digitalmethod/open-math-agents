import Mathlib

open Complex

namespace OMA.S_mo_383216

/-- An element of `ℓ¹(ℤ², ℂ)` represented as a summable Fourier coefficient family. -/
def IsL1 (a : ℤ × ℤ → ℂ) : Prop :=
  Summable fun z : ℤ × ℤ => ‖a z‖

/-- The `ℓ¹` norm on `ℤ × ℤ → ℂ`. -/
noncomputable def l1Norm (a : ℤ × ℤ → ℂ) : ℝ :=
  ∑' z : ℤ × ℤ, ‖a z‖

/-- Density in the `ℓ¹` norm on `ℓ¹(ℤ², ℂ)`. -/
def IsL1Dense (S : Set (ℤ × ℤ → ℂ)) : Prop :=
  ∀ a : ℤ × ℤ → ℂ, IsL1 a → ∀ ε : ℝ, 0 < ε →
    ∃ s ∈ S, IsL1 s ∧ l1Norm (a - s) < ε

/-- The unit element `1 = U⁰ V⁰` of the noncommutative torus. -/
noncomputable def unitElem : ℤ × ℤ → ℂ :=
  fun z => if z = (0, 0) then 1 else 0

/-- Twisted convolution product on `A_θ` corresponding to `V U = exp(2πiθ) U V`. -/
noncomputable def twistedMul (θ : ℝ) (a b : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun z => ∑' w : ℤ × ℤ,
    a w * b (z.1 - w.1, z.2 - w.2) *
      Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))

/-- Involution `a*` on `A_θ` corresponding to `(Uⁿ Vᵐ)* = exp(2πiθnm) U⁻ⁿ V⁻ᵐ`. -/
noncomputable def twistedStar (θ : ℝ) (a : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun z => star (a (-z.1, -z.2)) *
    Complex.exp (2 * Real.pi * Complex.I * θ * (z.1 : ℂ) * (z.2 : ℂ))

/-- First canonical unbounded `*-`derivation `δ₁(∑ a_{n,m} Uⁿ Vᵐ) = ∑ (2πi n) a_{n,m} Uⁿ Vᵐ`. -/
noncomputable def delta1 (a : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun z => (2 * Real.pi * Complex.I * (z.1 : ℂ)) * a z

/-- Second canonical unbounded `*-`derivation `δ₂(∑ a_{n,m} Uⁿ Vᵐ) = ∑ (2πi m) a_{n,m} Uⁿ Vᵐ`. -/
noncomputable def delta2 (a : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun z => (2 * Real.pi * Complex.I * (z.2 : ℂ)) * a z

/-- The algebraic noncommutative torus `A_θ^alg` of trigonometric polynomials. -/
def A_alg : Set (ℤ × ℤ → ℂ) :=
  {a | Set.Finite (Function.support a)}

/-- The analytic (exponentially decaying) noncommutative torus `A_θ^hol`. -/
def A_hol : Set (ℤ × ℤ → ℂ) :=
  {a | ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ z : ℤ × ℤ,
    Real.exp (c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖a z‖ ≤ C}

/-- The smooth Schwartz noncommutative torus `A_θ^∞`. -/
def A_smooth : Set (ℤ × ℤ → ℂ) :=
  {a | ∀ k : ℕ, ∃ C : ℝ, ∀ z : ℤ × ℤ,
    (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * ‖a z‖ ≤ C}

/-- A `*-`subalgebra of the twisted `ℓ¹` noncommutative torus that is `ℓ¹`-dense
and closed under both canonical unbounded `*-`derivations `δ₁` and `δ₂`. -/
def IsClosedDenseStarSubalg (θ : ℝ) (S : Set (ℤ × ℤ → ℂ)) : Prop :=
  (∀ a ∈ S, IsL1 a) ∧
  (0 : ℤ × ℤ → ℂ) ∈ S ∧
  unitElem ∈ S ∧
  (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧
  (∀ c : ℂ, ∀ a ∈ S, c • a ∈ S) ∧
  (∀ a ∈ S, ∀ b ∈ S, twistedMul θ a b ∈ S) ∧
  (∀ a ∈ S, twistedStar θ a ∈ S) ∧
  (∀ a ∈ S, delta1 a ∈ S) ∧
  (∀ a ∈ S, delta2 a ∈ S) ∧
  IsL1Dense S

/--
MathOverflow 383216: Dense subalgebra that is closed under unbounded derivation on
noncommutative torus.

Is the smooth Schwartz subalgebra `A_θ^∞` the ONLY dense `*-`subalgebra of the
noncommutative torus `A_θ` closed under the canonical unbounded `*-`derivations `δ₁, δ₂`?

Answer: No. For every `θ : ℝ`:
1. `δ₁` and `δ₂` are genuine `*-`derivations on `A_θ^∞` (satisfying the Leibniz rule
   and `*-`preservation for the twisted product and involution).
2. The strict chain `A_θ^alg ⊊ A_θ^hol ⊊ A_θ^∞` consists of three distinct `ℓ¹`-dense
   `*-`subalgebras of `A_θ` all closed under `δ₁` and `δ₂`.
3. Every `ℓ¹`-dense subalgebra remains dense under any contractive linear representation
   into a normed algebra (in particular in the C*-algebra completion `A_θ`).
-/
theorem main :
    ∀ θ : ℝ,
      IsClosedDenseStarSubalg θ A_smooth ∧
      IsClosedDenseStarSubalg θ A_hol ∧
      IsClosedDenseStarSubalg θ A_alg ∧
      (∀ a ∈ A_smooth, ∀ b ∈ A_smooth,
        delta1 (twistedMul θ a b) = twistedMul θ (delta1 a) b + twistedMul θ a (delta1 b) ∧
        delta2 (twistedMul θ a b) = twistedMul θ (delta2 a) b + twistedMul θ a (delta2 b)) ∧
      (∀ a ∈ A_smooth,
        delta1 (twistedStar θ a) = twistedStar θ (delta1 a) ∧
        delta2 (twistedStar θ a) = twistedStar θ (delta2 a)) ∧
      A_alg ⊂ A_hol ∧
      A_hol ⊂ A_smooth ∧
      (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
          (Φ : (ℤ × ℤ → ℂ) → B),
        (∀ a b : ℤ × ℤ → ℂ, IsL1 a → IsL1 b → ‖Φ a - Φ b‖ ≤ l1Norm (a - b)) →
        ∀ S : Set (ℤ × ℤ → ℂ), IsL1Dense S →
        ∀ a : ℤ × ℤ → ℂ, IsL1 a → ∀ ε : ℝ, 0 < ε → ∃ s ∈ S, ‖Φ a - Φ s‖ < ε) := by
  sorry

end OMA.S_mo_383216
