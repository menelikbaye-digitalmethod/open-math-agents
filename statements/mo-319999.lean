import Mathlib

/-!
# Surjective homomorphisms from `BV(𝕋)` onto `ℓ¹(ℤ)`

Source: https://mathoverflow.net/questions/319999
Credit: @artnoage

Functions on the circle `𝕋 = ℝ / ℤ` of bounded variation are represented as `1`-periodic
complex functions on `ℝ` of bounded variation on `[0, 1]`, under pointwise operations.
The Banach algebra `ℓ¹(ℤ)` consists of absolutely summable two-sided complex sequences
under convolution. The question asks whether there exists a surjective algebra homomorphism
from `BV(𝕋)` onto `ℓ¹(ℤ)`.
-/

namespace OMA.S_mo_319999

/-- `1`-periodic complex functions on `ℝ` of bounded variation on `[0, 1]`, modelling `BV(𝕋)`. -/
def IsBVCircle (f : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, f (x + 1) = f x) ∧ BoundedVariationOn f (Set.Icc 0 1)

/-- Absolutely summable two-sided complex sequences, modelling `ℓ¹(ℤ)`. -/
def IsL1 (a : ℤ → ℂ) : Prop :=
  Summable (fun n : ℤ => ‖a n‖)

/-- Convolution product of two-sided complex sequences. -/
noncomputable def conv (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' k : ℤ, a k * b (n - k)

theorem main :
    ∃ Φ : (ℝ → ℂ) → (ℤ → ℂ),
      (∀ f, IsBVCircle f → IsL1 (Φ f)) ∧
      (∀ a, IsL1 a → ∃ f, IsBVCircle f ∧ Φ f = a) ∧
      (∀ f g, IsBVCircle f → IsBVCircle g → Φ (f + g) = Φ f + Φ g) ∧
      (∀ (c : ℂ) f, IsBVCircle f → Φ (c • f) = c • Φ f) ∧
      (∀ f g, IsBVCircle f → IsBVCircle g → Φ (f * g) = conv (Φ f) (Φ g)) := by
  sorry

end OMA.S_mo_319999
