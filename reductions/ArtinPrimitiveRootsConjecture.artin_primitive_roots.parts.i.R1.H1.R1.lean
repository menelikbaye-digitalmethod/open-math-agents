import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1
import Mathlib

-- Reduction ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H1.R1 of step ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H1

/-!
# Monotone Convergence for Nested Kummer Sieve Densities

Reduces `ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H1` (existence of a
positive limit `x` approached by the truncated Kummer sieve densities) to mere existence and
uniform positivity of the finite-level sieve densities `δ y ≥ c > 0`, eliminating the limit `x`,
tolerance `ε`, threshold `y₀`, and `|δ - x| ≤ ε`:

* `H1`: for any decreasing sequence of sets `T : ℕ → Set ℕ` with relative densities `δ y ≥ c > 0`
  in `P`, `δ` is antitone and converges by monotone convergence to `x = ⨅ y, δ y ≥ c > 0`.
* `H2`: existence of uniformly positive relative densities `δ y ≥ c > 0` for the truncated
  Kummer sieve sets at every finite level `y`.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H1_R1

/-- Monotone convergence for nested relative densities: if `T` is decreasing and every `T y` has
relative density `δ y ≥ c > 0` in `P`, then `δ y` converges to a positive limit `x`. -/
def H1 : Prop :=
  ∀ (T : ℕ → Set ℕ) (P : Set ℕ) (δ : ℕ → ℝ) (c : ℝ),
    0 < c → (∀ y₁ y₂ : ℕ, y₁ ≤ y₂ → T y₂ ⊆ T y₁) →
    (∀ y : ℕ, c ≤ δ y ∧ (T y).HasDensity (δ y) P) →
    ∃ x : ℝ, 0 < x ∧ ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℕ, ∀ y : ℕ,
      y₀ ≤ y → ∃ d : ℝ, |d - x| ≤ ε ∧ (T y).HasDensity d P

/-- Uniformly positive finite-level Kummer sieve densities for non-square `a ≠ -1`. -/
def H2 : Prop :=
  ∀ a : ℤ, ¬IsSquare a → a ≠ -1 →
    ∃ (c : ℝ) (δ : ℕ → ℝ), 0 < c ∧ ∀ y : ℕ, c ≤ δ y ∧
      ({p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 →
          (a : ZMod p) ^ ((p - 1) / q) ≠ 1}).HasDensity (δ y) {p | p.Prime}

theorem main :
    H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1.H1 := by
  intro h1 h2 a ha ha'
  obtain ⟨c, δ, hc, hδ⟩ := h2 a ha ha'
  let T : ℕ → Set ℕ := fun y =>
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1}
  refine h1 T {p | p.Prime} δ c hc ?_ hδ
  rintro y₁ y₂ hy p ⟨hp, ha0, hq⟩
  exact ⟨hp, ha0, fun q hqp hqy hqd => hq q hqp (le_trans hqy hy) hqd⟩

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H1_R1
