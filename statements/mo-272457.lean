import Mathlib

/-!
# KL contraction by convolution on a finite group

Source: https://mathoverflow.net/questions/272457
Credit: @romechenko

The coefficient uses the smallest overlap between translates of the
noise law. This is the Dobrushin bound for the additive channel. The
binary example shows that a coefficient uniformly below one requires
a quantitative assumption on the noise, even for full-support laws.
-/

open scoped BigOperators

namespace OMA.S_mo_272457

def IsPMF {G : Type*} [Fintype G] (p : G → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

noncomputable def convolution {G : Type*} [Fintype G] [AddCommGroup G]
    (p r : G → ℝ) (z : G) : ℝ :=
  ∑ x, p x * r (z - x)

noncomputable def kl {G : Type*} [Fintype G] (p q : G → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

noncomputable def overlap {G : Type*} [Fintype G] [AddCommGroup G]
    (r : G → ℝ) (g : G) : ℝ :=
  ∑ x, min (r x) (r (x + g))

theorem main :
    (∀ (G : Type*) [Fintype G] [AddCommGroup G] (p q r : G → ℝ),
      IsPMF p → IsPMF q → IsPMF r → (∀ x, 0 < q x) →
      ∀ a : ℝ, 0 ≤ a → (∀ g, a ≤ overlap r g) →
        kl (convolution p r) (convolution q r) ≤ (1 - a) * kl p q) ∧
    (∀ c : ℝ, c < 1 →
      ∃ p q r : ZMod 2 → ℝ, IsPMF p ∧ IsPMF q ∧ IsPMF r ∧
        (∀ x, 0 < p x ∧ 0 < q x ∧ 0 < r x) ∧
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        c * kl p q < kl (convolution p r) (convolution q r)) := by
  sorry

end OMA.S_mo_272457
