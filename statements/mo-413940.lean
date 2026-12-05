import Mathlib

/-!
# Uniform mixing by equally scaling folds of the square

Source: https://mathoverflow.net/questions/413940 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

L and R are the two inverse branches h⁻¹ ∘ s⁻¹ and s⁻¹, respectively.
Continuous injections on the compact square are homeomorphisms onto their
images. Hence s is the inverse of R and h = R ∘ L⁻¹ on the left piece.
The complement is relative to the square. Its being the image of R makes
it compact as required by the source's homeomorphism with the square.
Both sides have area one half, so equal scaling is equivalently the pushforward
identity with factor two. Ambient representatives are used only on the square.
-/

namespace OMA.S_mo_413940

open MeasureTheory Set
open scoped ENNReal

abbrev Plane := ℝ × ℝ
def S : Set Plane := Icc 0 1 ×ˢ Icc 0 1

def Split (A : Set Plane) (L R : Plane → Plane) : Prop :=
  A ⊆ S ∧ MeasurableSet A ∧ ContinuousOn L S ∧ ContinuousOn R S ∧
  InjOn L S ∧ InjOn R S ∧ L '' S = closure A ∧ R '' S = S \ A ∧
  volume (closure A) = 1/2 ∧ volume (closure (S \ A)) = 1/2 ∧
  (volume.restrict S).map L = (2 : ℝ≥0∞) • volume.restrict (closure A) ∧
  (volume.restrict S).map R = (2 : ℝ≥0∞) • volume.restrict (S \ A)

noncomputable def step (L R : Plane → Plane) (f : Plane → ℝ) (x : Plane) := (f (L x) + f (R x))/2

noncomputable def iter (L R : ℕ → Plane → Plane) (f : Plane → ℝ) : ℕ → Plane → ℝ
  | 0 => f
  | n+1 => step (L n) (R n) (iter L R f n)

theorem main : ∃ (A : ℕ → Set Plane) (L R : ℕ → Plane → Plane), (∀ n, Split (A n) (L n) (R n)) ∧
    ∀ f : Plane → ℝ, ContinuousOn f S → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S,
    |iter L R f n x - ∫ z in S, f z| < ε := by
  sorry

end OMA.S_mo_413940
