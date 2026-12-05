import Mathlib

/-!
# Uniform convergence almost everywhere under adapted square folds

Source: https://mathoverflow.net/questions/321885 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

The square carries its relative topology and product Lebesgue measure. Bounded
nonnegative functions are represented by real values. The embeddings L and R
are homeomorphisms onto their images and represent the two inverse branches.
The pushforward identities express equal scaling on the two pieces of area
one half. Uniform convergence almost everywhere means uniform convergence
after removing a null set. For sequences the equivalent epsilon formulation
below can use a common null set by taking countably many rational tolerances.
-/

namespace OMA.S_mo_321885
open Set MeasureTheory Topology
open scoped ENNReal

abbrev Square := unitInterval × unitInterval

structure Split (A : Set Square) (L R : Square → Square) : Prop where
  measurable : MeasurableSet A
  leftEmbedding : IsEmbedding L
  rightEmbedding : IsEmbedding R
  leftRange : range L = closure A
  rightRange : range R = Aᶜ
  leftArea : volume (closure A) = 1/2
  rightArea : volume (closure Aᶜ) = 1/2
  leftScale : volume.map L = (2 : ℝ≥0∞) • volume.restrict (closure A)
  rightScale : volume.map R = (2 : ℝ≥0∞) • volume.restrict Aᶜ

noncomputable def iter (L R : ℕ → Square → Square) (f : Square → ℝ) : ℕ → Square → ℝ
  | 0 => f
  | n+1 => fun x => (iter L R f n (L n x) + iter L R f n (R n x))/2

theorem main :
    ∀ f : Square → ℝ, AEMeasurable f volume → (∀ x, 0 ≤ f x) → (∃ M : ℝ, ∀ x, f x ≤ M) →
      (∫ x, f x) = 1 → ∃ (A : ℕ → Set Square) (L R : ℕ → Square → Square),
      (∀ n, Split (A n) (L n) (R n)) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ᵐ x ∂volume, |iter L R f n x - 1| < ε := by
  sorry

end OMA.S_mo_321885
