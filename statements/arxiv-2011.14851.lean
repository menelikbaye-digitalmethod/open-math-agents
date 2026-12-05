import Mathlib

/-!
# Squaring the ordered terms of the symmetrized chaos kernel

Alexandre Pannier, *Pathwise large deviations for white noise chaos expansions*,
the vanishing cross-term identity in Example 5.3, following (5.8).
https://arxiv.org/abs/2011.14851

For pairwise distinct times, the ordered-simplex indicators attached to
distinct permutations have disjoint support. Thus the square of the sum
of the weighted terms equals the sum of their squares almost everywhere on
the time cube.
-/

namespace OMA.S_arxiv_2011_14851

open MeasureTheory

noncomputable def orderedTerm {n : ℕ} (a x₀ : ℝ → ℝ) (t : ℝ)
    (times : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) : ℝ :=
  open Classical in
  if Monotone (times ∘ σ) ∧ times (σ (Fin.last n)) ≤ t then
    a t * (∏ i : Fin n, a (times (σ i.succ))) * x₀ (times (σ 0))
  else 0

theorem main : ∀ (n : ℕ) (a x₀ : ℝ → ℝ) (t : ℝ),
    ∀ᵐ times : Fin (n + 1) → ℝ ∂volume.restrict (Set.univ.pi fun _ => Set.Icc 0 1),
    (∑ σ : Equiv.Perm (Fin (n + 1)), orderedTerm a x₀ t times σ) ^ 2 =
      ∑ σ : Equiv.Perm (Fin (n + 1)), (orderedTerm a x₀ t times σ) ^ 2 := by
  sorry

end OMA.S_arxiv_2011_14851
