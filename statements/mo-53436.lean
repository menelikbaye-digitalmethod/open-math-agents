import Mathlib

/-! Igor Rivin, “Asymptotic rearrangement”, https://mathoverflow.net/q/53436 (2011).
This answers the order-of-growth alternative with a sufficient condition on the
numbering of the second set: some fixed positive fraction of the first `n`
ranks is fixed for every `n`. The other ranks can be reordered arbitrarily.
Both input sets are enumerated in increasing order before the permutation is
applied. `A L` and `B L` are their actual strict sublevel counts (specified by
cutting the ordered enumerations); the output counts distinct values, not
indices. We assert two-sided constant-factor growth, not a limiting ratio or
a classification of permissible permutations. Formalization: AndrewG179. -/
namespace OMA.S_mo_53436
open Filter
open scoped Topology

noncomputable def hits (σ : Equiv.Perm ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => σ i = i)

noncomputable def sumCount (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A : ℝ → ℕ) (L : ℝ) : ℕ := by
  classical
  exact (((Finset.range (A L)).filter (fun i => a i + b (σ i) < L)).image
    (fun i => a i + b (σ i))).card

theorem main : ∀ (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A B : ℝ → ℕ) (α : ℝ),
    0 < α → StrictMono a → StrictMono b → (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ L i, a i < L ↔ i < A L) → (∀ L i, b i < L ↔ i < B L) →
    Tendsto (fun L => (A L : ℝ) / L ^ α) atTop (𝓝 1) →
    Tendsto (fun L => (B L : ℝ) / L ^ α) atTop (𝓝 1) →
    (∃ d : ℕ, 0 < d ∧ ∀ n, n ≤ d * (hits σ n).card) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      c * L ^ α ≤ (sumCount a b σ A L : ℝ) ∧ (sumCount a b σ A L : ℝ) ≤ C * L ^ α := by
  sorry

end OMA.S_mo_53436
