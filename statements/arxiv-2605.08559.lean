import Mathlib

/-!
# Finite-sample reconstruction of convex Lipschitz functionals

Source: https://arxiv.org/abs/2605.08559 (main theorem of the abstract)
Credit: @marcusbuffett

The paper asks whether a convex functional on a separable Hilbert space `H` can be
reconstructed, up to arbitrary uniform accuracy, from finitely many exact point evaluations by a
formula that preserves convexity and Lipschitz regularity, and answers this affirmatively: for
every compact convex `C ⊆ H`, every `L ≥ 0` and every `ε > 0` there is a finite-sample
reconstruction which is convex, `L`-Lipschitz and uniformly `ε`-accurate on `C`.

Formalization: the finite sample set `S ⊆ C` and the reconstruction map `R` are chosen from
`C`, `L` and `ε` only, before the functional. `R` sees a functional only through its values on
`S` (first conjunct). For every functional `ρ` that is convex and `L`-Lipschitz on `C`, the
reconstruction `R ρ` is convex and `L`-Lipschitz on all of `H`, and within `ε` of `ρ` on `C`.
-/

namespace OMA.S_arxiv_2605_08559

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (C : Set H), IsCompact C → Convex ℝ C →
    ∀ (L : NNReal) (ε : ℝ), 0 < ε →
    ∃ S : Finset H, (S : Set H) ⊆ C ∧ ∃ R : (H → ℝ) → H → ℝ,
      (∀ f g : H → ℝ, (∀ s ∈ S, f s = g s) → R f = R g) ∧
      ∀ ρ : H → ℝ, ConvexOn ℝ C ρ → LipschitzOnWith L ρ C →
        ConvexOn ℝ Set.univ (R ρ) ∧ LipschitzWith L (R ρ) ∧
        ∀ x ∈ C, |R ρ x - ρ x| ≤ ε := by
  sorry

end OMA.S_arxiv_2605_08559
