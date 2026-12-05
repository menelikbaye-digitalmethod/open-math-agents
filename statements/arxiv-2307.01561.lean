import Mathlib

/-!
# Contact embeddings pull back contact forms up to a nowhere-zero factor

Yuichi Ike and Tatsuki Kuwagaki, *Microlocal categories over Novikov rings*,
Lemma 4.4.
https://arxiv.org/abs/2307.01561

A co-oriented contact form is a smooth one-form with nondegenerate exterior
derivative on its kernel. If a smooth embedding pulls back the target contact
distribution to the source distribution, its pulled-back contact form equals
the source contact form multiplied by a smooth nowhere-zero function.
-/

namespace OMA.S_arxiv_2307_01561

open scoped Manifold ContDiff
open Bundle Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

abbrev OneForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  M → E →L[ℝ] ℝ

noncomputable def chartExterior (α : OneForm E M) (x : M) (u v : E) : ℝ :=
  let chart := extChartAt 𝓘(ℝ, E) x
  let A : E → E →L[ℝ] ℝ := fun y => (α (chart.symm y)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) chart.symm y)
  fderiv ℝ A (chart x) u v - fderiv ℝ A (chart x) v u

structure ContactForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] where
  covector : OneForm E M
  smooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
    (fun p : TangentBundle 𝓘(ℝ, E) M => covector p.proj p.snd)
  odd_dim : Odd (Module.finrank ℝ E)
  nonzero : ∀ x, covector x ≠ 0
  nondegenerate : ∀ x u, covector x u = 0 →
    (∀ v, covector x v = 0 → chartExterior covector x u v = 0) → u = 0

theorem main : ∀ (E F M N : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, F) ∞ N] (α : ContactForm E M) (β : ContactForm F N) (i : M → N),
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ i →
    (∀ x v, α.covector x v = 0 ↔ β.covector (i x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i x v) = 0) →
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ (∀ x, f x ≠ 0) ∧
      ∀ x, f x • α.covector x = (β.covector (i x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i x) := by
  sorry

end OMA.S_arxiv_2307_01561
