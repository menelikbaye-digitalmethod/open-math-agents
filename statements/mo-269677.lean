import Mathlib

/-!
# Lipschitz kernel

Source: https://mathoverflow.net/questions/269677 (tubmaster, 13 May 2017).

On `ℝ²`, consider the probability measure `μ = Leb|_{[0,1]} × δ_0` and the Markov kernel
`d(x, 0) = (1/2) (δ_{(x, f x)} + δ_{(x, -f x)})`. On `[0, 1] × {0}`, the Euclidean distance
between `(x, 0)` and `(y, 0)` is `|x - y|`, and the Kantorovich (1-Wasserstein) distance between
`d(x, 0)` and `d(y, 0)` is `kantorovichDist f x y`.

This theorem gives the exact characterization explaining why a general non-continuous `f` fails
to yield a Lipschitz kernel:
1. For every `f : ℝ → ℝ` and `x, y : ℝ`,
   `kantorovichDist f x y = Real.sqrt ((x - y) ^ 2 + (|f x| - |f y|) ^ 2)`.
2. For any `A ⊆ [0, 1]`, `d` is `1`-Lipschitz on `A` iff `|f|` is constant on `A` (and `d` is
   `1`-Lipschitz on a full-measure subset of `[0, 1]` iff `|f|` is a.e. constant on `[0, 1]`);
   for any `L ≥ 1`, `kantorovichDist f x y ≤ L * |x - y|` iff
   `|(|f x| - |f y|)| ≤ Real.sqrt (L ^ 2 - 1) * |x - y|`.
3. For the discontinuous step function `f = Set.indicator (Set.Icc (1/2 : ℝ) 1) (fun _ => 1)`,
   there is no full-measure subset `A ⊆ [0, 1]` and no constant `L : ℝ` such that
   `kantorovichDist f x y ≤ L * |x - y|` for all `x, y ∈ A`.
-/

namespace OMA.S_mo_269677

/-- The Kantorovich (1-Wasserstein) distance on `ℝ²` between the symmetric two-point measures
`(1/2)(δ_{(x, f x)} + δ_{(x, -f x)})` and `(1/2)(δ_{(y, f y)} + δ_{(y, -f y)})`. -/
noncomputable def kantorovichDist (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, LipschitzWith 1 g ∧
    r = |(g !₂[x, f x] + g !₂[x, -f x]) / 2 - (g !₂[y, f y] + g !₂[y, -f y]) / 2|}

/-- **MathOverflow #269677**: Exact formula for the Kantorovich distance of the symmetric
dilation kernel, characterization of `1`-Lipschitz and `L`-Lipschitz restrictions, and failure for
the indicator of `[1/2, 1]` on every full-measure subset of `[0, 1]`. -/
theorem main :
    (∀ (f : ℝ → ℝ) (x y : ℝ),
      kantorovichDist f x y = Real.sqrt ((x - y) ^ 2 + (|f x| - |f y|) ^ 2)) ∧
    (∀ (f : ℝ → ℝ) (A : Set ℝ), A ⊆ Set.Icc (0 : ℝ) 1 →
      ((∀ x ∈ A, ∀ y ∈ A, kantorovichDist f x y ≤ |x - y|) ↔
        ∀ x ∈ A, ∀ y ∈ A, |f x| = |f y|)) ∧
    (∀ (f : ℝ → ℝ),
      (∃ A ⊆ Set.Icc (0 : ℝ) 1,
        MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ A) = 0 ∧
        ∀ x ∈ A, ∀ y ∈ A, kantorovichDist f x y ≤ |x - y|) ↔
      ∃ c : ℝ, MeasureTheory.volume {x ∈ Set.Icc (0 : ℝ) 1 | |f x| ≠ c} = 0) ∧
    (∀ (f : ℝ → ℝ) (x y L : ℝ), 1 ≤ L →
      (kantorovichDist f x y ≤ L * |x - y| ↔
        |(|f x| - |f y|)| ≤ Real.sqrt (L ^ 2 - 1) * |x - y|)) ∧
    (let f : ℝ → ℝ := Set.indicator (Set.Icc (1 / 2 : ℝ) 1) (fun _ => 1);
      ¬ ∃ (A : Set ℝ) (L : ℝ), A ⊆ Set.Icc (0 : ℝ) 1 ∧
        MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ A) = 0 ∧
        ∀ x ∈ A, ∀ y ∈ A, kantorovichDist f x y ≤ L * |x - y|) := by
  sorry

end OMA.S_mo_269677
