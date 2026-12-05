import Mathlib

/-!
# MathOverflow 419577: quasi-Banach function spaces are subspace of L_p

Source: https://mathoverflow.net/questions/419577
Credit: @YevhenDiachenko0

Every quasi-Banach rearrangement-invariant function space on `[0,1]` lies in `L_p[0,1]` for some
`p > 0`; the asker asks whether the same holds for general (not rearrangement-invariant)
quasi-Banach function spaces, e.g. quasi-Banach lattices of functions on `[0,1]`.
We state: every quasi-Banach function space `X` on `[0,1]` (with Lebesgue measure) is contained
in `L_p[0,1]` for some `p > 0`. A quasi-Banach function space is encoded by `IsQBFS X N`: `X` is a
linear space of (a.e.-strongly) measurable functions on `[0,1]` containing the constant `1`,
`N` is a quasi-norm on `X` (`N f = 0` iff `f = 0` a.e., `N (c f) = |c| N f`,
`N (f + g) ≤ K (N f + N g)` for some `K ≥ 1`), `X` is an order ideal with monotone quasi-norm
(`|g| ≤ |f|` a.e., `f ∈ X`, `g` measurable imply `g ∈ X` and `N g ≤ N f`), and `X` is complete
(every `N`-Cauchy sequence in `X` converges in `N` to an element of `X`). Functions are compared
with respect to Lebesgue measure restricted to `[0,1]`; `MemLp f (ENNReal.ofReal p)` is
membership in `L_p[0,1]`.
-/

namespace OMA.S_mo_419577

open MeasureTheory

/-- Lebesgue measure on `[0,1]`. -/
noncomputable abbrev μ01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `X` with the functional `N` is a quasi-Banach function space (quasi-Banach lattice of
measurable functions) on `[0,1]`. -/
def IsQBFS (X : Set (ℝ → ℝ)) (N : (ℝ → ℝ) → ℝ) : Prop :=
  (∀ f ∈ X, AEStronglyMeasurable f μ01) ∧
  (0 : ℝ → ℝ) ∈ X ∧ (∀ f ∈ X, ∀ g ∈ X, f + g ∈ X) ∧ (∀ c : ℝ, ∀ f ∈ X, c • f ∈ X) ∧
  (∀ f ∈ X, 0 ≤ N f) ∧ (∀ f ∈ X, (N f = 0 ↔ f =ᵐ[μ01] 0)) ∧
  (∀ c : ℝ, ∀ f ∈ X, N (c • f) = |c| * N f) ∧
  (∃ K : ℝ, 1 ≤ K ∧ ∀ f ∈ X, ∀ g ∈ X, N (f + g) ≤ K * (N f + N g)) ∧
  (∀ f ∈ X, ∀ g : ℝ → ℝ, AEStronglyMeasurable g μ01 → (∀ᵐ x ∂μ01, |g x| ≤ |f x|) →
    g ∈ X ∧ N g ≤ N f) ∧
  (∀ u : ℕ → ℝ → ℝ, (∀ n, u n ∈ X) →
    (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, N (u m - u n) < ε) →
    ∃ g ∈ X, Filter.Tendsto (fun n => N (u n - g)) Filter.atTop (nhds 0)) ∧
  (fun _ => (1 : ℝ)) ∈ X

theorem main : ∀ (X : Set (ℝ → ℝ)) (N : (ℝ → ℝ) → ℝ), IsQBFS X N →
    ∃ p : ℝ, 0 < p ∧ ∀ f ∈ X, MemLp f (ENNReal.ofReal p) μ01 := by
  sorry

end OMA.S_mo_419577
