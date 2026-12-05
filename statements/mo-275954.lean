import Mathlib
/-! # Positivity of Hilbert space martingale quadratic covariation
https://mathoverflow.net/questions/275954
-/
namespace OMA.S_mo_275954
open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal

noncomputable def inc {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℝ≥0 → Ω → H) (e : HilbertBasis ℕ ℝ H) (t : ℝ≥0) (w : Ω) (n k i : ℕ) : ℝ :=
  ⟪X (t * (k+1 : ℕ) / 2^n) w - X (t * k / 2^n) w, e i⟫_ℝ

/-- The finite coordinate blocks of the covariation are characterized by dyadic
increment products (subsequence form of convergence uniformly on compacts in
probability). The HS sum is specified by its matrix entries in the given basis. -/
theorem main : ∀ (Ω H : Type*) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → H)
    (A : ℝ≥0 → Ω → H →L[ℝ] H),
    (∀ s : Set Ω, P s = 0 → MeasurableSet[F 0] s) → Martingale X F P →
    (∃ C : ℝ≥0, ∀ t, eLpNorm (X t) 2 P ≤ C) →
    (∀ᵐ w ∂P, X 0 w = 0 ∧ Continuous (fun t => X t w)) →
    (∀ᵐ w ∂P, ∀ t i j, ContinuousAt (fun u => ⟪A u w (e i), e j⟫_ℝ) t) →
    (∀ (t : ℝ≥0) (s : Finset ℕ), ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ w ∂P, ∀ i ∈ s, ∀ j ∈ s, Tendsto (fun l => ∑ k ∈ Finset.range (2^(ns l)),
        inc X e t w (ns l) k i * inc X e t w (ns l) k j) atTop (𝓝 ⟪A t w (e i), e j⟫_ℝ)) →
    ∀ᵐ w ∂P, ∀ t x, 0 ≤ ⟪A t w x, x⟫_ℝ := by sorry
end OMA.S_mo_275954
