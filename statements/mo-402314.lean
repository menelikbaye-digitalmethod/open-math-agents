import Mathlib

namespace OMA.S_mo_402314

open scoped Classical

/-- A sequence `lam : ℕ → ℝ` is the non-increasing enumeration of the positive
eigenvalues of a continuous linear operator `T` (counted with geometric
multiplicity and padded by `0` if there are finitely many positive eigenvalues). -/
def IsOrderedPosEigenvalues {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (lam : ℕ → ℝ) : Prop :=
  Antitone lam ∧ (∀ i : ℕ, 0 ≤ lam i) ∧
    Filter.Tendsto lam Filter.atTop (nhds 0) ∧
    ∀ μ : ℝ, 0 < μ →
      {i : ℕ | lam i = μ}.ncard =
        Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ)

/-- The sum of the top `k` eigenvalues of a compact positive self-adjoint operator `T`
(counted with multiplicity). -/
noncomputable def kyFanTopEigSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (k : ℕ) : ℝ :=
  if h : ∃ lam : ℕ → ℝ, IsOrderedPosEigenvalues T lam
  then ∑ i ∈ Finset.range k, h.choose i
  else 0

/-- A positive semi-definite Mercer kernel `k(x, y) = ∑' i, lam i * phi i x * phi i y`
on a finite measure space `(X, μ)` with `L^2(μ)`-orthonormal uniformly bounded
eigenfunctions `phi i` and summable non-negative eigenvalues `lam i`. -/
structure MercerKernel {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] where
  k : X → X → ℝ
  lam : ℕ → ℝ
  phi : ℕ → X → ℝ
  bound : ℝ
  lam_nonneg : ∀ i : ℕ, 0 ≤ lam i
  lam_summable : Summable lam
  phi_meas : ∀ i : ℕ, MeasureTheory.AEStronglyMeasurable (phi i) μ
  phi_bound : ∀ i : ℕ, ∀ x : X, |phi i x| ≤ bound
  phi_ortho : Orthonormal ℝ fun i : ℕ =>
    ((MeasureTheory.MemLp.of_bound (phi_meas i) bound
      (Filter.Eventually.of_forall (phi_bound i))).toLp (phi i) : MeasureTheory.Lp ℝ 2 μ)
  expansion : ∀ x y : X, HasSum (fun i : ℕ => lam i * phi i x * phi i y) (k x y)

/-- Predicate stating that `T` is the `L^2(μ)` integral operator induced by kernel `k`. -/
def IsKernelOperator {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (k : X → X → ℝ)
    (T : (MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ)) : Prop :=
  ∀ f : MeasureTheory.Lp ℝ 2 μ, ∀ᵐ x ∂μ, (T f) x = ∫ y : X, k x y * f y ∂μ

/-- Ky Fan variational principle and eigenvalue-sum subadditivity for compact positive
self-adjoint Hilbert space operators and Mercer integral kernel operators on `L^2(μ)`. -/
theorem main :
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : H →L[ℝ] H), IsCompactOperator T → T.IsPositive →
        ∃! lam : ℕ → ℝ, IsOrderedPosEigenvalues T lam) ∧
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : H →L[ℝ] H), IsCompactOperator T → T.IsPositive →
        ∀ k : ℕ, (∃ e : Fin k → H, Orthonormal ℝ e) →
          kyFanTopEigSum T k =
            ⨆ e : {e : Fin k → H // Orthonormal ℝ e}, ∑ i : Fin k, inner ℝ (T (e.1 i)) (e.1 i)) ∧
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (A B : H →L[ℝ] H), IsCompactOperator A → A.IsPositive →
        IsCompactOperator B → B.IsPositive →
        IsCompactOperator (A + B) ∧ (A + B).IsPositive ∧
          ∀ k : ℕ, kyFanTopEigSum (A + B) k ≤ kyFanTopEigSum A k + kyFanTopEigSum B k) ∧
    (∀ (X : Type*) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ] (K₁ K₂ : MercerKernel μ),
        ∃! T₁ : (MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ),
          IsCompactOperator T₁ ∧ T₁.IsPositive ∧ IsKernelOperator μ K₁.k T₁ ∧
            ∃! T₂ : (MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ),
              IsCompactOperator T₂ ∧ T₂.IsPositive ∧ IsKernelOperator μ K₂.k T₂ ∧
              IsCompactOperator (T₁ + T₂) ∧ (T₁ + T₂).IsPositive ∧
              IsKernelOperator μ (fun x y => K₁.k x y + K₂.k x y) (T₁ + T₂) ∧
              ∀ k : ℕ, kyFanTopEigSum (T₁ + T₂) k ≤ kyFanTopEigSum T₁ k + kyFanTopEigSum T₂ k) := by
  sorry

end OMA.S_mo_402314
