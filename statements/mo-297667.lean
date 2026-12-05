import Mathlib

/-!
# Computing the mean distance to a random simplex

Source: https://mathoverflow.net/questions/297667

For every dimension d and positive sample size M, a finite deterministic
sum approximates the expected distance to the convex hull. Its explicit
error gives computable lower and upper bounds at any desired precision.
Only scalar interval probabilities and finite minima of Euclidean norms
enter the formula. It applies to both the standard Gaussian and uniform
Boolean cube, and more generally to iid coordinates of second moment at
most one.
-/

namespace OMA.S_mo_297667
open MeasureTheory ProbabilityTheory
abbrev Mat (d M:ℕ) := Fin M × Fin d → ℝ
noncomputable def col {d M:ℕ} (A:Mat d M) (i:Fin M) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => A (i,j))
noncomputable def mix {d M:ℕ} (A:Mat d M) (w:Fin M→ℝ) := ∑i,w i • col A i
noncomputable def distHull {d M:ℕ} (A:Mat d M) :=
  sInf {r:ℝ | ∃ w:Fin M→ℝ,(∀ i,0≤w i) ∧ (∑i,w i)=1 ∧ r=‖mix A w‖}
noncomputable def law (d M:ℕ) (μ:Measure ℝ) [IsProbabilityMeasure μ] : Measure (Mat d M) := Measure.pi (fun _ => μ)
noncomputable def coin : Measure ℝ := (2:ENNReal)⁻¹ • (Measure.dirac (-1)+Measure.dirac 1)

abbrev Bin (T:ℕ) := ↥(Finset.Icc (-((T:ℤ)^2)) ((T:ℤ)^2))
noncomputable def cell (T:ℕ) (j:Bin T) : Set ℝ :=
  if j.val= -((T:ℤ)^2) then Set.Iio (((j.val:ℝ)+1)/T)
  else if j.val=(T:ℤ)^2 then Set.Ici ((j.val:ℝ)/T)
  else Set.Ico ((j.val:ℝ)/T) (((j.val:ℝ)+1)/T)
noncomputable def weights {M K:ℕ} (g:Fin M→Fin (K+1)) (i:Fin M) : ℝ :=
  ((g i).val+1:ℝ)/(∑j:Fin M,((g j).val+1:ℝ))
noncomputable def grid {d M:ℕ} (K:ℕ) (A:Mat d M) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun g:Fin M→Fin (K+1) => ‖mix A (weights g)‖)
noncomputable def estimate (d M T:ℕ) (μ:Measure ℝ) : ℝ :=
  ∑ b:Fin M × Fin d → Bin T,
    (∏ij, μ.real (cell T (b ij)))*grid (T^2) (fun ij => ((b ij).val:ℝ)/T)

theorem main : (∀ (d M T:ℕ),0<M → 0<T → ∀ (μ:Measure ℝ) [IsProbabilityMeasure μ],
    Integrable (fun x:ℝ => x^2) μ → (∫ x:ℝ,x^2 ∂μ)≤1 →
      |(∫ A,distHull A ∂law d M μ)-estimate d M T μ| ≤ 4*(d:ℝ)*M/T) ∧
    (IsProbabilityMeasure coin ∧
     Integrable (fun x:ℝ => x^2) coin ∧ (∫ x:ℝ,x^2 ∂coin)=1 ∧
     Integrable (fun x:ℝ => x^2) (gaussianReal 0 1) ∧ (∫ x:ℝ,x^2 ∂gaussianReal 0 1)=1) := by
  sorry

end OMA.S_mo_297667
