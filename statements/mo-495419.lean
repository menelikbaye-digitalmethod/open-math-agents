import Mathlib

/-!
# Eigenvalues of a Gaussian covariance matrix with harmonic population spectrum

Source: https://mathoverflow.net/questions/495419

Let W be the Gaussian matrix with row i divided by the square root of M(i+1).
Then WᵀW is the matrix in the question scaled by H_N/(NM). Its eigenvalues
are the listed descending eigenvalues of WWᵀ with the requisite zero padding.
The first probability estimate gives simultaneous squared-error control around
1,1/2,...,1/N. The second controls the empirical mean of the square roots of
the eigenvalues of X_N/M. For comparable dimensions it tends to zero in
probability, giving weak convergence of the empirical spectrum to a point
mass at zero, even as the leading eigenvalues follow the harmonic profile.
-/

namespace OMA.S_mo_495419

open MeasureTheory ProbabilityTheory Matrix Polynomial

abbrev Sample (N M : ℕ) := Fin M → Fin N → ℝ
noncomputable def law (N M : ℕ) : Measure (Sample N M) :=
  Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin N => gaussianReal 0 1))

noncomputable def weight {N : ℕ} (i : Fin N) : ℝ := ((i.val:ℝ)+1)⁻¹
noncomputable def harm (N:ℕ) : ℝ := ∑ i : Fin N, weight i
noncomputable def dataMat {N M : ℕ} (r : Sample N M) : Matrix (Fin N) (Fin M) ℝ :=
  fun i j => Real.sqrt (weight i/(M:ℝ)) * r j i
noncomputable def leftGram {N M : ℕ} (r : Sample N M) := dataMat r * (dataMat r)ᵀ
noncomputable def eig {N M : ℕ} (r : Sample N M) (i : Fin N) : ℝ :=
  (show (leftGram r).IsHermitian by change _ = _; simp [leftGram]).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i)

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ N M : ℕ, 0 < N → 0 < M →
    (∀ r : Sample N M,
      X^N * ((dataMat r)ᵀ * dataMat r).charpoly =
        X^M * ∏ i : Fin N, (X - Polynomial.C (eig r i))) ∧
    ∀ t : ℝ, 0 < t →
      law N M {r | t ≤ ∑ i : Fin N, (eig r i - weight i)^2}
        ≤ ENNReal.ofReal (C * harm N ^ 2 / ((M:ℝ)*t)) ∧
      law N M {r | t ≤ (∑ i : Fin N, Real.sqrt (((N:ℝ)/harm N) * eig r i)) / M}
        ≤ ENNReal.ofReal (2*(N:ℝ)/((M:ℝ)*t*Real.sqrt (harm N))) := by
  sorry

end OMA.S_mo_495419
