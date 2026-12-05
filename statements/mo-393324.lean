import Mathlib

/-!
# Zariski density for certain subsemigroups

Source: https://mathoverflow.net/questions/393324
Credit: Sudharsan Rajendiran

Let Γ be a Zariski-dense subgroup of GL(d, ℝ), let δ be the abscissa of convergence of the
Poincaré-type series Σ_{x ∈ Γ} e^{-s log ‖x‖} = Σ_{x ∈ Γ} ‖x‖^{-s}, and suppose this series
diverges at s = δ. If N is a subsemigroup of Γ with Σ_{x ∈ N} ‖x‖^{-δ} = ∞, is N Zariski dense
in GL(d, ℝ)? The asker writes that this feels like it should be true; we state the positive
answer.

Formalization conventions:
* ‖x‖ is the Frobenius norm of the matrix x; all norms on matrices are equivalent, so the
  abscissa of convergence and the divergence conditions do not depend on this choice.
* Series of nonnegative terms are summed in ENNReal (value ⊤ means divergence).
* The abscissa δ is the infimum of the set of s at which the series over Γ converges; we assume
  this set is nonempty (δ is a finite real number), as implicit in the question.
* A set S ⊆ GL(d, ℝ) is Zariski dense iff every polynomial in the d² matrix entries that
  vanishes on S vanishes on all of GL(d, ℝ) (the coordinate ring of GL(d, ℝ) is the
  localisation of this polynomial ring at the determinant, so this is equivalent).
-/

namespace OMA.S_mo_393324

/-- The Frobenius norm of an invertible real matrix. -/
noncomputable def nrm {d : ℕ} (g : Matrix.GeneralLinearGroup (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ((g : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2)

/-- The series Σ_{x ∈ S} ‖x‖^{-s}, valued in ENNReal. -/
noncomputable def series {d : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) (s : ℝ) :
    ENNReal :=
  ∑' x : S, ENNReal.ofReal (nrm (x : Matrix.GeneralLinearGroup (Fin d) ℝ) ^ (-s))

/-- The set of exponents at which the series over S converges. -/
def convSet {d : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) : Set ℝ :=
  {s | series S s < ⊤}

/-- The abscissa of convergence. -/
noncomputable def abscissa {d : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) : ℝ :=
  sInf (convSet S)

/-- Zariski density in GL(d, ℝ): every polynomial in the matrix entries vanishing on S
vanishes on all of GL(d, ℝ). -/
def ZDense {d : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) : Prop :=
  ∀ p : MvPolynomial (Fin d × Fin d) ℝ,
    (∀ g ∈ S, MvPolynomial.eval
      (fun ij : Fin d × Fin d => (g : Matrix (Fin d) (Fin d) ℝ) ij.1 ij.2) p = 0) →
    ∀ g : Matrix.GeneralLinearGroup (Fin d) ℝ, MvPolynomial.eval
      (fun ij : Fin d × Fin d => (g : Matrix (Fin d) (Fin d) ℝ) ij.1 ij.2) p = 0

theorem main :
    ∀ (d : ℕ) (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
      (N : Subsemigroup (Matrix.GeneralLinearGroup (Fin d) ℝ)),
      ZDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) →
      (convSet (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))).Nonempty →
      series (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))
        (abscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) = ⊤ →
      (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) ⊆ Γ →
      series (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))
        (abscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) = ⊤ →
      ZDense (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) := by
  sorry

end OMA.S_mo_393324
