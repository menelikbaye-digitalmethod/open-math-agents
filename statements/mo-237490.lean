import Mathlib

/-!
# Can the eigenvalues of X be recovered from those of U?

HCF, MathOverflow 237490, https://mathoverflow.net/questions/237490 (2016,
CC BY-SA 3.0). The explicit eigenvalue question, distinct from the follow-up
about computing a Siegel-space determinant: for fixed positive diagonal R,
are the eigenvalues, counted with multiplicities, of X = A exp(-R)+i B exp(R)
determined by those of the unitary U = A+iB? We use characteristic polynomials
over ℂ and put dⱼ = exp(rⱼ), so the positive rⱼ give exactly dⱼ > 1. The
entries of A and B are the real and imaginary parts of U, respectively.
Paul Garrett's source comment gives a determinant transformation formula,
not such a spectral recovery. Formalization: AndrewG179.
-/
namespace OMA.S_mo_237490

noncomputable def weighted {n : ℕ} (d : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  ((U i j).re / d j : ℝ) + Complex.I * (((U i j).im * d j : ℝ) : ℂ)

theorem main : ∀ (n : ℕ) (d : Fin n → ℝ), (∀ j, 1 < d j) →
    ∀ U V : Matrix (Fin n) (Fin n) ℂ,
    U * U.conjTranspose = 1 → V * V.conjTranspose = 1 →
    U.charpoly = V.charpoly → (weighted d U).charpoly = (weighted d V).charpoly := by sorry

end OMA.S_mo_237490
