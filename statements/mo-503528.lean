import Mathlib

/-!
# Polynomial filter on symmetric tridiagonal matrices

Source: https://mathoverflow.net/questions/503528
Credit: @harryxo

For the source's hollow tridiagonal matrix, diagonal shift, and triangular
correction matrix, applying the given polynomial filter to the first coordinate
vector and then applying the correction yields a nonzero multiple of a
principal eigenvector of the shifted matrix. A disproof would give allowed
parameters and a sorted eigenbasis for which the filtered vector fails this.

Formalization notes
* Rows and columns have indices 0 through `l`, using `Fin (l + 1)`.
  Both adjacent diagonals of `base m l` use the source's weights.
* `parameterA` and `parameterB` are the source's real quantities a and b.
  The diagonal addition in `shifted` is the sequence 0, d, ..., l d.
* The strictly increasing list of eigenvalues and a corresponding eigenbasis
  are given as data, as in the question. The last vector is the principal one.
* `filterPolynomial` is the monic polynomial with the prescribed roots.
  This fixes the arbitrary nonzero overall factor and does not affect the
  proportionality assertion.
* The first coordinate vector is `Pi.single 0 1`. The nonzero scalar in
  `main` ensures that the output can be normalized to a principal eigenvector.
-/

namespace OMA.S_mo_503528

open Matrix Polynomial
open scoped Matrix

noncomputable section

def offDiagonal (m k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * ((m : ℝ) - k + 1))

def base (m l : ℕ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun i j =>
    (if i.val + 1 = j.val then offDiagonal m j.val else 0) +
    (if j.val + 1 = i.val then offDiagonal m i.val else 0)

def parameterA (s : ℝ) : ℝ := 2 * Real.sqrt (s * (1 - s))

def parameterB (s : ℝ) : ℝ := 2 * s - 1

def shifted (m l : ℕ) (s : ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  base m l + Matrix.diagonal fun i => (i.val : ℝ) * (-2 * parameterB s / parameterA s)

def correction (m l : ℕ) (s : ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun i j =>
    if i ≤ j then
      Real.sqrt ((m.choose i.val : ℝ) / (m.choose j.val : ℝ)) *
        ((m - i.val).choose (j.val - i.val) : ℝ) *
        parameterA s ^ i.val * parameterB s ^ (j.val - i.val)
    else 0

def filterPolynomial (m l : ℕ) (s : ℝ) (eigenvalues : Fin (l + 1) → ℝ) : ℝ[X] :=
  ∏ i : Fin l, (X - C (eigenvalues i.castSucc * parameterA s + (m : ℝ) * parameterB s))

theorem main : ∀ (m l : ℕ) (s : ℝ), l ≤ m → 0 < s → s ≤ 1 / 2 →
    ∀ (eigenvalues : Fin (l + 1) → ℝ)
      (vectors : Module.Basis (Fin (l + 1)) ℝ (Fin (l + 1) → ℝ)),
    StrictMono eigenvalues →
    (∀ i, shifted m l s *ᵥ vectors i = eigenvalues i • vectors i) →
    ∃ c : ℝ, c ≠ 0 ∧
      correction m l s *ᵥ ((aeval (base m l) (filterPolynomial m l s eigenvalues)) *ᵥ
        Pi.single 0 1) = c • vectors (Fin.last l) := by
  sorry

end

end OMA.S_mo_503528
