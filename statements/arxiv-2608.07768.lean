import Mathlib

namespace OMA.S_arxiv_2608_07768

open Matrix

/-- Compression of a channel gain to the harmonic coordinates. -/
def compression {h a b : ℕ} (C : Matrix (Fin h) (Fin a) ℝ) (S : Matrix (Fin b) (Fin h) ℝ) :
    Matrix (Fin a) (Fin b) ℝ →ₗ[ℝ] Matrix (Fin h) (Fin h) ℝ where
  toFun K := C * K * S
  map_add' K L := by simp [Matrix.add_mul, Matrix.mul_add]
  map_smul' r K := by simp [Matrix.mul_smul, Matrix.smul_mul]

noncomputable def frobeniusSq {a b : ℕ} (K : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  trace (Kᵀ * K)

/--
Sandro Merino, *From a Scalar Parabolic Oscillator to Topological Thermostats:
Selective Feedback Control of Harmonic Flow Modes*, arXiv:2608.07768v1,
Theorem 8.3 (https://arxiv.org/abs/2608.07768).

With full harmonic actuation and sensing ranks, the gains that compress to
negative scalar damping form a translate of the compression kernel, of
dimension a*b-h*h. The gain formed using the two Gram matrix inverses is
the unique minimum-Frobenius-norm solution.
-/
theorem main : ∀ (e h a b : ℕ)
    (H : Matrix (Fin e) (Fin h) ℝ) (C : Matrix (Fin e) (Fin a) ℝ)
    (S : Matrix (Fin b) (Fin e) ℝ) (κ : ℝ),
    let A := Hᵀ * C
    let B := S * H
    A.rank = h → B.rank = h → 0 < κ →
    let T := compression A B
    let Q : Matrix (Fin h) (Fin h) ℝ := (-κ) • 1
    let Kmin := Aᵀ * (A * Aᵀ)⁻¹ * Q * (Bᵀ * B)⁻¹ * Bᵀ
    T Kmin = Q ∧
      (∀ (R : Matrix (Fin a) (Fin h) ℝ) (L : Matrix (Fin h) (Fin b) ℝ),
        A * R = 1 → L * B = 1 → ∀ K, T K = Q ↔
          ∃ Z ∈ T.ker, K = R * Q * L + Z) ∧
      Module.finrank ℝ T.ker = a * b - h * h ∧
      (∀ K, T K = Q → frobeniusSq Kmin ≤ frobeniusSq K ∧
        (frobeniusSq Kmin = frobeniusSq K → K = Kmin)) := by sorry

end OMA.S_arxiv_2608_07768
