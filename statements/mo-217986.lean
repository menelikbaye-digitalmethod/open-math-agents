import Mathlib
/-! # Parameter uncertainties in LQR
https://mathoverflow.net/questions/217986

A scalar determinantal level-set test in the plant parameters, clearing the denominator on the nonsingular (in particular stable) Lyapunov domain. The directions can be single-entry matrices. -/
namespace OMA.S_mo_217986
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev I (n : ℕ) := Fin n × Fin n

def coeff {n : ℕ} (F : M n) : Matrix (I n) (I n) ℝ := fun i j =>
  (if j.2 = i.2 then F j.1 i.1 else 0) + (if j.1 = i.1 then F j.2 i.2 else 0)
def vec {n : ℕ} (P : M n) : I n → ℝ := fun i => P i.1 i.2
def cost {n : ℕ} (x : Fin n → ℝ) (p : I n → ℝ) := ∑ i, x i.1 * p i * x i.2

theorem main : ∀ (n m d : ℕ) (A Q : M n) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (R : M m) (E : Fin d → M n) (t : Fin d → ℝ)
    (x : Fin n → ℝ) (J : ℝ),
    let F := A + ∑ k, t k • E k - B * K
    let W := Q + K.transpose * R * K
    let L := coeff F
    L.det ≠ 0 → ((∃ P : M n, F.transpose * P + P * F + W = 0 ∧ cost x (vec P) = J) ↔
      cost x (L.adjugate.mulVec (vec (-W))) = L.det * J) := by sorry
end OMA.S_mo_217986
