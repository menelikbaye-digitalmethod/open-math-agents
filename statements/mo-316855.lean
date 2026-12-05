import Mathlib

namespace OMA.S_mo_316855

/-- One-based grid coordinate in the chain of blocks. -/
def coord {p N : ℕ} (b : Fin p) (i : Fin N) : ℕ := b.val*N+i.val+1

def barrier (p N : ℕ) (t : ℕ) : ℝ := (t:ℝ)*((p*N+1:ℕ)- (t:ℝ))

noncomputable def green {N : ℕ} (h : ℝ) (i j : Fin N) : ℝ :=
  -h * ((min i.val j.val:ℕ)+1:ℝ) * ((N:ℝ) - (max i.val j.val:ℕ)) / ((N:ℝ)+1)

/-- Coordinate action of J ⊗ (Ghat What) + I ⊗ Hhat.
The two exterior grid values of v are zero. -/
noncomputable def action {d p N : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (h : ℝ)
    (w : Fin N → ℝ) (v : Fin d → ℕ → ℂ) (a : Fin d) (b : Fin p) (i : Fin N) : ℂ :=
  (((N:ℝ)-i.val)/((N:ℝ)+1):ℝ) * v a (b.val*N) +
  (((i.val:ℝ)+1)/((N:ℝ)+1):ℝ) * v a (b.val*N+N+1) +
  ∑ k, (J a k : ℂ) * ∑ j, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)

/-- A finite test on J, the Green matrix and the diagonal weights that puts
every complex eigenvalue of the full block matrix in the open unit disk. -/
theorem main : ∀ d p N : ℕ, 0 < d → 0 < p → 0 < N → ∀ h : ℝ, 0 < h →
    ∀ (J : Matrix (Fin d) (Fin d) ℝ) (w : Fin N → ℝ),
    (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 →
    (∀ (a : Fin d) (b : Fin p) (i : Fin N),
      (∑ k, |J a k|) * (∑ j, |green h i j| * w j * barrier p N (coord b j)) <
        ((i.val:ℝ)+1)*((N:ℝ)-i.val)) →
    ∀ (z : ℂ) (v : Fin d → ℕ → ℂ), (∀ a, v a 0 = 0 ∧ v a (p*N+1) = 0) →
    (∃ (a : Fin d) (b : Fin p) (i : Fin N), v a (coord b i) ≠ 0) →
    (∀ (a : Fin d) (b : Fin p) (i : Fin N),
      z * v a (coord b i) = action J h w v a b i) → ‖z‖ < 1 := by sorry

end OMA.S_mo_316855
