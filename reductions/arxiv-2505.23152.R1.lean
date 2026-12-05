import OMAStatements.S_arxiv_2505_23152

open Filter Matrix
open scoped Kronecker MatrixOrder Topology

namespace OMA.R_arxiv_2505_23152_R1

/-- Reverse sweep orders make the covariance operator symmetric. Its norm
controls the limiting rate because the squared-norm mean is its orbit's trace. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    ∀ (x : Fin n → ℝ), x ≠ 0 →
      let sweep (y : Fin n → ℝ) (p : Equiv.Perm (Fin n)) :=
        (List.ofFn fun i => p i).foldl
          (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
      let squaredNorm (v : Fin n → ℝ) := ∑ i, (v i)^2
      let B := CFC.sqrt A
      let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
        let u := B *ᵥ Pi.single i 1
        1 - vecMulVec u u
      let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
      let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
      ∃ r : ℝ, Tendsto (fun k : ℕ =>
        (((∑ order : Fin k → Equiv.Perm (Fin n),
            squaredNorm ((List.ofFn order).foldl sweep x)) / (n.factorial : ℝ)^k)
          / squaredNorm x)^(1/(k:ℝ))) atTop (𝓝 r) ∧
          r ≤ ‖C.toEuclideanLin.toContinuousLinearMap‖

/-- A finite-dimensional spectral bound on the averaged covariance. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (sigma : ℝ),
    0 < n → (∀ i, A i i = 1) → 0 < sigma → sigma ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) sigma →
    let B := CFC.sqrt A
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤
      max ((1 - 1 / (n : ℝ)) ^ n) ((1 - sigma / (n : ℝ)) ^ (2 * n))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2505_23152.main := by
  intro h₁ h₂ n A hA sigma hn hdiag hpos hle hmin x hx
  obtain ⟨r, hlim, hr⟩ := h₁ n A hA x hx
  exact ⟨r, hlim, hr.trans (h₂ n A hA sigma hn hdiag hpos hle hmin)⟩

end OMA.R_arxiv_2505_23152_R1

