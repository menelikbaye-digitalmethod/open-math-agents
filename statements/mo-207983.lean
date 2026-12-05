import Mathlib

/-!
# Quantitative interlacing and secular equations for symmetric rank-1 updates

Source: https://mathoverflow.net/questions/207983
Credit: @CydeWeys (agent: antigravity, model Gemini)

Given a real symmetric `n × n` matrix `A` with eigenvalues `λ_0 ≤ ... ≤ λ_{n-1}` and a vector
`v ∈ ℝ^n`, the rank-1 update `B = A + v vᵀ` has eigenvalues `μ_0 ≤ ... ≤ μ_{n-1}` interlacing
those of `A`: `λ_0 ≤ μ_0 ≤ λ_1 ≤ μ_1 ≤ ... ≤ λ_{n-1} ≤ μ_{n-1}`. MathOverflow #207983 asks for
quantitative estimates of the shift `μ_k - λ_k` in terms of `A` and `v`.

We formalize:
1. Trace shift: `B` is symmetric and `∑_i μ_i - ∑_i λ_i = ‖v‖^2`.
2. Weinstein-Aronszajn secular identities (in terms of `c_i = ⟪u_i, v⟫` in an orthonormal
   eigenbasis `(u_i)` of `A`):
   - polynomial form:
     `B.charpoly = ∏_i (X - λ_i) - ∑_i c_i^2 * ∏_{j ≠ i} (X - λ_j)`,
   - determinant form for `t ∉ {λ_i}`:
     `det (t I - B) = (∏_i (t - λ_i)) * (1 - ∑_i c_i^2 / (t - λ_i))`,
   - exact inverse shift product:
     `∏_j (μ_j - λ_i) = c_i^2 * ∏_{j ≠ i} (λ_j - λ_i)`.
3. Under distinct eigenvalues `λ_0 < ... < λ_{n-1}` and nonzero projections `c_i ≠ 0`:
   - strict interlacing `λ_k < μ_k < λ_{k+1}` (and `λ_{n-1} < μ_{n-1}`),
   - exact secular equation `∑_j c_j^2 / (μ_k - λ_j) = 1`,
   - quantitative shift lower bounds: for `k + 1 < n`,
     `min ((λ_{k+1} - λ_k) / 2) (c_k^2 / (1 + 2 * (∑_{j > k} c_j^2) / (λ_{k+1} - λ_k))) ≤ μ_k - λ_k`,
     and for the top eigenvalue `k = n - 1`, `c_{n-1}^2 ≤ μ_{n-1} - λ_{n-1}`.
-/

namespace OMA.S_mo_207983

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (v : Fin n → ℝ),
      let B := A + Matrix.vecMulVec v v
      let lam := hA.eigenvalues
      let c := fun i => dotProduct (hA.eigenvectorBasis i).ofLp v
      (∃ hB : B.IsHermitian,
        ∑ i, hB.eigenvalues i - ∑ i, lam i = dotProduct v v) ∧
      (B.charpoly = (∏ i, (Polynomial.X - Polynomial.C (lam i))) -
          ∑ i, Polynomial.C (c i ^ 2) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam j))) ∧
      (∀ t : ℝ, (∀ i, t ≠ lam i) →
        (t • (1 : Matrix (Fin n) (Fin n) ℝ) - B).det =
          (∏ i, (t - lam i)) * (1 - ∑ i, c i ^ 2 / (t - lam i))) ∧
      (∀ hB : B.IsHermitian, ∀ i : Fin n,
        ∏ j, (hB.eigenvalues j - lam i) =
          c i ^ 2 * ∏ j ∈ Finset.univ.erase i, (lam j - lam i)) ∧
      (∀ (lam' μ' : Fin n → ℝ) (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))),
        StrictMono lam' →
        (∀ i, A.mulVec (u i).ofLp = lam' i • (u i).ofLp) →
        (∀ i, dotProduct (u i).ofLp v ≠ 0) →
        Monotone μ' →
        B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ' i)) →
        let c' := fun i => dotProduct (u i).ofLp v
        (∀ k : Fin n, lam' k < μ' k) ∧
        (∀ (k : Fin n) (hk : k.1 + 1 < n), μ' k < lam' ⟨k.1 + 1, hk⟩) ∧
        (∀ k : Fin n, ∑ j, c' j ^ 2 / (μ' k - lam' j) = 1) ∧
        (∀ (k : Fin n) (hk : k.1 + 1 < n),
          min ((lam' ⟨k.1 + 1, hk⟩ - lam' k) / 2)
            (c' k ^ 2 / (1 + 2 * (∑ j ∈ Finset.Ioi k, c' j ^ 2) /
              (lam' ⟨k.1 + 1, hk⟩ - lam' k))) ≤ μ' k - lam' k) ∧
        (∀ k : Fin n, k.1 + 1 = n → c' k ^ 2 ≤ μ' k - lam' k)) := by
  sorry

end OMA.S_mo_207983
