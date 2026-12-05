import Mathlib

/-!
# Eigenvectors and Spectral Structure of Symmetric Positive Definite Toeplitz Matrices

Source: https://mathoverflow.net/questions/191145 (Sodalite, 19 December 2014).

The question asks for the structural and algorithmic theory governing the eigenvectors and full
eigendecomposition of an `n × n` real symmetric positive definite Toeplitz matrix
`T_n(t)_{ij} = t_{|i - j|}`, including its relation to circulant embeddings, FFTs, exact
eigenvector families, asymptotic Fourier approximation, and matrix inversion.

The formalization establishes five core pillars:
1. **Cantoni–Butler (1976) Centrosymmetry & Half-Size Block-Diagonal Reduction:**
   Every symmetric Toeplitz matrix commutes with the exchange matrix `J_n` (`J_nᵀ = J_n`,
   `J_n² = I`). Its symmetric (`J_n v = v`) and skew-symmetric (`J_n v = -v`) subspaces are
   orthogonal `T`-invariant complements; every simple eigenvalue has an eigenvector of pure parity;
   every symmetric Toeplitz matrix admits a full orthonormal eigenbasis of symmetric and
   skew-symmetric eigenvectors; and for even size `2 m`, the explicit orthogonal matrix
   `Q = (1 / √2) [I_m, I_m; J_m, -J_m]` block-diagonalizes `T_{2m}` into `diag(A + B J_m, A - B J_m)`,
   preserving both symmetry and positive definiteness on the two half-size blocks.
2. **Exact Closed-Form Tridiagonal SPD Toeplitz Eigendecomposition (DST-I Basis):**
   For every `n` and `a, b ∈ ℝ`, the DST-I sine vectors
   `v_k(j) = √(2 / (n + 1)) sin((k + 1)(j + 1) π / (n + 1))` form an exact orthonormal eigenbasis
   of the tridiagonal symmetric Toeplitz matrix `T_tri(n, a, b)` with exact eigenvalues
   `λ_k = a + 2 b cos((k + 1) π / (n + 1))`, Cantoni–Butler parity `J_n v_k = (-1)^k v_k`, and
   exact positive-definiteness criterion `T_tri(n, a, b) ≻ 0 ↔ 2 |b| cos(π / (n + 1)) < a`.
3. **Circulant Embedding & Unitary DFT Diagonalization:**
   Every `n × n` symmetric Toeplitz matrix embeds as the leading `n × n` principal submatrix of a
   `(2 n) × (2 n)` real symmetric circulant matrix, and every `m × m` complex circulant matrix is
   unitarily diagonalized by the normalized DFT matrix `F_m` (`F_mᴴ C F_m = diag(ĉ)`).
4. **Szegő Symbol Quadratic-Form Enclosure & Quantitative DFT Approximate-Eigenvector Bound:**
   For Wiener-class sequences (`∑ |t_r| < ∞`) with real even `1`-periodic symbol
   `f(θ) = t_0 + 2 ∑_{r ≥ 1} t_r cos(2 π r θ)`, the exact Szegő quadratic-form identity yields
   eigenvalue enclosure `m ≤ λ ≤ M` whenever `m ≤ f ≤ M` (and strict positive definiteness for all
   `n` whenever `f > 0`). Moreover, the normalized DFT modes `e_k(j) = n^{-1/2} exp(2 π i k j / n)`
   satisfy the explicit `O(1 / √n)` approximate-eigenvector residual bounds
   `‖T_n e_k - f_n(k / n) e_k‖₂ ≤ (2 / √n) ∑_{r=1}^{n-1} √r |t_r|` unconditionally and
   `‖T_n e_k - f(k / n) e_k‖₂ ≤ (2 / √n) ∑_{r=0}^∞ √r |t_r|` when `∑ √r |t_r| < ∞`.
5. **Persymmetry of `T⁻¹` & Non-Toeplitz Inverse Counterexample:**
   For every invertible symmetric Toeplitz matrix `T`, `T⁻¹` is symmetric and persymmetric
   (`J T⁻¹ J = T⁻¹`), yet there exists a `3 × 3` SPD Toeplitz matrix whose inverse is not Toeplitz.
-/

namespace OMA.S_mo_191145

open Matrix

/-- Real `n × n` symmetric Toeplitz matrix with entry `(i, j) ↦ t (Nat.dist i j)`. -/
def symToeplitz (n : ℕ) (t : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => t (Nat.dist i.val j.val)

/-- The `n × n` reversal (exchange) matrix `J_n` with `1`s on the anti-diagonal. -/
def exchangeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.rev = j then 1 else 0

/-- A vector `v ∈ ℝⁿ` is symmetric (even under index reversal) when `J_n v = v`. -/
def IsSymVec {n : ℕ} (v : Fin n → ℝ) : Prop :=
  exchangeMatrix n *ᵥ v = v

/-- A vector `v ∈ ℝⁿ` is skew-symmetric (odd under index reversal) when `J_n v = -v`. -/
def IsSkewVec {n : ℕ} (v : Fin n → ℝ) : Prop :=
  exchangeMatrix n *ᵥ v = -v

/-- Top-left `m × m` block `A` of `T_{m+m}(t)`. -/
def toeplitzBlockA (m : ℕ) (t : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    symToeplitz (m + m) t (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))

/-- Top-right `m × m` block `B` of `T_{m+m}(t)`. -/
def toeplitzBlockB (m : ℕ) (t : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    symToeplitz (m + m) t (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))

/-- Cantoni–Butler orthogonal matrix `Q = (1 / √2) [I_m, I_m; J_m, -J_m]` on `Fin (m + m)`. -/
noncomputable def cantoniButlerQ (m : ℕ) : Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  Matrix.of fun i j =>
    (1 / Real.sqrt 2) *
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)
        (exchangeMatrix m) (-exchangeMatrix m))
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-- Block-diagonal matrix `diag(A + B J_m, A - B J_m)` on `Fin (m + m)`. -/
def cantoniButlerDiag (m : ℕ) (t : ℕ → ℝ) : Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  Matrix.of fun i j =>
    (Matrix.fromBlocks
      (toeplitzBlockA m t + toeplitzBlockB m t * exchangeMatrix m) 0
      0 (toeplitzBlockA m t - toeplitzBlockB m t * exchangeMatrix m))
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-- Coefficient sequence of a tridiagonal symmetric Toeplitz matrix with diagonal `a` and
first sub/superdiagonal `b`. -/
def tridiagSeq (a b : ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then a else if k = 1 then b else 0

/-- Normalized DST-I sine eigenvector `v_k(j) = √(2 / (n + 1)) sin((k + 1)(j + 1) π / (n + 1))`. -/
noncomputable def dstVec (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  fun j =>
    Real.sqrt (2 / ((n : ℝ) + 1)) *
      Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))

/-- Exact eigenvalue `λ_k = a + 2 b cos((k + 1) π / (n + 1))` of `T_tri(n, a, b)`. -/
noncomputable def dstEig (n : ℕ) (a b : ℝ) (k : Fin n) : ℝ :=
  a + 2 * b * Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))

/-- Circulant matrix on `Fin m` with first column `c`: entry `(i, j)` is `c (i - j)`. -/
def circulant {R : Type*} {m : ℕ} (c : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => c (i - j)

/-- Symmetric `2 n`-vector embedding `symToeplitz n t` into a `(2 n) × (2 n)` symmetric circulant
matrix. -/
def circEmbedSeq (n : ℕ) (t : ℕ → ℝ) : Fin (2 * n) → ℝ :=
  fun r => if r.val ≤ n then t r.val else t (2 * n - r.val)

/-- Normalized unitary DFT matrix `(F_m)_{jk} = m^{-1/2} exp(2 π i j k / m)`. -/
noncomputable def dftMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k =>
    ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (m : ℝ)))

/-- Discrete Fourier eigenvalue `ĉ_k = ∑_r c_r exp(-2 π i r k / m)` of a circulant matrix. -/
noncomputable def circulantEig {m : ℕ} (c : Fin m → ℂ) (k : Fin m) : ℂ :=
  ∑ r : Fin m,
    c r * Complex.exp (-(2 * Real.pi * Complex.I * ((r.val : ℝ) * (k.val : ℝ) / (m : ℝ))))

/-- Real even `1`-periodic Szegő symbol `f(θ) = t_0 + 2 ∑_{r ≥ 1} t_r cos(2 π r θ)`. -/
noncomputable def szegoSymbol (t : ℕ → ℝ) (θ : ℝ) : ℝ :=
  t 0 + 2 * ∑' r : ℕ, t (r + 1) * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * θ)

/-- Truncated Szegő symbol `f_n(θ) = t_0 + 2 ∑_{1 ≤ r < n} t_r cos(2 π r θ)`. -/
noncomputable def truncSymbol (n : ℕ) (t : ℕ → ℝ) (θ : ℝ) : ℝ :=
  t 0 + 2 * ∑ r ∈ Finset.Ico 1 n, t r * Real.cos (2 * Real.pi * (r : ℝ) * θ)

/-- Normalized `k`-th DFT mode `e_k(j) = n^{-1/2} exp(2 π i k j / n)` in `ℂⁿ`. -/
noncomputable def dftMode (n : ℕ) (k : Fin n) : Fin n → ℂ :=
  fun j =>
    ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (j.val : ℝ) / (n : ℝ)))

/-- Euclidean `ℓ²` norm of a vector in `ℂⁿ`. -/
noncomputable def l2NormC {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2)

/-- Comprehensive spectral characterization of symmetric positive definite Toeplitz matrices. -/
theorem main :
    -- Part 1: Cantoni–Butler centrosymmetry, parity eigenbasis, and half-size block-diagonalization
    (∀ (n : ℕ) (t : ℕ → ℝ),
      let J := exchangeMatrix n
      let T := symToeplitz n t
      Jᵀ = J ∧ J * J = 1 ∧ Tᵀ = T ∧ J * T = T * J) ∧
    (∀ (n : ℕ) (t : ℕ → ℝ),
      let T := symToeplitz n t
      (∀ u v : Fin n → ℝ, IsSymVec u → IsSkewVec v → dotProduct u v = 0) ∧
      (∀ v : Fin n → ℝ, IsSymVec v → IsSymVec (T *ᵥ v)) ∧
      (∀ v : Fin n → ℝ, IsSkewVec v → IsSkewVec (T *ᵥ v)) ∧
      (∀ v : Fin n → ℝ, ∃ v_sym v_skew : Fin n → ℝ,
        IsSymVec v_sym ∧ IsSkewVec v_skew ∧ v = v_sym + v_skew) ∧
      (∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → T *ᵥ v = μ • v →
        (∀ u : Fin n → ℝ, T *ᵥ u = μ • u → ∃ c : ℝ, u = c • v) →
        IsSymVec v ∨ IsSkewVec v) ∧
      (∃ (μ : Fin n → ℝ) (u : Fin n → (Fin n → ℝ)),
        (∀ a b : Fin n, dotProduct (u a) (u b) = if a = b then 1 else 0) ∧
        (∀ a : Fin n, T *ᵥ u a = μ a • u a) ∧
        (∀ a : Fin n, IsSymVec (u a) ∨ IsSkewVec (u a)))) ∧
    (∀ (m : ℕ) (t : ℕ → ℝ),
      let Q := cantoniButlerQ m
      let A := toeplitzBlockA m t
      let B := toeplitzBlockB m t
      let Jm := exchangeMatrix m
      Qᵀ * Q = 1 ∧
      Q * Qᵀ = 1 ∧
      Qᵀ * symToeplitz (m + m) t * Q = cantoniButlerDiag m t ∧
      (A + B * Jm)ᵀ = A + B * Jm ∧
      (A - B * Jm)ᵀ = A - B * Jm ∧
      ((symToeplitz (m + m) t).PosDef → (A + B * Jm).PosDef ∧ (A - B * Jm).PosDef)) ∧
    -- Part 2: Exact DST-I eigendecomposition and positive-definiteness criterion for tridiagonal Toeplitz
    (∀ (n : ℕ) (a b : ℝ),
      (∀ k : Fin n, symToeplitz n (tridiagSeq a b) *ᵥ dstVec n k = dstEig n a b k • dstVec n k) ∧
      (∀ k l : Fin n, dotProduct (dstVec n k) (dstVec n l) = if k = l then 1 else 0) ∧
      (∀ k : Fin n, exchangeMatrix n *ᵥ dstVec n k = ((-1 : ℝ) ^ k.val) • dstVec n k) ∧
      (1 ≤ n →
        ((symToeplitz n (tridiagSeq a b)).PosDef ↔
          2 * |b| * Real.cos (Real.pi / ((n : ℝ) + 1)) < a))) ∧
    -- Part 3: Circulant embedding and unitary DFT diagonalization
    (∀ (n : ℕ) (t : ℕ → ℝ), 1 ≤ n →
      let C := circulant (circEmbedSeq n t)
      Cᵀ = C ∧
      ∀ i j : Fin n,
        C ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = symToeplitz n t i j) ∧
    (∀ (m : ℕ) (c : Fin m → ℂ), 1 ≤ m →
      let F := dftMatrix m
      Fᴴ * F = 1 ∧
      F * Fᴴ = 1 ∧
      Fᴴ * circulant c * F = Matrix.diagonal (circulantEig c)) ∧
    -- Part 4: Szegő quadratic-form enclosure and quantitative DFT approximate-eigenvector bounds
    (∀ (t : ℕ → ℝ), Summable (fun r : ℕ => |t r|) →
      (∀ (n : ℕ) (v : Fin n → ℝ),
        dotProduct v (symToeplitz n t *ᵥ v) =
          ∫ θ in (0 : ℝ)..1, szegoSymbol t θ *
            ‖∑ j : Fin n, (v j : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (j.val : ℝ) * θ)‖ ^ 2) ∧
      (∀ (m M : ℝ), (∀ θ ∈ Set.Icc (0 : ℝ) 1, m ≤ szegoSymbol t θ ∧ szegoSymbol t θ ≤ M) →
        ∀ (n : ℕ) (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → symToeplitz n t *ᵥ v = μ • v →
          m ≤ μ ∧ μ ≤ M) ∧
      ((∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < szegoSymbol t θ) →
        ∀ n : ℕ, (symToeplitz n t).PosDef)) ∧
    (∀ (n : ℕ) (t : ℕ → ℝ) (k : Fin n), 1 ≤ n →
      let Tc : Matrix (Fin n) (Fin n) ℂ := (symToeplitz n t).map Complex.ofReal
      let fk : ℂ := (truncSymbol n t ((k.val : ℝ) / (n : ℝ)) : ℂ)
      l2NormC (Tc *ᵥ dftMode n k - fk • dftMode n k) ≤
        (2 / Real.sqrt (n : ℝ)) * ∑ r ∈ Finset.Ico 1 n, Real.sqrt (r : ℝ) * |t r|) ∧
    (∀ (t : ℕ → ℝ), Summable (fun r : ℕ => Real.sqrt (r : ℝ) * |t r|) →
      ∀ (n : ℕ) (k : Fin n), 1 ≤ n →
        let Tc : Matrix (Fin n) (Fin n) ℂ := (symToeplitz n t).map Complex.ofReal
        let fk : ℂ := (szegoSymbol t ((k.val : ℝ) / (n : ℝ)) : ℂ)
        l2NormC (Tc *ᵥ dftMode n k - fk • dftMode n k) ≤
          (2 / Real.sqrt (n : ℝ)) * ∑' r : ℕ, Real.sqrt (r : ℝ) * |t r|) ∧
    -- Part 5: Persymmetry of T⁻¹ and non-Toeplitz inverse counterexample
    (∀ (n : ℕ) (t : ℕ → ℝ),
      let T := symToeplitz n t
      let J := exchangeMatrix n
      IsUnit T.det → T⁻¹ᵀ = T⁻¹ ∧ J * T⁻¹ * J = T⁻¹) ∧
    (∃ t : ℕ → ℝ,
      (symToeplitz 3 t).PosDef ∧
      ¬ ∃ s : ℕ → ℝ, (symToeplitz 3 t)⁻¹ = symToeplitz 3 s) := by
  sorry

end OMA.S_mo_191145
