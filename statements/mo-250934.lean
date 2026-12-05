import Mathlib

/-!
# Spectra of the quotient of a directed graph

Source: https://mathoverflow.net/questions/250934 (emcozzo, 28 September 2016).

For an undirected graph `G` and any partition of its vertex set into `m` nonempty blocks,
Haemers' quotient interlacing theorem shows that the spectrum of the quotient matrix `Q(G)`
interlaces the spectrum of `G`, with tight interlacing / Frobenius-norm equality when the
partition is equitable. MathOverflow 250934 asks under what conditions these inclusion and
interlacing results still hold for a directed graph `D` (even when the quotient graph `Q(D)`
itself is undirected).

We formalize the complete four-part answer:
1. **Directed Equitable Spectral Inclusion (no symmetry required):** For an arbitrary real
   `N × N` matrix `M` and surjective partition `π : Fin N → Fin m`, if `π` is row-equitable
   (`M * charMat π = charMat π * Q`), then `Q` is uniquely the unweighted quotient matrix,
   `Q.charpoly ∣ M.charpoly`, every real or complex eigenvalue of `Q` is an eigenvalue of `M`,
   and every eigenvector `x ≠ 0` of `Q` lifts to a nonzero eigenvector `charMat π *ᵥ x` of `M`.
2. **Reversible / Symmetrizable Directed Graph Interlacing:** If `M` is `w`-reversible
   (`W * M = Mᵀ * W` for positive vertex weights `w`, with `w = 1` recovering undirected graphs
   and general `w > 0` covering detailed-balance directed graphs), then the symmetrized matrix
   `H = W^(1/2) M W^(-1/2)` and symmetrized quotient `symQuotMat π w M` are symmetric, have the
   same characteristic polynomials as `M` and `quotMat π w M`, and satisfy Haemers' interlacing
   `λ_M(k) ≤ μ_Q(k) ≤ λ_M(N - m + k)` for every `k : Fin m`.
3. **Exact Equitability Criterion (Frobenius-Norm / Trace-Square Equality):** Under
   `w`-reversibility, `tr(B²) ≤ tr(Pᵀ H² P)` with equality if and only if `π` is row-equitable
   for `M` (`M * charMat π = charMat π * quotMat π w M`).
4. **Explicit 3-Vertex Directed Counterexample:** On the 3-vertex transitive tournament `A₃`
   with partition `V₀ = {0, 2}, V₁ = {1}`, `A₃` has all-real spectrum `{0, 0, 0}`, the quotient
   graph `Sᵀ A₃ S` is symmetric (undirected), yet the quotient matrix `Q₃` has characteristic
   polynomial `(X - 1)(X + 1/2)` with eigenvalues `-1/2 < 0 < 1`, violating interlacing on
   both ends.
-/

open Matrix Polynomial
open scoped Matrix

namespace OMA.S_mo_250934

/-- Characteristic matrix `S ∈ ℝ^{N × m}` of a vertex partition `π : Fin N → Fin m`, with
`S_{v, i} = 1` if `π v = i` and `0` otherwise. -/
def charMat {N m : ℕ} (π : Fin N → Fin m) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun v i => if π v = i then 1 else 0

/-- Total weight of block `i` under vertex weights `w : Fin N → ℝ`. -/
def blockWt {N m : ℕ} (π : Fin N → Fin m) (w : Fin N → ℝ) (i : Fin m) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v => π v = i), w v

/-- Orthonormalized weighted partition matrix `P_W = W^(1/2) S Λ_W^(-1/2)`. -/
noncomputable def P_W {N m : ℕ} (π : Fin N → Fin m) (w : Fin N → ℝ) :
    Matrix (Fin N) (Fin m) ℝ :=
  Matrix.diagonal (fun v => Real.sqrt (w v)) * charMat π *
    Matrix.diagonal (fun i => (Real.sqrt (blockWt π w i))⁻¹)

/-- Weighted quotient matrix `Q_W = Λ_W⁻¹ Sᵀ W M S` (for `w = 1`, the standard unweighted
quotient `Λ⁻¹ Sᵀ M S`). -/
noncomputable def quotMat {N m : ℕ} (π : Fin N → Fin m) (w : Fin N → ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i => (blockWt π w i)⁻¹) * (charMat π)ᵀ *
    Matrix.diagonal w * M * charMat π

/-- Symmetrized quotient matrix `P_Wᵀ (W^(1/2) M W^(-1/2)) P_W`, always similar to
`quotMat π w M`. -/
noncomputable def symQuotMat {N m : ℕ} (π : Fin N → Fin m) (w : Fin N → ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (P_W π w)ᵀ *
    (Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
      Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)) *
    P_W π w

/-- Nondecreasing sorted real eigenvalues of a symmetric `n × n` real matrix. -/
noncomputable def sortedEigenvalues {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) : Fin n → ℝ :=
  hH.eigenvalues ∘ Tuple.sort hH.eigenvalues

/-- Adjacency matrix of the 3-vertex transitive tournament `0 → 1, 1 → 2, 0 → 2`. -/
def A₃ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 1; 0, 0, 1; 0, 0, 0]

/-- Vertex partition `V₀ = {0, 2}`, `V₁ = {1}` of `Fin 3`. -/
def π₃ : Fin 3 → Fin 2 := ![0, 1, 0]

theorem main :
    -- Part 1: Directed equitable spectral inclusion (arbitrary directed matrix `M`)
    (∀ (N m : ℕ) (π : Fin N → Fin m), Function.Surjective π →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ),
      M * charMat π = charMat π * Q →
      Q = quotMat π (fun _ => 1) M ∧
      Q.charpoly ∣ M.charpoly ∧
      (∀ lam : ℝ, (Q - lam • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 →
        (M - lam • (1 : Matrix (Fin N) (Fin N) ℝ)).det = 0) ∧
      (∀ lam : ℂ,
        (Q.map Complex.ofReal - lam • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 →
        (M.map Complex.ofReal - lam • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 0) ∧
      (∀ (lam : ℝ) (x : Fin m → ℝ), x ≠ 0 → Q *ᵥ x = lam • x →
        charMat π *ᵥ x ≠ 0 ∧ M *ᵥ (charMat π *ᵥ x) = lam • (charMat π *ᵥ x))) ∧
    -- Part 2: Reversible / symmetrizable directed graph interlacing (Haemers' quotient interlacing)
    (∀ (N m : ℕ) (π : Fin N → Fin m), Function.Surjective π →
      ∀ (w : Fin N → ℝ), (∀ v, 0 < w v) →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ),
      Matrix.diagonal w * M = Mᵀ * Matrix.diagonal w →
      let H := Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
        Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)
      let B := symQuotMat π w M
      m ≤ N ∧
      (P_W π w)ᵀ * P_W π w = 1 ∧
      H.IsHermitian ∧
      B.IsHermitian ∧
      H.charpoly = M.charpoly ∧
      B.charpoly = (quotMat π w M).charpoly ∧
      (∀ (hH : H.IsHermitian) (hB : B.IsHermitian) (k : Fin m)
        (hk₁ : k.1 < N) (hk₂ : N - m + k.1 < N),
        sortedEigenvalues hH ⟨k.1, hk₁⟩ ≤ sortedEigenvalues hB k ∧
        sortedEigenvalues hB k ≤ sortedEigenvalues hH ⟨N - m + k.1, hk₂⟩)) ∧
    -- Part 3: Exact equitability criterion (Frobenius-norm / trace-square equality)
    (∀ (N m : ℕ) (π : Fin N → Fin m), Function.Surjective π →
      ∀ (w : Fin N → ℝ), (∀ v, 0 < w v) →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ),
      Matrix.diagonal w * M = Mᵀ * Matrix.diagonal w →
      let H := Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
        Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)
      let P := P_W π w
      let B := symQuotMat π w M
      (B * B).trace ≤ (Pᵀ * H * H * P).trace ∧
      ((B * B).trace = (Pᵀ * H * H * P).trace ↔
        M * charMat π = charMat π * quotMat π w M)) ∧
    -- Part 4: Explicit 3-vertex directed counterexample with undirected quotient
    (Function.Surjective π₃ ∧
      A₃.charpoly = Polynomial.X ^ 3 ∧
      ((charMat π₃)ᵀ * A₃ * charMat π₃)ᵀ = (charMat π₃)ᵀ * A₃ * charMat π₃ ∧
      (quotMat π₃ (fun _ => 1) A₃).charpoly =
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ∧
      (∀ r : ℝ, A₃.charpoly.eval r = 0 → r = 0) ∧
      (quotMat π₃ (fun _ => 1) A₃).charpoly.eval (-(1 / 2 : ℝ)) = 0 ∧
      (quotMat π₃ (fun _ => 1) A₃).charpoly.eval (1 : ℝ) = 0) := by
  sorry

end OMA.S_mo_250934
