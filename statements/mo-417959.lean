import Mathlib

/-!
# Identity involving Jack polynomials at x⁻¹

Source: https://mathoverflow.net/questions/417959

Let `J_λ^(α)(x)` be the monic Jack polynomial in `N` variables associated with a
partition `λ = (λ_1 ≥ … ≥ λ_N ≥ 0)` and parameter `α > 0`, normalized so that the
coefficient of the monomial symmetric polynomial `m_λ` is `1`. Equivalently, `J_λ^(α)`
is the unique polynomial of the form `m_λ + ∑_{μ ◁ λ} u_μ m_μ` (in the dominance order)
that is an eigenfunction of the Laplace-Beltrami operator

  D(α) = (α / 2) ∑_i x_i² ∂²/∂x_i² + ∑_{j ≠ i} (x_i² / (x_i - x_j)) ∂/∂x_i

with eigenvalue `e_λ = α b(λ') - b(λ) + (N - 1) |λ|`, where `b(λ) = ∑_i (i - 1) λ_i`.

For any integer `s ≥ λ_1` (i.e., `∀ i, λ_i ≤ s`), let
`λ̃ = (s - λ_N, s - λ_{N-1}, …, s - λ_1)` be the complementary partition. Then for every
invertible eigenvalue tuple `x ∈ (ℂˣ)^N`,

  (∏_i x_i)^s · J_λ^(α)(x⁻¹) = J_{λ̃}^(α)(x).
-/

namespace OMA.S_mo_417959

/-- A partition with at most `N` parts, encoded as a weakly decreasing tuple `Fin N → ℕ`. -/
def IsPartition {N : ℕ} (lam : Fin N → ℕ) : Prop :=
  Antitone lam

/-- The dominance partial order `μ ⊴ lam`: equal total weight and every prefix sum of `μ`
is at most the corresponding prefix sum of `lam`. -/
def Dominates {N : ℕ} (μ lam : Fin N → ℕ) : Prop :=
  (∑ i : Fin N, μ i) = (∑ i : Fin N, lam i) ∧
  ∀ k : ℕ, (∑ i : Fin N, if (i : ℕ) < k then μ i else 0) ≤
           (∑ i : Fin N, if (i : ℕ) < k then lam i else 0)

/-- The monomial symmetric polynomial `m_lam(x_1, …, x_N)`, summed over all distinct
permutations of the exponent tuple `lam`. -/
noncomputable def monomialSym {N : ℕ} (lam : Fin N → ℕ) : MvPolynomial (Fin N) ℝ :=
  ∑ β ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))).image
      (fun (σ : Equiv.Perm (Fin N)) => Finsupp.equivFunOnFinite.symm (fun i => lam (σ i))),
    MvPolynomial.monomial β (1 : ℝ)

/-- Triangularity in the monomial symmetric basis with leading coefficient `1` on `m_lam`:
`P = m_lam + ∑_{μ ◁ lam} u_μ m_μ`. -/
def IsMonicTriangular {N : ℕ} (lam : Fin N → ℕ) (P : MvPolynomial (Fin N) ℝ) : Prop :=
  ∃ (s : Finset (Fin N → ℕ)) (u : (Fin N → ℕ) → ℝ),
    (∀ μ ∈ s, IsPartition μ ∧ Dominates μ lam ∧ μ ≠ lam) ∧
    P = monomialSym lam + ∑ μ ∈ s, u μ • monomialSym μ

/-- `b(lam) = ∑_{i=1}^N (i - 1) lam_i`. -/
def partitionB {N : ℕ} (lam : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, (i : ℕ) * lam i

/-- `b(lam') = ∑_{k ≥ 1} (k - 1) lam'_k`, where `lam'_k = #{i | lam_i ≥ k}` is the
conjugate partition. -/
def partitionBConj {N : ℕ} (lam : Fin N → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (∑ i : Fin N, lam i),
    k * (Finset.univ.filter (fun i : Fin N => k < lam i)).card

/-- The Jack eigenvalue `e_lam = α b(lam') - b(lam) + (N - 1) |lam|`. -/
def jackEigenvalue {N : ℕ} (α : ℝ) (lam : Fin N → ℕ) : ℝ :=
  α * (partitionBConj lam : ℝ) - (partitionB lam : ℝ) +
    ((N : ℝ) - 1) * (∑ i : Fin N, (lam i : ℝ))

/-- Evaluation of the Laplace-Beltrami operator
`D(α) P = (α / 2) ∑_i x_i² ∂_i² P + ∑_{i ≠ j} (x_i² / (x_i - x_j)) ∂_i P`
at a point `x : Fin N → ℝ`. -/
noncomputable def laplaceBeltramiEval {N : ℕ} (α : ℝ)
    (P : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  (α / 2) * (∑ i : Fin N, (x i) ^ 2 *
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) +
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i P)

/-- `P` is the monic Jack polynomial `J_lam^(α)` in `N` variables: it has expansion
`m_lam + ∑_{μ ◁ lam} u_μ m_μ` and is an eigenfunction of `D(α)` with eigenvalue `e_lam`
at all points `x` with pairwise distinct coordinates. -/
def IsJackPoly {N : ℕ} (α : ℝ) (lam : Fin N → ℕ) (P : MvPolynomial (Fin N) ℝ) : Prop :=
  IsMonicTriangular lam P ∧
  ∀ x : Fin N → ℝ, Function.Injective x →
    laplaceBeltramiEval α P x = jackEigenvalue α lam * MvPolynomial.eval x P

/-- The complementary partition `lam̃ = (s - lam_N, s - lam_{N-1}, …, s - lam_1)`. -/
def complementPartition {N : ℕ} (s : ℕ) (lam : Fin N → ℕ) : Fin N → ℕ :=
  fun i => s - lam (Fin.rev i)

/-- For every `N`, `α > 0`, partition `lam` with at most `N` parts, and integer `s` with
`∀ i, lam i ≤ s`:
1. There is a unique monic Jack polynomial `J_lam^(α)`.
2. The monic Jack polynomials `J_lam^(α)` and `J_{lam̃}^(α)` satisfy
   `(∏_i x_i)^s · J_lam^(α)(x⁻¹) = J_{lam̃}^(α)(x)` for all `x : Fin N → ℂ` with
   all coordinates nonzero. -/
theorem main :
    ∀ (N : ℕ) (α : ℝ), 0 < α →
      ∀ (lam : Fin N → ℕ), IsPartition lam →
        ∀ (s : ℕ), (∀ i : Fin N, lam i ≤ s) →
          (∃! P : MvPolynomial (Fin N) ℝ, IsJackPoly α lam P) ∧
          (∀ P Q : MvPolynomial (Fin N) ℝ,
            IsJackPoly α lam P →
            IsJackPoly α (complementPartition s lam) Q →
            ∀ x : Fin N → ℂ, (∀ i : Fin N, x i ≠ 0) →
              (∏ i : Fin N, x i) ^ s * MvPolynomial.aeval (fun i => (x i)⁻¹) P =
                MvPolynomial.aeval x Q) := by
  sorry

end OMA.S_mo_417959
