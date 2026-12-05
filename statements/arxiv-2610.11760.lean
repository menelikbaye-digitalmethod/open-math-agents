import Mathlib

/-!
# First-order expansion of a perturbed product

Source: https://arxiv.org/abs/2610.11760 (Catia Scricciolo, Adaptive minimax multivariate
L¹-deconvolution: harmonic-mean rates under noise filtering, and a 1-Wasserstein equivalence;
supplementary material, Section S3, Lemma (First-order expansion of a perturbed product),
label lem:foexp)

> Let m ≥ 2 be an integer. For each ℓ ∈ {1, …, m}, let A_ℓ and B_ℓ be real numbers (or
> real-valued functions on some domain 𝒳) with max_{1 ≤ ℓ ≤ m} |A_ℓ| ≤ M_A and
> max_{1 ≤ ℓ ≤ m} |B_ℓ| ≤ M_B for some constants 0 < M_A, M_B < ∞. Let δ ∈ ℝ satisfy |δ| ≤ 1.
> Then,
> ∏_{ℓ=1}^m (A_ℓ + δ B_ℓ) = ∏_{ℓ=1}^m A_ℓ + δ ∑_{r=1}^m B_r ∏_{ℓ=1, ℓ ≠ r}^m A_ℓ + R_m(δ),
> where the remainder
> R_m(δ) := δ² ∑_{k=2}^m ∑_{S ⊂ {1,…,m}, |S| = k} δ^{k−2} (∏_{j ∈ S} B_j) ∏_{ℓ=1, ℓ ∉ S}^m A_ℓ,
> with the convention that products over an empty set are equal to 1. Moreover, the remainder
> satisfies |R_m(δ)| ≤ δ² ∑_{k=2}^m binom(m,k) M_B^k M_A^{m−k}.

What is stated: the lemma for real numbers A_ℓ, B_ℓ (the function case is the same statement
applied pointwise and is not repeated here): the expansion with the explicit remainder
`remainder m A B δ` = R_m(δ), and the bound on |R_m(δ)|. The closing remark R_m(δ) = O(δ²)
is an immediate consequence of the bound and is not stated separately.

Conventions: the index set {1, …, m} is `Fin m` (indices shifted by one); the subsets
S ⊂ {1, …, m} with |S| = k are `Finset.univ.powersetCard k`; ℓ ∉ S ranges over the complement
`Sᶜ`; ℓ ≠ r ranges over `Finset.univ.erase r`; empty products are 1 as in Mathlib.
-/

namespace OMA.S_arxiv_2610_11760

/-- The remainder R_m(δ) of the lemma. -/
noncomputable def remainder (m : ℕ) (A B : Fin m → ℝ) (δ : ℝ) : ℝ :=
  δ ^ 2 * ∑ k ∈ Finset.Icc 2 m, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
    δ ^ (k - 2) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ

theorem main :
    ∀ (m : ℕ), 2 ≤ m → ∀ (A B : Fin m → ℝ) (MA MB δ : ℝ), 0 < MA → 0 < MB →
      (∀ ℓ, |A ℓ| ≤ MA) → (∀ ℓ, |B ℓ| ≤ MB) → |δ| ≤ 1 →
      (∏ ℓ, (A ℓ + δ * B ℓ) =
          ∏ ℓ, A ℓ + δ * ∑ r, B r * ∏ ℓ ∈ Finset.univ.erase r, A ℓ + remainder m A B δ) ∧
        |remainder m A B δ| ≤
          δ ^ 2 * ∑ k ∈ Finset.Icc 2 m, (m.choose k : ℝ) * MB ^ k * MA ^ (m - k) := by
  sorry

end OMA.S_arxiv_2610_11760
