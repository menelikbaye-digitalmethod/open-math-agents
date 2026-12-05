import Mathlib

/-!
# Even Poisson-Dirichlet correlations

Source: https://arxiv.org/abs/1807.06564 (Costanza Benassi, Daniel Ueltschi,
*Loop correlations in random wire models*, Proposition in
Section 4, subsection Poisson-Dirichlet correlations)

> For all θ > 0 and all k ∈ ℕ, we have
> M_θ^even(2k) = Γ(2k+1) Γ(k+θ/2) Γ(θ) / (Γ(2k+θ) Γ(k+1) Γ(θ/2)).

Here, for a set partition X = X_1 ∪ ... ∪ X_ℓ of {1,…,n} with |X_i| = n_i, the paper's
Eq. (correl PD) gives
M_θ(X) = θ^ℓ Γ(θ) Γ(n_1) ⋯ Γ(n_ℓ) / Γ(θ + n_1 + ⋯ + n_ℓ),
and M_θ^even(2k) is the sum of M_θ(X) over the even set partitions X of {1,…,2k}, i.e. those
all of whose blocks have an even number of elements (Eq. (even PD corr)).

What is stated: the proposition, for every real θ > 0 and every k ∈ ℕ (k = 0 included, where
both sides equal 1). The paper introduces M_θ(X) as the probability, for the
Poisson-Dirichlet distribution PD(θ) and k independent uniform points of [0,1], that the
points induce the set partition X, and then evaluates it by Eq. (correl PD); here M_θ(X) is
defined directly by that closed formula, and the proposition is stated for it. The
probabilistic interpretation is not formalized.

Conventions: {1,…,n} is `Fin n`; a set partition of it is a
`Finpartition (Finset.univ : Finset (Fin n))` (blocks are nonempty, pairwise disjoint, and
cover everything); ℓ is the number of blocks `X.parts.card`; Γ is `Real.Gamma`.
-/

namespace OMA.S_arxiv_1807_06564

open Finset

/-- Eq. (correl PD): `M_θ(X) = θ^ℓ Γ(θ) ∏ Γ(n_i) / Γ(θ + n)` for a set partition `X` of
`Fin n` with blocks of sizes `n_i` (so that `∑ n_i = n`). -/
noncomputable def M (θ : ℝ) {n : ℕ} (X : Finpartition (univ : Finset (Fin n))) : ℝ :=
  θ ^ X.parts.card * Real.Gamma θ * (∏ B ∈ X.parts, Real.Gamma (B.card : ℝ)) /
    Real.Gamma (θ + n)

/-- Eq. (even PD corr): `M_θ^even(2k)`, the sum of `M_θ(X)` over the set partitions `X` of
`Fin (2k)` all of whose blocks have even cardinality. -/
noncomputable def Meven (θ : ℝ) (k : ℕ) : ℝ :=
  ∑ X ∈ (univ : Finset (Finpartition (univ : Finset (Fin (2 * k))))).filter
      (fun X => ∀ B ∈ X.parts, Even B.card), M θ X

theorem main : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ,
    Meven θ k = Real.Gamma (2 * k + 1) * Real.Gamma (k + θ / 2) * Real.Gamma θ /
      (Real.Gamma (2 * k + θ) * Real.Gamma (k + 1) * Real.Gamma (θ / 2)) := by
  sorry

end OMA.S_arxiv_1807_06564
