import Mathlib

/-!
# Sizes of Seidel shifts of a partition in an `m × k` rectangle (Lemma 16 and Corollary 17)

Source: arXiv:1905.05723, Anders S. Buch and Chengxi Wang, "Positivity determines the quantum
cohomology of Grassmannians", Lemma 16 (`lemma:seidelsum`) and Corollary 17 (`cor:seidelsize`),
Section 3 "Grassmannians" (theorem-like environments share one counter in the source).

This file formalizes a PROVEN result of the paper, not the catalogue's open conjecture. The
catalogue sentence is: "We conjecture that the same is true for any flag variety X = G/P of simply
laced Lie type."

Setting (verbatim, Section 3): "Let X = Gr(m,n) be the Grassmannian of m-dimensional vector
subspaces in ℂ^n and set k=n-m." ... "the Schubert varieties in X = Gr(m,n) can be indexed by
partitions λ contained in the rectangle (k^m) ..., we also denote this rectangle as m × k." A
partition is λ = (λ_1 ≥ λ_2 ≥ … ≥ λ_ℓ > 0) with λ_i = 0 for i > ℓ(λ), and |λ| = ∑ λ_i.

Definition (verbatim). "Given a partition λ ⊂ m × k, define the first Seidel shift of λ by
  λ↑1 = (λ_1+1, λ_2+1, …, λ_m+1) if λ_1 < k,   λ↑1 = (λ_2, λ_3, …, λ_m, 0) if λ_1 = k.
The p-th Seidel shift λ↑p is defined inductively by λ↑0 = λ and λ↑(p+1) = (λ↑p)↑1 for p ≥ 0."

Lemma 16 (verbatim). "For any partition λ ⊂ m × k we have ∑_{p=0}^{n-1} |λ↑p| = ½ kmn."

Corollary 17 (verbatim). "Let λ and μ be partitions contained in m × k such that |λ| > |μ|. Then
there exists p ∈ ℤ for which |λ↑p| < |μ↑p|."

Translation choices:
* A partition `λ ⊂ m × k` is a function `lam : ℕ → ℕ` (`lam i` is the part `λ_{i+1}`) that is
  weakly decreasing, has `lam 0 ≤ k`, and has `lam i = 0` for `i ≥ m` (at most `m` nonzero parts).
  `size lam = ∑_{i < m} lam i` is `|λ|`.
* `seidelShift m k` is the first Seidel shift, verbatim: if `λ_1 < k` the first `m` parts are
  increased by one; if not (i.e. `λ_1 = k`) the parts are shifted left, `(λ_2, …, λ_m, 0)`.
  `λ↑p` is the `p`-fold iterate `(seidelShift m k)^[p] lam`, matching the inductive definition.
* `n = m + k`; Lemma 16 is stated in `ℚ` with the factor `1/2`.
* Corollary 17: the paper defines `λ↑p` for `p ∈ ℤ` as `λ↑p'` for a natural `p' ≡ p (mod n)`, so
  the shifts over `p ∈ ℤ` are exactly those over `p ∈ ℕ`; the conclusion is stated with `p : ℕ`.
-/

namespace OMA.S_arxiv_1905_05723

/-- `lam` is a partition contained in the `m × k` rectangle (`lam i` = the `(i+1)`-st part). -/
def IsPartitionIn (m k : ℕ) (lam : ℕ → ℕ) : Prop :=
  Antitone lam ∧ lam 0 ≤ k ∧ ∀ i, m ≤ i → lam i = 0

/-- The size `|λ| = λ_1 + ⋯ + λ_m`. -/
def size (m : ℕ) (lam : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, lam i

/-- The first Seidel shift `λ↑1` of a partition `λ ⊂ m × k`. -/
def seidelShift (m k : ℕ) (lam : ℕ → ℕ) : ℕ → ℕ :=
  if lam 0 < k then fun i => if i < m then lam i + 1 else 0
  else fun i => lam (i + 1)

theorem main : ∀ m k : ℕ,
    (∀ lam : ℕ → ℕ, IsPartitionIn m k lam →
      ((∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) : ℚ) =
        1 / 2 * k * m * (m + k)) ∧
    (∀ lam mu : ℕ → ℕ, IsPartitionIn m k lam → IsPartitionIn m k mu →
      size m mu < size m lam →
      ∃ p : ℕ, size m ((seidelShift m k)^[p] lam) < size m ((seidelShift m k)^[p] mu)) := by
  sorry

end OMA.S_arxiv_1905_05723
