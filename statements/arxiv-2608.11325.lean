import Mathlib

/-!
# Cell-count decomposition of a chain complex over a field

Source: https://arxiv.org/abs/2608.11325, Theorem 3.1 and Corollary 3.5 (Baruch Schneider,
Diana Schneiderova, Yifan Zhang, "A Chain- and Diagram-Level Semantics for Morphological
Calculus Refinement, monodromy, and bivector orbit decompositions")

For a chain complex of finite-dimensional vector spaces `C₀, …, Cₙ` over a field `K` with
`d_k : C_k → C_{k-1}` and `d ∘ d = 0`, write `c_k = dim C_k`, `β_k = dim H_k` and
`r_k = rank d_k` (with `r_0 = 0`). Then `c_k = β_k + r_k + r_{k+1}` in every degree, hence for the
polynomials `M = ∑ c_k t^k`, `P = ∑ β_k t^k`, `B = ∑ r_{k+1} t^k` one has
`M(t) = P(t) + (1+t) B(t)` (Theorem 3.1), and `M(-1) = P(-1)` (Corollary 3.5).

Modelling notes: the paper works with the chain complex of a finite "script" (a free
`ℤ`-complex tensored with `K`); here the statement is for an arbitrary finite-dimensional complex
over a field, a mild generalization. The complex is `C : ℕ → Type` with `Cₖ` trivial above `n`;
the differential is indexed as `d k : C (k+1) → C k` (so `d k` is the paper's `∂_{k+1}`), and
`Z k` is the space of cycles (all of `C 0` in degree `0`).
-/

namespace OMA.S_arxiv_2608_11325

open Polynomial

variable {K : Type} [Field K]

/-- Cycles in degree `k`: everything in degree `0`, the kernel of `d (k-1)` in degree `k ≥ 1`. -/
def Z (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
    (d : ∀ k, C (k + 1) →ₗ[K] C k) : ∀ k, Submodule K (C k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (d k)

/-- Homology in degree `k`: cycles modulo boundaries. -/
abbrev H (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
    (d : ∀ k, C (k + 1) →ₗ[K] C k) (k : ℕ) : Type :=
  Z C d k ⧸ (LinearMap.range (d k)).comap (Z C d k).subtype

/-- The rank `r_k` of the boundary map `∂_k : C_k → C_{k-1}`, with `r_0 = 0`. -/
noncomputable def r (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
    (d : ∀ k, C (k + 1) →ₗ[K] C k) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Module.finrank K (LinearMap.range (d k))

/-- Theorem 3.1 (per degree and as polynomials) and Corollary 3.5. -/
theorem main : ∀ (K : Type) [Field K] (C : ℕ → Type) [∀ k, AddCommGroup (C k)]
    [∀ k, Module K (C k)] [∀ k, Module.Finite K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k)
    (_ : ∀ k, d k ∘ₗ d (k + 1) = 0) (n : ℕ) (_ : ∀ k, n < k → Subsingleton (C k)),
    (∀ k, Module.finrank K (C k) = Module.finrank K (H C d k) + r C d k + r C d (k + 1)) ∧
    (∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k =
      ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k +
        (1 + X) * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k) ∧
    (∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ) * (-1) ^ k =
      ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ) * (-1) ^ k) := by
  sorry

end OMA.S_arxiv_2608_11325
