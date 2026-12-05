import Mathlib

/-!
# Dual cone of the closed monotone cone Ū_K (setting 𝓔 = ℝ^D)

Source: https://arxiv.org/abs/2004.01679 (Jean-Christophe Mourrat, Nonconvex interactions in
mean-field spin glasses, Lemma 3.3 "Dual cone to Ū_K", Section 3.1)

> Let Ū_K^* denote the cone dual to Ū_K, that is,
> Ū_K^* := { x ∈ 𝓔^K : ∀ v ∈ Ū_K, x · v ≥ 0 }.
> We have
> Ū_K^* = { x ∈ 𝓔^K : ∀ k ∈ {1,…,K}, ∑_{ℓ=k}^K x_ℓ ≥ 0 },
> and
> Ū_K = { v ∈ 𝓔^K : ∀ x ∈ Ū_K^*, x · v ≥ 0 }.

Here (Section 3.1 of the paper) 𝓒 = (0,∞)^D or 𝓒 = S^D_{++}, with closure 𝓒̄ = ℝ_+^D or S^D_+,
ambient space 𝓔 = ℝ^D or S^D, the partial order x ≤ y iff y − x ∈ 𝓒̄, and
Ū_K = { x = (x_1,…,x_K) ∈ 𝓒̄^K : x_1 ≤ ⋯ ≤ x_K }.

What is stated: both identities of the lemma in the first of the paper's two settings,
𝓒̄ = ℝ_+^D, 𝓔 = ℝ^D (the paper proves the lemma for both settings; the matrix setting
𝓔 = S^D is not stated here). The statement is made for every K and D (the paper has K ≥ 1).

Conventions:
* an element of 𝓔^K = (ℝ^D)^K is a function `x : Fin K → Fin D → ℝ`; index k ∈ {1,…,K} of
  the paper is `k : Fin K` (0-based);
* the order on 𝓔 = ℝ^D given by the cone ℝ_+^D is the coordinatewise order, which is the
  order of `Fin D → ℝ` in Mathlib; so `x k ≥ 0` means x_k ∈ ℝ_+^D, and `Monotone x` means
  x_1 ≤ ⋯ ≤ x_K;
* the scalar product on 𝓔^K is x · v = ∑_k x_k · v_k = ∑_k ∑_d x k d * v k d;
* the tail sum ∑_{ℓ=k}^K x_ℓ is `∑ ℓ ∈ Finset.Ici k, x ℓ` (a vector of ℝ^D), and `≥ 0` is
  again the coordinatewise order.
-/

namespace OMA.S_arxiv_2004_01679

/-- The scalar product on `(ℝ^D)^K`. -/
noncomputable def dot {K D : ℕ} (x v : Fin K → Fin D → ℝ) : ℝ :=
  ∑ k, ∑ d, x k d * v k d

/-- The closed cone `Ū_K = {x ∈ (ℝ_+^D)^K : x_1 ≤ ⋯ ≤ x_K}`. -/
def Ubar (K D : ℕ) : Set (Fin K → Fin D → ℝ) :=
  {x | (∀ k, 0 ≤ x k) ∧ Monotone x}

/-- The dual cone `Ū_K^*`. -/
def UbarDual (K D : ℕ) : Set (Fin K → Fin D → ℝ) :=
  {x | ∀ v ∈ Ubar K D, 0 ≤ dot x v}

theorem main : ∀ K D : ℕ,
    UbarDual K D = {x | ∀ k : Fin K, 0 ≤ ∑ ℓ ∈ Finset.Ici k, x ℓ} ∧
    Ubar K D = {v | ∀ x ∈ UbarDual K D, 0 ≤ dot x v} := by
  sorry

end OMA.S_arxiv_2004_01679
