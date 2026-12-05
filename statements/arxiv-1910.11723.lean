import Mathlib

/-!
# Two commutation relations for the differential realization of sl_n

Source: https://arxiv.org/abs/1910.11723 (Hendrik De Bie, Wouter van de Vijver, Luc Vinet,
The Racah algebra and sl_n; Section 3 (Realizing sl_n in n−1 variables), Subsection 3.1
(Some operators in U(D_n)), Lemma 1)

> Let u_i, i ∈ {1…n−1} be real variables. [...]
> 𝔼 := ∑_{i=1}^{n−1} u_i ∂_i − k.
> [...] Let u_B := ∑_{k ∈ B} u_k. [...]
> δ_{αB} := 0 if α ∉ B, 1 if α ∈ B.
> It is then easy to check the following Lemma.
> Lemma 1. The following holds
> [u_B 𝔼, ∂_α] = −u_B ∂_α − δ_{αB} 𝔼,
> [u_A, ∂_α] = −δ_{αA}.

What is stated: Lemma 1, with both sides applied to an arbitrary polynomial f in the variables
u_1, …, u_{n−1} with real coefficients (the operators of the paper act on such polynomials), for
every n, every real deformation parameter k, all subsets A, B ⊆ {1, …, n−1} and every index α.

Conventions: the variables u_1, …, u_{n−1} are `X i` for `i : Fin (n - 1)` in
`MvPolynomial (Fin (n - 1)) ℝ` (index shift by one), ∂_α is `pderiv α`, u_B is `uSum B`,
𝔼 f = ∑_i u_i ∂_i f − k f is `Eop k f`, and δ_{αB} is `delta α B`. The operator u_B 𝔼 is
f ↦ u_B · 𝔼 f, u_A and δ act by multiplication (δ as a constant polynomial), and the commutator is
[P, Q] f = P (Q f) − Q (P f).
-/

namespace OMA.S_arxiv_1910_11723

open MvPolynomial

/-- u_B = ∑_{j ∈ B} u_j. -/
noncomputable def uSum {m : ℕ} (B : Finset (Fin m)) : MvPolynomial (Fin m) ℝ := ∑ j ∈ B, X j

/-- The Euler-type operator 𝔼 f = ∑_i u_i ∂_i f − k f. -/
noncomputable def Eop {m : ℕ} (k : ℝ) (f : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ i, X i * pderiv i f - C k * f

/-- δ_{αB} = 1 if α ∈ B, 0 otherwise. -/
noncomputable def delta {m : ℕ} (α : Fin m) (B : Finset (Fin m)) : ℝ := if α ∈ B then 1 else 0

theorem main :
    ∀ (n : ℕ) (k : ℝ) (A B : Finset (Fin (n - 1))) (α : Fin (n - 1))
      (f : MvPolynomial (Fin (n - 1)) ℝ),
      uSum B * Eop k (pderiv α f) - pderiv α (uSum B * Eop k f) =
          -(uSum B * pderiv α f) - C (delta α B) * Eop k f ∧
        uSum A * pderiv α f - pderiv α (uSum A * f) = -(C (delta α A) * f) := by
  sorry

end OMA.S_arxiv_1910_11723
