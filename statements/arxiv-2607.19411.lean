import Mathlib

/-!
# Almost complete graphs determined by Laplacian hook immanantal polynomials

Source: https://arxiv.org/abs/2607.19411
Credit: @max-otc

Claim: for n > 7, 1 ≤ k ≤ n and n ≠ 2k-1, every graph on n vertices obtained from K_n by deleting
at most five edges is determined (up to isomorphism, among all finite simple graphs) by
Φ_k(L(G),x), the immanant for the hook partition (k,1^(n-k)) of xI - L(G).
Conventions: the hook character χ_{(n-j,1^j)}(σ) is the coefficient of X^j in
(∏ over cycles c of σ (1 - (-X)^|c|)) / (1+X), fixed points counted as cycles of length 1.
The immanantal polynomial is Σ_σ χ(σ) ∏_i (xI - L)_{i,σ(i)} in ℤ[X], with j = n - k.
Not stated here: nothing; the case n = 2k-1 (left open) is excluded.
-/

namespace OMA.S_arxiv_2607_19411

open Polynomial

/-- Hook character with `j` legs, i.e. for partition `(n-j,1^j)`, via exterior powers of the
permutation representation divided by `(1+X)`. -/
noncomputable def hookChar {α : Type} [Fintype α] [DecidableEq α] (j : ℕ) (σ : Equiv.Perm α) : ℤ :=
  (((X + 1 : ℤ[X]) ^ (Fintype.card α - σ.cycleType.sum) *
      (σ.cycleType.map (fun l => (1 : ℤ[X]) - (-X) ^ l)).prod) /ₘ (X + 1 : ℤ[X])).coeff j

open Classical in
/-- Hook immanantal polynomial of the Laplacian of `G`: immanant of `X·I - L(G)`
for the hook with `j` legs. -/
noncomputable def hookPoly {m : ℕ} (G : SimpleGraph (Fin m)) (j : ℕ) : ℤ[X] :=
  ∑ σ : Equiv.Perm (Fin m), C (hookChar j σ) *
    ∏ i : Fin m, ((X : ℤ[X]) • (1 : Matrix (Fin m) (Fin m) ℤ[X]) -
      (G.lapMatrix ℤ).map C) i (σ i)

open Classical in
theorem main : ∀ n k : ℕ, 7 < n → 1 ≤ k → k ≤ n → n ≠ 2 * k - 1 →
    ∀ G : SimpleGraph (Fin n), (Gᶜ).edgeFinset.card ≤ 5 →
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      hookPoly H (n - k) = hookPoly G (n - k) → Nonempty (G ≃g H) := by
  sorry

end OMA.S_arxiv_2607_19411
