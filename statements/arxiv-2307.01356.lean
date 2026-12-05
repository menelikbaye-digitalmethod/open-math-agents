import Mathlib

/-!
# Comparing `μ_p` of the up-closure with the uniform measure on `[k]^n`

Source: arXiv:2307.01356, Nathan Keller, Noam Lifshitz and Omri Marcus, "Sharp Hypercontractivity
for Global Functions", Lemma `lem:compare_mu_p_to_slice` (Section "Quantitative Bounds on the Size
of Intersecting Families", subsection "Intersecting transitive-symmetric families of vectors").

This file formalizes a PROVEN result of the paper (the lemma above), not the catalogue's open
question. The catalogue sentence is: "While both inequalities hold in a sharp form when the hypercube
is endowed with the uniform measure, they do not hold for more general discrete product spaces, and
finding a `natural' generalization was a long-standing open problem."

Setting (verbatim). "Denote S = {S ∈ ({0,1}^k)^n | ∀i : |S_i| = 1}, and S_{≥1} = {S ∈ ({0,1}^k)^n |
∀i : |S_i| ≥ 1}. First, we embed A into S, to obtain Ã := {S = (S_1, S_2, ..., S_n) ∈ ({0,1}^k)^n |
∃ z ∈ A s.t. ∀i : S_i = {z_i}} ⊆ S. Then we take B = Ã^↑ to be the up-closure of Ã in
({0,1}^k)^n (i.e., we have x ∈ B if and only if ∃ y ∈ Ã : ∀i, y_i ≤ x_i)."
The biased measure is "μ_p on {0,1}^n (defined as μ_p(x) = p^{∑ x_i} (1-p)^{n-∑ x_i})", here on
the cube ({0,1}^k)^n = {0,1}^{nk}.

Lemma (verbatim). "For any k, n ∈ ℕ, p ∈ (0, 1], and any A ⊆ [k]^n, we have
|A|/k^n ≤ μ_p(B) / (1 - (1 - p)^k)^n."

Translation choices:
* `[k] = Fin k`; `A : Finset (Fin n → Fin k)`.
* A point of `({0,1}^k)^n` is encoded as `x : Fin n → Finset (Fin k)`, the block `x i ⊆ [k]` being
  the support of the `i`-th `{0,1}^k` coordinate; `y_i ≤ x_i` is `y i ⊆ x i`, and the number of
  ones of `x` is `∑ i, (x i).card`, so `μ_p(x) = p ^ (∑ i, (x i).card) * (1-p) ^ (n*k - ∑ i, (x i).card)`.
* `embed A` is `Ã`, `upClosure` is `·^↑`, and `muP n k p B = ∑_{x ∈ B} μ_p(x)`.
* Division is real division (Lean's `x / 0 = 0` only matters in the degenerate case `k = 0 < n`,
  where `[k]^n` is empty and both sides are `0`).
-/

namespace OMA.S_arxiv_2307_01356

/-- `μ_p(B)` for a family `B` of points of `({0,1}^k)^n`, a point being `n` subsets of `[k]`. -/
noncomputable def muP (n k : ℕ) (p : ℝ) (B : Finset (Fin n → Finset (Fin k))) : ℝ :=
  ∑ x ∈ B, p ^ (∑ i, (x i).card) * (1 - p) ^ (n * k - ∑ i, (x i).card)

/-- `Ã`: the embedding of `A ⊆ [k]^n` into the slice `S` of `({0,1}^k)^n`. -/
def embed {n k : ℕ} (A : Finset (Fin n → Fin k)) : Finset (Fin n → Finset (Fin k)) :=
  A.image (fun z i => {z i})

/-- The up-closure `T^↑` in `({0,1}^k)^n`. -/
def upClosure {n k : ℕ} (T : Finset (Fin n → Finset (Fin k))) :
    Finset (Fin n → Finset (Fin k)) :=
  Finset.univ.filter (fun x => ∃ y ∈ T, ∀ i, y i ⊆ x i)

theorem main : ∀ (k n : ℕ) (p : ℝ), 0 < p → p ≤ 1 → ∀ A : Finset (Fin n → Fin k),
    (A.card : ℝ) / (k : ℝ) ^ n ≤ muP n k p (upClosure (embed A)) / (1 - (1 - p) ^ k) ^ n := by
  sorry

end OMA.S_arxiv_2307_01356
