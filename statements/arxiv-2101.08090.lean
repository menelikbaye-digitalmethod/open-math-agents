import Mathlib

/-!
# Intersection matrices with 2-torsion discriminant group are numerically Gorenstein
(Proposition 10.5)

Source: arXiv:2101.08090, Dino Lorenzini and Stefan Schröer, "Discriminant groups of wild cyclic
quotient singularities", Proposition 10.5.

This file formalizes a PROVEN result of the paper (Proposition 10.5), not the catalogue's open
conjecture. The catalogue sentence is: "We also provide evidence towards the conjecture that in
this situation one may choose the wild action to be ramified precisely at the origin."

Definitions of the paper (verbatim).
* "An n × n intersection matrix N = (c_ij) is a symmetric negative-definite integer matrix with
  negative coefficients on the diagonal, and non-negative coefficients off the diagonal. The
  discriminant group Φ = Φ_N is defined as the finite abelian group Z^n/NZ^n, which has order
  |det(N)|."
* (10.2) "Let N = (c_ij) ∈ Mat_n(Z) be an intersection matrix. Let H_0 ∈ Z^n be the integer vector
  whose i-th coefficient is h_i := −c_ii − 2 for i = 1, ..., n. Since N is invertible, there exist
  a vector K ∈ Q^n such that NK = H_0. The vector K is called the canonical cycle of N. We say that
  N is numerically Gorenstein if K ∈ Z^n."

Proposition 10.5 (verbatim). "Let N = (c_ij) ∈ Mat_n(Z) be an intersection matrix with
discriminant group Φ_N killed by 2. Then N is numerically Gorenstein."

Translation choices:
* `N : Matrix (Fin n) (Fin n) ℤ`, any `n`. "Intersection matrix": `N` is symmetric
  (`N.transpose = N`), negative definite (`xᵀ N x < 0` for every nonzero `x ∈ ℚ^n`), has negative
  diagonal entries and non-negative off-diagonal entries; all four conditions are hypotheses.
  The paper also says "If not stated otherwise, we tacitly assume that Γ is connected" (Γ the
  graph of N); that connectivity assumption is NOT imposed here, which only strengthens the
  statement.
* "Φ_N = Z^n/NZ^n is killed by 2": for every `v ∈ ℤ^n`, `2 v ∈ N ℤ^n`, i.e. there is `w ∈ ℤ^n`
  with `N w = 2 v`.
* "Numerically Gorenstein": the canonical cycle `K ∈ ℚ^n`, i.e. any rational vector with
  `N K = H_0` where `(H_0)_i = −c_ii − 2`, has integer coordinates. (The paper notes `N` is
  invertible, so `K` is unique; the conclusion is stated for every rational solution.)
-/

namespace OMA.S_arxiv_2101_08090

open Matrix in
/-- Proposition 10.5 of arXiv:2101.08090. -/
theorem main : ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℤ),
    N.transpose = N →
    (∀ x : Fin n → ℚ, x ≠ 0 → x ⬝ᵥ ((N.map (Int.cast : ℤ → ℚ)) *ᵥ x) < 0) →
    (∀ i, N i i < 0) →
    (∀ i j, i ≠ j → 0 ≤ N i j) →
    (∀ v : Fin n → ℤ, ∃ w : Fin n → ℤ, N *ᵥ w = 2 • v) →
    ∀ K : Fin n → ℚ, (N.map (Int.cast : ℤ → ℚ)) *ᵥ K = (fun i => ((-N i i - 2 : ℤ) : ℚ)) →
    ∀ i, ∃ z : ℤ, K i = z := by
  sorry

end OMA.S_arxiv_2101_08090
