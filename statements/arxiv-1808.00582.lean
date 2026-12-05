import Mathlib

/-!
# An alternating sum of e_{n−s}[B_μ] vanishes unless μ = (n)

Source: https://arxiv.org/abs/1808.00582 (Michele D'Adderio, Alessandro Iraci, Anna Vanden Wyngaerd,
The Delta square conjecture, Lemma 4.9 in Section 4.5, used to prove Theorem 4.8)

> Given n ∈ ℕ, n ≥ 1 and μ ⊢ n
> ∑_{s=0}^{n} (−t)^s e_{n−s}[B_μ] = ∏_{i=0}^{n−1} (q^i − t) if μ = (n), and 0 otherwise.

where (Section 4.1) B_μ = ∑_{c ∈ μ} q^{a'_μ(c)} t^{l'_μ(c)}, the co-arm a'_μ(c) and co-leg l'_μ(c)
of a cell c of the Ferrers diagram of μ being the number of cells of μ strictly to the left of c
and strictly below c.

What is stated: the lemma exactly as in the paper, for every n ≥ 1 and every partition μ of n.

Conventions:
* q, t are the variables `X 0`, `X 1` of the polynomial ring `MvPolynomial (Fin 2) ℚ` (the identity
  is one of polynomials in q, t, so it holds in ℚ(q, t) as in the paper).
* A partition μ ⊢ n is a `Nat.Partition n`; its parts listed in weakly decreasing order
  μ_1 ≥ μ_2 ≥ ⋯ are `rows μ`. The Ferrers diagram (French convention, as in the paper: the
  longest row at the bottom) has its row r (r = 0, 1, … counted from the bottom) made of the cells
  in columns a = 0, …, μ_{r+1} − 1; such a cell has co-arm a and co-leg r.
* `cellWeights μ` is the multiset of the monomials q^{a'(c)} t^{l'(c)}, c ∈ μ, so that the
  alphabet B_μ is their sum, and since each monomial has coefficient 1 the plethystic evaluation
  e_k[B_μ] is the elementary symmetric polynomial e_k of these n monomials, `(cellWeights μ).esymm k`.
* μ = (n) (the one-row partition) is `μ = Nat.Partition.indiscrete n`.
-/

namespace OMA.S_arxiv_1808_00582

open MvPolynomial

/-- The parts of `μ` in weakly decreasing order `μ_1 ≥ μ_2 ≥ ⋯` (the rows of the diagram). -/
def rows {n : ℕ} (μ : Nat.Partition n) : List ℕ :=
  μ.parts.sort (· ≥ ·)

/-- The multiset of monomials `q^{a'(c)} t^{l'(c)}` over the cells `c` of `μ`: row `r` (from the
bottom, `r = 0, 1, …`) of length `μ_{r+1}` contributes `q^a t^r` for `a = 0, …, μ_{r+1} − 1`. -/
noncomputable def cellWeights {n : ℕ} (μ : Nat.Partition n) : Multiset (MvPolynomial (Fin 2) ℚ) :=
  ((rows μ).zipIdx.flatMap fun p => (List.range p.1).map fun a => X 0 ^ a * X 1 ^ p.2 :
    List (MvPolynomial (Fin 2) ℚ))

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ μ : Nat.Partition n,
    ∑ s ∈ Finset.range (n + 1), (-X 1 : MvPolynomial (Fin 2) ℚ) ^ s * (cellWeights μ).esymm (n - s) =
      if μ = Nat.Partition.indiscrete n then ∏ i ∈ Finset.range n, (X 0 ^ i - X 1 : MvPolynomial (Fin 2) ℚ)
      else 0 := by
  sorry

end OMA.S_arxiv_1808_00582
