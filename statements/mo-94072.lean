import Mathlib

/-!
# Dimension of fiber over projection of affine variety

Source: https://mathoverflow.net/questions/94072
Credit: @koolkao

## The problem (as the source states it)

Let $V$ be an irreducible variety of dimension $k$ living in $\mathbb{F}^n$ for some
algebraically closed field $\mathbb{F}$. Let $\pi: \mathbb{F}^n \to \mathbb{F}^m$ be projection
onto the first $m$ coordinates. Suppose the dimension of the Zariski closure of $\pi(V)$ is equal
to $j$. Is it true that for every $x \in \pi(V)$, the fiber $\pi^{-1}(x) \cap V$ has dimension
$k-j$? If not, what is a counterexample?

## Formalization notes

* Points of `F^n` are functions `Fin n → F`. For a set `S` of points, `dim S` is the Krull
  dimension of `F[X_0, ..., X_(n-1)] ⧸ I(S)`, where `I(S)` is Mathlib's
  `MvPolynomial.vanishingIdeal` (all polynomials vanishing on `S`). Since `I(S)` equals the
  ideal of the Zariski closure of `S`, `dim S` is the dimension of the Zariski closure of `S`; for
  a closed set (a variety, or a fiber) it is the usual dimension of that set. So the dimension of
  the Zariski closure of `π(V)` is `dim (π '' V)`, with no separate closure operation needed.
* An (affine) variety in `F^n` is a set of the form `MvPolynomial.zeroLocus F I` for an ideal `I`
  of `F[X_0, ..., X_(n-1)]`; it is irreducible when its vanishing ideal is prime.
* For `m ≤ n`, `π` is `proj hmn`, which keeps the coordinates `0, ..., m-1` (via `Fin.castLE`).
  The fiber `π^{-1}(x) ∩ V` is `V ∩ proj hmn ⁻¹' {x}`, a subset of `F^n`.
* `k` and `j` are natural numbers with `dim V = k` and `dim (π '' V) = j` (the dimensions of
  varieties are finite), and the conclusion asks for fiber dimension `k - j`, with natural
  subtraction (if `j ≤ k` this is the usual difference).
* The question asks whether the claim holds and, if not, for a counterexample. The answer in the
  thread is no, so `main` is the negation of the claim, quantified over every algebraically
  closed field `F` (in `Type`), every `m ≤ n`, every irreducible variety `V`, and every point of
  `π(V)`.
-/

namespace OMA.S_mo_94072

open MvPolynomial

/-- The dimension of (the Zariski closure of) a set of points of `F^n`: the Krull dimension of the
quotient of the polynomial ring by the ideal of polynomials vanishing on the set. -/
noncomputable def dim {F : Type} [Field F] {n : ℕ} (S : Set (Fin n → F)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin n) F ⧸ vanishingIdeal F S)

/-- Projection of `F^n` onto the first `m` coordinates, for `m ≤ n`. -/
def proj {F : Type} {n m : ℕ} (hmn : m ≤ n) (x : Fin n → F) : Fin m → F :=
  fun i => x (Fin.castLE hmn i)

theorem main : ¬ ∀ (F : Type) [Field F] [IsAlgClosed F] (n m : ℕ) (hmn : m ≤ n)
    (V : Set (Fin n → F)) (k j : ℕ),
    (∃ I : Ideal (MvPolynomial (Fin n) F), V = zeroLocus F I) →
    (vanishingIdeal F V).IsPrime →
    dim V = k → dim (proj hmn '' V) = j →
    ∀ x ∈ proj hmn '' V, dim (V ∩ proj hmn ⁻¹' {x}) = ((k - j : ℕ) : WithBot ℕ∞) := by
  sorry

end OMA.S_mo_94072
