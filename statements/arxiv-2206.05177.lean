import Mathlib

/-!
# Eigenvectors of the Hecke generator T_i for the eigenvalue t are symmetric in x_i, x_{i+1}

Source: https://arxiv.org/abs/2206.05177 (Luc Lapointe, m-Symmetric functions, non-symmetric
Macdonald polynomials and positivity conjectures, Remark 1 (label remarksym), Section 2)

> We have by (2.1) that if any polynomial f(x_1,…,x_N) is such that
> T_i f(x_1,…,x_N) = t f(x_1,…,x_N), then f(x_1,…,x_N) is symmetric in the variables x_i
> and x_{i+1}.

where (2.1) is the definition of the generators of the affine Hecke algebra acting on
ℚ(q,t)[x_1,…,x_N]:
T_i = t + (t x_i − x_{i+1})/(x_i − x_{i+1}) (K_{i,i+1} − 1), i = 1,…,N−1,
with K_{i,j} the operator exchanging the variables x_i and x_j.

What is stated: the first sentence of Remark 1, for every number of variables N, every
i with 1 ≤ i ≤ N − 1 and every polynomial f ∈ ℚ(q,t)[x_1,…,x_N]. (The remaining sentences of
the remark, about E_η and the t-symmetrization operator, are not stated here.)

Conventions: ℚ(q,t) is FractionRing (MvPolynomial (Fin 2) ℚ) with t the image of the
variable 1 (q is the variable 0 and plays no role here); polynomials in x_1,…,x_N are
MvPolynomial (Fin N) ℚ(q,t) with 0-indexed variables, so the paper's index i corresponds to
the variables X ⟨i − 1⟩, X ⟨i⟩, i.e. the Lean index i here ranges over i + 1 < N;
K_{i,i+1} f is rename (Equiv.swap _ _) f; T_i f, which involves a division by
x_i − x_{i+1}, is computed in the field of fractions FractionRing (MvPolynomial (Fin N) ℚ(q,t))
and the equation T_i f = t f is an equation in that field; symmetric in x_i and x_{i+1} means
K_{i,i+1} f = f.
-/

namespace OMA.S_arxiv_2206_05177

open MvPolynomial

/-- The coefficient field `ℚ(q,t)`: the field of fractions of `ℚ[q,t]`
(`q` is the variable `0`, `t` is the variable `1`). -/
abbrev Kqt : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The parameter `t ∈ ℚ(q,t)`. -/
noncomputable def tpar : Kqt := algebraMap (MvPolynomial (Fin 2) ℚ) Kqt (X 1)

/-- The embedding of `ℚ(q,t)[x_1, …, x_N]` into its field of fractions `ℚ(q,t)(x_1, …, x_N)`. -/
noncomputable abbrev emb (N : ℕ) :
    MvPolynomial (Fin N) Kqt →+* FractionRing (MvPolynomial (Fin N) Kqt) :=
  algebraMap (MvPolynomial (Fin N) Kqt) (FractionRing (MvPolynomial (Fin N) Kqt))

/-- The Hecke generator `T_i = t + (t x_i − x_{i+1})/(x_i − x_{i+1}) (K_{i,i+1} − 1)` applied to a
polynomial `f ∈ ℚ(q,t)[x_1, …, x_N]`, computed in the field of rational functions.
Variables are `0`-indexed: the paper's `x_i, x_{i+1}` are `X ⟨i, _⟩, X ⟨i + 1, _⟩` here, and
`K_{i,i+1}` (exchange of these two variables) is `rename (Equiv.swap _ _)`. -/
noncomputable def heckeT (N i : ℕ) (hi : i + 1 < N) (f : MvPolynomial (Fin N) Kqt) :
    FractionRing (MvPolynomial (Fin N) Kqt) :=
  emb N (C tpar * f) +
    emb N (C tpar * X (⟨i, by omega⟩ : Fin N) - X (⟨i + 1, hi⟩ : Fin N)) /
      emb N (X (⟨i, by omega⟩ : Fin N) - X (⟨i + 1, hi⟩ : Fin N)) *
      (emb N (rename (Equiv.swap (⟨i, by omega⟩ : Fin N) (⟨i + 1, hi⟩ : Fin N)) f) - emb N f)

/-- Remark 1: if `T_i f = t f` then `f` is symmetric in `x_i` and `x_{i+1}`. -/
theorem main : ∀ (N i : ℕ) (hi : i + 1 < N) (f : MvPolynomial (Fin N) Kqt),
    heckeT N i hi f = emb N (C tpar * f) →
    rename (Equiv.swap (⟨i, by omega⟩ : Fin N) (⟨i + 1, hi⟩ : Fin N)) f = f := by
  sorry

end OMA.S_arxiv_2206_05177

