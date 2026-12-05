import Mathlib

/-!
# Log-concavity of the cluster monomials (x₂+1)^m₁ (x₁+x₂+1)^m₂ of type A₂

Source: https://arxiv.org/abs/2408.03792, Lemma 5.2 and Theorem 5.3, case (3) (Zhichao Chen,
Guanhua Huang and Zhe Sun, "Log-concavity of cluster algebras of type A_n")

Definition 2.17 of the paper calls a nonzero (Laurent) polynomial with non-negative real
coefficients a_{i₁,…,i_m} log-concave if, for every variable index j and every exponent vector,
  a_{…,i_j,…}² ≥ a_{…,i_j - 1,…} · a_{…,i_j + 1,…},
where coefficients outside the exponent box are zero.

Lemma 5.2: for 0 ≤ k ≤ n - 1, C(n, k)² ≥ C(n - 1, k) · C(n + 1, k).

Theorem 5.3 proves that all cluster monomials of type A₂ are log-concave. Its case (3) treats
the third class ((x₂+1)/x₁)^m₁ ((x₁+x₂+1)/(x₁x₂))^m₂ by showing that the numerator
T_{m₁,m₂} = (x₂+1)^m₁ (x₁+x₂+1)^m₂ is log-concave for all m₁, m₂ ≥ 0 (its coefficient of
x₁^k x₂^l is C(m₂, k) · C(m₁+m₂-k, l)); the cluster monomial differs from T_{m₁,m₂} only by a
Laurent monomial factor, which shifts the coefficient array and does not affect log-concavity
(Remark 2.19).

`main` states Lemma 5.2 together with the log-concavity of T_{m₁,m₂} for all m₁, m₂.

Modelling notes. T_{m₁,m₂} is an honest polynomial, so it is modelled in
`MvPolynomial (Fin 2) ℝ`, with `X 0` for x₁ and `X 1` for x₂. The inequality of Definition 2.17
is stated for the three consecutive exponent vectors d, d + e_j, d + 2e_j with d any vector of
natural numbers; the only remaining instance of the definition (middle exponent 0, so that the
lower neighbour has exponent -1 and coefficient zero) reads a² ≥ 0 and is automatic. In
Lemma 5.2 the hypothesis 0 ≤ k ≤ n - 1 is written `k + 1 ≤ n`. The other four classes of
cluster monomials in Theorem 5.3, and Conjecture 5.5 of the paper (type A_n for n ≥ 3, open),
are not what is stated here.
-/

namespace OMA.S_arxiv_2408_03792

open MvPolynomial

/-- Log-concavity in the sense of Definition 2.17 of the paper, for a polynomial with real
coefficients: `f` is nonzero, has non-negative coefficients, and in each variable `j` the
coefficients satisfy `a_{d + e_j}² ≥ a_d · a_{d + 2e_j}` for every exponent vector `d`. -/
def LogConcave {σ : Type*} (f : MvPolynomial σ ℝ) : Prop :=
  f ≠ 0 ∧ (∀ d : σ →₀ ℕ, 0 ≤ f.coeff d) ∧
    ∀ (j : σ) (d : σ →₀ ℕ),
      f.coeff d * f.coeff (d + Finsupp.single j 2) ≤ f.coeff (d + Finsupp.single j 1) ^ 2

theorem main :
    (∀ n k : ℕ, k + 1 ≤ n → (n - 1).choose k * (n + 1).choose k ≤ n.choose k ^ 2) ∧
    ∀ m₁ m₂ : ℕ,
      LogConcave ((X 1 + 1) ^ m₁ * (X 0 + X 1 + 1) ^ m₂ : MvPolynomial (Fin 2) ℝ) := by
  sorry

end OMA.S_arxiv_2408_03792
