import Mathlib

/-!
# Closed form for the second parametric Apéry-like series

Ce Xu, "Contour Integration and Cyclotomic Apéry-Like Series Involving
Generalized Binomial Coefficients", Question 4.2.
https://arxiv.org/abs/2512.18121

The formula uses the regularized generalized hypergeometric function
with upper parameters 1/2 and q copies of a, and lower parameters q
copies of a + 1. It applies in particular to the roots of unity from
Theorem 4.1 and to the endpoint x = 1 in (4.7).
-/

namespace OMA.S_arxiv_2512_18121

open Complex

noncomputable def aperyCoefficient (a : ℂ) (q n : ℕ) : ℂ :=
  (n.centralBinom : ℂ) / ((n + a) ^ q * 4 ^ n)

theorem main :
    ∀ (a x : ℂ) (q : ℕ), (∀ n : ℕ, a ≠ -(n : ℂ)) → 0 < q → ‖x‖ ≤ 1 →
      HasSum (fun n : ℕ => aperyCoefficient a q n * x ^ n)
        (Gamma a ^ q * regularizedHGFun
          ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) x) := by
  sorry

end OMA.S_arxiv_2512_18121
