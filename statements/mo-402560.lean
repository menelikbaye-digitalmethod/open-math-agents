import Mathlib

/-!
# Function annihilated by ideal in universal envelope

Source: https://mathoverflow.net/questions/402560
Credit: @pankajarm

What is stated: the answer is no, already for the circle group G = R/Z. Its Lie algebra is
spanned by X = d/dt, its universal enveloping algebra over C is the polynomial ring C[X], and a
polynomial P = sum_i c_i X^i acts on smooth functions as the invariant differential operator
sum_i c_i (d/dt)^i. The statement says: there is a proper ideal J of C[X] (J is not the whole
ring) such that every smooth function on R/Z annihilated by all operators in J is zero.
Reading choices: smooth functions on the circle R/Z are written as smooth 1-periodic functions
f : R -> C (ContDiff of every finite order); the action of P on f at t is the finite sum over
i <= natDegree P of coeff_i * (i-th iterated derivative of f at t). The group is commutative, so
left ideals are ideals and left-invariant operators are the constant coefficient ones.
Asks left out: none (the question asks whether such f exists for every Lie group and every
proper left ideal; one group and one ideal with no such f settle it negatively).
How it is settled: refuted with J = (X - 1): f' = f forces f(t) = f(0) exp(t), and periodicity
gives f(0) = 0; in the proof file.
-/

namespace OMA.S_mo_402560

theorem main : ∃ J : Ideal (Polynomial ℂ), J ≠ ⊤ ∧
    ∀ f : ℝ → ℂ, (∀ n : ℕ, ContDiff ℝ n f) → Function.Periodic f 1 →
      (∀ P ∈ J, ∀ t : ℝ,
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * iteratedDeriv i f t = 0) →
      f = 0 := by sorry

end OMA.S_mo_402560
