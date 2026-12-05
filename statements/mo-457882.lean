import Mathlib

/-!
# MathOverflow 457882: Prime-to-$p$ quotients of ${\rm PSL}_{2}(\mathbb{Z}_{p})$

Source: https://mathoverflow.net/questions/457882
Credit: @YevhenDiachenko0

The question asks, for a prime `p`: (1) is there a finite quotient `H` of `PSL_2(Z_p)` whose order is
not divisible by `p` and which has a non-cyclic abelian subgroup, and (2) what is the maximal
pro-prime-to-`p` quotient of `PSL_2(Z_p)`.  The statement answers both: no such `H` exists, and every
normal subgroup of finite index prime to `p` is the whole group (so the maximal prime-to-`p` quotient
is trivial).  Conventions: `PSL_2(Z_p)` is Mathlib's `ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p]`,
that is `SL_2(Z_p)` modulo its centre `{1, -1}`; quotients are quotients of the abstract group
(surjective homomorphisms, respectively arbitrary normal subgroups of finite index), which includes
the continuous quotients by open normal subgroups meant in the question.
-/

namespace OMA.S_mo_457882

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (¬ ∃ (H : Type) (_ : Group H) (_ : Finite H)
        (f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p] →* H),
        Function.Surjective f ∧ ¬ p ∣ Nat.card H ∧
        ∃ K : Subgroup H, (∀ x ∈ K, ∀ y ∈ K, x * y = y * x) ∧ ¬ IsCyclic K) ∧
    (∀ N : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p]),
        N.Normal → N.FiniteIndex → ¬ p ∣ N.index → N = ⊤) := by
  sorry

end OMA.S_mo_457882
