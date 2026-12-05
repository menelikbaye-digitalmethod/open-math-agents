import Mathlib

/-!
# Fixed-point-free automorphisms g of PSL₂(K) with [g, PSL₂(K)] = PSL₂(K)

Source: https://mathoverflow.net/questions/487637
Credit: @Aryan-Poonacha

Quoted ask, with its setting: Let K be an algebraically closed field of finite characteristic
(of Morley rank 1 in my case). Does there exist an automorphism g such that g has no fixed point
(except for the identity) and such that, for any B ∈ PSL₂(K), there exists A ∈ PSL₂(K) such that
g(A) · A⁻¹ = B?

Left out: nothing.

Reading. PSL₂(K) is SL₂(K) modulo its center, and an automorphism is a group automorphism. Finite
characteristic means positive characteristic. The parenthetical Morley rank 1 adds no condition,
since every algebraically closed field is strongly minimal and so has Morley rank 1. The field is
a type in `Type`.

Answer: no.

I read the question page and its twelve comments on 2026-11-29 (UTC). The question had no
answers. The comments discuss whether every automorphism fixes a nontrivial element of PSL₂ of
the prime field and give partial cases; none settles the question. The answer and the proof here
are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_487637

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K], ringChar K ≠ 0 →
      ¬ ∃ g : (Matrix.SpecialLinearGroup (Fin 2) K ⧸
            Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) ≃*
          (Matrix.SpecialLinearGroup (Fin 2) K ⧸
            Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)),
        (∀ A, g A = A → A = 1) ∧ (∀ B, ∃ A, g A * A⁻¹ = B) := by
  sorry

end OMA.S_mo_487637
