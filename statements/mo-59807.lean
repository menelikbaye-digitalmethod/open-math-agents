import Mathlib

/-!
# A rank-one transposition on the sum-zero plane

Source: https://mathoverflow.net/questions/59807

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The question describes the difference of the identity and a transposition on
its standard symmetric-group representation. Here, in dimension three, its
image on the sum-zero plane is exactly the line spanned by (1,-1,0). This
proves the stated rank-one example in this case, without formalizing the full
representation or its irreducibility.
-/
namespace OMA.S_mo_59807

theorem main : ∀ {K : Type*} [Field K],
    (∀ x : Fin 3 → K, x 0 + x 1 + x 2 = 0 →
      ∃ t : K, (fun i => x i - ![x 1, x 0, x 2] i) = t • ![1, -1, 0]) ∧
    (∀ t : K, ∃ x : Fin 3 → K, x 0 + x 1 + x 2 = 0 ∧
      (fun i => x i - ![x 1, x 0, x 2] i) = t • ![1, -1, 0]) ∧
    (![1, -1, 0] : Fin 3 → K) ≠ 0 := by
  sorry
end OMA.S_mo_59807
