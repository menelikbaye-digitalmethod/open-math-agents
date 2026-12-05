import Mathlib

/-!
# Mathieu group M23 as an algebraic set in additive polynomial coefficients

Source: https://mathoverflow.net/questions/264513
Credit: @ihor-sokoliuk

For a primitive 23rd root z in any characteristic-two extension field, the 23
equations on the values of the additive polynomial force its coefficients to
belong to the 2048-element subfield and its restriction to permute the 23 roots.
The latter is the additive stabilizer model of the Mathieu group from the source.
-/

namespace OMA.S_mo_264513

def linearized {K : Type*} [Field K] (a : Fin 11 → K) (x : K) : K :=
  ∑ i, a i * x ^ (2 ^ i.val)

theorem main :
    ∀ (K : Type*) [Field K] [CharP K 2] (z : K), IsPrimitiveRoot z 23 →
      ∀ a : Fin 11 → K,
        (∀ j : Fin 23, (linearized a (z ^ j.val)) ^ 23 = 1) ↔
        ((∀ i : Fin 11, (a i) ^ 2048 = a i) ∧
          ∃ σ : Equiv.Perm (Fin 23), ∀ j : Fin 23,
            linearized a (z ^ j.val) = z ^ (σ j).val) := by
  sorry

end OMA.S_mo_264513
