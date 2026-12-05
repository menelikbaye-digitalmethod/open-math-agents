import Mathlib

/-!
# The factorization example (123)(45678) = (15)(24)(3876) . (14)(268)(357)
The question considers factorizations pi_1 pi_2 = tau_1 tau_2 of a product of two
permutations with disjoint supports (pi_1 on {1,..,n}, pi_2 on {n+1,..,n+m}) such that
every cycle of tau_1 and of tau_2 contains exactly one element of {1,...,n}. It gives the
example n = 3, m = 5: (123)(45678) = (15)(24)(3876) . (14)(268)(357). This file
formalizes exactly this example in the symmetric group on {1,...,8}, with the element k
represented by `k - 1 : Fin 8` and products composed right to left (the Mathlib
convention): the product identity holds and every cycle of both factors contains exactly
one element of {1,2,3}. The general classification question is NOT formalized.

Source: https://mathoverflow.net/questions/228710
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_228710

/-- The cycle `(l₁ l₂ … lₖ)` on `{1,…,8}`, with the element `k` encoded as `k - 1 : Fin 8`. -/
def cyc (l : List ℕ) : Equiv.Perm (Fin 8) := (l.map fun k : ℕ => Fin.ofNat 8 (k - 1)).formPerm

theorem main :
    cyc [1, 2, 3] * cyc [4, 5, 6, 7, 8] =
      (cyc [1, 5] * cyc [2, 4] * cyc [3, 8, 7, 6]) * (cyc [1, 4] * cyc [2, 6, 8] * cyc [3, 5, 7]) ∧
    (∀ τ ∈ [cyc [1, 5] * cyc [2, 4] * cyc [3, 8, 7, 6],
            cyc [1, 4] * cyc [2, 6, 8] * cyc [3, 5, 7]],
      ∀ x : Fin 8, (Finset.univ.filter fun a : Fin 8 => a.val < 3 ∧ τ.SameCycle x a).card = 1) := by sorry

end OMA.S_mo_228710
