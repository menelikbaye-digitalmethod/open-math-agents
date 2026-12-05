import Mathlib

/-!
# Largest subgroup of `Out(F̂₂)` which preserves the Nielsen invariant

Source: https://mathoverflow.net/questions/215932
Credit: @yhay81

The question explains that `Aut(F̂₂)` cannot preserve the conjugacy class of `⟨[x, y]⟩`, since
otherwise "all commutators of generating pairs of finite groups generate conjugate subgroups.
This is easily verified to be false - the smallest example is the alternating group `A₅`".

Stated here: the counterexample in `A₅`. There are two generating pairs `(a, b)` and `(c, d)`
of `A₅` (the alternating group on `Fin 5`) such that the cyclic subgroups `⟨[a, b]⟩` and
`⟨[c, d]⟩` are not conjugate in `A₅`. The commutator is `[a, b] = a b a⁻¹ b⁻¹`, written out.

Not stated here: the claim that `A₅` is the smallest such group, and the actual question, which
asks for the largest subgroup of `Out(F̂₂)` preserving the Nielsen invariant.
-/

namespace OMA.S_mo_215932

/-- `A₅` has generating pairs `(a, b)` and `(c, d)` whose commutators generate non-conjugate
subgroups. -/
theorem main :
    ∃ a b c d : alternatingGroup (Fin 5),
      Subgroup.closure {a, b} = ⊤ ∧ Subgroup.closure {c, d} = ⊤ ∧
        ∀ g : alternatingGroup (Fin 5),
          (Subgroup.zpowers (a * b * a⁻¹ * b⁻¹)).map (MulAut.conj g).toMonoidHom ≠ Subgroup.zpowers (c * d * c⁻¹ * d⁻¹) := by
  sorry

end OMA.S_mo_215932
