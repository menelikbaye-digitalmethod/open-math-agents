import Mathlib

/-!
# Computing abelianizations of some explict finite subgroups of GL₂(ℤ/pⁿℤ)

Source: https://mathoverflow.net/questions/230406
Credit: @Aryan-Poonacha

The concrete request is: then compute $[H,H]$:
Both displayed families range over invertible matrices with fixed ε.
The scalar u is the inverse of a² − ε b² in the residue ring.
The later requests about methods, references and the other families are omitted.
The question had no accepted answer on 2026-11-29 UTC.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_230406

open Matrix

def H {R : Type*} [CommRing R] (ε : R) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) :=
  Subgroup.closure {g : Matrix.GeneralLinearGroup (Fin 2) R |
    ∃ a b : R, g.val = !![a, b * ε; b, a] ∨
      g.val = !![a, b * ε; -b, -a]}

theorem main : ∀ (p n : ℕ), p.Prime → ∀ (ε : ZMod (p ^ n))
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ n))),
    g ∈ ⁅H ε, H ε⁆ ↔
      ∃ a b u : ZMod (p ^ n), (a ^ 2 - ε * b ^ 2) * u = 1 ∧
        g.val = !![u * (a ^ 2 + ε * b ^ 2), u * (2 * a * b) * ε;
                   u * (2 * a * b), u * (a ^ 2 + ε * b ^ 2)] := by
  sorry

end OMA.S_mo_230406
