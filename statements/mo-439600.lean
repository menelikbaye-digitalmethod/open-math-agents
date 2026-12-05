import Mathlib

/-!
# Derived subgroup of rational points vs. rational points of derived subgroups

Source: https://mathoverflow.net/questions/439600
Credit: @yhay81

For a connected split reductive group `G` over a field `k` there is an inclusion
`[G(k), G(k)] → [G,G](k)`. The question remarks that if `k` is not algebraically closed,
this need not be an equality, "e.g. `PGLₙ` over a finite field".

That example is stated here for `n = 2` and `k = 𝔽₃`. Since `PGL₂` is semisimple, its
derived subgroup is `PGL₂` itself, so `[G,G](k) = PGL₂(𝔽₃)`, and by Hilbert 90
`PGL₂(𝔽₃) = GL₂(𝔽₃) / 𝔽₃ˣ`, the quotient of `GL₂(𝔽₃)` by its center (the scalar
matrices). The claim is then that the commutator subgroup of this finite group is not the
whole group.

Not stated here: the identification of `[PGL₂, PGL₂](𝔽₃)` with `GL₂(𝔽₃)/𝔽₃ˣ` (standard facts
about algebraic groups, which Mathlib does not have), other `n` and finite fields, and the two
questions asking for necessary and sufficient conditions on `G`.
-/

namespace OMA.S_mo_439600

theorem main :
    commutator (GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))) ≠ ⊤ := by
  sorry

end OMA.S_mo_439600
