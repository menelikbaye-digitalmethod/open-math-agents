import Mathlib

/-!
# Derived subgroup of rational points versus rational points of derived subgroup

Source: https://mathoverflow.net/questions/195576
Credit: @yhay81

For a connected algebraic group `G` over `𝔽_p` and `q = pⁿ`, the question remarks that the
groups `G'(𝔽_q)` (rational points of the derived subgroup) and `G(𝔽_q)'` (derived subgroup of
the rational points) are not always equal, "for example, when `G = PGL_k`".

That example is stated here for `k = 2` and `q = 3`. Since `PGL₂` is semisimple, `G' = PGL₂`,
so `G'(𝔽₃) = PGL₂(𝔽₃)`, and by Hilbert 90 `PGL₂(𝔽₃) = GL₂(𝔽₃) / 𝔽₃ˣ`, the quotient of
`GL₂(𝔽₃)` by its center (the scalar matrices). The claim is that the derived subgroup of this
finite group is a proper subgroup, so `G(𝔽₃)' ≠ G'(𝔽₃)`.

Not stated here: the identification of `PGL₂(𝔽₃)` as the rational points of `PGL₂` (standard
facts about algebraic groups, which Mathlib does not have), other `k` and `q`, the claim that
the quotients `A_q` are isomorphic for `PGL₂`, and the questions about `A_q` in general.
-/

namespace OMA.S_mo_195576

theorem main :
    commutator (GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))) ≠ ⊤ := by
  sorry

end OMA.S_mo_195576
