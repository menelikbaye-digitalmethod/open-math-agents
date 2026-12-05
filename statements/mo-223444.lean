import Mathlib

/-!
# Tensor of Relative Bases

Source: https://mathoverflow.net/questions/223444
Credit: @pankajarm

What is stated: the fact the asker observes for a tower of cyclotomic fields holds for every
tower of commutative rings `W → V → U` (the top ring `U` need not even be commutative), with no
field or finiteness hypothesis: if `v` is a `W`-basis of `V` (indexed by `κ`) and `u` is a
`V`-basis of `U` (indexed by `ι`), then the products `u i * v j` are a `W`-basis of `U`, i.e.
there is a `W`-basis of `U` indexed by `ι × κ` whose `(i, j)` member is `u i * v j`. This is a
yes to both the main question (is it true in a more general setting) and the bonus question
(the cyclotomic rings `ℤ[ζ_m]`, which are not fields).
Reading choices: a tower of rings is given by `Algebra W V`, `Algebra V U`, `Algebra W U` with
the compatibility `IsScalarTower W V U`; an element `v j` of `V` is viewed in `U` through
`algebraMap V U`; a relative basis is a Mathlib `Module.Basis` over the smaller ring, with
arbitrary (possibly infinite) index types; `is a W-basis of U` is the existence of a
`Module.Basis (ι × κ) W U` with the prescribed members.
Asks left out: the asker's wish to phrase the fact through the tensor product
`U ⊗_V V ≅ U` (the conceptual how-should-I-view-this part) is not formalised.
How it is settled: proved in the proof file from the tower law for bases (Mathlib's
`Module.Basis.smulTower`).
-/

namespace OMA.S_mo_223444

theorem main : ∀ (W V U : Type*) [CommRing W] [CommRing V] [Ring U]
    [Algebra W V] [Algebra V U] [Algebra W U] [IsScalarTower W V U]
    (ι κ : Type*) (u : Module.Basis ι V U) (v : Module.Basis κ W V),
    ∃ b : Module.Basis (ι × κ) W U, ∀ i j, b (i, j) = u i * algebraMap V U (v j) := by sorry

end OMA.S_mo_223444
