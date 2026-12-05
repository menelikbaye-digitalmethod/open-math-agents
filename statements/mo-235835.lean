import Mathlib

/-!
# The augmentation filtration on a group ring

Source: https://mathoverflow.net/questions/235835
Credit: @pankajarm

What is stated: the first part of the question, for the truncated group rings `ℚG / I^n`. Let `G`
be any group, `I` the augmentation ideal of `ℚG` (the kernel of `∑ a_i g_i ↦ ∑ a_i`), and `n` a
natural number. Then every ring automorphism `f` of `ℚG / I^n` maps the augmentation ideal
`I / I^n` (the image of `I` in the quotient) onto itself: `f x ∈ I / I^n ↔ x ∈ I / I^n`. So the
answer to the question for `ℚG^(n)` is yes: the augmentation ideal is determined by the algebraic
structure.
Reading choices: `ℚG` is `MonoidAlgebra ℚ G`; `I` is `RingHom.ker` of the augmentation, written
as `MonoidAlgebra.lift ℚ ℚ G 1` (it sends every group element to `1`); `I / I^n` is
`Ideal.map (Ideal.Quotient.mk (I ^ n)) I`. The question asks about automorphisms of the Hopf
algebra structure; each of these is in particular an automorphism of the underlying ring, and the
statement is made for all ring automorphisms, which is stronger. All `n` are allowed (for `n = 0`
the quotient is the zero ring).
Asks left out: the completed group ring (the inverse limit of the `ℚG / I^n`), and the request
for a class of groups in case the answer were negative.
How it is settled: proved in the proof file. For `n ≥ 1` the ideal `I / I^n` is exactly the set
of elements `x` with `x ^ n = 0`, since the quotient by it is the field `ℚ`; this set is preserved
by every ring automorphism.
-/

namespace OMA.S_mo_235835

/-- The augmentation ideal of the rational group ring of `G`. -/
noncomputable abbrev augIdeal (G : Type) [Group G] : Ideal (MonoidAlgebra ℚ G) :=
  RingHom.ker (MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ))

theorem main : ∀ (G : Type) [Group G] (n : ℕ)
    (f : (MonoidAlgebra ℚ G ⧸ augIdeal G ^ n) ≃+* (MonoidAlgebra ℚ G ⧸ augIdeal G ^ n))
    (x : MonoidAlgebra ℚ G ⧸ augIdeal G ^ n),
    f x ∈ (augIdeal G).map (Ideal.Quotient.mk (augIdeal G ^ n)) ↔
      x ∈ (augIdeal G).map (Ideal.Quotient.mk (augIdeal G ^ n)) := by sorry

end OMA.S_mo_235835
