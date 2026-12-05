import Mathlib

/-!
# the Yoneda embedding for finite groups and surjections from a free group

Source: https://mathoverflow.net/questions/253581
Credit: @pankajarm

What is stated: the first numbered question, answered in the negative. There is a finite
(2-generated) group `G` and a bijection `φ` of the set `Surj(F_2, G)` of surjective homomorphisms
from the free group of rank 2 onto `G` that commutes with the action of `Aut(F_2)` by
precomposition, but is not induced by any automorphism `α` of `G` (that is, `φ` is not
`f ↦ α ∘ f`).
Reading choices: `F_2` is `FreeGroup (Fin 2)`, `Aut` is `MulAut`, the `Aut(F_2)`-set `G(F_2)` is the
subtype of surjective homomorphisms with `σ` acting by `f ↦ f ∘ σ`; an equivariant automorphism of
this set is an `Equiv.Perm` with `φ (f ∘ σ) = (φ f) ∘ σ` (written with an auxiliary `g = f ∘ σ` so
that no surjectivity proof appears in the statement); `comes from α` means `φ f = α ∘ f` for all
`f`. Since the conclusion denies the existence of `α`, the set of surjections is automatically
nonempty, so the group found is 2-generated.
Asks left out: questions (2) to (5) (equivariant surjections between different groups, the versions
on single orbits, and the restriction to nonabelian finite simple groups), and the reference
request. The same example also answers (2) negatively with `G' = G`, but that is not stated.
How it is settled: refuted by `G = (Z/5)^2`: surjections are invertible 2x2 matrices mod 5, the
square of the determinant is invariant under `Aut(F_2)` (which acts through `GL_2(Z)`), and `φ` is
the identity where it is 1 and inversion `f ↦ f⁻¹` where it is 4; proved in the proof file.
-/

namespace OMA.S_mo_253581

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (φ : Equiv.Perm {f : FreeGroup (Fin 2) →* G // Function.Surjective f}),
      (∀ (σ : MulAut (FreeGroup (Fin 2)))
          (f g : {f : FreeGroup (Fin 2) →* G // Function.Surjective f}),
          g.1 = f.1.comp σ.toMonoidHom → (φ g).1 = (φ f).1.comp σ.toMonoidHom) ∧
      ¬ ∃ α : MulAut G, ∀ f, (φ f).1 = α.toMonoidHom.comp f.1 := by sorry

end OMA.S_mo_253581
