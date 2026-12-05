import Mathlib
/-!
# Can the product of a simple and a non-simple indecomposable representation be semisimple?
Source: https://mathoverflow.net/questions/210000
Credit: @Aryan-Poonacha

Giuseppe Sellaroli asks: Are there any circumstances under which the product representation $\rho\otimes\pi$ can be semisimple (isomorphic to a direct sum of irreducible representations)?
Answer: yes. One example uses the sl₂ Verma modules of highest weights
1/2 and 0 over the complex numbers. I read the question, its update and
the comments on 2026-11-29 UTC. There were no answers and no accepted
answer. The example and argument are this submission's own. The additional
finite-dimensional spin(3,1) question is motivation and is left open here.

The Lie algebra is finite-dimensional over a characteristic-zero field;
the two modules may be infinite-dimensional. The tensor product carries
Mathlib's diagonal action. A module is semisimple exactly when its simple
submodules span it.
-/
namespace OMA.S_mo_210000

open scoped TensorProduct

theorem main :
    ∃ (K : Type) (fk : Field K),
      letI := fk
      ∃ (L : Type) (rl : LieRing L),
        letI := rl
        ∃ al : LieAlgebra K L,
          letI := al
          CharZero K ∧ FiniteDimensional K L ∧ LieAlgebra.IsSemisimple K L ∧
            ∃ (V W : Type) (av : AddCommGroup V) (aw : AddCommGroup W),
              letI := av
              letI := aw
              ∃ (mv : Module K V) (mw : Module K W)
                (bv : LieRingModule L V) (bw : LieRingModule L W),
                letI := mv
                letI := mw
                letI := bv
                letI := bw
                ∃ (lv : LieModule K L V) (lw : LieModule K L W),
                  letI := lv
                  letI := lw
                  Nontrivial V ∧ IsSimpleOrder (LieSubmodule K L V) ∧
                    (∃ P : LieSubmodule K L W, P ≠ ⊥ ∧ P ≠ ⊤) ∧
                    (∀ P Q : LieSubmodule K L W,
                      IsCompl P Q → P = ⊥ ∨ Q = ⊥) ∧
                    sSup {P : LieSubmodule K L (V ⊗[K] W) | IsAtom P} = ⊤ := by
  sorry

end OMA.S_mo_210000
