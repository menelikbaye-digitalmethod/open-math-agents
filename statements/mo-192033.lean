import Mathlib

/-!
# Is there a non-trivial Hopf algebra without left coideal subalgebra?

Source: https://mathoverflow.net/questions/192033 (Sebastien Palcoux, CC BY-SA 3.0).
Credit: @jeremyfo

The source: "Let `H` be a finite dimensional Hopf C*-algebra. A *-subalgebra `I` of `H` is a
left coideal if `Δ(I) ⊂ H ⊗ I`. `H` is called maximal if it has no left coideal *-subalgebra
other than `ℂ` and `H`. Question: Is there a non-trivial maximal finite dimensional Hopf
C*-algebra? (non-trivial means not the Hopf algebra of a group)". Remark of the source: the
Hopf algebra of a group is maximal iff the group is cyclic of prime order.

`main` states the positive answer: such a Hopf C*-algebra exists.

Reading choices, where the source leaves something implicit:
* A finite dimensional Hopf C*-algebra (Kac algebra) is a finite dimensional complex Hopf
  algebra `H` with an involution and a C*-norm for which the comultiplication is a
  *-homomorphism, `Δ(x*) = Δ(x)*`, where `(a ⊗ b)* = a* ⊗ b*` (Mathlib's star on the tensor
  product). The norm is given by `NormedRing` and `CStarRing`, the scalar action comes from
  the Hopf algebra structure, and their compatibility is the hypothesis `‖c • x‖ = ‖c‖ ‖x‖`
  together with `StarModule ℂ H`.
* `Δ(I) ⊂ H ⊗ I`: the image of `I` under `Δ` lies in the range of `H ⊗ I → H ⊗ H`.
* A *-subalgebra contains the unit (`StarSubalgebra`), so `ℂ` is `⊥` and `H` is `⊤`.
* "Not the Hopf algebra of a group": `H` is not isomorphic, as a bialgebra, to a group algebra
  `ℂ[G]`. For a maximal `H` this also excludes the algebra of functions on a group: by the
  remark of the source that group is cyclic of prime order, and its function algebra is the
  group algebra of the dual group. (In a comment the author says "trivial" could also be
  replaced by "commutative and cocommutative".)

Status (not part of the statement): no answer was posted. The source notes that Hopf algebras
of prime dimension are group algebras (Y. Zhu), which settles the prime dimension case.

Not stated here: the motivation in terms of maximal depth 2 subfactors.
-/

namespace OMA.S_mo_192033

open TensorProduct

theorem main :
    ∃ (H : Type) (_ : NormedRing H) (_ : StarRing H) (_ : CStarRing H) (_ : HopfAlgebra ℂ H)
      (_ : StarModule ℂ H),
      Module.Finite ℂ H ∧
      (∀ (c : ℂ) (x : H), ‖c • x‖ = ‖c‖ * ‖x‖) ∧
      (∀ x : H, Coalgebra.comul (R := ℂ) (star x) = star (Coalgebra.comul (R := ℂ) x)) ∧
      (∀ I : StarSubalgebra ℂ H,
        (∀ x ∈ I, Coalgebra.comul (R := ℂ) x ∈
          LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) I.subtype.toLinearMap)) →
        I = ⊥ ∨ I = ⊤) ∧
      ¬ ∃ (G : Type) (_ : Group G), Nonempty (H ≃ₐc[ℂ] MonoidAlgebra ℂ G) := by
  sorry

end OMA.S_mo_192033
