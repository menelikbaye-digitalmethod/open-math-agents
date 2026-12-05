import Mathlib

/-! # On a rationality question about morphic actions of a unipotent algebraic group

Source: https://mathoverflow.net/questions/344458

A counterexample in the requested local-field case. We use the split unipotent group
`Ga` and the affine line. A polynomial `P` over the base field specifies the regular
map `(s,x) ↦ x + P(s)`; the first two conditions give the action laws after base
change to the algebraic closure. On rational points we use relative Zariski
closedness, i.e. being the common zeros of base-field polynomials.
-/
namespace OMA.S_mo_344458

abbrev k := LaurentSeries (ZMod 2)
abbrev K := AlgebraicClosure k

theorem main : ∃ (P : Polynomial k) (x : k),
    P.eval₂ (algebraMap k K) (0 : K) = 0 ∧
    (∀ s t : K, P.eval₂ (algebraMap k K) (s+t) =
      P.eval₂ (algebraMap k K) s + P.eval₂ (algebraMap k K) t) ∧
    ¬ ∃ S : Set (Polynomial k), ∀ y : k,
      (∃ t : k, x + P.eval t = y) ↔ ∀ Q ∈ S, Q.eval y = 0 := by sorry

end OMA.S_mo_344458
