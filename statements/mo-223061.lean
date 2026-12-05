import Mathlib
/-! # Action of a Drinfeld modular group on a Drinfeld symmetric space
https://mathoverflow.net/questions/223061

Question 2, negative answer in rank four and dimension two. We work in any
normed overfield of the coefficient ring with the indicated infinity absolute
value, in particular the completed algebraic closure. Membership of the
central lattice in the domain is made explicit. The lower bound on nonzero
coefficient combinations expresses freeness and discreteness at once.
-/
namespace OMA.S_mo_223061
open Matrix Polynomial Set Topology
abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R
noncomputable def comb {k E : Type*} [Field k] [NormedField E]
    (ι : k[X] →+* E) (S : M E) (p q : Fin 2 → k[X]) (i : Fin 2) : E :=
  ι (p i) + ∑ j, ι (q j) * S j i
noncomputable def domain {k E : Type*} [Field k] [NormedField E] (ι : k[X] →+* E) : Set (M E) :=
  {S | ∃ δ : ℝ, 0 < δ ∧ ∀ p q, (p ≠ 0 ∨ q ≠ 0) → ∃ i, δ ≤ ‖comb ι S p q i‖}
theorem main : ∀ {k E : Type*} [Field k] [Finite k] [NeZero (2 : k)] [NormedField E]
    (ι : k[X] →+* E) (ω : E), Function.Injective ι → 1 < ‖ι X‖ →
    ω ∉ Set.range (ι.comp Polynomial.C) → ω^2 ∈ Set.range (ι.comp Polynomial.C) →
    ω • (1 : M E) ∈ domain ι →
    ∀ U ∈ 𝓝[domain ι] (ω • (1 : M E)), ∃ S ∈ U ∩ domain ι,
      ∃ A B C D : M k[X], IsUnit (Matrix.fromBlocks A B C D) ∧
        IsUnit (A.map ι + B.map ι * S) ∧
        C.map ι + D.map ι * S = S * (A.map ι + B.map ι * S) ∧
        C.map ι + D.map ι * (ω • (1 : M E)) ≠
          (ω • (1 : M E)) * (A.map ι + B.map ι * (ω • (1 : M E))) := by sorry
end OMA.S_mo_223061
