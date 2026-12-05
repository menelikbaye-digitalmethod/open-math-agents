import Mathlib

/-! Grothendieck’s description of Chern classes as they appear in Hartshorne
https://mathoverflow.net/questions/495841

Use additive notation for the Picard group `P` on the bundle space: if
`L` represents the tautological line, `-L` represents its dual since their
tensor product is trivial. `c₁` is the first Chern class homomorphism, so
the two generator conventions use `c₁ L` and `c₁ (-L)`. `A` and `B` model
the Chow rings downstairs and upstairs. The last identity describes actual
projection to the base, using only additivity and the projection formula;
the power is taken BEFORE pushforward, not after it.
-/
namespace OMA.S_mo_495841

open Finset

theorem main :
    ∀ (A B P : Type) [CommRing A] [CommRing B] [AddCommGroup P]
      (c₁ : P →+ B) (L : P) (pull : A →+* B) (push : B →+ A)
      (proj : ∀ a b, push (pull a * b) = a * push b)
      (r : ℕ) (c : ℕ → A),
      let hart := ∑ i ∈ range (r+1), (-1 : B)^i * pull (c i) * (c₁ (-L))^(r-i)
      let groth := ∑ i ∈ range (r+1), pull (c i) * (c₁ L)^(r-i)
      c₁ (-L) = -c₁ L ∧ hart = (-1:B)^r * groth ∧
        (hart = 0 ↔ groth = 0) ∧
        push hart = (-1:A)^r * (∑ i ∈ range (r+1), c i * push ((c₁ L)^(r-i))) := by
  sorry

end OMA.S_mo_495841
