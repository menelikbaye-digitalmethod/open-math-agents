import Mathlib

/-! # Variation on an exact sequence of logarithmic differentials
Source: https://mathoverflow.net/questions/213162

The sequence is stated on arbitrary adapted SNC coordinate stalks. `h` indexes
removed components, and `w` indexes a wedge of degree `p`. In the middle
module the basis uses ordinary differentials in the removed directions and
logarithmic differentials along the retained divisor. The source uses the
full logarithmic basis multiplied by a local equation of the removed divisor.
The last term is the image sheaf of simultaneous tangential restriction to
the removed components (each with the retained logarithmic boundary). Its
explicit coordinate model below uses a quotient for each wedge: its equation
is the product of the removed coordinates *not* in that wedge. These stalk
models represent the canonical image, rather than requiring a choice of
coordinates to glue the last term.
-/
namespace OMA.S_mo_213162

theorem main :
    ∀ {R : Type} [CommRing R] [IsDomain R] (n p : ℕ)
      (h : Finset (Fin n)) (x : Fin n → R),
      (∀ i ∈ h, Prime (x i)) →
      (∀ i ∈ h, ∀ j ∈ h, i ≠ j → ¬ x i ∣ x j) →
      let W := {w : Finset (Fin n) // w.card = p}
      let e := fun w : W => ∏ i ∈ h \ w.val, x i
      let Q := (w : W) → R ⧸ Ideal.span {e w}
      let T := (i : {i // i ∈ h}) →
        (w : {w : W // i.val ∉ w.val}) → R ⧸ Ideal.span {x i.val}
      ∃ (a : (W → R) →ₗ[R] (W → R)) (b : (W → R) →ₗ[R] Q)
        (c : Q →ₗ[R] T),
        (∀ u w, a u w = e w * u w) ∧
        (∀ u w, b u w = Ideal.Quotient.mk (Ideal.span {e w}) (u w)) ∧
        (∀ u i w, c (b u) i w = Ideal.Quotient.mk (Ideal.span {x i.val}) (u w.val)) ∧
        Function.Injective a ∧ Function.Exact a b ∧ Function.Surjective b ∧
        Function.Injective c := by sorry

end OMA.S_mo_213162
