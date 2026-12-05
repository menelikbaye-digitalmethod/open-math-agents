import Mathlib
/-! # On the analogy between p-derivations and derivations
https://mathoverflow.net/questions/446096

Differences of Frobenius lifts, divided by p and reduced modulo p, obey a Frobenius-twisted derivation law. In contrast, even the canonical p-derivation of the integers cannot be additive.
-/
namespace OMA.S_mo_446096
theorem main : ∀ (p : ℕ), p.Prime →
 (∀ (A B : Type*) [CommRing A] [CommRing B] (q : A →+* B) (_ : (p : B) = 0)
   (_ : Function.Injective (fun x : A => (p : A)*x))
   (φ ψ : A →+* A) (d e : A → A)
   (_ : ∀ x, φ x = x^p + p*d x) (_ : ∀ x, ψ x = x^p + p*e x),
   let D := fun x => q (d x - e x)
   (∀ x y, D (x+y) = D x + D y) ∧
   (∀ x y, D (x*y) = q x ^ p * D y + q y ^ p * D x)) ∧
 (∀ δ : ℤ → ℤ, (∀ x, x = x^p + p*δ x) → ¬ ∀ x y, δ (x+y) = δ x + δ y) := by sorry
end OMA.S_mo_446096
