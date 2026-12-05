import Mathlib
/-! # Confusion with formally unramified = immersion and formally smooth = submersion
https://mathoverflow.net/questions/247926

Affine infinitesimal lifting criteria and their consequences for tangent maps at rational points. -/
namespace OMA.S_mo_247926
variable {k : Type} [Field k] {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
abbrev D (k : Type) [Field k] := TrivSqZeroExt k k
def tangent {C : Type} [CommRing C] [Algebra k C] (p : C →ₐ[k] k) := {v : C →ₐ[k] D k // (TrivSqZeroExt.fstHom k k k).comp v = p}
def differential (f : A →ₐ[k] B) (p : B →ₐ[k] k) (v : tangent p) : tangent (p.comp f) := ⟨v.val.comp f, congrArg (fun g : B →ₐ[k] k => g.comp f) v.property⟩
def SquareZero {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (q : R →ₐ[k] S) := Function.Surjective q ∧ ∀ x y, q x = 0 → q y = 0 → x*y = 0
def Lifting (f : A →ₐ[k] B) (criterion : Type → Prop) := ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (q : R →ₐ[k] S), SquareZero q → ∀ (a : A →ₐ[k] R) (b : B →ₐ[k] S), q.comp a = b.comp f → criterion {l : B →ₐ[k] R // q.comp l = b ∧ l.comp f = a}
theorem main : ∀ (f : A →ₐ[k] B) (p : B →ₐ[k] k), (Lifting f Subsingleton → Function.Injective (differential f p)) ∧ (Lifting f Nonempty → Function.Surjective (differential f p)) := by sorry
end OMA.S_mo_247926
