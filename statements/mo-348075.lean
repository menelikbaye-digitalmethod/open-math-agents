import Mathlib
/-! # Action of étale fundamental group
https://mathoverflow.net/questions/348075

We use the fiber-functor description: specialize `C` to the category of finite étale covers and `F` to geometric fiber. A pointed splitting gives a bijection `e` from that fiber to the sheet labels. For affine fields the geometric points are algebra embeddings into an algebraic closure, whereas ordinary points are prime ideals.
-/
namespace OMA.S_mo_348075
open CategoryTheory
abbrev k := ZMod 2
abbrev L := GaloisField 2 2
abbrev Ω := AlgebraicClosure k
universe u v w
theorem main : (∀ (C : Type u) [Category.{v} C] (F : C ⥤ Type w) (Y : C),
  ∃ ρ : Aut F →* Equiv.Perm (F.obj Y),
    (∀ g x, ρ g x = g.hom.app Y x) ∧
    ∀ (d : ℕ) (e : F.obj Y ≃ Fin d), ∃ σ : Aut F →* Equiv.Perm (Fin d),
      ∀ g x, σ g (e x) = e (ρ g x)) ∧
  (Subsingleton (PrimeSpectrum L) ∧ Nat.card (L →ₐ[k] Ω) = 2 ∧
   ∀ i : L →ₐ[k] Ω, ∃ j : L →ₐ[k] Ω, j ≠ i ∧ (∀ x, j x = (i x)^2) ∧ (∀ x, i x = (j x)^2)) := by sorry
end OMA.S_mo_348075
