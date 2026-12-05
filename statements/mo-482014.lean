import Mathlib
/-! # Full level structure Deligne-Rapoport v.s. Katz-Mazur
Source: https://mathoverflow.net/questions/482014

On the invertible-level locus both markings are isomorphisms. In the category of commutative group schemes over the base, T denotes the torsion object and A the standard constant object. A reason to use DR coordinates is that changes of standard coordinates act on the left by postcomposition, simply transitively when a marking exists. In KM bases the same left action requires an inverse. We state this categorical reason for arbitrary objects, so it applies in particular to these group schemes.
-/
namespace OMA.S_mo_482014
open CategoryTheory
universe v u
theorem main : ∀ {C : Type u} [Category.{v} C] (T A : C),
    ∃ flip : (T ≅ A) ≃ (A ≅ T),
      (∀ d, flip d = d.symm) ∧
      (∀ (g h : A ≅ A) (d : T ≅ A), (d.trans h).trans g = d.trans (h.trans g)) ∧
      (∀ (d e : T ≅ A), ∃! g : A ≅ A, d.trans g = e) ∧
      (∀ (g : A ≅ A) (d : T ≅ A), flip (d.trans g) = g.symm.trans (flip d)) := by sorry
end OMA.S_mo_482014
