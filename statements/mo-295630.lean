import Mathlib

/-!
An algebraic obstruction relevant to MO 295630. The ring A = ℤ × ℤ/2 has a retraction to ℤ but is not flat over ℤ. The functor R ↦ {x : R | 2x = 0, x² = x} is closed under addition and negation, defining the group-scheme structure on Spec A; its map to the terminal group scheme has an identity section, hence is an epimorphism of fppf sheaves, while the map is not flat. This formalizes the split nonflat algebra and the functor's closure laws.
Source: https://mathoverflow.net/questions/295630
-/
namespace OMA.S_mo_295630

theorem main :
    (∀ z : ℤ, ((z, (z : ZMod 2)) : ℤ × ZMod 2).1 = z) ∧
    ¬ Module.Flat ℤ (ℤ × ZMod 2) ∧
    (∀ (R : Type) [CommRing R] (x y : R),
      2*x = 0 → x^2 = x → 2*y = 0 → y^2 = y →
      2*(x+y) = 0 ∧ (x+y)^2 = x+y ∧ 2*(-x) = 0 ∧ (-x)^2 = -x) := by
  sorry
end OMA.S_mo_295630