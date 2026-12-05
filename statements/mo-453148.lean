import Mathlib

/-! # Extension of averaged nonexpansiveness for mappings that are not self maps

Source: https://mathoverflow.net/questions/453148

For a map between different Hilbert spaces, an isometric reference map from the
(domain) subset into the codomain replaces the identity. The theorem gives the
usual squared-distance characterization of averagedness relative to that map.
-/
namespace OMA.S_mo_453148

theorem main : ∀ {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (D : Set H) (i f : D → G)
    (_hi : ∀ x y : D, ‖i x - i y‖ = ‖(x : H) - y‖)
    (a : ℝ) (_ha : 0 < a) (_hb : a < 1),
    (∃ g : D → G, (∀ x y : D, ‖g x - g y‖ ≤ ‖(x : H) - y‖) ∧
      ∀ x, f x = (1-a) • i x + a • g x) ↔
    ∀ x y : D, ‖f x - f y‖ ^ 2 + ((1-a)/a) * ‖(i x - f x) - (i y - f y)‖ ^ 2 ≤
      ‖(x : H) - y‖ ^ 2 := by sorry

end OMA.S_mo_453148
