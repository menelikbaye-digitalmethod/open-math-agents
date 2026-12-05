import Mathlib
/-! # Ext groups of tensor products of Specht modules
https://mathoverflow.net/questions/397214

Counterexample for both degrees: take k = F₂, a = 1, b = 2,
λ = μ = (1), ν = (3). A one-row (skew) tableau has just one row tabloid and trivial column group, so its Specht module and its dual are trivial lines. Thus both arguments of Ext are the trivial line. We express Ext(k,k) by its inhomogeneous group cochain complex: a nonzero class is a cocycle which is not a coboundary. All differential signs are plus in F₂.
-/
namespace OMA.S_mo_397214
abbrev G := Equiv.Perm (Fin 1) × Equiv.Perm (Fin 2)
abbrev K := ZMod 2

theorem main :
    (∃ f : G → K, (∀ g h, f (g*h) = f g + f h) ∧
      ¬ ∃ c : K, ∀ g, f g = c - c) ∧
    (∃ z : G → G → K, (∀ g h i, z h i + z (g*h) i + z g (h*i) + z g h = 0) ∧
      ¬ ∃ u : G → K, ∀ g h, z g h = u h + u (g*h) + u g) := by sorry
end OMA.S_mo_397214
