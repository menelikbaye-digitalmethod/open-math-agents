import Mathlib
/-! # Arbitrary base change of a parahoric subgroup in split case
https://mathoverflow.net/questions/459156

Rank-one counterexample, in matrix coordinates. Use F₂[[s]] → F₂[[t]], s ↦ t².
The standard SL₂ Iwahori has coordinates (a,b,c,d) with ad-sbc=1 and
matrix [[a,b],[sc,d]]. Thus its base-changed points are H 2 below.
In the lattice tree, facets are vertices and edges; choosing a basis of a
lattice (adapted to the residue line for an edge) gives H 0 and H 1,
respectively, up to GL₂-conjugacy. We exclude *every* such conjugate.
-/
namespace OMA.S_mo_459156
abbrev R := PowerSeries (ZMod 2)
abbrev K := FractionRing R
abbrev M := Matrix (Fin 2) (Fin 2) K
noncomputable def H (n : ℕ) : Set M := {m | ∃ a b c d : R, m = (!![a,b;PowerSeries.X^n*c,d] : Matrix _ _ R).map (algebraMap R K) ∧ m.det = 1}
theorem main : ∀ n ≤ 1, ∀ g : Mˣ, H 2 ≠ (fun m => (g : M) * m * (↑g⁻¹ : M)) '' H n := by sorry
end OMA.S_mo_459156
