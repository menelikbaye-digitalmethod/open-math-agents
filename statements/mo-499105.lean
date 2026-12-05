import Mathlib
/-! # Comparing i-th minima of a lattice and discrete subgroup
https://mathoverflow.net/questions/499105 -/
namespace OMA.S_mo_499105
open Polynomial
abbrev V (F : Type) [Field F] := Fin 3 → LaurentSeries F
noncomputable def u (F : Type) [Field F] : LaurentSeries F := (HahnSeries.single (-1 : ℤ) (1 : F))
noncomputable def flow (F : Type) [Field F] (j : Fin 3) : LaurentSeries F := if j = 2 then (u F) ^ (-2 : ℤ) else u F
noncomputable def weight (F : Type) [Field F] [Fintype F] (j : Fin 3) : ℝ := if j = 2 then (Fintype.card F : ℝ)⁻¹ else Real.sqrt (Fintype.card F)
/-- Bounded vectors with polynomial coordinates in U^m, U = sqrt(T). The norm of a nonzero polynomial in U^m is |U|^(m deg). -/
noncomputable def bounded (F : Type) [Field F] [Fintype F] (m : ℕ) (r : ℝ) : Set (V F) := {v | ∃ p : Fin 3 → F[X], (∀ j, v j = flow F j * aeval ((u F)^m) (p j)) ∧ ∀ j, p j ≠ 0 → weight F j * (Real.sqrt (Fintype.card F))^(m * (p j).natDegree) ≤ r}
noncomputable def minimum (F : Type) [Field F] [Fintype F] (m i : ℕ) : ℝ := sInf {r : ℝ | 0 ≤ r ∧ i ≤ Module.finrank (LaurentSeries F) (Submodule.span (LaurentSeries F) (bounded F m r))}
theorem main : ∀ (F : Type) [Field F] [Fintype F] (i : ℕ), 1 ≤ i → i ≤ 3 → minimum F 1 i = minimum F 2 i := by sorry
end OMA.S_mo_499105
