import Mathlib

/-! # Multiplicative structure of the K-theory of Severi-Brauer varieties
https://mathoverflow.net/questions/352471

Split degree two, in degree zero: use the projective-bundle presentation,
with X representing the tautological line bundle. The proposed cyclic
multiplication would make the square of this basis class equal to one.
-/
namespace OMA.S_mo_352471
open Polynomial
noncomputable abbrev K := AdjoinRoot ((X - 1 : ℤ[X]) ^ 2)
noncomputable def L : K := AdjoinRoot.root _
theorem main : L ^ 2 = 2 * L - 1 ∧ L ^ 2 ≠ 1 := by sorry
end OMA.S_mo_352471
