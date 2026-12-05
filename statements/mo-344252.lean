import Mathlib

/-!
# Strong approximation, Chinese remainder theorem and surjectivity of reduction

Source: https://mathoverflow.net/questions/344252
Credit: @Aryan-Poonacha

Gory asks: I would like to understand why are the (two last) following statements
equivalents. These are density of the integral matrices in SL(2, Ẑ) and
surjectivity modulo every positive integer. We use the standard inverse limit
description of Ẑ. Matrices of determinant one are compatible families of
matrices of determinant one, with the subspace topology of the product of
the discrete finite groups. The finite congruence conditions generate the
product of the p-adic topologies by the Chinese remainder theorem.

The adelic assertion is background. The later questions about weak
approximation and Hensel's lemma are omitted. The question had no accepted
answer when read on 2026-11-29. The answer and proof are this submission's own.
-/

namespace OMA.S_mo_344252

abbrev SL (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

abbrev reduce (m : ℕ+) : SL ℤ →* SL (ZMod (m : ℕ)) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

abbrev ProSL := {B : (n : ℕ+) → SL (ZMod (n : ℕ)) //
  ∀ (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)) (i j : Fin 2),
    ZMod.castHom h (ZMod (m : ℕ)) ((B n).1 i j) = (B m).1 i j}

def embed (A : SL ℤ) : ProSL :=
  ⟨fun n => reduce n A, fun m n h i j => by
    change (ZMod.castHom h (ZMod (m : ℕ))) ((A.1 i j : ℤ) : ZMod (n : ℕ)) = _
    rw [map_intCast]
    rfl⟩

theorem main : DenseRange embed ↔ ∀ m : ℕ+, Function.Surjective (reduce m) := by
  sorry

end OMA.S_mo_344252
