import Mathlib

/-!
# A zero fiber and a fiber of size q−1 for sums of matrix conjugacy classes

Source: https://mathoverflow.net/questions/500583 (MathOverflow question by Vanya).
David E Speyer's source comment rules out exact constancy by divisibility.
The author then asks for approximate equality. The examples here exclude both a
uniform bound on additive discrepancy and uniform positive relative comparison, even
for diagonal targets of equal trace and with the required spectral types.
A fiber is represented by its first summand X; the second is uniquely Z−X.
-/

namespace OMA.S_mo_500583

open Matrix Polynomial
open scoped Matrix

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
variable {K : Type*} [Field K]

def nonsplit (D : K) : M K := !![0,D;1,0]
def splitMat (K : Type*) [Field K] : M K := !![1,0;0,-1]
def conjugates (A : M K) : Set (M K) :=
  {X | ∃ P : (M K)ˣ, X = (↑P : M K) * A * (↑(P⁻¹) : M K)}
def fiber (D : K) (Z : M K) : Set (M K) :=
  {X | X ∈ conjugates (nonsplit D) ∧ Z-X ∈ conjugates (splitMat K)}

theorem main :
    (∀ (K : Type) [Field K] [Fintype K] (D : K), ¬IsSquare D → (2 : K) ≠ 0 →
      Irreducible (nonsplit D).charpoly ∧ (splitMat K).charpoly = (X-1) * (X+1) ∧
      (1 : K) ≠ -1 ∧ (nonsplit D).trace + (splitMat K).trace = (0 : M K).trace ∧
      (0 : M K).trace = (splitMat K).trace ∧
      (fiber D (0 : M K)).ncard = 0 ∧ (fiber D (splitMat K)).ncard = Fintype.card K - 1) ∧
    (∀ B : ℕ, ∃ (p : ℕ) (hp : p.Prime), p > B ∧
      letI : Fact p.Prime := ⟨hp⟩
      ∃ D : ZMod p, ¬IsSquare D ∧ (fiber D (0 : M (ZMod p))).ncard = 0 ∧
        (fiber D (splitMat (ZMod p))).ncard > B) := by
  sorry

end OMA.S_mo_500583
