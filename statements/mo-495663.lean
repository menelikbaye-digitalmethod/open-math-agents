import Mathlib
/-! # Pushforward of Line Bundles under Birational Morphisms
https://mathoverflow.net/questions/495663

Affine chart formulation for the blowup of a two-generator ideal (a,b) with
relatively prime nonzero generators. Its charts inside the rational function
field are R[b/a] and R[a/b]; the exceptional Cartier divisor E has equations
 a and b there. The intersection condition computes sections of O(nE) over
the inverse image of Spec R. This calculation is local on the base.
-/
namespace OMA.S_mo_495663
open Algebra
theorem main : ∀ (R K : Type*) [CommRing R] [IsDomain R] [GCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K], ∀ (a b : R), a ≠ 0 → b ≠ 0 → IsRelPrime a b → ∀ (n : ℕ) (q : K),
 (algebraMap R K a ^ n * q ∈ adjoin R ({algebraMap R K b / algebraMap R K a} : Set K) ∧ algebraMap R K b ^ n * q ∈ adjoin R ({algebraMap R K a / algebraMap R K b} : Set K)) ↔ q ∈ Set.range (algebraMap R K) := by sorry
end OMA.S_mo_495663
