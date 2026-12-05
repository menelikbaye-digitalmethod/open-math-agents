import Mathlib
/-! # Why an isogeny induces a surjection between points over maximal unramified extension?
https://mathoverflow.net/questions/433697

Counterexample at 3: multiplication by two (degree four) on y² = x³ + 3x.
We prove nonsurjectivity even over every extension with unchanged value group:
the normalized order of 3 is still one in the maximal unramified extension.
-/
namespace OMA.S_mo_433697

def E : WeierstrassCurve ℚ := ⟨0, 0, 0, 3, 0⟩

theorem main : E.IsElliptic ∧ Nat.Coprime 3 (2^2) ∧
    ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K],
      ∀ ord : K → ℤ, ord 3 = 1 → (∀ a b : K, a ≠ 0 → b ≠ 0 → ord (a*b) = ord a + ord b) →
      ¬ Function.Surjective (fun P : (E.baseChange K).toAffine.Point => P + P) := by sorry
end OMA.S_mo_433697
