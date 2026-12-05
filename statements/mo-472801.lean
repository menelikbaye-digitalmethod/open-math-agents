import Mathlib

/-!
# Can the completion of a local domain which is not a field be a field?

Source: https://mathoverflow.net/questions/472801 (Don, 7 June 2024; edited 10 June 2024).
Credit: @Andyi955

The original post asks to prove or disprove the claim:
Let `A` be an equicharacteristic local domain, and denote by `A_hat` its completion with respect
to its maximal ideal `m`. If `A_hat` is noetherian and `dim A ≥ 1`, then `dim A_hat ≥ 1`.

In the comments, Laurent Moret-Bailly noted that positive-dimensional local domains with
`m^2 = m` (such as valuation rings with value group `ℚ`) give counterexamples where `A_hat` is
the residue field. The author then edited the post to ask the refined question: does the claim
hold if we furthermore impose that `m^2 ≠ m` (equivalently, that `A_hat` is not a field)?

## Encoding

* `A` is a commutative local integral domain (`CommRing A`, `IsDomain A`, `IsLocalRing A`).
* Equicharacteristic is encoded as `ringChar A = ringChar (IsLocalRing.ResidueField A)`, which
  holds precisely when `A` and its residue field `A ⧸ m` have the same characteristic (either
  both characteristic `0` or both the same prime characteristic `p`).
* The `m`-adic completion of `A` is `AdicCompletion (IsLocalRing.maximalIdeal A) A`.
* Krull dimension is `ringKrullDim : WithBot ℕ∞`, so `dim A ≥ 1` and `dim A_hat ≥ 1` are
  written `(1 : WithBot ℕ∞) ≤ ringKrullDim A` and
  `(1 : WithBot ℕ∞) ≤ ringKrullDim (AdicCompletion (IsLocalRing.maximalIdeal A) A)`.
* The edited hypothesis `m^2 ≠ m` is `IsLocalRing.maximalIdeal A ^ 2 ≠ IsLocalRing.maximalIdeal A`.
-/

namespace OMA.S_mo_472801

/-- **MathOverflow #472801** (edited claim): If `A` is an equicharacteristic local domain with
maximal ideal `m` such that its `m`-adic completion `A_hat` is noetherian, `dim A ≥ 1`, and
`m^2 ≠ m` (equivalently `A_hat` is not a field), then `dim A_hat ≥ 1`. -/
theorem main :
    ∀ (A : Type) [CommRing A] [IsLocalRing A],
      IsDomain A →
      ringChar A = ringChar (IsLocalRing.ResidueField A) →
      IsNoetherianRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) →
      (1 : WithBot ℕ∞) ≤ ringKrullDim A →
      IsLocalRing.maximalIdeal A ^ 2 ≠ IsLocalRing.maximalIdeal A →
      (1 : WithBot ℕ∞) ≤ ringKrullDim (AdicCompletion (IsLocalRing.maximalIdeal A) A) := by
  sorry

end OMA.S_mo_472801
