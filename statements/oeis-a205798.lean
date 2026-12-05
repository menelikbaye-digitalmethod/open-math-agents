import Mathlib

/-!
# A205798: Exceptional parameters of two-weight irreducible cyclic codes

Source: https://oeis.org/A205798
Schmidt and White, Conjecture 4.4 and Table 1:
https://doi.org/10.1006/ffta.2000.0293
-/

namespace OMA.S_oeis_a205798

/-- The Hamming weight of the word whose coordinate at `i` is
`Tr(α * ξ ^ i)` in the prime field. -/
noncomputable def weight {p m len : ℕ} [Fact p.Prime]
    (ξ α : GaloisField p m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin len =>
    Algebra.trace (ZMod p) (GaloisField p m) (α * ξ ^ i.val) ≠ 0)).card

/-- The length and degree specify the field of a primitive root of order
`len`. Outside the semiprimitive case, exactly two nonzero trace-code weights
can occur only at the eleven tabulated indices `u = (p^m - 1)/len`. -/
theorem main :
    ∀ (p m len : ℕ) [Fact p.Prime],
      0 < m → 1 < len → len ∣ p ^ m - 1 → (p - 1) ∣ len →
      (∀ d : ℕ, 0 < d → d < m → ¬ len ∣ p ^ d - 1) →
      ∀ ξ : GaloisField p m, IsPrimitiveRoot ξ len →
        let u := (p ^ m - 1) / len
        (∀ j : ℕ, ¬ u ∣ p ^ j + 1) →
        (∃ w₁ w₂ : ℕ, 0 < w₁ ∧ w₁ < w₂ ∧
          {w : ℕ | 0 < w ∧ ∃ α, weight (len := len) ξ α = w} = {w₁, w₂}) →
        u ∈ ({11, 19, 35, 37, 43, 67, 107, 133, 163, 323, 499} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a205798
