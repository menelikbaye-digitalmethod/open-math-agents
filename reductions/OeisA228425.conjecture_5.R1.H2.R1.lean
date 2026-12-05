import OMAReductions.R_OeisA228425_conjecture_5_R1
import Mathlib
/-!
# A228425 conjecture 5, step `OeisA228425.conjecture_5.R1.H2`: split at `n = 120`
* `H1`: `n ≤ 120` for all pairs with `k ≥ 4` (explicit witnesses, primality by `norm_num`);
* `H2`: `n > 120` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA228425_conjecture_5_R1_H2_R1
open OeisA228425

/-- The finite range. -/
def H1 : Prop := ∀ k m : ℕ, 4 ≤ k → (k, m) ∈ sunPolygonalPairs →
  ∀ n : ℕ, 1 < n → n ≤ 120 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber m y)

/-- The remaining range. -/
def H2 : Prop := ∀ k m : ℕ, 4 ≤ k → (k, m) ∈ sunPolygonalPairs →
  ∀ n : ℕ, 1 < n → 120 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_5_R1.H2 := by
  intro h1 h2 k m hk hm n hn
  by_cases h : n ≤ 120
  · exact h1 k m hk hm n hn h
  · exact h2 k m hk hm n hn (by omega)

end OMA.R_OeisA228425_conjecture_5_R1_H2_R1
