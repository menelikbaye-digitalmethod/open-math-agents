import OMAReductions.R_oeis_a095303_R1
import Mathlib
/-!
# A095303, step `oeis-a095303.R1.H2`: `x^2 = y^m + 2` modulo `8`
* `H1`: `y` even and `m ≥ 2`: then `y^m + 2 ≡ 2 (mod 4)`, never a square.
* `H2`: `y` odd with `y ≢ 7 (mod 8)` or `m` even: `y^2 ≡ 1 (mod 8)`, so `y^m + 2` is
  `3`, `3`, `5` or `7` modulo `8`, never a square.
* `H3`: `y ≡ 7 (mod 8)` and `m` odd (the open core): a uniform bound on `m`.
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a095303_R1_H2_R1

/-- Even base. -/
def H1 : Prop := ∀ x y m : ℕ, 2 ≤ y → Even y → 2 ≤ m → x ^ 2 ≠ y ^ m + 2

/-- Odd base, excluded modulo `8`. -/
def H2 : Prop := ∀ x y m : ℕ, 2 ≤ y → Odd y → (y % 8 ≠ 7 ∨ Even m) → x ^ 2 ≠ y ^ m + 2

/-- `y ≡ 7 (mod 8)` and odd exponent. -/
def H3 : Prop := ∃ B : ℕ, ∀ x y m : ℕ, 2 ≤ y → y % 8 = 7 → Odd m → x ^ 2 = y ^ m + 2 → m ≤ B

theorem main : H1 → H2 → H3 → OMA.R_oeis_a095303_R1.H2 := by
  intro h1 h2 ⟨B, h3⟩
  refine ⟨max B 1, fun x y m hy h => ?_⟩
  rcases Nat.even_or_odd y with he | ho
  · by_contra hm
    exact h1 x y m hy he (by omega) h
  · by_cases c : y % 8 = 7 ∧ Odd m
    · exact le_trans (h3 x y m hy c.1 c.2 h) (le_max_left _ _)
    · exfalso
      refine h2 x y m hy ho ?_ h
      by_cases c1 : y % 8 = 7
      · exact Or.inr (Nat.not_odd_iff_even.mp (fun hm => c ⟨c1, hm⟩))
      · exact Or.inl c1

end OMA.R_oeis_a095303_R1_H2_R1
