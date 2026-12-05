import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1
import Mathlib
/-!
# Oppermann, step `Oppermann.oppermann_conjecture.parts.ii.R1.H2.R1.H1`: split at `x = 2500`
* `H1`: `x ≤ 2500` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `x > 2500` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1
open Finset
/-- The finite range. -/
def H1 : Prop := ∀ x : ℕ, 1000 < x → x ≤ 70500000000000 → x ≤ 2500 →
    ∃ p ∈ Ioo (x ^ 2) (x * (x + 1)), p.Prime

/-- The remaining range. -/
def H2 : Prop := ∀ x : ℕ, 1000 < x → x ≤ 70500000000000 → 2500 < x →
    ∃ p ∈ Ioo (x ^ 2) (x * (x + 1)), p.Prime

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1.H1 := by
  intro h1 h2 x c0 c1
  by_cases h : x ≤ 2500
  · exact h1 x c0 c1 h
  · exact h2 x c0 c1 (by omega)

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1
