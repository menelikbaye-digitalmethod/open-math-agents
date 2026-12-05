import OMAReductions.R_mo_439892_R1
import Mathlib
/-!
# MO 439892, step `mo-439892.R1.H2`: split at `p = 3000`
* `H1`: `p ≤ 3000` (explicit prime pairs, primality by `norm_num`);
* `H2`: `p > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_mo_439892_R1_H2_R1

/-- The finite range. -/
def H1 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 5 → ¬ (p - 4).Prime → p ≤ 3000 →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

/-- The remaining range. -/
def H2 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 5 → ¬ (p - 4).Prime → 3000 < p →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

theorem main : H1 → H2 → OMA.R_mo_439892_R1.H2 := by
  intro h1 h2 hg p c1 c2 c3
  by_cases h : p ≤ 3000
  · exact h1 hg p c1 c2 c3 h
  · exact h2 hg p c1 c2 c3 (by omega)

end OMA.R_mo_439892_R1_H2_R1
