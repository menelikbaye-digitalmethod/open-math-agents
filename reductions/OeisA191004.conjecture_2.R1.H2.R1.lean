import OMAReductions.R_OeisA191004_conjecture_2_R1
import Mathlib
/-!
# A191004 conjecture 2, step `OeisA191004.conjecture_2.R1.H2`: split at `m = 5000`
* `H1`: `3003 < m ≤ 5000` (explicit `p, q`; Jacobi symbols over the explicit factorisation of `m`, by `norm_num`);
* `H2`: `m > 5000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA191004_conjecture_2_R1_H2_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ m : ℕ, 3003 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) → m ≤ 5000 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧
      ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1

/-- The remaining range. -/
def H2 : Prop :=
  ∀ m : ℕ, 5000 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧
      ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1

theorem main : H1 → H2 → OMA.R_OeisA191004_conjecture_2_R1.H2 := by
  intro h1 h2 m c0 c1 c2
  by_cases h : m ≤ 5000
  · exact h1 m c0 c1 c2 h
  · exact h2 m (by omega) c1 c2

end OMA.R_OeisA191004_conjecture_2_R1_H2_R1
