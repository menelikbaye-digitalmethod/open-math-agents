import OMAReductions.R_arxiv_1801_04770_R1
import Mathlib
/-!
# Step `arxiv-1801.04770.R1.H2`: `(a^n - 2)(b^n - 2)` modulo `4` and `8`
* `H1`: `a`, `b` of opposite parity. For even `a` and `n ≥ 2`, `a^n - 2 ≡ 2 (mod 4)`, while
  `b^n - 2` is odd, so the product is `2 (mod 4)`, never a square.
* `H2`: `a`, `b` odd, `n` odd and `(a - 2)(b - 2) ≢ 1 (mod 8)`. Then `a^n ≡ a`, `b^n ≡ b (mod 8)`,
  so the product is an odd residue other than `1` modulo `8`, never a square.
* `H3`: the remaining cases (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_arxiv_1801_04770_R1_H2_R1

/-- Opposite parity. -/
def H1 : Prop := ∀ a b n x : ℕ, 2 < a → a < b → 6 < n →
    (Odd n ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ Odd ((a ^ n - 2).factorization q) ∧
      Odd ((b ^ n - 2).factorization q)) →
    (a + b) % 2 = 1 → ((a : ℤ) ^ n - 2) * ((b : ℤ) ^ n - 2) ≠ (x : ℤ) ^ 2

/-- Both odd, `n` odd, excluded modulo `8`. -/
def H2 : Prop := ∀ a b n x : ℕ, 2 < a → a < b → 6 < n →
    (Odd n ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ Odd ((a ^ n - 2).factorization q) ∧
      Odd ((b ^ n - 2).factorization q)) →
    a % 2 = 1 → b % 2 = 1 → Odd n → (a - 2) * (b - 2) % 8 ≠ 1 → ((a : ℤ) ^ n - 2) * ((b : ℤ) ^ n - 2) ≠ (x : ℤ) ^ 2

/-- The remaining cases. -/
def H3 : Prop := ∀ a b n x : ℕ, 2 < a → a < b → 6 < n →
    (Odd n ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ Odd ((a ^ n - 2).factorization q) ∧
      Odd ((b ^ n - 2).factorization q)) →
    (a + b) % 2 = 0 → ¬ (a % 2 = 1 ∧ b % 2 = 1 ∧ Odd n ∧ (a - 2) * (b - 2) % 8 ≠ 1) → ((a : ℤ) ^ n - 2) * ((b : ℤ) ^ n - 2) ≠ (x : ℤ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1801_04770_R1.H2 := by
  intro h1 h2 h3 a b n x c1 c2 c3 c4
  by_cases d1 : (a + b) % 2 = 1
  · exact h1 a b n x c1 c2 c3 c4 d1
  by_cases d2 : a % 2 = 1 ∧ b % 2 = 1 ∧ Odd n ∧ (a - 2) * (b - 2) % 8 ≠ 1
  · exact h2 a b n x c1 c2 c3 c4 d2.1 d2.2.1 d2.2.2.1 d2.2.2.2
  exact h3 a b n x c1 c2 c3 c4 (by omega) d2

end OMA.R_arxiv_1801_04770_R1_H2_R1
