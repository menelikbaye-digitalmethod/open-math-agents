import OMAReductions.R_OeisA232616_conjecture_3_R2_H2_R1
import Mathlib
/-!
# A232616, step `OeisA232616.conjecture_3.R2.H2.R1.H1`: `d^(n-2) a^n + t = b^2` modulo `8`, `4`, `3`
Here `n = d^2 t` is odd, so `d`, `t`, `n - 2` are odd and `n ≥ 4`.
* `H1`: `a` even and `t ≢ 1 (mod 8)`: then `8 ∣ a^n`, so `b^2 ≡ t ∈ {3, 5, 7} (mod 8)`.
* `H2`: `a` odd and `d a + t ≢ 0 (mod 4)`: odd powers fix odd residues mod `4`, so
  `b^2 ≡ d a + t ≡ 2 (mod 4)`.
* `H3`: `d a + t ≡ 2 (mod 3)`: odd powers fix residues mod `3`, so `b^2 ≡ 2 (mod 3)`.
* `H4`: the remaining cases (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1

/-- `a` even and `t ≢ 1`, excluded modulo `8`. -/
def H1 : Prop := ∀ d a b t : ℕ, 1 < d → 0 < a → 0 < b → 0 < t →
  a.Coprime b → let n := d^2*t
  n.Coprime 2 → a % 2 = 0 → t % 8 ≠ 1 → d^(n-2)*a^n+t ≠ b^2

/-- `a` odd and `d a + t ≢ 0`, excluded modulo `4`. -/
def H2 : Prop := ∀ d a b t : ℕ, 1 < d → 0 < a → 0 < b → 0 < t →
  a.Coprime b → let n := d^2*t
  n.Coprime 2 → a % 2 = 1 → (d*a+t) % 4 ≠ 0 → d^(n-2)*a^n+t ≠ b^2

/-- `d a + t ≡ 2`, excluded modulo `3`. -/
def H3 : Prop := ∀ d a b t : ℕ, 1 < d → 0 < a → 0 < b → 0 < t →
  a.Coprime b → let n := d^2*t
  n.Coprime 2 → (d*a+t) % 3 = 2 → d^(n-2)*a^n+t ≠ b^2

/-- The remaining cases. -/
def H4 : Prop := ∀ d a b t : ℕ, 1 < d → 0 < a → 0 < b → 0 < t →
  a.Coprime b → let n := d^2*t
  n.Coprime 2 → ¬ (a % 2 = 0 ∧ t % 8 ≠ 1) → ¬ (a % 2 = 1 ∧ (d*a+t) % 4 ≠ 0) →
  (d*a+t) % 3 ≠ 2 → d^(n-2)*a^n+t ≠ b^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA232616_conjecture_3_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 d a b t c1 c2 c3 c4 c5 n c6
  by_cases e1 : a % 2 = 0 ∧ t % 8 ≠ 1
  · exact h1 d a b t c1 c2 c3 c4 c5 c6 e1.1 e1.2
  by_cases e2 : a % 2 = 1 ∧ (d*a+t) % 4 ≠ 0
  · exact h2 d a b t c1 c2 c3 c4 c5 c6 e2.1 e2.2
  by_cases e3 : (d*a+t) % 3 = 2
  · exact h3 d a b t c1 c2 c3 c4 c5 c6 e3
  exact h4 d a b t c1 c2 c3 c4 c5 c6 e1 e2 e3

end OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1
