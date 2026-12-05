import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2

/-!
# Mod-840 Collapse (`{289, 529}`) and Generalized Type I `p² + 4d` Divisor Sieve

Reduces `Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2` (the `p ≡ 2, 4 (mod 7)` residual
Erdős–Straus branch) via two complementary number-theoretic sieves:

* `H1`:
  1. Using `(p + 4).Coprime (4 * p + 1)` to rule out `p ≡ 1 (mod 5)` (common factor `5`) together
     with `p % 7 ∈ {2, 4}`, the six mod-840 residue classes `{1, 121, 169, 289, 361, 529}` collapse
     to the two classes `p % 840 ∈ {289, 529}`, making `p % 24 = 1` and `p % 7 ∈ {2, 4}` redundant.
  2. **Generalized Type I `p² + 4d` divisor family**: for any odd prime `p` and any `d > 0` with
     `¬ p ∣ d`, any non-square-root divisor `q ∣ p² + 4d` satisfying `4d ∣ q + p` yields positive
     integers `b, c` with `4bcd = (b + c)p + 1` and `b ≠ c`, giving the strict Egyptian-fraction
     decomposition `4 / p = 1 / (cd) + 1 / (bd) + 1 / (bcdp)`.
* `H2`: the residual `p % 840 ∈ {289, 529}` primes satisfying all previous Type II obstructions
  together with the new Type I exclusion for every `d > 0` coprime to `p`.
-/

namespace OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- Collapse of the six mod-840 classes to `{289, 529}` and the generalized Type I `p² + 4d`
divisor theorem producing strict three-term Egyptian fractions for `4 / p`. -/
def H1 : Prop :=
  (∀ p : ℕ,
    (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529) →
    (p + 4).Coprime (4 * p + 1) → (p % 7 = 2 ∨ p % 7 = 4) →
    p % 840 = 289 ∨ p % 840 = 529) ∧
  (∀ p d q : ℕ, p.Prime → p % 2 = 1 → 0 < d → ¬ p ∣ d →
    q ∣ p ^ 2 + 4 * d → 4 * d ∣ q + p → q * q ≠ p ^ 2 + 4 * d →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z)

/-- Residual `p % 840 ∈ {289, 529}` primes filtered by both generalized Type II (`c²d ≤ 144`)
and generalized Type I (`p² + 4d`) divisor exclusions. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 840 = 289 ∨ p % 840 = 529) →
    (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
    (p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨
      p % 13 = 7 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    (p + 4).Coprime (4 * p + 1) →
    (∀ c d : ℕ, 0 < c → 0 < d → c ^ 2 * d ≤ 144 → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1) →
    (∀ d q : ℕ, 0 < d → ¬ p ∣ d → q ∣ p ^ 2 + 4 * d → 4 * d ∣ q + p →
      q * q = p ^ 2 + 4 * d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hp h24 h840 h11 h13 hp4 h4p1 hcop htype2 h7
  have h289 : p % 840 = 289 ∨ p % 840 = 529 := h1.1 p h840 hcop h7
  by_cases htype1 : ∀ d q : ℕ, 0 < d → ¬ p ∣ d → q ∣ p ^ 2 + 4 * d → 4 * d ∣ q + p →
      q * q = p ^ 2 + 4 * d
  · exact h2 p hp h289 h11 h13 hp4 h4p1 hcop htype2 htype1
  · push Not at htype1
    obtain ⟨d, q, hd, hnd, hdvd, hmod, hsq⟩ := htype1
    exact h1.2 p d q hp (by omega) hd hnd hdvd hmod hsq

end OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
