import OMAStatements.S_oeis_a282135
import Mathlib

/-!
Reduction oeis-a282135.R1 of A282135 (every n > 15 is a sum of three products of two primes).

Proved here: the conjecture follows from the two Goldbach statements, by residue class mod 4.
* n = 2 mod 4: n / 2 is odd and at least 9, so n / 2 = a + b + c with primes a, b, c (H1, the
  ternary Goldbach statement, which is Helfgott's theorem) and n = 2a + 2b + 2c.
* n = 0 mod 4: n = 2*2 + 2b + 2c with b + c = (n - 4) / 2 even.
* n = 1 mod 4: n = 3*3 + 2b + 2c with b + c = (n - 9) / 2 even.
* n = 3 mod 4: 19 = 2*2 + 2*3 + 3*3, and otherwise n = 3*5 + 2b + 2c with b + c = (n - 15) / 2 even.
The last three classes use H2, the binary Goldbach statement.

Left: H1 (ternary Goldbach for odd numbers from 7 on; a known theorem, not in Mathlib) and
H2 (binary Goldbach).
-/

namespace OMA.R_oeis_a282135_R1

/-- Ternary Goldbach: every odd number from 7 on is a sum of three primes. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 7 ≤ m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

/-- Binary Goldbach: every even number from 4 on is a sum of two primes. -/
def H2 : Prop := ∀ m : ℕ, Even m → 4 ≤ m → ∃ b c : ℕ, b.Prime ∧ c.Prime ∧ b + c = m

lemma p2 : Nat.Prime 2 := Nat.prime_two

lemma p3 : Nat.Prime 3 := Nat.prime_three

lemma p5 : Nat.Prime 5 := Nat.prime_five

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282135.main := by
  intro h1 h2 n hn
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · obtain ⟨b, c, hb, hc, hbc⟩ := h2 ((n - 4) / 2) (Nat.even_iff.2 (by omega)) (by omega)
    exact ⟨2, 2, 2, b, 2, c, p2, p2, p2, hb, p2, hc, by omega⟩
  · obtain ⟨b, c, hb, hc, hbc⟩ := h2 ((n - 9) / 2) (Nat.even_iff.2 (by omega)) (by omega)
    exact ⟨3, 3, 2, b, 2, c, p3, p3, p2, hb, p2, hc, by omega⟩
  · obtain ⟨a, b, c, ha, hb, hc, habc⟩ := h1 (n / 2) (Nat.odd_iff.2 (by omega)) (by omega)
    exact ⟨2, a, 2, b, 2, c, p2, ha, p2, hb, p2, hc, by omega⟩
  · by_cases h19 : n = 19
    · exact ⟨2, 2, 2, 3, 3, 3, p2, p2, p2, p3, p3, p3, by omega⟩
    · obtain ⟨b, c, hb, hc, hbc⟩ := h2 ((n - 15) / 2) (Nat.even_iff.2 (by omega)) (by omega)
      exact ⟨3, 5, 2, b, 2, c, p3, p5, p2, hb, p2, hc, by omega⟩

end OMA.R_oeis_a282135_R1
