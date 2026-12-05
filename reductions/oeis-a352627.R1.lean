import OMAStatements.S_oeis_a352627
import Mathlib

-- Reduction oeis-a352627.R1 of A352627: Number of ways to write n as a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2, where a,b,c,d are nonnegative integers.
-- Credit: @PieLord757
-- Proved here: n = 0 is represented, and representability descends by a factor 4, since
-- F(c, d) = c^4 + c^2 d^2 + 4 d^4 satisfies F(2d, c) = 4 F(c, d), so (a, b, c, d) for m
-- gives (2a, 2b, 2d, c) for 4m. Hence every multiple of 4 follows from a smaller number.
-- What is left is n not divisible by 4: n = 1, 2 or 3 mod 4 (H1, H2, H3).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a352627_R1

/-- Every n that is 1 mod 4 is represented. -/
def H1 : Prop := ∀ n : ℕ, n % 4 = 1 →
  ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n

/-- Every n that is 2 mod 4 is represented. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 2 →
  ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n

/-- Every n that is 3 mod 4 is represented. -/
def H3 : Prop := ∀ n : ℕ, n % 4 = 3 →
  ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n

theorem descent (m : ℕ)
    (h : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = m) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 4 * m := by
  obtain ⟨a, b, c, d, h⟩ := h
  exact ⟨2 * a, 2 * b, 2 * d, c, by rw [← h]; ring⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a352627.main := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hc with hc | hc | hc | hc
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · exact ⟨0, 0, 0, 0, by rw [hn]; norm_num⟩
      · have hlt : n / 4 < n := Nat.div_lt_self hn (by norm_num)
        have he : n = 4 * (n / 4) := by omega
        rw [he]
        exact descent (n / 4) (ih (n / 4) hlt)
    · exact h1 n hc
    · exact h2 n hc
    · exact h3 n hc

end OMA.R_oeis_a352627_R1
