import OMAReductions.R_oeis_a064807_R1
import Mathlib

/-!
Reduction of oeis-a064807.R1.H1: split the four odd residue classes mod 9.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a064807_R1_H1_R1

/-- The class n ≡ 2 (mod 9). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ∣ ArithmeticFunction.sigma 1 n → Odd n →
    n % 9 = 2 → False

/-- The class n ≡ 4 (mod 9). -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n ∣ ArithmeticFunction.sigma 1 n → Odd n →
    n % 9 = 4 → False

/-- The class n ≡ 6 (mod 9). -/
def H3 : Prop := ∀ n : ℕ, 0 < n → n ∣ ArithmeticFunction.sigma 1 n → Odd n →
    n % 9 = 6 → False

/-- The class n ≡ 8 (mod 9). -/
def H4 : Prop := ∀ n : ℕ, 0 < n → n ∣ ArithmeticFunction.sigma 1 n → Odd n →
    n % 9 = 8 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a064807_R1.H1 := by
  intro h1 h2 h3 h4 n hn hd ho hr
  rcases hr with h | h | h | h
  · exact h1 n hn hd ho h
  · exact h2 n hn hd ho h
  · exact h3 n hn hd ho h
  · exact h4 n hn hd ho h

end OMA.R_oeis_a064807_R1_H1_R1
