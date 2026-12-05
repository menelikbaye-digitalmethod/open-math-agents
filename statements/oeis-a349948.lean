import Mathlib

/-!
Peter Bala's strong-divisibility conjecture for the powers-of-k
subsequences of Randall L. Rathbun's A349948. The offset is one, with
a(1)=0, a(2)=10 and a(n+2)=4a(n+1)-a(n)+8. This is the recurrence
given in the entry for the tetrahedral-sided isosceles Heron triangle
pairs. The conjecture concerns this indexed sequence.

Stefano Spezia and Michael Somos supplied the closed form and Chebyshev
representation in the entry. Sylvester stated the orbit theorem, and W. S. Foster
proved it in 1889 (Dickson, History of the Theory of Numbers, I, p. 403). Rice
recalls it in Integers 7 (2007), A26, p. 2. In July 2026 Bala also used
it with Chebyshev composition for powers of the ordinary Lucas sequence
(Example 4 of his note). This application identifies the trace-4 sequence
of A349948 as the translated orbit for each positive k.
Sources: https://oeis.org/A349948, https://oeis.org/A000058/a000058_1.pdf,
https://math.colgate.edu/~integers/h26/h26.pdf.
-/

namespace OMA.S_oeis_a349948

def terms : ℕ → ℕ
  | 0 => 0
  | 1 => 10
  | n+2 => 4*terms (n+1)+8-terms n

def a (n : ℕ) : ℕ := terms (n-1)

def Statement : Prop := ∀ k : ℕ, 1 ≤ k → ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
  Nat.gcd (a (k^m)) (a (k^n)) = a (k^(Nat.gcd m n))

theorem main : Statement := by sorry
end OMA.S_oeis_a349948
