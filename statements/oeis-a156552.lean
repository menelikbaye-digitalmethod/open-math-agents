import Mathlib
namespace OMA.S_oeis_a156552

/-- Append e low-order one bits to the base-two representation of x. -/
def ones : ℕ → ℕ → ℕ
  | 0,x => x
  | e+1,x => 2*ones e x+1

/-- Scan the primes in increasing order. For each prime its exponent supplies
one bits, with a zero separating this prime's positions from the next prime's. -/
def pack (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => ones (n.factorization p) (2*pack n ps)

def code (n : ℕ) := pack n ((List.range (n+1)).filter Nat.Prime)

/-- The Baum–Sweet cubic of A037011 after multiplying by x. The coefficient
of x is the first term in the original positive-indexed entry. -/
def Cubic (S : PowerSeries (ZMod 2)) : Prop :=
  S = PowerSeries.X + PowerSeries.X*S^3

def SquareClaim : Prop :=
  (∃! S, Cubic S) ∧
  ∀ S, Cubic S →
    (∀ n, 0<n → (PowerSeries.coeff (code n+1) S=1 ↔ IsSquare n)) ∧
    (PowerSeries.coeff (code 2) S=1 ∧ ¬ IsSquare (2:ℕ))

/-- Count adjacent pairs of binary digits whose higher-order bit is at least
the lower-order bit, as in Kimberling's A033265. -/
def rises (n : ℕ) : ℕ :=
  if n≤1 then 0 else rises (n/2) + (if n%4=1 then 0 else 1)
termination_by n
decreasing_by omega

def DivisorRule (r : ℕ → ℕ) : Prop :=
  r 1=0 ∧ ∀ n, 1<n → r n = ∑ d∈n.divisors, if d=1 then 0 else 2^(rises (r d))

def Statement : Prop := SquareClaim ∧
  ∃ r : ℕ → ℕ, DivisorRule r ∧ ¬ ∃ k : ℕ, ∀ n, 0<n → r n=2^k*code n

theorem main : Statement := by sorry
end OMA.S_oeis_a156552
