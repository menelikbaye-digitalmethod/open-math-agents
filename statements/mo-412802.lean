import Mathlib

/-!
# A finite test for the Fibonacci regime of a gcd recurrence

Source: https://mathoverflow.net/questions/412802.
Starting at (1,1), a pair stores two consecutive terms in chronological order.
-/
namespace OMA.S_mo_412802

def orbit (c : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 => let (a,b) := orbit c n
           (b, a+b+c*a.gcd b)

/-- In the coprime regime the recurrence reduces to this affine map. -/
def affine {R : Type*} [Semiring R] (c : R) (z : R × R) : R × R :=
  (z.2,z.1+z.2+c)

/-- The product of the two possible Cassini obstructions. -/
def obstruction (c : ℕ) := (2*c+1)*(2*c*(c+1)+1)

def avoidsZero (c p : ℕ) := ∀ j < p^2,
  (affine (c : ZMod p))^[j] (1,1) ≠ (0,0)

/-- The finite coprimality test, an all-time Fibonacci formula at c=9,
and a contrasting eventual scaling law at c=4. -/
theorem main :
    (∀ c, (∀ n, (orbit c n).1.Coprime (orbit c n).2) ↔
      ∀ p, p.Prime → p ∣ obstruction c → avoidsZero c p) ∧
    (∀ n, (orbit 9 n).1 + 9 = 10*Nat.fib (n+1) ∧
      (orbit 9 n).1.Coprime (orbit 9 n).2) ∧
    (∀ n, (orbit 4 (n+15)).1 = 45*(orbit 4 (n+9)).1) := by
  sorry

end OMA.S_mo_412802
