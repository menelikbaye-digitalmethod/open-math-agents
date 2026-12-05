import Mathlib

/-!
# A base-p digit sum inequality for products of exponents

Source: https://arxiv.org/abs/2407.04570, Conjecture 5.1 and the definition
of the exponent product preceding Corollary 1.3. A positive product whose
residue vanishes is represented by q-1. The inequality uses doubled digit
sums to avoid rational arithmetic. Exception (ii) is printed as equality of
integers, so it is expressed by clearing the denominator 3.
-/
namespace OMA.S_arxiv_2407_04570

def digitSum (p m : ℕ) : ℕ := (Nat.digits p m).sum

def star (q e d : ℕ) : ℕ :=
  if e = 0 ∨ d = 0 then 0 else ((e*d-1) % (q-1))+1

def exception (p n d : ℕ) : Prop :=
  digitSum p d = 2 ∨
    (p = 5 ∧ Odd n ∧ ∃ i j : ℕ, 3*d = 5^j * (5^i+1))

theorem main : ∀ (p n d : ℕ), p.Prime → 0 < n → 0 < d → d ≤ p^n-1 →
    d % (p-1) ≠ 1 % (p-1) → d % (p-1) ≠ ((p+1)/2) % (p-1) →
    ¬ exception p n d → ∃ e : ℕ, 0 < e ∧ e ≤ p^n-1 ∧
      n*(p-1) + 2*digitSum p e < 2*digitSum p (star (p^n) e d) := by sorry

end OMA.S_arxiv_2407_04570
