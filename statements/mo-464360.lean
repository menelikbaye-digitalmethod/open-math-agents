import Mathlib

/-! MathOverflow 464360. The input n corresponds to the odd candidate k = 2n+1.
The iteration holds its value fixed once it reaches 2n. Reaching k in finitely
many steps thus says exactly that the stopping value b(n) equals k. -/
namespace OMA.S_mo_464360

def step (n a : ℕ) : ℕ :=
  if a < 2*n then a + min (2 ^ a.factorization 2) (a / 2 ^ a.factorization 2) else a

/-- Each pair of set bits contributes a one to its sum of bit positions.
Binary long multiplication requires no carry precisely when all such sums are distinct. -/
def CarryFree (u v : ℕ) : Prop :=
  ∀ i j p q : ℕ, u.testBit i = true → v.testBit j = true →
    u.testBit p = true → v.testBit q = true → i+j = p+q → i = p ∧ j = q

theorem main : ∀ n : ℕ, (∃ s : ℕ, (step n)^[s] n = 2*n+1) →
    ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u*v = 2*n+1 ∧ CarryFree u v := by sorry

end OMA.S_mo_464360
