import Mathlib

/-! # The ternary generalized Pascal triangle, OEIS A282715

Leroy, Rigo and Stipulanti formulated these recurrences in Section 7 of
arXiv:1705.08343 and established regularity in arXiv:1705.10065.
This proof counts subwords according to their final digit, treating the
empty word as part of the zero bucket.
-/

namespace OMA.S_oeis_a282715

/-- The columns having a positive word-binomial coefficient are exactly
the distinct scattered subwords of the base-three expansion. The digits
here are least significant first, as in Mathlib. Reading a subword as a
number discards leading zeros and includes the empty word, column zero. -/
def support (w : List Nat) : Finset Nat :=
  (w.sublists'.map (Nat.ofDigits 3)).toFinset

def S (n : Nat) : ℤ := (support (Nat.digits 3 n)).card

theorem main : (S 0=1 ∧ S 1=2 ∧ S 2=2) ∧
  (∀ n : Nat, S (3*n+2)=5*S n-S (3*n)-S (3*n+1) ∧
    S (9*n)= -S n+2*S (3*n) ∧
    S (9*n+1)= -2*S n+2*S (3*n)+S (3*n+1) ∧
    S (9*n+3)= -2*S n+S (3*n)+2*S (3*n+1) ∧
    S (9*n+4)= -S n+2*S (3*n+1) ∧
    S (9*n+6)=8*S n-S (3*n)-2*S (3*n+1) ∧
    S (9*n+7)=8*S n-2*S (3*n)-S (3*n+1)) ∧
  (∀ k r : Nat, r<3^k → S (3*3^k+r)=S (3^k+r)+S r ∧
    S (4*3^k+r)=2*S (3^k+r)-S r ∧
    S (5*3^k+r)=S (3^k+r)+2*S (2*3^k+r)-2*S r ∧
    S (6*3^k+r)=S (2*3^k+r)+S r ∧
    S (7*3^k+r)=S (2*3^k+r)+2*S (3^k+r)-2*S r ∧
    S (8*3^k+r)=2*S (2*3^k+r)-S r) ∧
  (∀ k r : Nat, r<3^k → S (2*3^k+r)=S (2*3^k+(3^k-1-r))) := by
  sorry

end OMA.S_oeis_a282715
