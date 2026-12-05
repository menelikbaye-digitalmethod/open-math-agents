import Mathlib

/-!
# On Choudhry's x1^k+x2^k+x3^k+x4^k = y1^k+y2^k+y3^k+y4^k for k=7

Source: https://mathoverflow.net/questions/191932
Credit: @zarnab222-dev

The source uses the form S_k(X) = (X1-X2-X3)^k + (-X1+X2-X3)^k + (-X1-X2+X3)^k + (X1+X2+X3)^k
and says the equation S_k(X) = S_k(Y) is identically true for k = 1 and is true for k = 3, 7 if
X1 X2 X3 = Y1 Y2 Y3 and 2(X1^4+X2^4+X3^4) - 5(X1^2+X2^2+X3^2)^2 equals the same expression in Y.
It then lists seven solutions (u1,...,u5) with X = (u1 u2, u3 u4, 2 u5), Y = (2 u1 u4, u2 u3, u5).
Stated here, over the integers: (1) S_1(X) = S_1(Y) always, and the two conditions imply
S_3(X) = S_3(Y) and S_7(X) = S_7(Y); (2) each of the seven listed rows gives X, Y satisfying both
conditions and S_k(X) = S_k(Y) for k = 1, 3, 7.
-/

namespace OMA.S_mo_191932

/-- The form S_k(X1, X2, X3) of the source. -/
def S (k : ℕ) (a b c : ℤ) : ℤ :=
  (a - b - c) ^ k + (-a + b - c) ^ k + (-a - b + c) ^ k + (a + b + c) ^ k

/-- The quartic in the second condition. -/
def Q (a b c : ℤ) : ℤ := 2 * (a ^ 4 + b ^ 4 + c ^ 4) - 5 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2

/-- The table of the source, rows (u1, u2, u3, u4, u5). -/
def table : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(127, 139, 313, 1, 23647), (227, 27, 113, 13, 1305), (14737, 139, 15899, 25, 544069),
   (303, 304, 338, 37, 24616), (431, 187, 365, 49, 6929), (871, 163, 4364, 127, 254405),
   (439, 2459, 247, 1175, 261851)]

theorem main :
    (∀ a b c d e f : ℤ, S 1 a b c = S 1 d e f ∧
      (a * b * c = d * e * f → Q a b c = Q d e f → S 3 a b c = S 3 d e f ∧ S 7 a b c = S 7 d e f)) ∧
    (∀ u ∈ table,
      let a := u.1 * u.2.1
      let b := u.2.2.1 * u.2.2.2.1
      let c := 2 * u.2.2.2.2
      let d := 2 * u.1 * u.2.2.2.1
      let e := u.2.1 * u.2.2.1
      let f := u.2.2.2.2
      a * b * c = d * e * f ∧ Q a b c = Q d e f ∧
        S 1 a b c = S 1 d e f ∧ S 3 a b c = S 3 d e f ∧ S 7 a b c = S 7 d e f) := by
  sorry

end OMA.S_mo_191932
