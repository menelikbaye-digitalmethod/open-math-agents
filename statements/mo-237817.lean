import Mathlib

/-!
# Vanishing of power of nilpotent operator ad e in different characteristics

Source: https://mathoverflow.net/questions/237817
Credit: @zarnab222-dev

The source recalls Kostant: for a regular nilpotent e of a simple Lie algebra with Coxeter number h,
(ad e)^(2h-2) is nonzero while (ad e)^(2h-1) = 0 in characteristic 0, and Jantzen's observation that in
characteristic p >= h one has (ad e)^p = 0; it asks for a uniform explanation of the difference.
This states both facts in type A, for sl_n (n >= 2, Coxeter number h = n) and the regular nilpotent
e = sum of the simple root vectors E_{i,i+1}: over the rationals (ad e)^(2n-1) vanishes on every trace-zero
matrix and (ad e)^(2n-2) does not; over ZMod p with p prime and p >= n, (ad e)^p vanishes on sl_n.
Here ad e X = e X - X e and (ad e)^k is the k-fold iterate.
-/

namespace OMA.S_mo_237817

/-- The regular nilpotent e = sum of E_{i,i+1}: entry (i, j) is 1 when j = i + 1. -/
def shift (R : Type) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

/-- The adjoint action ad e X = e X - X e. -/
def ad {R : Type} [Ring R] {n : ℕ} (e : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R :=
  fun X => e * X - X * e

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (∀ X : Matrix (Fin n) (Fin n) ℚ, X.trace = 0 → (ad (shift ℚ n))^[2 * n - 1] X = 0) ∧
      (∃ X : Matrix (Fin n) (Fin n) ℚ, X.trace = 0 ∧ (ad (shift ℚ n))^[2 * n - 2] X ≠ 0)) ∧
    (∀ n p : ℕ, 2 ≤ n → p.Prime → n ≤ p →
      ∀ X : Matrix (Fin n) (Fin n) (ZMod p), X.trace = 0 → (ad (shift (ZMod p) n))^[p] X = 0) := by
  sorry

end OMA.S_mo_237817
