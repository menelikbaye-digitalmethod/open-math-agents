import Mathlib
/-! # Counting / characterizing the isolated points of a particular algebraic variety
https://mathoverflow.net/questions/314948

Use the Zariski topology on rational points, with principal opens as a basis.
-/
namespace OMA.S_mo_314948
abbrev M (F : Type*) (a b : ℕ) := Matrix (Fin a) (Fin b) F
variable {F : Type*} [Field F] {n p q r : ℕ}
def sol (X : M F n p) (Y : M F n r) (U : M F p q) (V : M F q r) :=
 X.transpose * (X * U * V - Y) * V.transpose = 0 ∧ U.transpose * X.transpose * (X * U * V - Y) = 0
abbrev Idx (p q r : ℕ) := (Fin p × Fin q) ⊕ (Fin q × Fin r)
def coord (U : M F p q) (V : M F q r) : Idx p q r → F := Sum.elim (fun i => U i.1 i.2) (fun i => V i.1 i.2)
def isolated (X : M F n p) (Y : M F n r) (z : M F p q × M F q r) := sol X Y z.1 z.2 ∧ ∃ f : MvPolynomial (Idx p q r) F, MvPolynomial.eval (coord z.1 z.2) f ≠ 0 ∧ ∀ w : M F p q × M F q r, sol X Y w.1 w.2 → MvPolynomial.eval (coord w.1 w.2) f ≠ 0 → w = z
theorem main : ∀ (F : Type*) [Field F] (n p q r : ℕ) (X : M F n p) (Y : M F n r), (Infinite F → ∀ z, isolated (q:=q) X Y z → z = (0,0)) ∧ (∀ [Fintype F], Nat.card {z : M F p q × M F q r // isolated (q:=q) X Y z} ≤ Fintype.card F ^ (p*q+q*r)) := by sorry
end OMA.S_mo_314948
