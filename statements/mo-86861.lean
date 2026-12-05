import Mathlib
/-! # Defining ℤ in ℚ
Geometric interpretation of the two quantifier patterns: https://mathoverflow.net/questions/86861
We use negation normal form for quantifier-free ring conditions (terms are integer polynomials).
-/
noncomputable section
namespace OMA.S_mo_86861
abbrev RPoly (V : Type) := MvPolynomial V ℤ
def val {V : Type} (p : RPoly V) (x : V → ℚ) := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x p
inductive Cond (V : Type) where
| zero (p : RPoly V)
| nonzero (p : RPoly V)
| conj (a b : Cond V)
| disj (a b : Cond V)
def holds {V : Type} : Cond V → (V → ℚ) → Prop
| .zero p, x => val p x = 0
| .nonzero p, x => val p x ≠ 0
| .conj a b, x => holds a x ∧ holds b x
| .disj a b, x => holds a x ∨ holds b x
abbrev integral (t : ℚ) := ∃ z : ℤ, t = z
/-- Given either definition, obtain a single affine hypersurface: in the universal case
its projected rational points are exactly the nonintegers (the matrix describes a
counterexample); in the universal-existential case integrality means the fiber
projects onto the whole affine space of universal coordinates. -/
theorem main : (∀ (n : ℕ) (c : Cond (Unit ⊕ Fin n)),
 (∀ t, integral t ↔ ¬ ∃ u, holds c (Sum.elim (fun _ => t) u)) →
 ∃ (W : Type) (_ : Fintype W) (p : RPoly ((Unit ⊕ Fin n) ⊕ W)), ∀ t, ¬ integral t ↔ ∃ u w, val p (Sum.elim (Sum.elim (fun _ => t) u) w) = 0) ∧
 (∀ (n m : ℕ) (c : Cond ((Unit ⊕ Fin n) ⊕ Fin m)),
 (∀ t, integral t ↔ ∀ u, ∃ v, holds c (Sum.elim (Sum.elim (fun _ => t) u) v)) →
 ∃ (W : Type) (_ : Fintype W) (p : RPoly (((Unit ⊕ Fin n) ⊕ Fin m) ⊕ W)), ∀ t, integral t ↔ ∀ u, ∃ v w, val p (Sum.elim (Sum.elim (Sum.elim (fun _ => t) u) v) w) = 0) := by sorry
end OMA.S_mo_86861
