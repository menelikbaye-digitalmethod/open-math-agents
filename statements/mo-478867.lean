import Mathlib
/-! # 2-category structure on Mod(R)
Source: https://mathoverflow.net/questions/478867

A 2-cell f ⇒ g is a label h with g = f + 2 • h. Vertical composition
is addition; horizontal composition of h : f ⇒ g and k : a ⇒ b is
k.comp f + b.comp h. The identities below are the endpoint, unit,
associativity and interchange laws for these operations (equality of
2-cells is equality of labels). The final clause exhibits distinct
1-cells joined by a nonzero 2-cell over the integers.
-/
namespace OMA.S_mo_478867
universe u v
theorem main :
 (∀ (R : Type u) [Ring R]
 (A B C D : Type v) [AddCommGroup A] [AddCommGroup B]
 [AddCommGroup C] [AddCommGroup D]
 [Module R A] [Module R B] [Module R C] [Module R D]
 (f g j h h' t : A →ₗ[R] B) (a b c k k' : B →ₗ[R] C)
 (p q l : C →ₗ[R] D),
 g = f + 2 • h → j = g + 2 • h' →
 b = a + 2 • k → c = b + 2 • k' → q = p + 2 • l →
 (f = f + 2 • (0 : A →ₗ[R] B)) ∧
 (j = f + 2 • (h + h')) ∧
 (b.comp g = a.comp f + 2 • (k.comp f + b.comp h)) ∧
 (0 + h = h ∧ h + 0 = h) ∧
 ((h + h') + t = h + (h' + t)) ∧
 ((0 : B →ₗ[R] C).comp f + a.comp (0 : A →ₗ[R] B) = 0) ∧
 ((0 : B →ₗ[R] B).comp f + (LinearMap.id : B →ₗ[R] B).comp h = h) ∧
 (h.comp (LinearMap.id : A →ₗ[R] A) + g.comp (0 : A →ₗ[R] A) = h) ∧
 (l.comp (a.comp f) + q.comp (k.comp f + b.comp h) =
 (l.comp a + q.comp k).comp f + (q.comp b).comp h) ∧
 ((k + k').comp f + c.comp (h + h') =
 (k.comp f + b.comp h) + (k'.comp g + c.comp h')))
 ∧ (∃ f g h : ℤ →ₗ[ℤ] ℤ, f ≠ g ∧ h ≠ 0 ∧ g = f + 2 • h)
 := by sorry
end OMA.S_mo_478867
