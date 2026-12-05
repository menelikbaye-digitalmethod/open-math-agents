import Mathlib
/-! # Exactness is often an open condition. How often?
https://mathoverflow.net/questions/121375

First-order deformations over the dual numbers: on a graded module extended by ε²=0,
the differential sends (x,y) to (dx,ex+dy). Indices run through all integers.
-/
namespace OMA.S_mo_121375

def liftD {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (d e : A →ₗ[R] B) (v : A × A) : B × B :=
  (d v.1, e v.1 + d v.2)

theorem main : ∀ (R : Type*) [CommRing R] (M : ℤ → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (d e : ∀ i, M (i+1) →ₗ[R] M i),
    (∀ i (y : M (i+1)), d i y = 0 ↔ ∃ x, d (i+1) x = y) →
    (∀ i x, e i (d (i+1) x) + d i (e (i+1) x) = 0) →
    ∀ i (v : M (i+1) × M (i+1)), liftD (d i) (e i) v = 0 ↔
      ∃ w, liftD (d (i+1)) (e (i+1)) w = v := by sorry
end OMA.S_mo_121375
