import Mathlib

namespace OMA.S_mo_337136

def torsionIdeal {R : Type*} [CommRing R] (a : R) : Ideal R where
  carrier := {b | ∃ s : R, s * a = a ∧ s * b = 0}
  zero_mem' := ⟨1, one_mul _, mul_zero _⟩
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s*t, by rw [mul_assoc, ht, hs], ?_⟩
    rw [mul_add, mul_right_comm s t x, hx, zero_mul, mul_assoc, hy, mul_zero, add_zero]
  smul_mem' := by
    rintro r x ⟨s, hs, hx⟩
    exact ⟨s, hs, by change s * (r*x) = 0; rw [mul_left_comm, hx, mul_zero]⟩

def ann {R : Type*} [CommRing R] (a : R) : Ideal R where
  carrier := {b | b*a = 0}
  zero_mem' := zero_mul a
  add_mem' := by rintro x y hx hy; change (x+y)*a = 0; rw [add_mul, hx, hy, zero_add]
  smul_mem' := by rintro r x hx; change (r*x)*a = 0; rw [mul_assoc, hx, mul_zero]

theorem main :
    ∀ (R : Type*) [CommRing R] (a : R),
      (∀ b : R, Disjoint (Ideal.span {a}) (Ideal.span {b}) →
        ann a ⊔ ann b = ⊤) ↔
      ∀ J : Ideal (R ⧸ torsionIdeal a), J ≠ ⊥ →
        ¬ Disjoint J (Ideal.span {Ideal.Quotient.mk (torsionIdeal a) a}) := by
  sorry

end OMA.S_mo_337136
