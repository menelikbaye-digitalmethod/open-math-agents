import Mathlib
/-! # Adjoint for Spv, the Space of Valuations
https://mathoverflow.net/questions/324656

For the usual space-valued Spv on opposite rings, a left adjoint would represent its point functor by a ring. Even this necessary natural equivalence does not exist. Valuations up to equivalence are encoded by their comparison relations.
-/
namespace OMA.S_mo_324656

def pull {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (v : ValuativeRel R) : ValuativeRel A where
  vle a b := v.vle (f a) (f b)
  vle_total _ _ := v.vle_total _ _
  vle_trans := v.vle_trans
  vle_add h k := by simpa using v.vle_add h k
  mul_vle_mul_left h z := by simpa using v.mul_vle_mul_left h (f z)
  vle_mul_cancel h k := v.vle_mul_cancel (by simpa using h) (by simpa using k)
  not_vle_one_zero := by simpa using v.not_vle_one_zero
  vle_mul_comm := by intros; simp only [map_mul, mul_comm]; exact (v.vle_total _ _).elim id id

theorem main : ¬ ∃ (B : Type) (_ : CommRing B)
    (e : (R : Type) → [CommRing R] → ValuativeRel R ≃ (R →+* B)),
    ∀ (A R : Type) [CommRing A] [CommRing R] (f : A →+* R) (v : ValuativeRel R),
      e A (pull f v) = (e R v).comp f := by sorry
end OMA.S_mo_324656
