import OMAStatements.S_mo_435822

open scoped Ideal.Quotient TensorProduct

namespace OMA.S_mo_435822

/-- Over a ring with principal finitely generated ideals, it suffices to control
the annihilator of each scalar acting on the module. -/
private theorem flat_of_annihilation {A M : Type*} [CommRing A] [IsBezout A]
    [AddCommGroup M] [Module A M]
    (h : ∀ (a : A) (z : M), a • z = 0 → ∃ b : A, ∃ y : M, a * b = 0 ∧ z = b • y) :
    Module.Flat A M := by
  apply Module.Flat.iff_rTensor_injective.mpr
  intro I hI
  obtain ⟨a, rfl⟩ := IsBezout.isPrincipal_of_FG I hI
  let J : Ideal A := Ideal.span {a}
  let g : J := ⟨a, Ideal.mem_span_singleton_self a⟩
  -- Every tensor with a principal ideal as its first factor uses a single generator.
  have represent (t : J ⊗[A] M) : ∃ z : M, t = g ⊗ₜ[A] z := by
    induction t with
    | zero => exact ⟨0, by rw [TensorProduct.tmul_zero]⟩
    | tmul x z =>
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp x.property
        have hx : b • g = x := Subtype.ext hb
        exact ⟨b • z, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hx]⟩
    | add t u ht hu =>
        obtain ⟨z, rfl⟩ := ht
        obtain ⟨w, rfl⟩ := hu
        exact ⟨z + w, by rw [TensorProduct.tmul_add]⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨z, rfl⟩ := represent t
  have haz : a • z = 0 := by
    simpa [J, g] using congrArg (TensorProduct.lid A M) ht
  obtain ⟨b, y, hab, rfl⟩ := h a z haz
  have hbg : b • g = 0 := Subtype.ext (by change b * a = 0; rw [mul_comm, hab])
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hbg, TensorProduct.zero_tmul]

private theorem quotientFrobenius_mk {R : Type*} [CommRing R] [IsLocalRing R]
    {p : ℕ} (hp : p.Prime) {π : R} (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (hdiv : π ^ p ∣ (p : R)) (x : R) :
    quotientFrobenius p hp π hπ hdiv (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (x ^ p) := by
  exact (map_pow (Ideal.Quotient.mk _) x p).symm

end OMA.S_mo_435822

open OMA.S_mo_435822 in
theorem OMA.solution : type_of% @OMA.S_mo_435822.main := by
  intro p hp R _ _ _ _ _ _ π hπ hreg hdiv
  let I : Ideal R := Ideal.span {π}
  let J : Ideal R := Ideal.span {π ^ p}
  let A := R ⧸ I
  let B := R ⧸ J
  let q : R →+* A := Ideal.Quotient.mk I
  let r : R →+* B := Ideal.Quotient.mk J
  let : Algebra A B := (quotientFrobenius p hp π hπ hdiv).toAlgebra
  let : IsBezout A := Ideal.Quotient.mk_surjective.isBezout q
  change Module.Flat A B
  apply flat_of_annihilation
  intro a z haz
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) z
  change q x • r w = 0 at haz
  by_cases hx : π ∣ x
  · have hzero : q x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
    exact ⟨1, r w, by rw [hzero, zero_mul], (one_smul A (r w)).symm⟩
  obtain ⟨b, hb⟩ := (ValuationRing.dvd_total x π).resolve_right hx
  have hx0 : x ≠ 0 := by
    intro he
    exact (isRegular_iff_ne_zero.mp hreg) (by simpa [he] using hb)
  have hsmul (v u : R) : q v • r u = r (v ^ p * u) := by
    change quotientFrobenius p hp π hπ hdiv (q v) * r u = r (v ^ p * u)
    rw [quotientFrobenius_mk hp hπ hdiv, map_mul]
  rw [hsmul] at haz
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp haz)
  have hw : w = b ^ p * y := mul_left_cancel₀ (pow_ne_zero _ hx0) (by
    simpa only [hb, mul_pow, mul_assoc] using hy)
  refine ⟨q b, r y, ?_, ?_⟩
  · rw [← map_mul, ← hb]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π)
  · rw [hsmul, hw]
