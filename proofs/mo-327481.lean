import OMAStatements.S_mo_327481

-- Problem: Centralizers of Cartan subgroups II
-- Upstream: formal-conjectures statements/mo-327481.lean:0 (declaration OMA.S_mo_327481.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Proof: write k = j + 1 and A = O / 2^k. Every unit of A reduces to 1 in O / 2 = F2 x F2.
-- Let N = mm o nu o red, where red : A -> O / 2 is reduction, nu (a, b) = (0, a) on F2 x F2
-- (additive, nu o nu = 0, not multiplication by an element) and mm : O / 2 -> A is
-- multiplication by 2^j. Then T = id + N is an additive involution of A that commutes with
-- multiplication by every unit, but T is not multiplication by a unit (that would force nu to
-- be O / 2-linear, because mm is injective). So T is in the centralizer and not in the Cartan.

namespace OMA.W

open OMA.S_mo_327481

variable {O : Type} [CommRing O]

theorem span_le (j : ℕ) :
    Ideal.span {((2 ^ (j + 1) : ℕ) : O)} ≤ Ideal.span {((2 : ℕ) : O)} := by
  rw [Ideal.span_singleton_le_span_singleton]
  exact Nat.cast_dvd_cast (dvd_pow_self 2 (Nat.succ_ne_zero j))

noncomputable def red (j : ℕ) : Residue O (2 ^ (j + 1)) →+* Residue O 2 :=
  Ideal.Quotient.factor (span_le j)

theorem red_mk (j : ℕ) (x : O) :
    red j (Ideal.Quotient.mk (Ideal.span {((2 ^ (j + 1) : ℕ) : O)}) x) =
      Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : O)}) x := by
  simp [red]

noncomputable def mm (j : ℕ) : Residue O 2 →+ Residue O (2 ^ (j + 1)) :=
  (Submodule.mapQ (Ideal.span {((2 : ℕ) : O)}) (Ideal.span {((2 ^ (j + 1) : ℕ) : O)})
    (LinearMap.mulLeft O ((2 : O) ^ j)) (by
      intro x hx
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      rw [Ideal.mem_span_singleton] at hx ⊢
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y, by push_cast; ring⟩)).toAddMonoidHom

theorem mm_mk (j : ℕ) (x : O) :
    mm j (Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : O)}) x) =
      Ideal.Quotient.mk (Ideal.span {((2 ^ (j + 1) : ℕ) : O)}) ((2 : O) ^ j * x) := rfl

theorem mm_add_self (j : ℕ) (z : Residue O 2) : mm j z + mm j z = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [mm_mk, ← map_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨y, by push_cast; ring⟩

theorem red_mm (j : ℕ) (z : Residue O 2) : red j (mm j z) = (2 ^ j : ℕ) • z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [mm_mk, red_mk, nsmul_eq_mul, map_mul, map_pow]
  push_cast
  rfl

theorem mul_mm (j : ℕ) (a : Residue O (2 ^ (j + 1))) (z : Residue O 2) :
    a * mm j z = mm j (red j a * z) := by
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [red_mk, ← map_mul, mm_mk, mm_mk, ← map_mul]
  congr 1
  ring

theorem mm_eq_zero [IsDomain O] [CharZero O] (j : ℕ) (z : Residue O 2) (h : mm j z = 0) :
    z = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [mm_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨t, ht⟩ := h
  push_cast at ht
  have h2 : y = 2 * t :=
    mul_left_cancel₀ (pow_ne_zero j (two_ne_zero : (2 : O) ≠ 0)) (by rw [ht]; ring)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨t, by push_cast; exact h2⟩

def nu0 : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2 :=
  (AddMonoidHom.inr (ZMod 2) (ZMod 2)).comp (AddMonoidHom.fst (ZMod 2) (ZMod 2))

noncomputable def nu (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) : Residue O 2 →+ Residue O 2 :=
  φ.symm.toAddMonoidHom.comp (nu0.comp φ.toAddMonoidHom)

theorem nu_apply (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (z : Residue O 2) :
    nu φ z = φ.symm (0, (φ z).1) := rfl

theorem nu_nu (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (z : Residue O 2) :
    nu φ (nu φ z) = 0 := by
  simp [nu_apply]

noncomputable def NN (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (j : ℕ) :
    Residue O (2 ^ (j + 1)) →+ Residue O (2 ^ (j + 1)) :=
  (mm j).comp ((nu φ).comp (red j).toAddMonoidHom)

theorem NN_apply (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (j : ℕ) (x : Residue O (2 ^ (j + 1))) :
    NN φ j x = mm j (nu φ (red j x)) := rfl

theorem NN_NN (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (j : ℕ) (x : Residue O (2 ^ (j + 1))) :
    NN φ j (NN φ j x) = 0 := by
  rw [NN_apply, NN_apply, red_mm, map_nsmul, nu_nu, smul_zero, map_zero]

theorem unit_prod : ∀ p q : ZMod 2 × ZMod 2, p * q = 1 → p = 1 := by decide

theorem red_unit (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (j : ℕ) (u : (Residue O (2 ^ (j + 1)))ˣ) :
    red j (u : Residue O (2 ^ (j + 1))) = 1 := by
  have h1 : φ (red j (u : Residue O (2 ^ (j + 1)))) *
      φ (red j ((u⁻¹ : (Residue O (2 ^ (j + 1)))ˣ) : Residue O (2 ^ (j + 1)))) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have h2 := unit_prod _ _ h1
  apply φ.injective
  rw [h2, map_one]

theorem NN_unit (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (j : ℕ) (u : (Residue O (2 ^ (j + 1)))ˣ)
    (x : Residue O (2 ^ (j + 1))) :
    NN φ j ((u : Residue O (2 ^ (j + 1))) * x) = (u : Residue O (2 ^ (j + 1))) * NN φ j x := by
  rw [NN_apply, NN_apply, mul_mm, map_mul, red_unit φ, one_mul, one_mul]

theorem TT_invol (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (j : ℕ) :
    Function.Involutive
      ((AddMonoidHom.id (Residue O (2 ^ (j + 1))) + NN φ j).toZModLinearMap (2 ^ (j + 1))) := by
  intro x
  simp only [AddMonoidHom.coe_toZModLinearMap, AddMonoidHom.add_apply, AddMonoidHom.id_apply,
    map_add, NN_NN, add_zero]
  have h := mm_add_self j (nu φ (red j x))
  rw [← NN_apply] at h
  rw [add_assoc, h, add_zero]

noncomputable def TT (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (j : ℕ) :
    Residue O (2 ^ (j + 1)) ≃ₗ[ZMod (2 ^ (j + 1))] Residue O (2 ^ (j + 1)) :=
  LinearEquiv.ofInvolutive _ (TT_invol φ j)

theorem TT_apply (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (j : ℕ) (x : Residue O (2 ^ (j + 1))) :
    TT φ j x = x + NN φ j x := rfl

theorem key [IsDomain O] [CharZero O] (φ : Residue O 2 ≃+* ZMod 2 × ZMod 2) (j : ℕ) :
    cartan O (2 ^ (j + 1)) < Subgroup.centralizer (cartan O (2 ^ (j + 1)) : Set _) := by
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, TT φ j, ?_, ?_⟩
  · intro g hg
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hg
    obtain ⟨v, rfl⟩ := MonoidHom.mem_range.mp hh
    rw [← map_mul, ← map_mul, mul_comm]
  · rw [Subgroup.mem_centralizer_iff]
    intro h hh
    obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hh
    ext x
    simp only [LinearEquiv.mul_apply, Units.mulLeftLinearEquiv_apply, TT_apply, NN_unit, mul_add]
  · intro hT
    obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp hT
    have hT' : ∀ x : Residue O (2 ^ (j + 1)),
        (w : Residue O (2 ^ (j + 1))) * x = x + NN φ j x := by
      intro x
      have := LinearEquiv.congr_fun hw x
      simpa [TT_apply] using this
    obtain ⟨e₀, he⟩ := Ideal.Quotient.mk_surjective (φ.symm ((1, 0) : ZMod 2 × ZMod 2))
    have h1 := hT' 1
    rw [mul_one] at h1
    have h2 := hT' (Ideal.Quotient.mk _ e₀)
    rw [h1, add_mul, one_mul, add_right_inj, mul_comm, NN_apply, NN_apply, mul_mm, red_mk, he,
      map_one] at h2
    have h3 : mm j (φ.symm ((1, 0) : ZMod 2 × ZMod 2) * nu φ 1 -
        nu φ (φ.symm ((1, 0) : ZMod 2 × ZMod 2))) = 0 := by
      rw [map_sub, h2, sub_self]
    have h4 := mm_eq_zero j _ h3
    have h5 := congrArg φ h4
    simp [nu_apply] at h5

end OMA.W

theorem OMA.solution : type_of% @OMA.S_mo_327481.main := by
  intro K _ _ _ _ hφ k hk
  obtain ⟨φ⟩ := hφ
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact OMA.W.key φ j
