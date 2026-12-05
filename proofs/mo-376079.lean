import OMAStatements.S_mo_376079

-- Let z = p·I (central) and h(gK) = v_p(det g), so h(z·x) = h(x) + 2. For a nonzero stable W,
-- U = (z - 1)W is stable, lies in W and is nonzero. If U = W, take w ∈ W nonzero with minimal
-- spread of h over its support; w = (z - 1)w' with w' ∈ W nonzero, and the spread of
-- (z - 1)w' is that of w' plus 2, a contradiction.

namespace OMA.P_mo_376079

open OMA.S_mo_376079

variable {p : ℕ} [Fact p.Prime]

noncomputable def vu (u : ℚ_[p]ˣ) : ℤ := Padic.valuation (u : ℚ_[p])

theorem vu_mul (u w : ℚ_[p]ˣ) : vu (u * w) = vu u + vu w := by
  simp [vu, Units.val_mul, Padic.valuation_mul u.ne_zero w.ne_zero]

theorem vu_one : vu (1 : ℚ_[p]ˣ) = 0 := by simp [vu, Padic.valuation_one]

theorem vu_int (u : ℤ_[p]ˣ) :
    vu (Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u) = 0 := by
  have h1 : vu (Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u) +
      vu (Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u⁻¹) = 0 := by
    rw [← vu_mul, ← map_mul, mul_inv_cancel, map_one, vu_one]
  have h2 : 0 ≤ vu (Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u) :=
    PadicInt.valuation_coe_nonneg (x := (u : ℤ_[p]))
  have h3 : 0 ≤ vu (Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u⁻¹) :=
    PadicInt.valuation_coe_nonneg (x := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
  omega

noncomputable def hG (g : G p) : ℤ := vu (Matrix.GeneralLinearGroup.det g)

theorem hG_mul (g g' : G p) : hG (g * g') = hG g + hG g' := by
  simp only [hG, map_mul, vu_mul]

theorem hG_one : hG (1 : G p) = 0 := by simp only [hG, map_one, vu_one]

theorem hG_K (k : G p) (hk : k ∈ K p) : hG k = 0 := by
  obtain ⟨u, rfl⟩ := hk
  unfold hG
  rw [Matrix.GeneralLinearGroup.map_det]
  exact vu_int _

noncomputable def h : Cosets p → ℤ :=
  Quotient.lift hG (by
    intro a b hab
    have hab' : a⁻¹ * b ∈ K p := QuotientGroup.leftRel_apply.1 hab
    have : b = a * (a⁻¹ * b) := by group
    rw [this, hG_mul, hG_K _ hab', add_zero])

theorem h_mk (g : G p) : h (QuotientGroup.mk g : Cosets p) = hG g := rfl

theorem h_smul (g : G p) (x : Cosets p) : h (g • x) = hG g + h x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [MulAction.Quotient.smul_mk, h_mk, h_mk, smul_eq_mul, hG_mul]

noncomputable def z : G p :=
  Units.map (algebraMap ℚ_[p] (Matrix (Fin 2) (Fin 2) ℚ_[p])).toMonoidHom
    (Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem z_comm (g : G p) : g * z = z * g := by
  ext1
  simp only [z, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    Units.val_mk0]
  exact (Algebra.commutes _ _).symm

theorem hG_z : hG (z : G p) = 2 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : ((Matrix.GeneralLinearGroup.det (z : G p) : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) * p := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    simp only [z, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mk0,
      Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]
    rfl
  unfold hG vu
  rw [e, Padic.valuation_mul hp0 hp0, Padic.valuation_p]
  rfl

theorem hG_zinv : hG (z⁻¹ : G p) = -2 := by
  have := hG_mul (z : G p) z⁻¹
  rw [mul_inv_cancel, hG_one, hG_z] at this
  omega

variable {k : Type*} [Field k]

theorem tr_apply_smul (g : G p) (v : Cosets p →₀ k) (x : Cosets p) :
    OMA.S_mo_376079.translate g v (g • x) = v x := by
  unfold OMA.S_mo_376079.translate
  rw [Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply (MulAction.injective g) v x

theorem tr_apply (g : G p) (v : Cosets p →₀ k) (x : Cosets p) :
    OMA.S_mo_376079.translate g v x = v (g⁻¹ • x) := by
  conv_lhs => rw [← smul_inv_smul g x]
  exact tr_apply_smul g v _

theorem tr_comp (g g' : G p) (v : Cosets p →₀ k) :
    OMA.S_mo_376079.translate g (OMA.S_mo_376079.translate g' v) = OMA.S_mo_376079.translate (g * g') v := by
  ext x
  rw [tr_apply, tr_apply, tr_apply, mul_inv_rev, mul_smul]

theorem core (v : Cosets p →₀ k) (hv : v ≠ 0) :
    ∃ a ∈ v.support, ∃ b ∈ v.support, (∀ x ∈ v.support, h x ≤ h a ∧ h b ≤ h x) ∧
      (OMA.S_mo_376079.translate (z : G p) v - v) ((z : G p) • a) = v a ∧ (OMA.S_mo_376079.translate (z : G p) v - v) b = -v b := by
  have hne : v.support.Nonempty := Finsupp.support_nonempty_iff.2 hv
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image v.support h hne
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image v.support h hne
  refine ⟨a, ha, b, hb, fun x hx => ⟨hamax x hx, hbmin x hx⟩, ?_, ?_⟩
  · rw [Finsupp.sub_apply, tr_apply_smul]
    have : v ((z : G p) • a) = 0 := by
      by_contra hc
      have := hamax _ (Finsupp.mem_support_iff.2 hc)
      rw [h_smul, hG_z] at this
      omega
    rw [this, sub_zero]
  · rw [Finsupp.sub_apply, tr_apply]
    have : v ((z : G p)⁻¹ • b) = 0 := by
      by_contra hc
      have := hbmin _ (Finsupp.mem_support_iff.2 hc)
      rw [h_smul, hG_zinv] at this
      omega
    rw [this, zero_sub]

end OMA.P_mo_376079

open OMA.P_mo_376079 OMA.S_mo_376079 in
theorem OMA.solution : type_of% @OMA.S_mo_376079.main := by
  intro p _ k _ _ ⟨W, hst, hne, hirr⟩
  let T : (Cosets p →₀ k) →ₗ[k] (Cosets p →₀ k) := OMA.S_mo_376079.translate z - LinearMap.id
  have hT : ∀ v, T v = OMA.S_mo_376079.translate z v - v := fun v => rfl
  let U := W.map T
  have hUW : U ≤ W := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hT]
    exact W.sub_mem (hst z w hw) hw
  have hUst : stable U := by
    rintro g _ ⟨w, hw, rfl⟩
    refine ⟨OMA.S_mo_376079.translate g w, hst g w hw, ?_⟩
    show T (OMA.S_mo_376079.translate g w) = OMA.S_mo_376079.translate g (T w)
    rw [hT, hT, map_sub, tr_comp, tr_comp, z_comm]
  obtain ⟨w0, hw0W, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rcases hirr U hUst hUW with hU | hU
  · have hmem : T w0 ∈ U := ⟨w0, hw0W, rfl⟩
    rw [hU, Submodule.mem_bot] at hmem
    obtain ⟨a, ha, b, -, -, hza, -⟩ := core w0 hw0
    rw [← hT, hmem, Finsupp.zero_apply] at hza
    exact (Finsupp.mem_support_iff.1 ha) hza.symm
  · classical
    have hex : ∃ n : ℕ, ∃ w ∈ W, w ≠ 0 ∧
        ∀ x ∈ w.support, ∀ y ∈ w.support, h x - h y ≤ (n : ℤ) := by
      obtain ⟨a, -, b, -, hab, -, -⟩ := core w0 hw0
      refine ⟨(h a - h b).toNat, w0, hw0W, hw0, fun x hx y hy => ?_⟩
      have h1 := (hab x hx).1
      have h2 := (hab y hy).2
      omega
    obtain ⟨w, hwW, hw0', hwn⟩ := Nat.find_spec hex
    have hwU : w ∈ U := hU ▸ hwW
    obtain ⟨w', hw'W, hw'⟩ := hwU
    have hw'0 : w' ≠ 0 := by
      rintro rfl
      exact hw0' (by rw [← hw', map_zero])
    obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := core w' hw'0
    rw [← hT, hw'] at hza hzb
    have hza' : (z : G p) • a ∈ w.support := by
      rw [Finsupp.mem_support_iff, hza]; exact Finsupp.mem_support_iff.1 ha
    have hzb' : b ∈ w.support := by
      rw [Finsupp.mem_support_iff, hzb, neg_ne_zero]; exact Finsupp.mem_support_iff.1 hb
    have hbound := hwn _ hza' _ hzb'
    rw [h_smul, hG_z] at hbound
    have hba := (hab b hb).1
    have hmin := Nat.find_min' hex (m := Nat.find hex - 2) ⟨w', hw'W, hw'0, fun x hx y hy => by
      have h1 := (hab x hx).1
      have h2 := (hab y hy).2
      have : (2 : ℤ) ≤ (Nat.find hex : ℤ) := by omega
      push_cast [Nat.cast_sub (by omega : 2 ≤ Nat.find hex)]
      omega⟩
    omega
