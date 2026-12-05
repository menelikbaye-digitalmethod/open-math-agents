import OMAStatements.S_mo_405725

open PadicInt Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_405725.main := by
  intro p q hp hq hne K _ _ _ _ _ _ _ _ ζ hζ
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd)
  have hu : IsUnit (q : ℤ_[p]) := by
    by_contra h
    have hm : (q : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at hm
    exact hq0 hm
  let x : ℤ_[p] := p * (↑(hu.unit⁻¹) : ℤ_[p])
  have hqx : x * (q : ℤ_[p]) = p := by
    calc x * (q : ℤ_[p]) = (p : ℤ_[p]) * (↑(hu.unit⁻¹) * ↑hu.unit) := by rw [hu.unit_spec, ← mul_assoc]
         _ = p := by simp
  refine ⟨x, (eq_div_iff (by exact_mod_cast hq.ne_zero)).mpr (by simpa only [PadicInt.coe_mul, PadicInt.coe_natCast] using congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hqx), ?_⟩
  let χ : AddChar ℤ_[p] K := (AddChar.zmodChar p hζ).compAddMonoidHom
    PadicInt.toZMod.toAddMonoidHom
  have hc : Continuous χ := by
    apply Metric.continuous_iff.mpr
    intro a ε hε
    refine ⟨1, zero_lt_one, fun b hab => ?_⟩
    have hm : b-a ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      PadicInt.not_isUnit_iff.mpr (by simpa [dist_eq_norm] using hab)
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at hm
    simpa [χ, hm] using hε
  have h1 : χ 1 = ζ := by
    change AddChar.zmodChar p hζ (PadicInt.toZMod 1) = _
    rw [map_one, ← Nat.cast_one (R := ZMod p), AddChar.zmodChar_apply', pow_one]
  have hx : χ x = 1 := by simp [χ, x]
  let f : C(ℤ_[p],K) := ⟨χ, hc⟩
  have h := ContinuousMap.hasSum_apply (PadicInt.hasSum_mahler f) x
  simpa only [PadicInt.mahlerTerm_apply, mahler_apply, f, ContinuousMap.coe_mk,
    fwdDiff_addChar_eq, AddChar.map_zero_eq_one, mul_one, h1, hx] using h
