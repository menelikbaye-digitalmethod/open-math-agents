import OMAStatements.S_mo_354588

namespace OMA.Aux_354588
open PowerSeries
noncomputable section
abbrev κ := RatFunc ℂ
abbrev B := PowerSeries κ

def c : B →+* κ := PowerSeries.constantCoeff

def Asub : Subring B := (algebraMap ℂ κ).range.comap c

abbrev A := Asub

lemma mem_A (s : B) : s ∈ Asub ↔ c s ∈ (algebraMap ℂ κ).range := Iff.rfl

lemma alg_mem_range {x : κ} (hx : IsIntegral ℂ x) : x ∈ (algebraMap ℂ κ).range := by
  have h := minpoly.irreducible hx
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible ℂ h
  exact minpoly.mem_range_of_degree_eq_one ℂ x h1

lemma unit_of_ne (a : A) (h : c a.1 ≠ 0) : IsUnit a := by
  have hu : IsUnit a.1 := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; exact (isUnit_iff_ne_zero.2 h)
  obtain ⟨u, hu⟩ := hu
  have hcu : c ↑u⁻¹ = (c a.1)⁻¹ := by
    have : c a.1 * c ↑u⁻¹ = 1 := by
      rw [← map_mul, ← hu]; simp
    exact (eq_inv_of_mul_eq_one_right this)
  obtain ⟨z, hz⟩ := a.2
  have hmem : (↑u⁻¹ : B) ∈ Asub := by
    rw [mem_A, hcu]
    have : c a.1 = algebraMap ℂ κ z := hz.symm
    rw [this, ← map_inv₀]; exact ⟨_, rfl⟩
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  simp [← hu]

instance : IsDomain A := inferInstanceAs (IsDomain Asub)

instance : IsLocalRing A := by
  haveI : Nontrivial A := inferInstanceAs (Nontrivial Asub)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  obtain ⟨z, hz⟩ := a.2
  by_cases h : c a.1 = 0
  · right
    apply unit_of_ne
    simp [h, c] at *
  · left; exact unit_of_ne a h

instance : IsLocalHom A.subtype := ⟨fun a h => by
  apply unit_of_ne
  intro h0
  have : IsUnit a.1 := h
  rw [PowerSeries.isUnit_iff_constantCoeff] at this
  exact this.ne_zero h0⟩

lemma X_not_range : RatFunc.X ∉ (algebraMap ℂ κ).range := by
  rintro ⟨z, hz⟩
  have h1 : algebraMap ℂ κ z = algebraMap (Polynomial ℂ) κ (Polynomial.C z) := by
    simp [RatFunc.algebraMap_C]
  have h2 : (RatFunc.X : κ) = algebraMap (Polynomial ℂ) κ Polynomial.X := by simp
  rw [h1, h2] at hz
  have := RatFunc.algebraMap_injective ℂ hz.symm
  have h3 := congrArg (Polynomial.coeff · 1) this
  simp at h3

lemma rank_le_one_of_surj {K L : Type} [Field K] [Field L] (f : K →+* L)
    (hf : Function.Surjective f) : 
    (letI := f.toAlgebra; Module.rank K L) ≤ 1 := by
  letI := f.toAlgebra
  rw [rank_le_one_iff]
  refine ⟨1, fun v => ?_⟩
  obtain ⟨r, hr⟩ := hf v
  exact ⟨r, by rw [Algebra.smul_def]; simp [RingHom.algebraMap_toAlgebra, hr]⟩

lemma rank_gt_one (m : IsLocalRing.ResidueField A →+* IsLocalRing.ResidueField B)
    (hm : ∀ a : A, m (IsLocalRing.residue A a) = IsLocalRing.residue B a.1) :
    ¬ ((letI := m.toAlgebra; Module.rank (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)) ≤ 1) := by
  intro h
  letI := m.toAlgebra
  rw [rank_le_one_iff] at h
  obtain ⟨v₀, hv⟩ := h
  set t : B := PowerSeries.C (RatFunc.X : κ) with ht
  obtain ⟨r₁, h1⟩ := hv 1
  obtain ⟨r₂, h2⟩ := hv (IsLocalRing.residue B t)
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at h1 h2
  have hv0 : v₀ ≠ 0 := by rintro rfl; simp at h1
  have hr1 : m r₁ ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have e : m r₂ = IsLocalRing.residue B t * m r₁ := by
    apply mul_right_cancel₀ hv0
    rw [h2, mul_assoc, h1, mul_one]
  have e2 : m (r₂ / r₁) = IsLocalRing.residue B t := by
    rw [map_div₀, e]; field_simp
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (r₂ / r₁)
  rw [← ha, hm] at e2
  have e3 : IsLocalRing.residue B (t - a.1) = 0 := by rw [map_sub, e2, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff] at e3
  have e4 : c (t - a.1) = 0 := by
    by_contra hne
    apply (IsLocalRing.mem_maximalIdeal _).1 e3
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.2 hne
  have e5 : c t = RatFunc.X := by simp [c, ht]
  rw [map_sub, e5, sub_eq_zero] at e4
  exact X_not_range (e4 ▸ a.2)

abbrev ι : FractionRing A →+* FractionRing B :=
  OMA.S_mo_354588.onFrac A.subtype Subtype.val_injective

lemma ι_alg (a : A) : ι (algebraMap A (FractionRing A) a) = algebraMap B (FractionRing B) a.1 := by
  unfold ι OMA.S_mo_354588.onFrac
  rw [IsFractionRing.lift_algebraMap]; rfl

lemma X_mem : (PowerSeries.X : B) ∈ Asub := ⟨0, by simp [c]⟩
lemma Xmul_mem (b : B) : PowerSeries.X * b ∈ Asub := ⟨0, by simp [c]⟩

lemma ι_surj : Function.Surjective ι := by
  intro y
  obtain ⟨b1, b2, hb2, rfl⟩ := IsFractionRing.div_surjective (A := B) y
  have hb2' : b2 ≠ 0 := nonZeroDivisors.ne_zero hb2
  have hX : (PowerSeries.X : B) ≠ 0 := PowerSeries.X_ne_zero
  refine ⟨algebraMap A (FractionRing A) ⟨_, Xmul_mem b1⟩ / algebraMap A (FractionRing A) ⟨_, Xmul_mem b2⟩, ?_⟩
  rw [map_div₀, ι_alg, ι_alg]
  have hne : algebraMap B (FractionRing B) (PowerSeries.X * b2) ≠ 0 := by
    intro h
    have := (IsFractionRing.injective B (FractionRing B)) (h.trans (map_zero _).symm)
    exact mul_ne_zero hX hb2' this
  simp only [map_mul] at hne ⊢
  have hX' : algebraMap B (FractionRing B) PowerSeries.X ≠ 0 := by
    intro h; exact hX ((IsFractionRing.injective B (FractionRing B)) (h.trans (map_zero _).symm))
  have hb' : algebraMap B (FractionRing B) b2 ≠ 0 := by
    intro h; exact hb2' ((IsFractionRing.injective B (FractionRing B)) (h.trans (map_zero _).symm))
  field_simp

lemma int_closed : IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro z hz
  obtain ⟨p, hpm, hp⟩ := hz
  have hι : Function.Injective ι := ι.injective
  -- ι z integral over B
  have e1 : (ι.comp (algebraMap A (FractionRing A))) = (algebraMap B (FractionRing B)).comp A.subtype := by
    ext a; exact ι_alg a
  have hint : IsIntegral B (ι z) := by
    refine ⟨p.map A.subtype, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg ι hp
    rw [Polynomial.hom_eval₂, map_zero, e1] at this
    exact this
  obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff (FractionRing B)).1 inferInstance hint
  have hpb : Polynomial.eval₂ A.subtype b p = 0 := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_zero, Polynomial.hom_eval₂, hb]
    rw [← e1, ← Polynomial.hom_eval₂, hp, map_zero]
  have hφ0 : ∀ a : A, c a.1 ∈ (algebraMap ℂ κ).range := fun a => a.2
  let ψ : A →+* (algebraMap ℂ κ).range := (c.comp A.subtype).codRestrict _ hφ0
  let e := RingEquiv.ofBijective (algebraMap ℂ κ).rangeRestrict
    ⟨fun x y h => (algebraMap ℂ κ).injective (congrArg Subtype.val h), (algebraMap ℂ κ).rangeRestrict_surjective⟩
  let φ : A →+* ℂ := (e.symm : (algebraMap ℂ κ).range →+* ℂ).comp ψ
  have hφ : ∀ a : A, algebraMap ℂ κ (φ a) = c a.1 := by
    intro a
    have : e (φ a) = ψ a := e.apply_symm_apply (ψ a)
    have h2 := congrArg Subtype.val this
    exact h2
  have e2 : (algebraMap ℂ κ).comp φ = c.comp A.subtype := RingHom.ext hφ
  have hcb : IsIntegral ℂ (c b) := by
    refine ⟨p.map φ, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map, e2]
    have := congrArg c hpb
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  have hbA : b ∈ Asub := alg_mem_range hcb
  refine ⟨⟨b, hbA⟩, ?_⟩
  apply hι
  rw [ι_alg]; exact hb

end
end OMA.Aux_354588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354588.main) := by
  intro H
  haveI : IsIntegrallyClosed OMA.Aux_354588.Asub := OMA.Aux_354588.int_closed
  have h := H OMA.Aux_354588.Asub OMA.Aux_354588.B OMA.Aux_354588.Asub.subtype Subtype.val_injective
  have r1 := OMA.Aux_354588.rank_le_one_of_surj _ OMA.Aux_354588.ι_surj
  have r2 := OMA.Aux_354588.rank_gt_one _
    (fun a => IsLocalRing.ResidueField.map_residue OMA.Aux_354588.Asub.subtype a)
  exact r2 (h.trans r1)
