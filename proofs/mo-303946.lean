import OMAStatements.S_mo_303946

open OMA.S_mo_303946

namespace MO303946Proof

/-- Every element `x : L` in a quadratic extension `L / k` is a `k`-linear combination of `1`
and any element `θ ∉ range (algebraMap k L)`. -/
lemma span_one_theta {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) {θ : L} (hθ : θ ∉ Set.range (algebraMap k L)) (x : L) :
    ∃ c₁ c₂ : k, x = algebraMap k L c₁ + algebraMap k L c₂ * θ := by
  let f : (k × k) →ₗ[k] L :=
    { toFun := fun p => algebraMap k L p.1 + algebraMap k L p.2 * θ
      map_add' := fun p q => by simp [map_add, add_mul]; ring
      map_smul' := fun r p => by
        rw [RingHom.id_apply, show (r • p).1 = r * p.1 from rfl,
          show (r • p).2 = r * p.2 from rfl, Algebra.smul_def, map_mul, map_mul]
        ring }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hp' : algebraMap k L p.1 + algebraMap k L p.2 * θ = 0 := hp
    by_cases hp2 : p.2 = 0
    · have hp1 : p.1 = 0 := (algebraMap k L).injective (by simpa [hp2] using hp')
      ext <;> assumption
    · exfalso
      apply hθ
      refine ⟨-p.1 * p.2⁻¹, ?_⟩
      have hne : algebraMap k L p.2 ≠ 0 := fun h0 => hp2 ((algebraMap k L).injective (by simpa using h0))
      have hmul : algebraMap k L p.2 * (θ - algebraMap k L (-p.1 * p.2⁻¹)) = 0 := by
        rw [mul_sub, ← map_mul, show p.2 * (-p.1 * p.2⁻¹) = -p.1 by field_simp [hp2], map_neg]
        linear_combination hp'
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)).symm
  have : FiniteDimensional k L := Module.finite_of_finrank_pos (by omega)
  have hrank : Module.finrank k (LinearMap.range f) = Module.finrank k L := by
    rw [LinearMap.finrank_range_of_inj hfinj, hdim, Module.finrank_prod, Module.finrank_self]
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨⟨c₁, c₂⟩, hc⟩ := LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top : x ∈ LinearMap.range f)
  exact ⟨c₁, c₂, hc.symm⟩

/-- An element of `L` is fixed by the non-trivial automorphism `σ` iff it lies in `k`. -/
lemma sigma_fixed_iff {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) (u : L) :
    σ u = u ↔ u ∈ Set.range (algebraMap k L) := by
  refine ⟨fun hσu => ?_, fun ⟨c, hc⟩ => hc ▸ σ.commutes c⟩
  by_contra hu
  apply hσ
  ext x
  obtain ⟨c₁, c₂, rfl⟩ := span_one_theta hdim hu x
  change σ (algebraMap k L c₁ + algebraMap k L c₂ * u) = algebraMap k L c₁ + algebraMap k L c₂ * u
  rw [map_add, map_mul, σ.commutes, σ.commutes, hσu]

/-- In a quadratic extension `L / k`, any non-trivial `k`-automorphism `σ` is an involution. -/
lemma sigma_invol {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) (x : L) :
    σ (σ x) = x := by
  obtain ⟨α, hα⟩ : ∃ α : L, σ α ≠ α := by
    by_contra! hall
    exact hσ (AlgEquiv.ext hall)
  have hα_not : α ∉ Set.range (algebraMap k L) := by
    rw [← sigma_fixed_iff hdim σ hσ]
    exact hα
  obtain ⟨p, s, hsq⟩ := span_one_theta hdim hα_not (α ^ 2)
  have hsqσ : (σ α) ^ 2 = algebraMap k L p + algebraMap k L s * σ α := by
    calc (σ α) ^ 2 = σ (α ^ 2) := (map_pow σ α 2).symm
      _ = σ (algebraMap k L p + algebraMap k L s * α) := congrArg σ hsq
      _ = algebraMap k L p + algebraMap k L s * σ α := by simp
  have hfac : (α - σ α) * (α + σ α - algebraMap k L s) = 0 := by
    linear_combination hsq - hsqσ
  have hne : α - σ α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hsum : α + σ α = algebraMap k L s :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  have hσsum : σ α + σ (σ α) = algebraMap k L s := by
    calc σ α + σ (σ α) = σ (α + σ α) := (map_add σ _ _).symm
      _ = σ (algebraMap k L s) := congrArg σ hsum
      _ = algebraMap k L s := σ.commutes s
  have hσα : σ (σ α) = α := by linear_combination hσsum - hsum
  obtain ⟨c₁, c₂, rfl⟩ := span_one_theta hdim hα_not x
  simp [hσα]

/-- Every norm `x * σ x` lies in the base field `k`. -/
lemma norm_mem_range {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) (x : L) :
    ∃ r : k, algebraMap k L r = x * σ x := by
  have hfix : σ (x * σ x) = x * σ x := by
    rw [map_mul, sigma_invol hdim σ hσ x, mul_comm]
  obtain ⟨r, hr⟩ := (sigma_fixed_iff hdim σ hσ (x * σ x)).mp hfix
  exact ⟨r, hr⟩

noncomputable def normK {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) (x : L) : k :=
  Classical.choose (norm_mem_range hdim σ hσ x)

lemma algebraMap_normK {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) (x : L) :
    algebraMap k L (normK hdim σ hσ x) = x * σ x :=
  Classical.choose_spec (norm_mem_range hdim σ hσ x)

lemma normK_algebraMap {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) (c : k) :
    normK hdim σ hσ (algebraMap k L c) = c ^ 2 := by
  apply (algebraMap k L).injective
  rw [algebraMap_normK, σ.commutes, map_pow, sq]

lemma normK_mul {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) (x y : L) :
    normK hdim σ hσ (x * y) = normK hdim σ hσ x * normK hdim σ hσ y := by
  apply (algebraMap k L).injective
  rw [map_mul, algebraMap_normK, algebraMap_normK, algebraMap_normK, map_mul]
  ring

@[simp]
lemma normK_zero {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) :
    normK hdim σ hσ 0 = 0 := by
  simpa using normK_algebraMap hdim σ hσ 0

lemma mem_Mj2_iff {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl)
    (x : Matrix (Fin 2) (Fin 2) L) :
    x ∈ Mj2 k L σ ↔ x 0 1 = -σ (x 1 0) ∧ x 1 1 = σ (x 0 0) := by
  refine ⟨fun hx => ?_, fun ⟨h01, h11⟩ v => ?_⟩
  · have h := hx ![1, 0]
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [jMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, map_one, neg_zero, mul_zero, add_zero,
      zero_add, mul_one] at h0 h1
    exact ⟨h0, h1⟩
  · ext i
    fin_cases i
    · simp [jMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11, sigma_invol hdim σ hσ]
    · simp [jMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11, sigma_invol hdim σ hσ]
      ring

lemma mem_H20_iff {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl)
    (y : Matrix (Fin 2) (Fin 2) L) :
    y ∈ H20 k L σ ↔
      (∃ z : k, y 0 0 = algebraMap k L z ∧ y 1 1 = -algebraMap k L z) ∧ y 0 1 = σ (y 1 0) := by
  refine ⟨fun ⟨hT, htr⟩ => ?_, fun ⟨⟨z, hy00, hy11⟩, hy01⟩ => ?_⟩
  · have h00 : σ (y 0 0) = y 0 0 := by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M 0 0) hT
    have h01 : σ (y 1 0) = y 0 1 := by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M 0 1) hT
    obtain ⟨z, hz⟩ := (sigma_fixed_iff hdim σ hσ (y 0 0)).mp h00
    have htr' : y 0 0 + y 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    exact ⟨⟨z, hz.symm, by linear_combination htr' - hz.symm⟩, h01.symm⟩
  · refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hy00, hy11, hy01, sigma_invol hdim σ hσ]
    · simp [Matrix.trace, Fin.sum_univ_two, hy00, hy11]

lemma hopfMap_pair {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) (a b : L) :
    hopfMap σ !![a, -σ b; b, σ a] =
      !![algebraMap k L (normK hdim σ hσ a - normK hdim σ hσ b), -2 * σ (a * b);
         -2 * (a * b), -algebraMap k L (normK hdim σ hσ a - normK hdim σ hσ b)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hopfMap, Matrix.mul_apply, Fin.sum_univ_two, map_sub, algebraMap_normK,
      sigma_invol hdim σ hσ] <;>
    ring

lemma surj_iff_pair {k L : Type} [Field k] [Field L] [Algebra k L] (h2 : (2 : k) ≠ 0)
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl) :
    (∀ y ∈ H20 k L σ, ∃ x ∈ Mj2 k L σ, hopfMap σ x = y) ↔
      ∀ (z : k) (ζ : L), ∃ a b : L, normK hdim σ hσ a - normK hdim σ hσ b = z ∧ a * b = ζ := by
  have h2L : (2 : L) ≠ 0 :=
    fun h0 => h2 ((algebraMap k L).injective (by rw [map_ofNat, map_zero]; exact h0))
  refine ⟨fun hsurj z ζ => ?_, fun hpair y hy => ?_⟩
  · let y : Matrix (Fin 2) (Fin 2) L :=
      !![algebraMap k L z, σ (-2 * ζ); -2 * ζ, -algebraMap k L z]
    have hy : y ∈ H20 k L σ := (mem_H20_iff hdim σ hσ y).mpr ⟨⟨z, rfl, rfl⟩, rfl⟩
    obtain ⟨x, hxM, hxy⟩ := hsurj y hy
    obtain ⟨hx01, hx11⟩ := (mem_Mj2_iff hdim σ hσ x).mp hxM
    have hxmat : x = !![x 0 0, -σ (x 1 0); x 1 0, σ (x 0 0)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx01, hx11]
    rw [hxmat, hopfMap_pair hdim σ hσ] at hxy
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M 0 0) hxy
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M 1 0) hxy
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, y] at h00 h10
    refine ⟨x 0 0, x 1 0, (algebraMap k L).injective h00, ?_⟩
    apply mul_left_cancel₀ (neg_ne_zero.mpr h2L)
    exact h10
  · obtain ⟨⟨z, hy00, hy11⟩, hy01⟩ := (mem_H20_iff hdim σ hσ y).mp hy
    obtain ⟨a, b, hab1, hab2⟩ := hpair z (-(2 : L)⁻¹ * y 1 0)
    refine ⟨!![a, -σ b; b, σ a], (mem_Mj2_iff hdim σ hσ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [hopfMap_pair hdim σ hσ]
    have h2ab : -2 * (a * b) = y 1 0 := by
      rw [hab2]
      field_simp [h2L]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [hab1] using hy00.symm
    · simpa [← h2ab, map_ofNat] using hy01.symm
    · exact h2ab
    · simpa [hab1] using hy11.symm

lemma forward_imp {k L : Type} [Field k] [Field L] [Algebra k L] (h2 : (2 : k) ≠ 0)
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl)
    (hpair : ∀ (z : k) (ζ : L), ∃ a b : L,
      normK hdim σ hσ a - normK hdim σ hσ b = z ∧ a * b = ζ) :
    ∃ (_ : LinearOrder k) (_ : IsStrictOrderedRing k),
      (∀ a : k, 0 ≤ a → IsSquare a) ∧
      ∃ d : k, 0 < d ∧ ∃ ι : L, ι ^ 2 = algebraMap k L (-d) := by
  have h2L : (2 : L) ≠ 0 :=
    fun h0 => h2 ((algebraMap k L).injective (by rw [map_ofNat, map_zero]; exact h0))
  have hcond1 : ∀ (z : k) (ζ : L), IsSquare (z ^ 2 + normK hdim σ hσ ζ) := by
    intro z ζ
    obtain ⟨a, b, hab1, hab2⟩ := hpair z (algebraMap k L 2⁻¹ * ζ)
    refine ⟨normK hdim σ hσ a + normK hdim σ hσ b, ?_⟩
    have hprod : normK hdim σ hσ a * normK hdim σ hσ b = (2⁻¹ : k) ^ 2 * normK hdim σ hσ ζ := by
      rw [← normK_mul, hab2, normK_mul, normK_algebraMap]
    calc z ^ 2 + normK hdim σ hσ ζ
        = (normK hdim σ hσ a - normK hdim σ hσ b) ^ 2 +
            4 * ((2⁻¹ : k) ^ 2 * normK hdim σ hσ ζ) := by
            rw [hab1]
            field_simp [h2]
            ring
      _ = (normK hdim σ hσ a - normK hdim σ hσ b) ^ 2 +
            4 * (normK hdim σ hσ a * normK hdim σ hσ b) := by rw [hprod]
      _ = (normK hdim σ hσ a + normK hdim σ hσ b) * (normK hdim σ hσ a + normK hdim σ hσ b) := by ring
  have hcond2 : ∀ z : k, (∃ v : L, normK hdim σ hσ v = z) ∨ (∃ v : L, normK hdim σ hσ v = -z) := by
    intro z
    obtain ⟨a, b, hab1, hab2⟩ := hpair z 0
    rcases mul_eq_zero.mp hab2 with rfl | rfl
    · right
      refine ⟨b, ?_⟩
      rw [normK_zero, zero_sub] at hab1
      linear_combination -hab1
    · left
      refine ⟨a, ?_⟩
      rw [normK_zero, sub_zero] at hab1
      exact hab1
  have hcondA : ∀ ζ : L, IsSquare (normK hdim σ hσ ζ) := fun ζ => by
    simpa using hcond1 0 ζ
  have hcondB : ∀ z : k, IsSquare z ∨ IsSquare (-z) := fun z => by
    rcases hcond2 z with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact Or.inl (hv ▸ hcondA v)
    · exact Or.inr (hv ▸ hcondA v)
  have hcondC : ∀ z₁ z₂ : k, IsSquare (z₁ ^ 2 + z₂ ^ 2) := fun z₁ z₂ => by
    simpa [normK_algebraMap] using hcond1 z₁ (algebraMap k L z₂)
  obtain ⟨α, hα⟩ : ∃ α : L, σ α ≠ α := by
    by_contra! hall
    exact hσ (AlgEquiv.ext hall)
  let ι : L := α - σ α
  have hι_ne : ι ≠ 0 := sub_ne_zero.mpr hα.symm
  have hσι : σ ι = -ι := by
    dsimp [ι]
    rw [map_sub, sigma_invol hdim σ hσ α]
    ring
  have hι_sq_fix : σ (ι ^ 2) = ι ^ 2 := by
    rw [map_pow, hσι, neg_sq]
  obtain ⟨c, hc⟩ := (sigma_fixed_iff hdim σ hσ (ι ^ 2)).mp hι_sq_fix
  have hc_ne : c ≠ 0 := fun hc0 => hι_ne (mul_self_eq_zero.mp (by rw [← sq, ← hc, hc0, map_zero]))
  have hc_not_sq : ¬ IsSquare c := by
    rintro ⟨s, hs⟩
    have hs_eq : ι ^ 2 = (algebraMap k L s) ^ 2 := by
      rw [← hc, hs, map_mul, ← sq]
    have hfac : (ι - algebraMap k L s) * (ι + algebraMap k L s) = 0 := by linear_combination hs_eq
    have hnot_fix : σ ι ≠ ι := fun hfix =>
      hι_ne ((mul_eq_zero.mp (by linear_combination -hfix + hσι : 2 * ι = 0)).resolve_left h2L)
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · have hι_eq : ι = algebraMap k L s := sub_eq_zero.mp hsub
      exact hnot_fix (by rw [hι_eq, σ.commutes])
    · have hι_eq : ι = algebraMap k L (-s) := by rw [map_neg]; linear_combination hadd
      exact hnot_fix (by rw [hι_eq, σ.commutes])
  let d : k := -c
  have hd_eq : normK hdim σ hσ ι = d := by
    apply (algebraMap k L).injective
    rw [algebraMap_normK, hσι, mul_neg, ← sq, ← hc]
    simp [d]
  have hd_sq : IsSquare d := hd_eq ▸ hcondA ι
  have hneg1_not_sq : ¬ IsSquare (-1 : k) := by
    rintro ⟨u, hu⟩
    obtain ⟨r, hr⟩ := hd_sq
    apply hc_not_sq
    refine ⟨u * r, ?_⟩
    have hcu : c = (-1 : k) * d := by simp [d]
    rw [hcu, hu, hr]
    ring
  classical
  let po : PartialOrder k :=
    { le := fun x y => IsSquare (y - x)
      le_refl := fun x => ⟨0, by ring⟩
      le_trans := fun x y z ⟨a, ha⟩ ⟨b, hb⟩ => by
        obtain ⟨s, hs⟩ := hcondC a b
        refine ⟨s, ?_⟩
        linear_combination hs + ha + hb
      le_antisymm := fun x y ⟨a, ha⟩ ⟨b, hb⟩ => by
        by_contra hxy
        have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        have ha0 : a ≠ 0 := fun h0 => hyx (by simpa [h0] using ha)
        apply hneg1_not_sq
        refine ⟨b * a⁻¹, ?_⟩
        rw [show b * a⁻¹ * (b * a⁻¹) = (b * b) * (a * a)⁻¹ by ring]
        rw [show b * b = -(a * a) by linear_combination -hb - ha]
        field_simp [ha0] }
  let lo : LinearOrder k :=
    { toPartialOrder := po
      le_total := fun x y => hcondB (y - x) |>.imp id (fun ⟨a, ha⟩ => ⟨a, by linear_combination ha⟩)
      toDecidableLE := Classical.decRel _ }
  have hle : ∀ x y : k, @LE.le k lo.toLE x y ↔ IsSquare (y - x) := fun _ _ => Iff.rfl
  let sor : @IsStrictOrderedRing k _ lo.toPartialOrder :=
    let _ := lo
    { add_le_add_left := fun x y h z => by
        rw [hle] at h ⊢
        simpa [add_sub_add_right_eq_sub] using h
      le_of_add_le_add_left := fun x y z h => by
        rw [hle] at h ⊢
        simpa [add_sub_add_left_eq_sub] using h
      zero_le_one := (hle 0 1).mpr ⟨1, by ring⟩
      mul_lt_mul_of_pos_left := fun a ha b c hbc => by
        obtain ⟨hab_le, hab_ne⟩ := lt_iff_le_and_ne.mp ha
        obtain ⟨hbc_le, hbc_ne⟩ := lt_iff_le_and_ne.mp hbc
        obtain ⟨u, hu⟩ : IsSquare a := by simpa [sub_zero] using (hle 0 a).mp hab_le
        obtain ⟨v, hv⟩ : IsSquare (c - b) := (hle b c).mp hbc_le
        refine lt_iff_le_and_ne.mpr ⟨(hle (a * b) (a * c)).mpr ⟨u * v, ?_⟩, ?_⟩
        · linear_combination (c - b) * hu + (u * u) * hv
        · exact fun h => mul_ne_zero hab_ne.symm (sub_ne_zero.mpr hbc_ne.symm)
            (by rw [mul_sub, h, sub_self])
      mul_lt_mul_of_pos_right := fun c hc a b hab => by
        obtain ⟨hc_le, hc_ne⟩ := lt_iff_le_and_ne.mp hc
        obtain ⟨hab_le, hab_ne⟩ := lt_iff_le_and_ne.mp hab
        obtain ⟨u, hu⟩ : IsSquare c := by simpa [sub_zero] using (hle 0 c).mp hc_le
        obtain ⟨v, hv⟩ : IsSquare (b - a) := (hle a b).mp hab_le
        refine lt_iff_le_and_ne.mpr ⟨(hle (a * c) (b * c)).mpr ⟨u * v, ?_⟩, ?_⟩
        · linear_combination (b - a) * hu + (u * u) * hv
        · exact fun h => mul_ne_zero (sub_ne_zero.mpr hab_ne.symm) hc_ne.symm
            (by rw [sub_mul, h, sub_self]) }
  refine ⟨lo, sor, fun a ha => by simpa [sub_zero] using (hle 0 a).mp ha, d, ?_, ι, ?_⟩
  · exact (@lt_iff_le_and_ne k lo.toPartialOrder 0 d).mpr
      ⟨(hle 0 d).mpr (by simpa using hd_sq), (neg_ne_zero.mpr hc_ne).symm⟩
  · simp [d, hc]

lemma reverse_imp {k L : Type} [Field k] [Field L] [Algebra k L]
    (hdim : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) (hσ : σ ≠ AlgEquiv.refl)
    [LinearOrder k] [IsStrictOrderedRing k]
    (heuc : ∀ a : k, 0 ≤ a → IsSquare a)
    {d : k} (hd : 0 < d) {ι : L} (hι : ι ^ 2 = algebraMap k L (-d)) :
    ∀ (z : k) (ζ : L), ∃ a b : L, normK hdim σ hσ a - normK hdim σ hσ b = z ∧ a * b = ζ := by
  have hι_not : ι ∉ Set.range (algebraMap k L) := by
    rintro ⟨c, hc⟩
    have hsq : c ^ 2 = -d := (algebraMap k L).injective (by rw [map_pow, hc, hι])
    have h0 : 0 ≤ c ^ 2 := sq_nonneg c
    linarith [hd]
  have hσι : σ ι = -ι := by
    have hne : σ ι ≠ ι := by
      intro hfix
      exact hι_not ((sigma_fixed_iff hdim σ hσ ι).mp hfix)
    have hsq : (σ ι) ^ 2 = ι ^ 2 := by
      rw [← map_pow, hι, σ.commutes]
    have hfac : (σ ι - ι) * (σ ι + ι) = 0 := by linear_combination hsq
    have hadd := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hadd
  have hN_pos : ∀ ζ : L, 0 ≤ normK hdim σ hσ ζ ∧ (ζ ≠ 0 → 0 < normK hdim σ hσ ζ) := by
    intro ζ
    obtain ⟨u, v, rfl⟩ := span_one_theta hdim hι_not ζ
    have hN : normK hdim σ hσ (algebraMap k L u + algebraMap k L v * ι) = u ^ 2 + d * v ^ 2 := by
      apply (algebraMap k L).injective
      rw [algebraMap_normK]
      simp only [map_add, map_mul, σ.commutes, hσι, map_pow]
      have hι' : ι * ι = -algebraMap k L d := by simpa [sq, map_neg] using hι
      linear_combination -(algebraMap k L v) ^ 2 * hι'
    rw [hN]
    refine ⟨add_nonneg (sq_nonneg u) (mul_nonneg hd.le (sq_nonneg v)), fun hζ => ?_⟩
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv0 => hζ (by simp [hu, hv0])
      exact add_pos_of_nonneg_of_pos (sq_nonneg u) (mul_pos hd (sq_pos_of_ne_zero hv))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (mul_nonneg hd.le (sq_nonneg v))
  intro z ζ
  by_cases hζ : ζ = 0
  · subst hζ
    by_cases hz : 0 ≤ z
    · obtain ⟨r, hr⟩ := heuc z hz
      exact ⟨algebraMap k L r, 0, by simp [normK_algebraMap, sq, ← hr]⟩
    · have hnz : 0 ≤ -z := by linarith
      obtain ⟨r, hr⟩ := heuc (-z) hnz
      refine ⟨0, algebraMap k L r, ?_, by simp⟩
      rw [normK_zero, normK_algebraMap, zero_sub, sq, ← hr, neg_neg]
  · have hNζ_pos : 0 < normK hdim σ hσ ζ := (hN_pos ζ).2 hζ
    have hw_sq_nonneg : 0 ≤ z ^ 2 + 4 * normK hdim σ hσ ζ := by positivity
    obtain ⟨w₀, hw₀⟩ := heuc (z ^ 2 + 4 * normK hdim σ hσ ζ) hw_sq_nonneg
    let w : k := if 0 ≤ w₀ then w₀ else -w₀
    have hw_nonneg : 0 ≤ w := by dsimp [w]; split_ifs <;> linarith
    have hw_sq : w ^ 2 = z ^ 2 + 4 * normK hdim σ hσ ζ := by
      dsimp [w]
      split_ifs <;> linear_combination -hw₀
    have hz_lt_w : z < w := by
      have hzw : z ^ 2 < w ^ 2 := by linarith
      nlinarith
    let t : k := (w - z) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    obtain ⟨r, hr⟩ := heuc t ht_pos.le
    have hr_ne : r ≠ 0 := fun hr0 => ht_pos.ne' (by simpa [hr0] using hr)
    let b : L := algebraMap k L r
    have hb_ne : b ≠ 0 := by simpa [b] using (algebraMap k L).injective.ne hr_ne
    let a : L := ζ / b
    refine ⟨a, b, ?_, div_mul_cancel₀ ζ hb_ne⟩
    have hNb : normK hdim σ hσ b = t := by rw [normK_algebraMap, sq, ← hr]
    have hNa_mul : normK hdim σ hσ a * t = normK hdim σ hσ ζ := by
      rw [← hNb, ← normK_mul, div_mul_cancel₀ ζ hb_ne]
    have hquad : t ^ 2 + z * t = normK hdim σ hσ ζ := by
      dsimp [t]
      linear_combination (1 / 4 : k) * hw_sq
    have hNa : normK hdim σ hσ a = t + z := by
      apply mul_right_cancel₀ ht_pos.ne'
      linear_combination hNa_mul - hquad
    rw [hNa, hNb]
    ring

theorem main_proof :
    ∀ (k L : Type) [Field k] [Field L] [Algebra k L],
      (2 : k) ≠ 0 →
      Module.finrank k L = 2 →
      ∀ σ : L ≃ₐ[k] L, σ ≠ AlgEquiv.refl →
      ((∀ y ∈ H20 k L σ, ∃ x ∈ Mj2 k L σ, hopfMap σ x = y) ↔
        ∃ (_ : LinearOrder k) (_ : IsStrictOrderedRing k),
          (∀ a : k, 0 ≤ a → IsSquare a) ∧
          ∃ d : k, 0 < d ∧ ∃ ι : L, ι ^ 2 = algebraMap k L (-d)) := by
  intro k L _ _ _ h2 hdim σ hσ
  rw [surj_iff_pair h2 hdim σ hσ]
  refine ⟨forward_imp h2 hdim σ hσ, fun ⟨lo, sor, heuc, d, hd, ι, hι⟩ => ?_⟩
  let _ := lo
  let _ := sor
  exact reverse_imp hdim σ hσ heuc hd hι

end MO303946Proof

theorem OMA.solution : type_of% @OMA.S_mo_303946.main :=
  MO303946Proof.main_proof
