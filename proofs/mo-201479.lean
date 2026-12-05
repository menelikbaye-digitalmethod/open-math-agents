import OMAStatements.S_mo_201479
import Mathlib

namespace MO201479Aux
open scoped ComplexConjugate IsMulCommutative

private lemma complex_bounds (z u : ℂ) (h : z ^ 2 - z = u)
    (hu : ‖u‖ = 1) (hp : u ≠ 1) (hm : u ≠ -1) :
    0 < (Complex.normSq z + Complex.normSq (1 - z) - 2) ∧
    Complex.normSq z + Complex.normSq (1 - z) - 2 < 1 := by
  have hu' : Complex.normSq u = 1 := by simp [Complex.normSq_eq_norm_sq, hu]
  have hup := Complex.normSq_pos.mpr (sub_ne_zero.mpr hp)
  have hum := Complex.normSq_pos.mpr (sub_ne_zero.mpr hm)
  rw [Complex.normSq_sub, hu'] at hup hum
  simp at hup hum
  have he : (2 * z - 1) ^ 2 = 1 + 4 * u := by rw [← h]; ring
  have hnorm : (Complex.normSq (2 * z - 1)) ^ 2 = 17 + 8 * u.re := by
    have hh := congrArg Complex.normSq he
    rw [map_pow, Complex.normSq_add, map_mul, hu'] at hh
    norm_num [Complex.mul_re, Complex.normSq_ofNat] at hh
    linarith only [hh]
  have hz : Complex.normSq (2 * z - 1) =
      2 * (Complex.normSq z + Complex.normSq (1 - z)) - 1 := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hn := Complex.normSq_nonneg (2 * z - 1)
  have hlow : 3 < Complex.normSq (2 * z - 1) := by
    by_contra! hh
    nlinarith only [hnorm, hum, mul_nonneg hn (sub_nonneg.mpr hh)]
  have hhigh : Complex.normSq (2 * z - 1) < 5 := by
    by_contra! hh
    nlinarith only [hnorm, hup, mul_nonneg (by positivity : 0 ≤ Complex.normSq (2 * z - 1) + 5)
      (sub_nonneg.mpr hh)]
  constructor <;> linarith

open Polynomial in
private lemma integral_of_quadratic_unit {K : Type*} [Field K] [CharZero K]
    (z u : K) (h : z ^ 2 - z = u) (k : ℕ) (hk : k ≠ 0) (hu : u ^ k = 1) :
    IsIntegral ℤ z := by
  have hmonic : (X ^ 2 - X : ℤ[X]).Monic := by
    apply monic_X_pow_sub
    simp
  refine ⟨(X ^ 2 - X) ^ k - 1, (hmonic.pow k).sub_of_left ?_, ?_⟩
  · have hd : (X ^ 2 - X : ℤ[X]).degree = 2 := by compute_degree!
    rw [degree_one, degree_pow' (by simp [hmonic.leadingCoeff]), hd]
    simp [nsmul_eq_mul, Nat.pos_of_ne_zero hk]
  · change aeval z ((X ^ 2 - X) ^ k - (1 : ℤ[X])) = 0
    simp [h, hu]

private lemma quadratic_unit {K : Type*} [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (z u : K) (h : z ^ 2 - z = u)
    (k : ℕ) (hk : k ≠ 0) (hu : u ^ k = 1) : u = 1 ∨ u = -1 := by
  by_contra! hne
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (k := ℚ) φ (NumberField.ComplexEmbedding.conjugate φ) (by ext; simp)
  have hσ' : NumberField.ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  have hconj (ψ : K →+* ℂ) : NumberField.ComplexEmbedding.IsConj ψ σ.symm := by
    obtain ⟨ν, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
      (k := ℚ) φ ψ (by ext; simp)
    simpa using hσ'.comp ν.symm
  let t := z * σ.symm z + (1 - z) * (1 - σ.symm z) - 2
  have ht (ψ : K →+* ℂ) (x : K) :
      ψ x * ψ (σ.symm x) = (Complex.normSq (ψ x) : ℂ) := by
    rw [(hconj ψ).eq, Complex.normSq_eq_conj_mul_self, mul_comm]
    rfl
  have ht' (ψ : K →+* ℂ) :
      ψ t = ((Complex.normSq (ψ z) + Complex.normSq (1 - ψ z) - 2 : ℝ) : ℂ) := by
    simp only [t, map_sub, map_add, map_mul, map_one, map_ofNat,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat]
    rw [ht]
    have hh := ht ψ (1 - z)
    simpa only [map_sub, map_one] using congrArg (fun x : ℂ => ↑(Complex.normSq (ψ z)) + x - 2) hh
  have hb (ψ : K →+* ℂ) :
      0 < Complex.normSq (ψ z) + Complex.normSq (1 - ψ z) - 2 ∧
      Complex.normSq (ψ z) + Complex.normSq (1 - ψ z) - 2 < 1 := by
    apply complex_bounds (ψ z) (ψ u)
    · simpa using congrArg ψ h
    · exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hu, map_one]) hk
    · exact fun he => hne.1 (ψ.injective (by simpa only [map_one, map_neg] using he))
    · exact fun he => hne.2 (ψ.injective (by simpa only [map_one, map_neg] using he))
  have ht0 : t ≠ 0 := by
    intro he
    have hh := ht' φ
    rw [he, map_zero] at hh
    exact (ne_of_gt (hb φ).1) (by exact_mod_cast hh.symm)
  have hz := integral_of_quadratic_unit z u h k hk hu
  have hc : IsIntegral ℤ (σ.symm z) := hz.map ((σ.symm.toRingEquiv : K →+* K).toIntAlgHom)
  have hi : IsIntegral ℤ t :=
    ((hz.mul hc).add ((isIntegral_one.sub hz).mul (isIntegral_one.sub hc))).sub
      (by rw [← one_add_one_eq_two]; exact isIntegral_one.add isIntegral_one)
  obtain ⟨ψ, hψ⟩ :=
    NumberField.exists_conjugate_one_le_norm (K := K) (α := ⟨t, hi⟩)
      (fun he => ht0 (congrArg (fun x : NumberField.RingOfIntegers K => (x : K)) he))
  change 1 ≤ ‖ψ t‖ at hψ
  rw [ht', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb ψ).1] at hψ
  exact (not_lt_of_ge hψ) (hb ψ).2
open scoped Cyclotomic

private lemma cyclo_adjoin {n : ℕ} [NeZero n] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ n) :
    IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {ξ}) := by
  change IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {ξ}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (hξ.isIntegral (NeZero.pos n)).tower_top.isAlgebraic]
  exact hξ.adjoin_isCyclotomicExtension ℚ

private lemma cyclo_exists (n : ℕ) [NeZero n] :
    ∃ E : IntermediateField ℚ ℂ, IsCyclotomicExtension {n} ℚ E := by
  let ξ := Complex.exp (2 * Real.pi * Complex.I / (n : ℕ))
  have hξ : IsPrimitiveRoot ξ n := Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
  exact ⟨IntermediateField.adjoin ℚ {ξ}, cyclo_adjoin hξ⟩

private lemma exist_aut_of_coprime {n r : ℕ} [NeZero n] (hr : r.Coprime n)
    (E : Type*) [Field E] [Algebra ℚ E] [IsCyclotomicExtension {n} ℚ E] :
    ∃ σ : E ≃ₐ[ℚ] E, σ (IsCyclotomicExtension.zeta n ℚ E) =
      (IsCyclotomicExtension.zeta n ℚ E) ^ r := by
  have hxpow := (IsCyclotomicExtension.zeta_spec n ℚ E).pow_of_coprime r hr
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  exact ⟨IsCyclotomicExtension.fromZetaAut hxpow hirr,
    IsCyclotomicExtension.fromZetaAut_spec hxpow hirr⟩

private lemma lift_fixed_of_adjoin (E : IntermediateField ℚ ℂ) (σ : E ≃ₐ[ℚ] E)
    (S : Set ℂ) (hgen : ∀ v ∈ S, ∃ t : E, (t : ℂ) = v ∧ σ t = t)
    {y : ℂ} (hy : y ∈ IntermediateField.adjoin ℚ S) :
    ∃ b : E, (b : ℂ) = y ∧ σ b = b := by
  have hKE : IntermediateField.adjoin ℚ S ≤ E := IntermediateField.adjoin_le_iff.mpr (by
    intro v hv
    obtain ⟨t, ht, _⟩ := hgen v hv
    rw [← ht]
    exact t.prop)
  let f := IntermediateField.inclusion hKE
  have hfix : σ.toAlgHom.comp f = f := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro v hv
    let vE : E := f ⟨v, IntermediateField.subset_adjoin ℚ _ hv⟩
    change σ vE = vE
    obtain ⟨t, ht, ht'⟩ := hgen v hv
    have he : vE = t := Subtype.ext ht.symm
    rw [he]
    exact ht'
  exact ⟨f ⟨y, hy⟩, rfl, DFunLike.congr_fun hfix ⟨y, hy⟩⟩

set_option maxHeartbeats 800000 in

private lemma conductor_automorphism {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0)
    (hc : n.Coprime p) (j : ℕ) (hj : 2 * j ≡ 1 [MOD p])
    (ζ a y : ℂ) (hζ : ζ ^ n = 1) (ha : a ^ n = 1)
    (hy : y ∈ IntermediateField.adjoin ℚ ({ζ, a} : Set ℂ)) :
    ∃ (E : IntermediateField ℚ ℂ) (σ : E ≃ₐ[ℚ] E) (w b : E),
      IsPrimitiveRoot w p ∧ σ w = w ^ 2 ∧ (b : ℂ) = y ∧ σ b = b := by
  let r := Nat.chineseRemainder hc 1 2
  let s := Nat.chineseRemainder hc 1 j
  have hrs : (r : ℕ) * s ≡ 1 [MOD n * p] := by
    rw [← hc.lcm_eq_mul]
    exact Nat.mod_lcm (by simpa using r.prop.1.mul s.prop.1)
      ((r.prop.2.mul s.prop.2).trans hj)
  have hr := Nat.coprime_of_mul_modEq_one (s : ℕ) hrs
  let : NeZero n := ⟨hn⟩
  let : NeZero (n * p) := ⟨Nat.mul_ne_zero hn hp⟩
  obtain ⟨E, hE⟩ := cyclo_exists (n * p)
  let x := IsCyclotomicExtension.zeta (n * p) ℚ E
  have hx : IsPrimitiveRoot x (n * p) := IsCyclotomicExtension.zeta_spec _ _ _
  obtain ⟨σ, hσ'⟩ := exist_aut_of_coprime hr E
  have hσ : σ x = x ^ (r : ℕ) := hσ'
  have hxₙ : IsPrimitiveRoot (x ^ p) n :=
    hx.pow (NeZero.pos _) (Nat.mul_comm n p)
  have hxₚ : IsPrimitiveRoot (x ^ n) p := hx.pow (NeZero.pos _) rfl
  have hnfixed : σ (x ^ p) = x ^ p := by
    rw [map_pow, hσ, ← pow_mul, Nat.mul_comm (r : ℕ) p, pow_mul,
      pow_eq_pow_of_modEq r.prop.1 hxₙ.pow_eq_one, pow_one]
  have hpsquare : σ (x ^ n) = (x ^ n) ^ 2 := by
    rw [map_pow, hσ, ← pow_mul, Nat.mul_comm (r : ℕ) n, pow_mul,
      pow_eq_pow_of_modEq r.prop.2 hxₚ.pow_eq_one]
  have hroot (v : ℂ) (hv : v ^ n = 1) : ∃ t : E, (t : ℂ) = v ∧ σ t = t := by
    have hh := hxₙ.map_of_injective E.val.injective
    obtain ⟨k, _, hk⟩ := hh.eq_pow_of_pow_eq_one hv
    refine ⟨(x ^ p) ^ k, ?_, by rw [map_pow, hnfixed]⟩
    change E.val ((x ^ p) ^ k) = v
    rw [map_pow]
    exact hk
  obtain ⟨b, hb, hfix⟩ := lift_fixed_of_adjoin E σ _ (by
    intro v hv
    apply hroot
    have hv' : v = ζ ∨ v = a := by simpa using hv
    rcases hv' with he | he
    · rw [he]; exact hζ
    · rw [he]; exact ha) hy
  exact ⟨E, σ, x ^ n, b, hxₚ, hpsquare, hb, hfix⟩

private lemma fixed_square_impossible {E : Type*} [Field E] [CharZero E]
    (σ : E ≃ₐ[ℚ] E) (b c : E) (hb : σ b = b) (hc : σ c = -c)
    (hc0 : c ≠ 0) (h : b ^ 2 = c ^ 2) : False := by
  have hs : b = c ∨ b = -c := by
    have h' : (b - c) * (b + c) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with hh | hh
    · exact Or.inl (sub_eq_zero.mp hh)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hh)
  have hfix : σ c = c := by
    rcases hs with rfl | hh
    · exact hb
    · rw [hh, map_neg, neg_inj] at hb
      exact hb
  exact hc0 (by linear_combination (1 / 2 : E) * (hfix.symm.trans hc))

private lemma conductor_five {n : ℕ} (hn : n ≠ 0) (ζ a y : ℂ)
    (hζ : ζ ^ n = 1) (ha : a ^ n = 1)
    (hy : y ∈ IntermediateField.adjoin ℚ ({ζ, a} : Set ℂ)) (hs : y ^ 2 = 1 / 4 + 1) :
    5 ∣ n := by
  by_contra hnd
  have hcop := (Nat.prime_five.coprime_iff_not_dvd.mpr hnd).symm
  obtain ⟨E, σ, w, b, hw, hσ, hb, hfix⟩ :=
    conductor_automorphism hn (by decide : 5 ≠ 0) hcop 3 (by decide) ζ a y hζ ha hy
  let c : E := 1 + 2 * (w + w ^ 4)
  have hgeom := hw.geom_sum_eq_zero (by decide)
  simp [Finset.sum_range_succ] at hgeom
  have hw5 := hw.pow_eq_one
  have hc : c ^ 2 = 5 := by
    dsimp [c]
    linear_combination (8 + 4 * w ^ 3) * hw5 + 4 * hgeom
  have hσc : σ c = -c := by
    simp only [c, map_add, map_mul, map_one, map_ofNat, map_pow, hσ]
    linear_combination 2 * w ^ 3 * hw5 + 2 * hgeom
  have hb' : (2 * b) ^ 2 = (5 : E) := by
    apply E.val.injective
    change (2 * (b : ℂ)) ^ 2 = 5
    rw [hb]
    linear_combination 4 * hs
  exact fixed_square_impossible σ (2 * b) c (by rw [map_mul, map_ofNat, hfix]) hσc
    (by intro h; rw [h] at hc; norm_num at hc) (hb'.trans hc.symm)

private lemma conductor_three {n : ℕ} (hn : n ≠ 0) (ζ a y : ℂ)
    (hζ : ζ ^ n = 1) (ha : a ^ n = 1)
    (hy : y ∈ IntermediateField.adjoin ℚ ({ζ, a} : Set ℂ)) (hs : y ^ 2 = 1 / 4 + -1) :
    3 ∣ n := by
  by_contra hnd
  have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr hnd).symm
  obtain ⟨E, σ, w, b, hw, hσ, hb, hfix⟩ :=
    conductor_automorphism hn (by decide : 3 ≠ 0) hcop 2 (by decide) ζ a y hζ ha hy
  let c : E := 1 + 2 * w
  have hgeom := hw.geom_sum_eq_zero (by decide)
  simp [Finset.sum_range_succ] at hgeom
  have hc : c ^ 2 = -3 := by
    dsimp [c]
    linear_combination 4 * hgeom
  have hσc : σ c = -c := by
    simp only [c, map_add, map_mul, map_one, map_ofNat, hσ]
    linear_combination 2 * hgeom
  have hb' : (2 * b) ^ 2 = (-3 : E) := by
    apply E.val.injective
    change (2 * (b : ℂ)) ^ 2 = -3
    rw [hb]
    linear_combination 4 * hs
  exact fixed_square_impossible σ (2 * b) c (by rw [map_mul, map_ofNat, hfix]) hσc
    (by intro h; rw [h] at hc; norm_num at hc) (hb'.trans hc.symm)
private lemma cases_of_square (m : ℕ) (hm : 0 < m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m)
    (a : ℂ) (k : ℕ) (hk : 0 < k) (ha : a ^ k = 1) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin ℚ ({ζ, a} : Set ℂ))
    (hs : y ^ 2 = 1 / 4 + a ^ m) : a ^ m = 1 ∨ a ^ m = -1 := by
  let : NeZero (m * k) := ⟨Nat.ne_of_gt (Nat.mul_pos hm hk)⟩
  let ξ := Complex.exp (2 * Real.pi * Complex.I / (m * k : ℕ))
  have hξ : IsPrimitiveRoot ξ (m * k) := Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
  let E := IntermediateField.adjoin ℚ ({ξ} : Set ℂ)
  let : IsCyclotomicExtension {m * k} ℚ E :=
    cyclo_adjoin hξ
  let : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {m * k} ℚ E
  let : NumberField E := { to_finiteDimensional := IsCyclotomicExtension.finite_of_singleton (m * k) ℚ E }
  have hξmem : ξ ∈ E := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hmem {v : ℂ} (hv : v ^ (m * k) = 1) : v ∈ E := by
    obtain ⟨l, _, rfl⟩ := hξ.eq_pow_of_pow_eq_one hv
    exact pow_mem hξmem l
  have haz : a ∈ E := hmem (by rw [Nat.mul_comm, pow_mul, ha, one_pow])
  have hK : IntermediateField.adjoin ℚ ({ζ, a} : Set ℂ) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact hmem (by rw [pow_mul, hζ.pow_eq_one, one_pow])
      · exact haz)
  let u : E := (⟨a, haz⟩ : E) ^ m
  let z : E := (1 / 2 : E) + ⟨y, hK hy⟩
  have he : z ^ 2 - z = u := by
    apply E.val.injective
    change (1 / 2 + y : ℂ) ^ 2 - (1 / 2 + y) = a ^ m
    linear_combination hs
  have hu : u ^ k = 1 := by
    apply E.val.injective
    change (a ^ m) ^ k = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]
  rcases quadratic_unit z u he k hk.ne' hu with hh | hh
  · exact Or.inl (congrArg (fun x : E => (x : ℂ)) hh)
  · exact Or.inr (congrArg (fun x : E => (x : ℂ)) hh)

private lemma forward (m : ℕ) (hm : 0 < m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m)
    (a : ℂ) (ha : ∃ k : ℕ, 0 < k ∧ a ^ k = 1)
    (h : ∃ y ∈ IntermediateField.adjoin ℚ ({ζ, a} : Set ℂ), y ^ 2 = 1 / 4 + a ^ m) :
    (a ^ m = 1 ∧ 5 ∣ m) ∨ (a ^ m = -1 ∧ 3 ∣ m) := by
  obtain ⟨k, hk, ha⟩ := ha
  obtain ⟨y, hy, hs⟩ := h
  rcases cases_of_square m hm ζ hζ a k hk ha y hy hs with hh | hh
  · exact Or.inl ⟨hh, conductor_five hm.ne' ζ a y hζ.pow_eq_one hh hy (by rwa [hh] at hs)⟩
  · refine Or.inr ⟨hh, ?_⟩
    have hz : ζ ^ (m * 2) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    have ha' : a ^ (m * 2) = 1 := by rw [pow_mul, hh]; norm_num
    have hd := conductor_three (Nat.mul_ne_zero hm.ne' (by decide)) ζ a y hz ha' hy
      (by rwa [hh] at hs)
    exact (Nat.prime_three.dvd_mul.mp hd).resolve_right (by decide)
lemma half_mem (S : Set ℂ) : (1 / 2 : ℂ) ∈ IntermediateField.adjoin ℚ S := by
  have := IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ S) (1 / 2 : ℚ)
  simpa using this

/-- The easy direction: explicit square roots from a primitive 5th or 3rd root of unity. -/
lemma backward (m : ℕ) (hm : 0 < m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (a : ℂ)
    (h : (a ^ m = 1 ∧ 5 ∣ m) ∨ (a ^ m = -1 ∧ 3 ∣ m)) :
    ∃ y ∈ IntermediateField.adjoin ℚ ({ζ, a} : Set ℂ), y ^ 2 = 1 / 4 + a ^ m := by
  have hz : ζ ∈ IntermediateField.adjoin ℚ ({ζ, a} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  rcases h with ⟨ha, h5⟩ | ⟨ha, h3⟩
  · obtain ⟨k, hk⟩ := h5
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hξ : IsPrimitiveRoot (ζ ^ k) 5 := by
      have := hζ.pow_of_dvd hk0 (by rw [hk]; exact Dvd.intro_left 5 rfl)
      rwa [hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)] at this
    set ξ := ζ ^ k
    have h5' : ξ ^ 5 = 1 := hξ.pow_eq_one
    have hs := hξ.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at hs
    refine ⟨1 / 2 + ξ + ξ ^ 4, ?_, ?_⟩
    · have hx : ξ ∈ IntermediateField.adjoin ℚ ({ζ, a} : Set ℂ) := pow_mem hz k
      exact add_mem (add_mem (half_mem _) hx) (pow_mem hx 4)
    · rw [ha]
      linear_combination (2 + ξ ^ 3) * h5' + hs
  · obtain ⟨k, hk⟩ := h3
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hω : IsPrimitiveRoot (ζ ^ k) 3 := by
      have := hζ.pow_of_dvd hk0 (by rw [hk]; exact Dvd.intro_left 3 rfl)
      rwa [hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)] at this
    set ω := ζ ^ k
    have hs := hω.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at hs
    refine ⟨1 / 2 + ω, ?_, ?_⟩
    · exact add_mem (half_mem _) (pow_mem hz k)
    · rw [ha]
      linear_combination hs

end MO201479Aux

theorem OMA.solution : type_of% @OMA.S_mo_201479.main := by
  intro m hm ζ hζ a ha
  exact ⟨MO201479Aux.forward m hm ζ hζ a ha, MO201479Aux.backward m hm ζ hζ a⟩
