import OMAStatements.S_mo_366970

namespace MO366970Proof

open scoped InnerProductSpace NNReal
open Set MeasureTheory OMA.S_mo_366970

/-! ### Part 1: Operator convexity of `a ↦ a ^ p` for `1 ≤ p ≤ 2` -/

section OperatorConvexity

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma convexOn_cfc_rpowIntegrand₁₂ {p t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ (Ici (0 : A)) (cfc (Real.rpowIntegrand₁₂ p t)) := by
  have h₁ : (Ici (0 : A)).EqOn (cfc (Real.rpowIntegrand₁₂ p t))
      (fun x : A =>
        t ^ (p - 1) • (t⁻¹ • x + t • Ring.inverse (algebraMap ℝ A t + x) - 1)) := by
    intro x (hx : 0 ≤ x)
    have hspec : ∀ r ∈ spectrum ℝ x, t + r ≠ 0 := fun r hr => by
      have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hx hr
      linarith
    have hcont_inv : ContinuousOn (fun z : ℝ => (t + z)⁻¹) (spectrum ℝ x) :=
      ContinuousOn.inv₀ (by fun_prop) hspec
    have hcont_lin : ContinuousOn (fun z : ℝ => t⁻¹ * z) (spectrum ℝ x) := by fun_prop
    have hcont_tinv : ContinuousOn (fun z : ℝ => t * (t + z)⁻¹) (spectrum ℝ x) :=
      continuousOn_const.mul hcont_inv
    have hcont_sum : ContinuousOn (fun z : ℝ => t⁻¹ * z + t * (t + z)⁻¹) (spectrum ℝ x) :=
      hcont_lin.add hcont_tinv
    have hcont_inner : ContinuousOn (fun z : ℝ => t⁻¹ * z + t * (t + z)⁻¹ - 1) (spectrum ℝ x) :=
      hcont_sum.sub continuousOn_const
    calc cfc (Real.rpowIntegrand₁₂ p t) x
        = cfc (fun z => t ^ (p - 1) * (t⁻¹ * z + t * (t + z)⁻¹ - 1)) x := rfl
      _ = t ^ (p - 1) • cfc (fun z => t⁻¹ * z + t * (t + z)⁻¹ - 1) x :=
          cfc_const_mul (t ^ (p - 1)) _ x hcont_inner
      _ = t ^ (p - 1) • (cfc (fun z => t⁻¹ * z + t * (t + z)⁻¹) x - cfc (fun _ : ℝ => (1 : ℝ)) x) := by
          rw [cfc_sub (fun z => t⁻¹ * z + t * (t + z)⁻¹) (fun _ => (1 : ℝ)) x hcont_sum continuousOn_const]
      _ = t ^ (p - 1) • (cfc (fun z => t⁻¹ * z) x + cfc (fun z => t * (t + z)⁻¹) x - 1) := by
          rw [cfc_add x (fun z => t⁻¹ * z) (fun z => t * (t + z)⁻¹) hcont_lin hcont_tinv,
            cfc_const_one ℝ x]
      _ = t ^ (p - 1) • (t⁻¹ • x + t • Ring.inverse (algebraMap ℝ A t + x) - 1) := by
          rw [cfc_const_mul t⁻¹ (fun z : ℝ => z) x continuousOn_id, cfc_id' ℝ x,
            cfc_const_mul t _ x hcont_inv, cfc_inv _ x hspec (by fun_prop),
            cfc_const_add t (fun z : ℝ => z) x continuousOn_id, cfc_id' ℝ x]
  refine ConvexOn.congr ?_ h₁.symm
  refine ConvexOn.smul (by positivity) ?_
  refine ConvexOn.sub ?_ (concaveOn_const (1 : A) (convex_Ici 0))
  refine ConvexOn.add ?_ ?_
  · exact (convexOn_id (convex_Ici (0 : A))).smul (by positivity)
  · exact (CStarAlgebra.convexOn_ringInverse_algebraMap_add ht).smul (by positivity)

private lemma convexOn_rpow_Ioo_one_two {p : ℝ} (hp : p ∈ Ioo 1 2) :
    ConvexOn ℝ (Ici (0 : A)) (fun a : A => CFC.rpow a p) := by
  let q : ℝ≥0 := ⟨p, by linarith [hp.1]⟩
  have hq : q ∈ Ioo (1 : ℝ≥0) 2 := by exact_mod_cast hp
  have hqpos : 0 < q := lt_trans zero_lt_one hq.1
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₁₂ A hq
  have hEq : (Ici (0 : A)).EqOn (fun a : A => CFC.rpow a p)
      (fun a : A => ∫ t in Ioi 0, cfcₙ (Real.rpowIntegrand₁₂ q t) a ∂μ) := by
    intro a ha
    change CFC.rpow a (q : ℝ) = _
    rw [CFC.rpow_eq_pow, ← CFC.nnrpow_eq_rpow hqpos]
    exact (hμ a ha).2
  refine ConvexOn.congr ?_ hEq.symm
  refine integral_convexOn_of_integrand_ae (convex_Ici 0) ?_ fun a ha => (hμ a ha).1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hcongr : (Ici (0 : A)).EqOn (cfc (Real.rpowIntegrand₁₂ q t))
      (cfcₙ (Real.rpowIntegrand₁₂ q t)) := by
    intro a (ha : 0 ≤ a)
    have hcont : ContinuousOn (Real.rpowIntegrand₁₂ (q : ℝ) t) (quasispectrum ℝ a) := by
      unfold Real.rpowIntegrand₁₂
      refine continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_))).sub
        continuousOn_const)
      have hr0 : 0 ≤ r := quasispectrum_nonneg_of_nonneg a ha r hr
      have ht' : 0 < t := ht
      linarith
    exact (cfcₙ_eq_cfc (hf := hcont) (hf0 := Real.rpowIntegrand₁₂_zero ht)).symm
  exact (convexOn_cfc_rpowIntegrand₁₂ ht).congr hcongr

private lemma convexOn_sq :
    ConvexOn ℝ (Ici (0 : A)) (fun a : A => a ^ 2) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab => ?_⟩
  have hsa : IsSelfAdjoint (x - y) := (IsSelfAdjoint.of_nonneg hx).sub (IsSelfAdjoint.of_nonneg hy)
  have hnonneg : 0 ≤ (a * b) • (star (x - y) * (x - y)) :=
    smul_nonneg (mul_nonneg ha hb) (star_mul_self_nonneg (x - y))
  have hid : a • x ^ 2 + b • y ^ 2 - (a • x + b • y) ^ 2 =
      (a * b) • (star (x - y) * (x - y)) := by
    rw [hsa.star_eq]
    have h1 : a - a * a = a * b := by nlinarith
    have h2 : b - b * b = a * b := by nlinarith
    have h3 : b * a = a * b := mul_comm b a
    calc a • x ^ 2 + b • y ^ 2 - (a • x + b • y) ^ 2
        = a • (x * x) + b • (y * y) -
            ((a * a) • (x * x) + (a * b) • (x * y) + ((a * b) • (y * x) + (b * b) • (y * y))) := by
          simp only [sq, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, h3]
          abel
      _ = (a - a * a) • (x * x) + (b - b * b) • (y * y) - (a * b) • (x * y) - (a * b) • (y * x) := by
          simp only [sub_smul]; abel
      _ = (a * b) • (x * x) + (a * b) • (y * y) - (a * b) • (x * y) - (a * b) • (y * x) := by
          rw [h1, h2]
      _ = (a * b) • ((x - y) * (x - y)) := by
          simp only [mul_sub, sub_mul, smul_sub]; abel
  rw [← sub_nonneg, hid]
  exact hnonneg

private lemma convexOn_rpow_Icc_one_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ConvexOn ℝ (Ici (0 : A)) (fun a : A => CFC.rpow a p) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · exact (convexOn_id (convex_Ici (0 : A))).congr fun a ha => (CFC.rpow_one a ha).symm
  · rcases eq_or_lt_of_le hp2 with rfl | hp2'
    · exact convexOn_sq.congr fun a ha => by
        simpa using (CFC.rpow_natCast a 2 ha).symm
    · exact convexOn_rpow_Ioo_one_two ⟨hp1', hp2'⟩

private lemma rpow_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : 0 ≤ a) {p : ℝ} (hp : 0 < p) :
    CFC.rpow (c • a) p = c ^ p • CFC.rpow a p := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · rw [zero_smul, Real.zero_rpow hp.ne', zero_smul, CFC.zero_rpow hp.ne']
  · rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow,
      CFC.rpow_eq_cfc_real (smul_nonneg hc ha), CFC.rpow_eq_cfc_real ha]
    have hcont : ContinuousOn (fun x : ℝ => x ^ p) ((c • ·) '' spectrum ℝ a) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hp.le
    rw [← cfc_comp_smul c (fun x : ℝ => x ^ p) a hcont]
    have hcongr : EqOn (fun x : ℝ => (c • x) ^ p) (fun x : ℝ => c ^ p * x ^ p) (spectrum ℝ a) := by
      intro x hx
      simp only [smul_eq_mul]
      exact Real.mul_rpow hc (spectrum_nonneg_of_nonneg ha hx)
    have hcont' : ContinuousOn (fun x : ℝ => x ^ p) (spectrum ℝ a) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hp.le
    rw [cfc_congr hcongr, cfc_const_mul (c ^ p) (fun x : ℝ => x ^ p) a hcont']

private lemma eq_zero_of_rpow_eq_zero {a : A} (ha : 0 ≤ a) {p : ℝ} (hp : 0 < p)
    (h : CFC.rpow a p = 0) : a = 0 := by
  let q : ℝ≥0 := ⟨p, hp.le⟩
  have hq : 0 < q := hp
  have h' : a ^ q = 0 := by rwa [CFC.nnrpow_eq_rpow hq]
  calc a = (a ^ q) ^ q⁻¹ := (CFC.nnrpow_nnrpow_inv a hq.ne' ha).symm
    _ = (0 : A) ^ q⁻¹ := by rw [h']
    _ = 0 := CFC.zero_nnrpow

end OperatorConvexity

/-! ### Part 2: Forward direction (`1 ≤ p ≤ 2` implies triangle inequality) -/

section Forward

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tuplePNorm_nonneg (p : ℝ) (A B : H →L[ℂ] H) : 0 ≤ tuplePNorm p A B :=
  Real.rpow_nonneg (norm_nonneg _) _

private lemma tuplePNorm_smul {c : ℝ} (hc : 0 ≤ c) {p : ℝ} (hp : 0 < p)
    {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    tuplePNorm p (c • A) (c • B) = c * tuplePNorm p A B := by
  unfold tuplePNorm
  rw [rpow_smul_of_nonneg hc hA hp, rpow_smul_of_nonneg hc hB hp, ← smul_add,
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc p),
    Real.mul_rpow (Real.rpow_nonneg hc p) (norm_nonneg _),
    ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma tuplePNorm_eq_zero_imp {p : ℝ} (hp : 0 < p) {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : tuplePNorm p A B = 0) : A = 0 ∧ B = 0 := by
  unfold tuplePNorm at h0
  have hnorm : ‖CFC.rpow A p + CFC.rpow B p‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖CFC.rpow A p + CFC.rpow B p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos (1 / p)).ne' h0
  have hsum : CFC.rpow A p + CFC.rpow B p = 0 := norm_eq_zero.mp hnorm
  have hAp : 0 ≤ CFC.rpow A p := CFC.rpow_nonneg
  have hBp : 0 ≤ CFC.rpow B p := CFC.rpow_nonneg
  have hA0 : CFC.rpow A p = 0 := le_antisymm ((le_add_of_nonneg_right hBp).trans_eq hsum) hAp
  have hB0 : CFC.rpow B p = 0 := by rw [hA0, zero_add] at hsum; exact hsum
  exact ⟨eq_zero_of_rpow_eq_zero hA hp hA0, eq_zero_of_rpow_eq_zero hB hp hB0⟩

private lemma tuplePNorm_triangle {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {A₁ B₁ A₂ B₂ : H →L[ℂ] H} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) :
    tuplePNorm p (A₁ + A₂) (B₁ + B₂) ≤ tuplePNorm p A₁ B₁ + tuplePNorm p A₂ B₂ := by
  have hp : 0 < p := by linarith
  set r₁ := tuplePNorm p A₁ B₁
  set r₂ := tuplePNorm p A₂ B₂
  have hr₁ : 0 ≤ r₁ := tuplePNorm_nonneg p A₁ B₁
  have hr₂ : 0 ≤ r₂ := tuplePNorm_nonneg p A₂ B₂
  rcases eq_or_lt_of_le hr₁ with hr₁0 | hr₁pos
  · obtain ⟨rfl, rfl⟩ := tuplePNorm_eq_zero_imp hp hA₁ hB₁ hr₁0.symm
    rw [zero_add, zero_add]; linarith
  rcases eq_or_lt_of_le hr₂ with hr₂0 | hr₂pos
  · obtain ⟨rfl, rfl⟩ := tuplePNorm_eq_zero_imp hp hA₂ hB₂ hr₂0.symm
    rw [add_zero, add_zero]; linarith
  set R := r₁ + r₂
  have hR : 0 < R := add_pos hr₁pos hr₂pos
  set θ₁ := r₁ / R
  set θ₂ := r₂ / R
  have hθ₁ : 0 ≤ θ₁ := div_nonneg hr₁pos.le hR.le
  have hθ₂ : 0 ≤ θ₂ := div_nonneg hr₂pos.le hR.le
  have hθsum : θ₁ + θ₂ = 1 := by simp only [θ₁, θ₂, R]; field_simp
  set A₁' := r₁⁻¹ • A₁
  set B₁' := r₁⁻¹ • B₁
  set A₂' := r₂⁻¹ • A₂
  set B₂' := r₂⁻¹ • B₂
  have hA₁' : 0 ≤ A₁' := smul_nonneg (inv_nonneg.mpr hr₁pos.le) hA₁
  have hB₁' : 0 ≤ B₁' := smul_nonneg (inv_nonneg.mpr hr₁pos.le) hB₁
  have hA₂' : 0 ≤ A₂' := smul_nonneg (inv_nonneg.mpr hr₂pos.le) hA₂
  have hB₂' : 0 ≤ B₂' := smul_nonneg (inv_nonneg.mpr hr₂pos.le) hB₂
  have hnorm1 : ‖CFC.rpow A₁' p + CFC.rpow B₁' p‖ ≤ 1 := by
    have h1 : tuplePNorm p A₁' B₁' = 1 := by
      rw [tuplePNorm_smul (inv_nonneg.mpr hr₁pos.le) hp hA₁ hB₁, inv_mul_cancel₀ hr₁pos.ne']
    have h2 : (‖CFC.rpow A₁' p + CFC.rpow B₁' p‖ ^ (1 / p)) ^ p = 1 ^ p := by
      simpa [tuplePNorm] using congrArg (· ^ p) h1
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hp.ne', Real.rpow_one,
      Real.one_rpow] at h2
    exact h2.le
  have hnorm2 : ‖CFC.rpow A₂' p + CFC.rpow B₂' p‖ ≤ 1 := by
    have h1 : tuplePNorm p A₂' B₂' = 1 := by
      rw [tuplePNorm_smul (inv_nonneg.mpr hr₂pos.le) hp hA₂ hB₂, inv_mul_cancel₀ hr₂pos.ne']
    have h2 : (‖CFC.rpow A₂' p + CFC.rpow B₂' p‖ ^ (1 / p)) ^ p = 1 ^ p := by
      simpa [tuplePNorm] using congrArg (· ^ p) h1
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hp.ne', Real.rpow_one,
      Real.one_rpow] at h2
    exact h2.le
  have hle1 : CFC.rpow A₁' p + CFC.rpow B₁' p ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (add_nonneg CFC.rpow_nonneg CFC.rpow_nonneg)).mp hnorm1
  have hle2 : CFC.rpow A₂' p + CFC.rpow B₂' p ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (add_nonneg CFC.rpow_nonneg CFC.rpow_nonneg)).mp hnorm2
  have hconv := convexOn_rpow_Icc_one_two (A := H →L[ℂ] H) hp1 hp2
  have hconvA := hconv.2 hA₁' hA₂' hθ₁ hθ₂ hθsum
  have hconvB := hconv.2 hB₁' hB₂' hθ₁ hθ₂ hθsum
  have hcomb : CFC.rpow (θ₁ • A₁' + θ₂ • A₂') p + CFC.rpow (θ₁ • B₁' + θ₂ • B₂') p ≤ 1 := calc
    CFC.rpow (θ₁ • A₁' + θ₂ • A₂') p + CFC.rpow (θ₁ • B₁' + θ₂ • B₂') p
      ≤ (θ₁ • CFC.rpow A₁' p + θ₂ • CFC.rpow A₂' p) +
          (θ₁ • CFC.rpow B₁' p + θ₂ • CFC.rpow B₂' p) := add_le_add hconvA hconvB
    _ = θ₁ • (CFC.rpow A₁' p + CFC.rpow B₁' p) + θ₂ • (CFC.rpow A₂' p + CFC.rpow B₂' p) := by
          simp only [smul_add]; abel
    _ ≤ θ₁ • (1 : H →L[ℂ] H) + θ₂ • (1 : H →L[ℂ] H) :=
          add_le_add (smul_le_smul_of_nonneg_left hle1 hθ₁) (smul_le_smul_of_nonneg_left hle2 hθ₂)
    _ = 1 := by rw [← add_smul, hθsum, one_smul]
  have hnorm_comb : ‖CFC.rpow (θ₁ • A₁' + θ₂ • A₂') p + CFC.rpow (θ₁ • B₁' + θ₂ • B₂') p‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (add_nonneg CFC.rpow_nonneg CFC.rpow_nonneg)).mpr hcomb
  have htp_comb : tuplePNorm p (θ₁ • A₁' + θ₂ • A₂') (θ₁ • B₁' + θ₂ • B₂') ≤ 1 := by
    unfold tuplePNorm
    calc ‖CFC.rpow (θ₁ • A₁' + θ₂ • A₂') p + CFC.rpow (θ₁ • B₁' + θ₂ • B₂') p‖ ^ (1 / p)
        ≤ (1 : ℝ) ^ (1 / p) := Real.rpow_le_rpow (norm_nonneg _) hnorm_comb (by positivity)
      _ = 1 := Real.one_rpow _
  have hc1 : R * (r₁ / R * r₁⁻¹) = 1 := by field_simp [hR.ne', hr₁pos.ne']
  have hc2 : R * (r₂ / R * r₂⁻¹) = 1 := by field_simp [hR.ne', hr₂pos.ne']
  have hAeq : A₁ + A₂ = R • (θ₁ • A₁' + θ₂ • A₂') := by
    simp only [smul_add, smul_smul, θ₁, θ₂, A₁', A₂', hc1, hc2, one_smul]
  have hBeq : B₁ + B₂ = R • (θ₁ • B₁' + θ₂ • B₂') := by
    simp only [smul_add, smul_smul, θ₁, θ₂, B₁', B₂', hc1, hc2, one_smul]
  rw [hAeq, hBeq, tuplePNorm_smul hR.le hp
    (add_nonneg (smul_nonneg hθ₁ hA₁') (smul_nonneg hθ₂ hA₂'))
    (add_nonneg (smul_nonneg hθ₁ hB₁') (smul_nonneg hθ₂ hB₂'))]
  nlinarith

end Forward

/-! ### Part 3: Rank-1 projections and Hilbert-space helpers -/

section RankOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma exists_two_orthonormal (hrank : 2 ≤ Module.rank ℂ H) :
    ∃ e₁ e₂ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℂ = 0 := by
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.rank ℂ H = 0 := rank_subsingleton' ℂ H
    rw [h0] at hrank
    exact absurd hrank (by norm_num)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : H)
  set e₁ : H := ‖v₁‖⁻¹ • v₁
  have he₁ : ‖e₁‖ = 1 := by
    simp [e₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁)]
  have hnot_span : ∃ v₂ : H, v₂ ∉ Submodule.span ℂ ({e₁} : Set H) := by
    by_contra hall
    push Not at hall
    have htop : (⊤ : Submodule ℂ H) ≤ Submodule.span ℂ ({e₁} : Set H) := fun x _ => hall x
    have hle : Module.rank ℂ H ≤ 1 := by
      calc Module.rank ℂ H = Module.rank ℂ (⊤ : Submodule ℂ H) := (rank_top ℂ H).symm
        _ ≤ Module.rank ℂ (Submodule.span ℂ ({e₁} : Set H)) := Submodule.rank_mono htop
        _ ≤ Cardinal.mk ({e₁} : Set H) := rank_span_le _
        _ = 1 := by simp
    have : (2 : Cardinal) ≤ 1 := hrank.trans hle
    norm_num at this
  obtain ⟨v₂, hv₂⟩ := hnot_span
  set w : H := v₂ - ⟪e₁, v₂⟫_ℂ • e₁
  have hw : w ≠ 0 := by
    intro h0
    have : v₂ = ⟪e₁, v₂⟫_ℂ • e₁ := sub_eq_zero.mp h0
    apply hv₂
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  set e₂ : H := ‖w‖⁻¹ • w
  have he₂ : ‖e₂‖ = 1 := by
    simp [e₂, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have horth : ⟪e₁, e₂⟫_ℂ = 0 := by
    simp [e₂, w, inner_self_eq_norm_sq_to_K, he₁]
  exact ⟨e₁, e₂, he₁, he₂, horth⟩

private noncomputable def rankOneProj (u : H) : H →L[ℂ] H :=
  ContinuousLinearMap.smulRight (innerSL ℂ u) u

@[simp]
private lemma rankOneProj_apply (u x : H) : rankOneProj u x = ⟪u, x⟫_ℂ • u := rfl

private lemma rankOneProj_nonneg (u : H) : 0 ≤ rankOneProj u := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [ContinuousLinearMap.coe_coe, rankOneProj_apply, inner_smul_left, inner_smul_right]
    rw [← inner_conj_symm x u, ← inner_conj_symm u y]
    ring
  · intro x
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, rankOneProj_apply,
      inner_smul_left, RCLike.re_to_complex]
    rw [← Complex.normSq_eq_conj_mul_self]
    simp [Complex.normSq_nonneg]

private lemma rankOneProj_mul_self {u : H} (hu : ‖u‖ = 1) :
    rankOneProj u * rankOneProj u = rankOneProj u := by
  ext x
  simp [inner_self_eq_norm_sq_to_K, hu]

private lemma rankOneProj_mul_eq_zero {u₁ u₂ : H} (h : ⟪u₁, u₂⟫_ℂ = 0) :
    rankOneProj u₁ * rankOneProj u₂ = 0 := by
  ext x
  simp [h]

private lemma norm_rankOneProj {u : H} (hu : ‖u‖ = 1) : ‖rankOneProj u‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [rankOneProj_apply, norm_smul, hu, mul_one, one_mul]
    calc ‖⟪u, x⟫_ℂ‖ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
      _ = ‖x‖ := by rw [hu, one_mul]
  · calc (1 : ℝ) = ‖rankOneProj u u‖ := by
          simp [rankOneProj_apply, inner_self_eq_norm_sq_to_K, hu]
      _ ≤ ‖rankOneProj u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
      _ = ‖rankOneProj u‖ := by rw [hu, mul_one]

private lemma re_inner_le_norm_of_unit {T : H →L[ℂ] H} {u : H} (hu : ‖u‖ = 1) :
    (⟪u, T u⟫_ℂ).re ≤ ‖T‖ := calc
  (⟪u, T u⟫_ℂ).re ≤ ‖⟪u, T u⟫_ℂ‖ := Complex.re_le_norm _
  _ ≤ ‖u‖ * ‖T u‖ := norm_inner_le_norm u (T u)
  _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T u) (norm_nonneg u)
  _ = ‖T‖ := by rw [hu]; ring

private lemma spectrum_subset_ortho_proj {P₁ P₂ : H →L[ℂ] H}
    (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂) (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0)
    (c₁ c₂ : ℝ) :
    spectrum ℝ (c₁ • P₁ + c₂ • P₂) ⊆ ({0, c₁, c₂} : Set ℝ) := by
  intro r hr
  by_contra hnot
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
  obtain ⟨hr0, hr1, hr2⟩ := hnot
  have hrc1 : r - c₁ ≠ 0 := sub_ne_zero.mpr hr1
  have hrc2 : r - c₂ ≠ 0 := sub_ne_zero.mpr hr2
  set Q₀ : H →L[ℂ] H := 1 - P₁ - P₂
  have hQ1 : Q₀ * P₁ = 0 := by simp [Q₀, sub_mul, h11, h21]
  have h1Q : P₁ * Q₀ = 0 := by simp [Q₀, mul_sub, h11, h12]
  have hQ2 : Q₀ * P₂ = 0 := by simp [Q₀, sub_mul, h12, h22]
  have h2Q : P₂ * Q₀ = 0 := by simp [Q₀, mul_sub, h21, h22]
  have hQQ : Q₀ * Q₀ = Q₀ := by simp [Q₀, sub_mul, mul_sub, h11, h22, h12, h21]
  have hsum : Q₀ + P₁ + P₂ = 1 := by simp only [Q₀]; abel
  have hdecomp : algebraMap ℝ (H →L[ℂ] H) r - (c₁ • P₁ + c₂ • P₂) =
      r • Q₀ + (r - c₁) • P₁ + (r - c₂) • P₂ := by
    rw [Algebra.algebraMap_eq_smul_one, ← hsum]
    simp only [smul_add, sub_smul]
    abel
  set invOp : H →L[ℂ] H := r⁻¹ • Q₀ + (r - c₁)⁻¹ • P₁ + (r - c₂)⁻¹ • P₂
  have hmul_r : (algebraMap ℝ (H →L[ℂ] H) r - (c₁ • P₁ + c₂ • P₂)) * invOp = 1 := by
    rw [hdecomp]
    simp only [invOp, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      hQQ, hQ1, h1Q, hQ2, h2Q, h11, h22, h12, h21, smul_zero, add_zero, zero_add,
      inv_mul_cancel₀ hr0, inv_mul_cancel₀ hrc1, inv_mul_cancel₀ hrc2, one_smul, hsum]
  have hmul_l : invOp * (algebraMap ℝ (H →L[ℂ] H) r - (c₁ • P₁ + c₂ • P₂)) = 1 := by
    rw [hdecomp]
    simp only [invOp, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      hQQ, hQ1, h1Q, hQ2, h2Q, h11, h22, h12, h21, smul_zero, add_zero, zero_add,
      mul_inv_cancel₀ hr0, mul_inv_cancel₀ hrc1, mul_inv_cancel₀ hrc2, one_smul, hsum]
  exact hr (isUnit_iff_exists.mpr ⟨invOp, hmul_r, hmul_l⟩)

variable [CompleteSpace H]

private lemma cfc_quad_eq (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (α β : ℝ) :
    cfc (fun x : ℝ => α * (x * x) + β * x) A = α • (A * A) + β • A := by
  rw [cfc_add A (fun x : ℝ => α * (x * x)) (fun x : ℝ => β * x)
      (continuousOn_const.mul (continuousOn_id.mul continuousOn_id))
      (continuousOn_const.mul continuousOn_id),
    cfc_const_mul α (fun x : ℝ => x * x) A (continuousOn_id.mul continuousOn_id),
    cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) A continuousOn_id continuousOn_id,
    cfc_const_mul β (fun x : ℝ => x) A continuousOn_id,
    cfc_id' ℝ A hA]

private lemma rpow_ortho_proj {P₁ P₂ : H →L[ℂ] H} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂) (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0)
    {c₁ c₂ p : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hp : 0 < p) :
    CFC.rpow (c₁ • P₁ + c₂ • P₂) p = c₁ ^ p • P₁ + c₂ ^ p • P₂ := by
  set A := c₁ • P₁ + c₂ • P₂
  have hA : 0 ≤ A := add_nonneg (smul_nonneg hc₁ hP₁) (smul_nonneg hc₂ hP₂)
  have hspec := spectrum_subset_ortho_proj h11 h22 h12 h21 c₁ c₂
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA]
  by_cases hc12 : c₁ = c₂
  · subst hc12
    by_cases h0 : c₁ = 0
    · subst h0
      simp [A, Real.zero_rpow hp.ne']
    · have hcongr : EqOn (fun x : ℝ => x ^ p) (fun x : ℝ => c₁ ^ (p - 1) * x) (spectrum ℝ A) := by
        intro x hx
        rcases hspec hx with rfl | rfl | rfl
        · simp [Real.zero_rpow hp.ne']
        · dsimp only; rw [← Real.rpow_add_one (lt_of_le_of_ne hc₁ (Ne.symm h0)).ne']; ring_nf
        · dsimp only; rw [← Real.rpow_add_one (lt_of_le_of_ne hc₁ (Ne.symm h0)).ne']; ring_nf
      rw [cfc_congr hcongr, cfc_const_mul _ (fun x : ℝ => x) A continuousOn_id, cfc_id' ℝ A]
      simp only [A, smul_add, smul_smul]
      have hmul : c₁ ^ (p - 1) * c₁ = c₁ ^ p := by
        rw [← Real.rpow_add_one (lt_of_le_of_ne hc₁ (Ne.symm h0)).ne']; ring_nf
      rw [hmul]
  · by_cases h1 : c₁ = 0
    · subst h1
      have h2 : c₂ ≠ 0 := Ne.symm hc12
      have hcongr : EqOn (fun x : ℝ => x ^ p) (fun x : ℝ => c₂ ^ (p - 1) * x) (spectrum ℝ A) := by
        intro x hx
        rcases hspec hx with rfl | rfl | rfl
        · simp [Real.zero_rpow hp.ne']
        · simp [Real.zero_rpow hp.ne']
        · dsimp only; rw [← Real.rpow_add_one (lt_of_le_of_ne hc₂ (Ne.symm h2)).ne']; ring_nf
      rw [cfc_congr hcongr, cfc_const_mul _ (fun x : ℝ => x) A continuousOn_id, cfc_id' ℝ A]
      simp only [A, zero_smul, zero_add, Real.zero_rpow hp.ne', smul_smul]
      have hmul : c₂ ^ (p - 1) * c₂ = c₂ ^ p := by
        rw [← Real.rpow_add_one (lt_of_le_of_ne hc₂ (Ne.symm h2)).ne']; ring_nf
      rw [hmul]
    · by_cases h2 : c₂ = 0
      · subst h2
        have hcongr : EqOn (fun x : ℝ => x ^ p) (fun x : ℝ => c₁ ^ (p - 1) * x) (spectrum ℝ A) := by
          intro x hx
          rcases hspec hx with rfl | rfl | rfl
          · simp [Real.zero_rpow hp.ne']
          · dsimp only; rw [← Real.rpow_add_one (lt_of_le_of_ne hc₁ (Ne.symm h1)).ne']; ring_nf
          · simp [Real.zero_rpow hp.ne']
        rw [cfc_congr hcongr, cfc_const_mul _ (fun x : ℝ => x) A continuousOn_id, cfc_id' ℝ A]
        simp only [A, zero_smul, add_zero, Real.zero_rpow hp.ne', smul_smul]
        have hmul : c₁ ^ (p - 1) * c₁ = c₁ ^ p := by
          rw [← Real.rpow_add_one (lt_of_le_of_ne hc₁ (Ne.symm h1)).ne']; ring_nf
        rw [hmul]
      · set α := (c₁ ^ (p - 1) - c₂ ^ (p - 1)) / (c₁ - c₂)
        set β := (c₁ * c₂ ^ (p - 1) - c₂ * c₁ ^ (p - 1)) / (c₁ - c₂)
        have hdiff : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc12
        have hval1 : α * (c₁ * c₁) + β * c₁ = c₁ ^ p := by
          have hc1pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h1)
          have hpow1 : c₁ ^ (p - 1) * c₁ = c₁ ^ p := by
            rw [← Real.rpow_add_one hc1pos.ne']; ring_nf
          rw [← hpow1]
          simp only [α, β]
          field_simp [hdiff]
          ring
        have hval2 : α * (c₂ * c₂) + β * c₂ = c₂ ^ p := by
          have hc2pos : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm h2)
          have hpow2 : c₂ ^ (p - 1) * c₂ = c₂ ^ p := by
            rw [← Real.rpow_add_one hc2pos.ne']; ring_nf
          rw [← hpow2]
          simp only [α, β]
          field_simp [hdiff]
          ring
        have hcongr : EqOn (fun x : ℝ => x ^ p) (fun x : ℝ => α * (x * x) + β * x)
            (spectrum ℝ A) := by
          intro x hx
          rcases hspec hx with rfl | rfl | rfl
          · simp [Real.zero_rpow hp.ne']
          · exact hval1.symm
          · exact hval2.symm
        rw [cfc_congr hcongr, cfc_quad_eq A (IsSelfAdjoint.of_nonneg hA) α β]
        have hAA : A * A = (c₁ * c₁) • P₁ + (c₂ * c₂) • P₂ := by
          simp only [A, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
            h11, h22, h12, h21, smul_zero, add_zero, zero_add]
        rw [hAA]
        calc α • ((c₁ * c₁) • P₁ + (c₂ * c₂) • P₂) + β • (c₁ • P₁ + c₂ • P₂)
            = (α * (c₁ * c₁) + β * c₁) • P₁ + (α * (c₂ * c₂) + β * c₂) • P₂ := by
              simp only [smul_add, smul_smul, add_smul]; abel
          _ = c₁ ^ p • P₁ + c₂ ^ p • P₂ := by rw [hval1, hval2]

private lemma rpow_smul_rankOneProj {u : H} (hu : ‖u‖ = 1) {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    CFC.rpow (c • rankOneProj u) p = c ^ p • rankOneProj u := by
  have h := rpow_ortho_proj (rankOneProj_nonneg u) (le_refl (0 : H →L[ℂ] H))
    (rankOneProj_mul_self hu) (mul_zero 0) (mul_zero _) (zero_mul _) hc (le_refl 0) hp
  simpa [Real.zero_rpow hp.ne'] using h

/-- Elementary Hilbert-space upper bound for `‖X + M • rankOneProj u‖` when `X ≥ 0` and `M > ‖X‖`. -/
private lemma norm_add_smul_rankOneProj_le {X : H →L[ℂ] H} (hX : 0 ≤ X)
    {u : H} (hu : ‖u‖ = 1) {M K : ℝ} (hXK : ‖X‖ ≤ K) (hKM : K < M) :
    ‖X + M • rankOneProj u‖ ≤ M + (⟪u, X u⟫_ℂ).re + K ^ 2 / (M - K) := by
  have hK : 0 ≤ K := (norm_nonneg X).trans hXK
  have hM : 0 ≤ M := hK.trans hKM.le
  have hMK : 0 < M - K := sub_pos.mpr hKM
  have hμ : 0 ≤ (⟪u, X u⟫_ℂ).re := by
    have hpos := (ContinuousLinearMap.nonneg_iff_isPositive X).mp hX
    have h1 := hpos.inner_nonneg_right u
    exact (Complex.nonneg_iff.mp h1).1
  set R := M + (⟪u, X u⟫_ℂ).re + K ^ 2 / (M - K)
  have hR : 0 ≤ R := by positivity
  have hXM : 0 ≤ X + M • rankOneProj u := add_nonneg hX (smul_nonneg hM (rankOneProj_nonneg u))
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ hR hXM]
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  have hsym : ((algebraMap ℝ (H →L[ℂ] H) R - (X + M • rankOneProj u) : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
    rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have hRsa : IsSelfAdjoint (algebraMap ℝ (H →L[ℂ] H) R) := by
      simp [IsSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    exact hRsa.sub (IsSelfAdjoint.of_nonneg hXM)
  refine ⟨hsym, fun z => ?_⟩
  have h1z : (1 : H →L[ℂ] H) z = z := rfl
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, FunLike.coe_sub, FunLike.coe_add,
    FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Algebra.algebraMap_eq_smul_one,
    h1z, inner_sub_left, inner_add_left, RCLike.re_to_complex, Complex.sub_re, Complex.add_re]
  rw [show (⟪R • z, z⟫_ℂ).re = R * ‖z‖ ^ 2 by
    rw [inner_smul_left_eq_smul, inner_self_eq_norm_sq_to_K]
    change (R • ((‖z‖ : ℂ) ^ 2)).re = R * ‖z‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]]
  set α : ℂ := ⟪u, z⟫_ℂ
  set w : H := z - α • u
  have huw : ⟪u, w⟫_ℂ = 0 := by
    simp [w, α, inner_self_eq_norm_sq_to_K, hu]
  have hz_eq : z = α • u + w := by simp [w]
  have hpyth : ‖z‖ ^ 2 = ‖α‖ ^ 2 + ‖w‖ ^ 2 := by
    have h1 : ‖α • u + w‖ ^ 2 = ‖α • u‖ ^ 2 + ‖w‖ ^ 2 := by
      simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • u) w
        (by rw [inner_smul_left, huw, mul_zero])
    rw [← hz_eq, norm_smul, hu, mul_one] at h1
    exact h1
  have hP_term : (⟪M • rankOneProj u z, z⟫_ℂ).re = M * ‖α‖ ^ 2 := by
    rw [inner_smul_left_eq_smul, rankOneProj_apply, inner_smul_left]
    change (M • (starRingEnd ℂ α * α)).re = M * ‖α‖ ^ 2
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.real_smul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hXsym : ((X : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (IsSelfAdjoint.of_nonneg hX)
  have hX_expand : (⟪X z, z⟫_ℂ).re =
      ‖α‖ ^ 2 * (⟪u, X u⟫_ℂ).re + 2 * (starRingEnd ℂ α * ⟪X u, w⟫_ℂ).re + (⟪X w, w⟫_ℂ).re := by
    conv_lhs => rw [hz_eq]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, mul_add, Complex.add_re]
    have h1 : (α * ((starRingEnd ℂ) α * ⟪X u, u⟫_ℂ)).re = ‖α‖ ^ 2 * (⟪u, X u⟫_ℂ).re := by
      have hsym_u : ⟪X u, u⟫_ℂ = ⟪u, X u⟫_ℂ := hXsym u u
      rw [hsym_u, ← mul_assoc, mul_comm α (starRingEnd ℂ α),
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
    have hcross : ⟪X w, u⟫_ℂ = starRingEnd ℂ ⟪X u, w⟫_ℂ := by
      change ⟪(X : H →ₗ[ℂ] H) w, u⟫_ℂ = _
      rw [hXsym w u, inner_conj_symm]
      rfl
    have h2 : (α * ⟪X w, u⟫_ℂ).re = (starRingEnd ℂ α * ⟪X u, w⟫_ℂ).re := by
      rw [hcross, ← Complex.conj_re (α * starRingEnd ℂ ⟪X u, w⟫_ℂ), map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [h1, h2]
    ring
  have hcross_le : (starRingEnd ℂ α * ⟪X u, w⟫_ℂ).re ≤ K * ‖α‖ * ‖w‖ := calc
    (starRingEnd ℂ α * ⟪X u, w⟫_ℂ).re
      ≤ ‖starRingEnd ℂ α * ⟪X u, w⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖α‖ * ‖⟪X u, w⟫_ℂ‖ := by rw [norm_mul, Complex.norm_conj]
    _ ≤ ‖α‖ * (‖X u‖ * ‖w‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg α)
    _ ≤ ‖α‖ * ((‖X‖ * ‖u‖) * ‖w‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm X u
    _ ≤ ‖α‖ * ((K * 1) * ‖w‖) := by rw [hu]; gcongr
    _ = K * ‖α‖ * ‖w‖ := by ring
  have hw_le : (⟪X w, w⟫_ℂ).re ≤ K * ‖w‖ ^ 2 := calc
    (⟪X w, w⟫_ℂ).re ≤ ‖⟪X w, w⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖X w‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ (‖X‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm X w) (norm_nonneg w)
    _ ≤ (K * ‖w‖) * ‖w‖ := by gcongr
    _ = K * ‖w‖ ^ 2 := by ring
  have hsq : 0 ≤ (M - K) * (‖w‖ - K / (M - K) * ‖α‖) ^ 2 :=
    mul_nonneg hMK.le (sq_nonneg _)
  have hsq_exp : (M - K) * (‖w‖ - K / (M - K) * ‖α‖) ^ 2 =
      (M - K) * ‖w‖ ^ 2 - 2 * K * ‖α‖ * ‖w‖ + (K ^ 2 / (M - K)) * ‖α‖ ^ 2 := by
    field_simp [hMK.ne']
    ring
  rw [hsq_exp] at hsq
  have hw_nonneg : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have hR_def : R = M + (⟪u, X u⟫_ℂ).re + K ^ 2 / (M - K) := rfl
  have hterm : 0 ≤ (⟪u, X u⟫_ℂ).re * ‖w‖ ^ 2 := mul_nonneg hμ hw_nonneg
  have hterm2 : 0 ≤ (K ^ 2 / (M - K)) * ‖w‖ ^ 2 := mul_nonneg (by positivity) hw_nonneg
  rw [hP_term, hX_expand, hpyth, hR_def]
  linarith

end RankOne

/-! ### Part 4: Counterexamples for `0 < p < 1` and `p > 2` -/

section Counterexamples

private lemma exists_delta_neg {p : ℝ} (hp2 : 2 < p) :
    ∃ x y δ : ℝ, 0 < x ∧ 0 < y ∧ x + y = 2 ∧ 0 < δ ∧
      let r₁ := x + δ * y
      let r₂ := y + δ * x
      let D₁₁ := (r₁ ^ (p - 1) * x + r₂ ^ (p - 1) * y) / 2 - 1
      let Bt := (r₁ ^ (p - 1) - r₂ ^ (p - 1)) / 2 * Real.sqrt (x * y)
      let Ct := (r₁ ^ (p - 1) * y + r₂ ^ (p - 1) * x) / 2 - δ ^ (p - 1)
      0 < D₁₁ ∧ D₁₁ * Ct - Bt ^ 2 < 0 := by
  have hq : 0 < p - 2 := by linarith
  set q := p - 2
  set y : ℝ := (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (1 / q))
  have hy_pos : 0 < y := by positivity
  have hy_pow_lt : (1 / 2 : ℝ) ^ (1 / q) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hy_lt_half : y < 1 / 2 := by
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (1 / q)) < 1 / 2
    linarith
  set x : ℝ := 2 - y
  have hx_gt : 3 / 2 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hxy : x + y = 2 := by ring
  set A₀ : ℝ := (x ^ p + y ^ p) / 2 - 1
  set B₀ : ℝ := (x ^ (p - 1) - y ^ (p - 1)) / 2 * Real.sqrt (x * y)
  set C₀ : ℝ := (x ^ (p - 1) * y + y ^ (p - 1) * x) / 2
  have hA₀_pos : 0 < A₀ := by
    have hxp : (2 : ℝ) < x ^ p := calc
      (2 : ℝ) < (3 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hx_gt.le (by norm_num)
      _ ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le (by linarith) hp2.le
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy_pos p
    linarith [show A₀ = (x ^ p + y ^ p) / 2 - 1 from rfl]
  have hdet₀_neg : A₀ * C₀ - B₀ ^ 2 < 0 := by
    have hx_p : x ^ p = x ^ q * (x * x) := by
      rw [show x * x = x ^ (2 : ℝ) by norm_num [sq], ← Real.rpow_add hx_pos]; congr 1; ring
    have hy_p : y ^ p = y ^ q * (y * y) := by
      rw [show y * y = y ^ (2 : ℝ) by norm_num [sq], ← Real.rpow_add hy_pos]; congr 1; ring
    have hx_p1 : x ^ (p - 1) = x ^ q * x := by
      rw [← Real.rpow_add_one hx_pos.ne']; congr 1; ring
    have hy_p1 : y ^ (p - 1) = y ^ q * y := by
      rw [← Real.rpow_add_one hy_pos.ne']; congr 1; ring
    have hsq : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (by positivity)
    have hid : A₀ * C₀ - B₀ ^ 2 = (x * y) / 2 * (2 * (x * y) ^ q - (x ^ q + y ^ q)) := by
      rw [Real.mul_rpow hx_pos.le hy_pos.le]
      simp only [A₀, B₀, C₀]
      rw [mul_pow, hsq, hx_p, hy_p, hx_p1, hy_p1]
      have hxy2 : (x + y) ^ 2 = 4 := by rw [hxy]; norm_num
      linear_combination (x * y * x ^ q * y ^ q / 4) * hxy2
    rw [hid]
    have h2yq : 2 * y ^ q < 1 := by
      have hyq : y ^ q = (1 / 2 : ℝ) ^ q * (1 / 2 : ℝ) := by
        simp only [y]
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
          one_div_mul_cancel hq.ne', Real.rpow_one]
      have hhalfq : (1 / 2 : ℝ) ^ q < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) hq
      rw [hyq]
      linarith
    have hbracket : 2 * (x * y) ^ q - (x ^ q + y ^ q) < 0 := by
      rw [Real.mul_rpow hx_pos.le hy_pos.le]
      have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx_pos q
      have hyq_pos : 0 < y ^ q := Real.rpow_pos_of_pos hy_pos q
      nlinarith
    nlinarith [mul_pos hx_pos hy_pos]
  let r₁ : ℝ → ℝ := fun δ => x + δ * y
  let r₂ : ℝ → ℝ := fun δ => y + δ * x
  let D₁₁ : ℝ → ℝ := fun δ => ((r₁ δ) ^ (p - 1) * x + (r₂ δ) ^ (p - 1) * y) / 2 - 1
  let Bt : ℝ → ℝ := fun δ => ((r₁ δ) ^ (p - 1) - (r₂ δ) ^ (p - 1)) / 2 * Real.sqrt (x * y)
  let Ct : ℝ → ℝ := fun δ => ((r₁ δ) ^ (p - 1) * y + (r₂ δ) ^ (p - 1) * x) / 2 - δ ^ (p - 1)
  let F : ℝ → ℝ := fun δ => D₁₁ δ * Ct δ - (Bt δ) ^ 2
  have hD₁₁_0 : D₁₁ 0 = A₀ := by
    simp only [D₁₁, r₁, r₂, A₀, zero_mul, add_zero]
    rw [← Real.rpow_add_one hx_pos.ne', ← Real.rpow_add_one hy_pos.ne']
    ring_nf
  have hF_0 : F 0 = A₀ * C₀ - B₀ ^ 2 := by
    have hp1_ne : p - 1 ≠ 0 := by linarith
    simp only [F, hD₁₁_0, Bt, Ct, r₁, r₂, B₀, C₀, zero_mul, add_zero, Real.zero_rpow hp1_ne,
      sub_zero]
  have hcont_r₁ : ContinuousAt (fun δ => (r₁ δ) ^ (p - 1)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simp [r₁, hx_pos.ne']))
  have hcont_r₂ : ContinuousAt (fun δ => (r₂ δ) ^ (p - 1)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simp [r₂, hy_pos.ne']))
  have hcont_δ : ContinuousAt (fun δ : ℝ => δ ^ (p - 1)) 0 :=
    ContinuousAt.rpow_const continuousAt_id (Or.inr (by linarith))
  have hcont_D₁₁ : ContinuousAt D₁₁ 0 :=
    (((hcont_r₁.mul continuousAt_const).add (hcont_r₂.mul continuousAt_const)).div_const 2).sub
      continuousAt_const
  have hcont_Bt : ContinuousAt Bt 0 :=
    ((hcont_r₁.sub hcont_r₂).div_const 2).mul continuousAt_const
  have hcont_Ct : ContinuousAt Ct 0 :=
    (((hcont_r₁.mul continuousAt_const).add (hcont_r₂.mul continuousAt_const)).div_const 2).sub
      hcont_δ
  have hcont_F : ContinuousAt F 0 := (hcont_D₁₁.mul hcont_Ct).sub (hcont_Bt.pow 2)
  have hev1 : ∀ᶠ δ in nhds (0 : ℝ), F δ < 0 :=
    hcont_F.eventually (Iio_mem_nhds (hF_0.symm ▸ hdet₀_neg))
  have hev2 : ∀ᶠ δ in nhds (0 : ℝ), 0 < D₁₁ δ :=
    hcont_D₁₁.eventually (Ioi_mem_nhds (hD₁₁_0.symm ▸ hA₀_pos))
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  have hδball : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  obtain ⟨hFδ, hD₁₁δ⟩ := hε hδball
  exact ⟨x, y, ε / 2, hx_pos, hy_pos, hxy, by positivity, hD₁₁δ, hFδ⟩

private lemma quad_diff_real {x y δ p r₁ r₂ : ℝ}
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hδpos : 0 < δ) :
    let D₁₁ := (r₁ ^ (p - 1) * x + r₂ ^ (p - 1) * y) / 2 - 1
    let Bt := (r₁ ^ (p - 1) - r₂ ^ (p - 1)) / 2 * Real.sqrt (x * y)
    let Ct := (r₁ ^ (p - 1) * y + r₂ ^ (p - 1) * x) / 2 - δ ^ (p - 1)
    let D₁₂ := Real.sqrt δ * Bt
    (r₁ ^ (p - 1) * (-D₁₂ * Real.sqrt x + D₁₁ * Real.sqrt (δ * y)) ^ 2 +
      r₂ ^ (p - 1) * (-D₁₂ * Real.sqrt y - D₁₁ * Real.sqrt (δ * x)) ^ 2) / 2 -
      (D₁₂ ^ 2 + δ ^ p * D₁₁ ^ 2) =
    D₁₁ * δ * (D₁₁ * Ct - Bt ^ 2) := by
  intro D₁₁ Bt Ct D₁₂
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
  have hsqdx : Real.sqrt (δ * x) ^ 2 = δ * x := Real.sq_sqrt (by positivity)
  have hsqdy : Real.sqrt (δ * y) ^ 2 = δ * y := Real.sq_sqrt (by positivity)
  have hsqδ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδpos.le
  have hcr1 : Real.sqrt x * Real.sqrt (δ * y) = Real.sqrt δ * Real.sqrt (x * y) := by
    rw [← Real.sqrt_mul hx_pos.le, ← Real.sqrt_mul hδpos.le]; congr 1; ring
  have hcr2 : Real.sqrt y * Real.sqrt (δ * x) = Real.sqrt δ * Real.sqrt (x * y) := by
    rw [← Real.sqrt_mul hy_pos.le, ← Real.sqrt_mul hδpos.le]; congr 1; ring
  have hδp : δ ^ p = δ * δ ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hδpos.ne']; ring_nf
  have hq1 : (-D₁₂ * Real.sqrt x + D₁₁ * Real.sqrt (δ * y)) ^ 2 =
      D₁₂ ^ 2 * x - 2 * D₁₂ * D₁₁ * (Real.sqrt δ * Real.sqrt (x * y)) + D₁₁ ^ 2 * (δ * y) := by
    calc (-D₁₂ * Real.sqrt x + D₁₁ * Real.sqrt (δ * y)) ^ 2
        = D₁₂ ^ 2 * Real.sqrt x ^ 2 - 2 * D₁₂ * D₁₁ * (Real.sqrt x * Real.sqrt (δ * y)) +
            D₁₁ ^ 2 * Real.sqrt (δ * y) ^ 2 := by ring
      _ = _ := by rw [hsqx, hsqdy, hcr1]
  have hq2 : (-D₁₂ * Real.sqrt y - D₁₁ * Real.sqrt (δ * x)) ^ 2 =
      D₁₂ ^ 2 * y + 2 * D₁₂ * D₁₁ * (Real.sqrt δ * Real.sqrt (x * y)) + D₁₁ ^ 2 * (δ * x) := by
    calc (-D₁₂ * Real.sqrt y - D₁₁ * Real.sqrt (δ * x)) ^ 2
        = D₁₂ ^ 2 * Real.sqrt y ^ 2 + 2 * D₁₂ * D₁₁ * (Real.sqrt y * Real.sqrt (δ * x)) +
            D₁₁ ^ 2 * Real.sqrt (δ * x) ^ 2 := by ring
      _ = _ := by rw [hsqy, hsqdx, hcr2]
  rw [hq1, hq2, hδp]
  have hD11_eq : (r₁ ^ (p - 1) * x + r₂ ^ (p - 1) * y) / 2 - 1 = D₁₁ := rfl
  have hBt_eq : (r₁ ^ (p - 1) - r₂ ^ (p - 1)) / 2 * Real.sqrt (x * y) = Bt := rfl
  have hCt_eq : (r₁ ^ (p - 1) * y + r₂ ^ (p - 1) * x) / 2 - δ ^ (p - 1) = Ct := rfl
  have h1 : (r₁ ^ (p - 1) * (D₁₂ ^ 2 * x - 2 * D₁₂ * D₁₁ * (Real.sqrt δ * Real.sqrt (x * y)) +
        D₁₁ ^ 2 * (δ * y)) +
      r₂ ^ (p - 1) * (D₁₂ ^ 2 * y + 2 * D₁₂ * D₁₁ * (Real.sqrt δ * Real.sqrt (x * y)) +
        D₁₁ ^ 2 * (δ * x))) / 2 - (D₁₂ ^ 2 + δ * δ ^ (p - 1) * D₁₁ ^ 2) =
      D₁₂ ^ 2 * ((r₁ ^ (p - 1) * x + r₂ ^ (p - 1) * y) / 2 - 1) -
      2 * D₁₂ * D₁₁ * (Real.sqrt δ * ((r₁ ^ (p - 1) - r₂ ^ (p - 1)) / 2 * Real.sqrt (x * y))) +
      D₁₁ ^ 2 * δ * ((r₁ ^ (p - 1) * y + r₂ ^ (p - 1) * x) / 2 - δ ^ (p - 1)) := by ring
  rw [h1, hD11_eq, hBt_eq, hCt_eq]
  have hD12_sq : D₁₂ ^ 2 = δ * Bt ^ 2 := by
    simp only [D₁₂, mul_pow, hsqδ]
  have hD12_mul : D₁₂ * (Real.sqrt δ * Bt) = δ * Bt ^ 2 := by
    simp only [D₁₂]
    rw [show Real.sqrt δ * Bt * (Real.sqrt δ * Bt) = Real.sqrt δ ^ 2 * Bt ^ 2 by ring, hsqδ]
  calc D₁₂ ^ 2 * D₁₁ - 2 * D₁₂ * D₁₁ * (Real.sqrt δ * Bt) + D₁₁ ^ 2 * δ * Ct
      = D₁₂ ^ 2 * D₁₁ - 2 * D₁₁ * (D₁₂ * (Real.sqrt δ * Bt)) + D₁₁ ^ 2 * δ * Ct := by ring
    _ = (δ * Bt ^ 2) * D₁₁ - 2 * D₁₁ * (δ * Bt ^ 2) + D₁₁ ^ 2 * δ * Ct := by
        rw [hD12_sq, hD12_mul]
    _ = D₁₁ * δ * (D₁₁ * Ct - Bt ^ 2) := by ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma not_triangle_of_lt_one {e₁ : H} (he₁ : ‖e₁‖ = 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ (∀ A₁ B₁ A₂ B₂ : H →L[ℂ] H, 0 ≤ A₁ → 0 ≤ B₁ → 0 ≤ A₂ → 0 ≤ B₂ →
        tuplePNorm p (A₁ + A₂) (B₁ + B₂) ≤ tuplePNorm p A₁ B₁ + tuplePNorm p A₂ B₂) := by
  intro htri
  set P := rankOneProj e₁
  have hP : 0 ≤ P := rankOneProj_nonneg e₁
  have hP_rpow : CFC.rpow P p = P := by
    simpa [one_smul, Real.one_rpow] using rpow_smul_rankOneProj he₁ zero_le_one hp0
  have hspec := htri P 0 0 P hP le_rfl le_rfl hP
  have hleft : tuplePNorm p (P + 0) (0 + P) = (2 : ℝ) ^ (1 / p) := by
    unfold tuplePNorm
    rw [add_zero, zero_add, hP_rpow, ← two_smul ℝ P, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_rankOneProj he₁, mul_one]
  have hright1 : tuplePNorm p P 0 = 1 := by
    unfold tuplePNorm
    rw [hP_rpow, CFC.zero_rpow hp0.ne', add_zero, norm_rankOneProj he₁, Real.one_rpow]
  have hright2 : tuplePNorm p 0 P = 1 := by
    unfold tuplePNorm
    rw [hP_rpow, CFC.zero_rpow hp0.ne', zero_add, norm_rankOneProj he₁, Real.one_rpow]
  rw [hleft, hright1, hright2] at hspec
  have hgt : (2 : ℝ) < (2 : ℝ) ^ (1 / p) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ < (2 : ℝ) ^ (1 / p) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((one_lt_div hp0).mpr hp1)
  linarith

omit [CompleteSpace H] in
private lemma avg_rankOne_eq {e₁ e₂ : H} {x y δ : ℝ}
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hxy : x + y = 2) (hδpos : 0 < δ) :
    let r₁ := x + δ * y
    let r₂ := y + δ * x
    let w₁ : H := (Real.sqrt x / Real.sqrt r₁) • e₁ + (Real.sqrt (δ * y) / Real.sqrt r₁) • e₂
    let w₂ : H := (Real.sqrt y / Real.sqrt r₂) • e₁ + (-(Real.sqrt (δ * x) / Real.sqrt r₂)) • e₂
    (1 / 2 : ℝ) • (r₁ • rankOneProj w₁ + r₂ • rankOneProj w₂) =
      (1 : ℝ) • rankOneProj e₁ + δ • rankOneProj e₂ := by
  intro r₁ r₂ w₁ w₂
  have hr₁pos : 0 < r₁ := by positivity
  have hr₂pos : 0 < r₂ := by positivity
  set s1 : ℝ := Real.sqrt r₁
  set s2 : ℝ := Real.sqrt r₂
  ext z
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    rankOneProj_apply, w₁, w₂, inner_add_left, inner_smul_left_eq_smul, Complex.real_smul]
  set c11 : ℝ := Real.sqrt x / s1
  set c12 : ℝ := Real.sqrt (δ * y) / s1
  set c21 : ℝ := Real.sqrt y / s2
  set c22 : ℝ := -(Real.sqrt (δ * x) / s2)
  have hs1_sq : s1 * s1 = r₁ := Real.mul_self_sqrt hr₁pos.le
  have hs2_sq : s2 * s2 = r₂ := Real.mul_self_sqrt hr₂pos.le
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
  have hsqdy : Real.sqrt (δ * y) * Real.sqrt (δ * y) = δ * y :=
    Real.mul_self_sqrt (by positivity)
  have hsqdx : Real.sqrt (δ * x) * Real.sqrt (δ * x) = δ * x :=
    Real.mul_self_sqrt (by positivity)
  have hcross : Real.sqrt x * Real.sqrt (δ * y) = Real.sqrt y * Real.sqrt (δ * x) := by
    rw [← Real.sqrt_mul hx_pos.le, ← Real.sqrt_mul hy_pos.le]; congr 1; ring
  have hm11 : (1 / 2 : ℝ) * (r₁ * (c11 * c11) + r₂ * (c21 * c21)) = 1 := by
    have e1 : r₁ * (c11 * c11) = x := by
      simp only [c11]; rw [div_mul_div_comm, hsqx, hs1_sq]; field_simp [hr₁pos.ne']
    have e2 : r₂ * (c21 * c21) = y := by
      simp only [c21]; rw [div_mul_div_comm, hsqy, hs2_sq]; field_simp [hr₂pos.ne']
    rw [e1, e2, hxy]; norm_num
  have hm12 : (1 / 2 : ℝ) * (r₁ * (c12 * c11) + r₂ * (c22 * c21)) = 0 := by
    have e1 : r₁ * (c12 * c11) = Real.sqrt (δ * y) * Real.sqrt x := by
      simp only [c11, c12]; rw [div_mul_div_comm, hs1_sq]; field_simp [hr₁pos.ne']
    have e2 : r₂ * (c22 * c21) = -(Real.sqrt (δ * x) * Real.sqrt y) := by
      simp only [c21, c22]; rw [neg_mul, div_mul_div_comm, hs2_sq]; field_simp [hr₂pos.ne']
    rw [e1, e2]; linarith [hcross]
  have hm22 : (1 / 2 : ℝ) * (r₁ * (c12 * c12) + r₂ * (c22 * c22)) = δ := by
    have e1 : r₁ * (c12 * c12) = δ * y := by
      simp only [c12]; rw [div_mul_div_comm, hsqdy, hs1_sq]; field_simp [hr₁pos.ne']
    have e2 : r₂ * (c22 * c22) = δ * x := by
      simp only [c22]; rw [neg_mul_neg, div_mul_div_comm, hsqdx, hs2_sq]; field_simp [hr₂pos.ne']
    rw [e1, e2]
    calc (1 / 2 : ℝ) * (δ * y + δ * x) = (1 / 2 : ℝ) * (δ * (x + y)) := by ring
      _ = δ := by rw [hxy]; ring
  have hexp :
      (1 / 2 : ℝ) • (r₁ • (((c11 : ℂ) * ⟪e₁, z⟫_ℂ + (c12 : ℂ) * ⟪e₂, z⟫_ℂ) •
          (c11 • e₁ + c12 • e₂)) +
        r₂ • (((c21 : ℂ) * ⟪e₁, z⟫_ℂ + (c22 : ℂ) * ⟪e₂, z⟫_ℂ) •
          (c21 • e₁ + c22 • e₂))) =
      ((((1 / 2 : ℝ) * (r₁ * (c11 * c11) + r₂ * (c21 * c21)) : ℝ) : ℂ) * ⟪e₁, z⟫_ℂ +
       (((1 / 2 : ℝ) * (r₁ * (c12 * c11) + r₂ * (c22 * c21)) : ℝ) : ℂ) * ⟪e₂, z⟫_ℂ) • e₁ +
      ((((1 / 2 : ℝ) * (r₁ * (c12 * c11) + r₂ * (c22 * c21)) : ℝ) : ℂ) * ⟪e₁, z⟫_ℂ +
       (((1 / 2 : ℝ) * (r₁ * (c12 * c12) + r₂ * (c22 * c22)) : ℝ) : ℂ) * ⟪e₂, z⟫_ℂ) • e₂ := by
    simp only [smul_add, add_smul, ← Complex.coe_smul, smul_smul]
    rw [show ((((1 / 2 : ℝ) : ℂ) * ((r₁ : ℂ) * (((c11 : ℂ) * ⟪e₁, z⟫_ℂ + (c12 : ℂ) * ⟪e₂, z⟫_ℂ) * (c11 : ℂ)))) • e₁ +
          (((1 / 2 : ℝ) : ℂ) * ((r₁ : ℂ) * (((c11 : ℂ) * ⟪e₁, z⟫_ℂ + (c12 : ℂ) * ⟪e₂, z⟫_ℂ) * (c12 : ℂ)))) • e₂) +
          ((((1 / 2 : ℝ) : ℂ) * ((r₂ : ℂ) * (((c21 : ℂ) * ⟪e₁, z⟫_ℂ + (c22 : ℂ) * ⟪e₂, z⟫_ℂ) * (c21 : ℂ)))) • e₁ +
          (((1 / 2 : ℝ) : ℂ) * ((r₂ : ℂ) * (((c21 : ℂ) * ⟪e₁, z⟫_ℂ + (c22 : ℂ) * ⟪e₂, z⟫_ℂ) * (c22 : ℂ)))) • e₂) =
        ((((1 / 2 : ℝ) : ℂ) * ((r₁ : ℂ) * (((c11 : ℂ) * ⟪e₁, z⟫_ℂ + (c12 : ℂ) * ⟪e₂, z⟫_ℂ) * (c11 : ℂ))) +
          ((1 / 2 : ℝ) : ℂ) * ((r₂ : ℂ) * (((c21 : ℂ) * ⟪e₁, z⟫_ℂ + (c22 : ℂ) * ⟪e₂, z⟫_ℂ) * (c21 : ℂ)))) • e₁) +
        ((((1 / 2 : ℝ) : ℂ) * ((r₁ : ℂ) * (((c11 : ℂ) * ⟪e₁, z⟫_ℂ + (c12 : ℂ) * ⟪e₂, z⟫_ℂ) * (c12 : ℂ))) +
          ((1 / 2 : ℝ) : ℂ) * ((r₂ : ℂ) * (((c21 : ℂ) * ⟪e₁, z⟫_ℂ + (c22 : ℂ) * ⟪e₂, z⟫_ℂ) * (c22 : ℂ)))) • e₂) by
      simp only [add_smul]; abel]
    congr 1
    · rw [← add_smul]; congr 1; push_cast; ring
    · rw [← add_smul]; congr 1; push_cast; ring
  rw [hexp, hm11, hm12, hm22]
  simp [← Complex.coe_smul, smul_smul]

private lemma exists_rpow_convexity_failure {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    {p : ℝ} (hp2 : 2 < p) :
    ∃ (A₁ A₂ : H →L[ℂ] H) (u : H),
      0 ≤ A₁ ∧ 0 ≤ A₂ ∧ ‖u‖ = 1 ∧
      ((⟪u, CFC.rpow A₁ p u⟫_ℂ).re + (⟪u, CFC.rpow A₂ p u⟫_ℂ).re) / 2 <
        (⟪u, CFC.rpow (((1 / 2 : ℝ) • (A₁ + A₂))) p u⟫_ℂ).re := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, y, δ, hx_pos, hy_pos, hxy, hδpos, hD₁₁δ, hFδ⟩ := exists_delta_neg hp2
  set r₁ : ℝ := x + δ * y
  set r₂ : ℝ := y + δ * x
  have hr₁pos : 0 < r₁ := by positivity
  have hr₂pos : 0 < r₂ := by positivity
  set s1 : ℝ := Real.sqrt r₁
  set s2 : ℝ := Real.sqrt r₂
  set w₁ : H := (Real.sqrt x / s1) • e₁ + (Real.sqrt (δ * y) / s1) • e₂
  set w₂ : H := (Real.sqrt y / s2) • e₁ + (-(Real.sqrt (δ * x) / s2)) • e₂
  have hnorm_lin : ∀ a b : ℝ, ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    have horth_ab : ⟪a • e₁, b • e₂⟫_ℂ = 0 := by
      simp [inner_smul_left_eq_smul, inner_smul_right_eq_smul, horth]
    have h1 : ‖a • e₁ + b • e₂‖ ^ 2 = ‖a • e₁‖ ^ 2 + ‖b • e₂‖ ^ 2 := by
      simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • e₁) (b • e₂) horth_ab
    rw [h1, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hw₁ : ‖w₁‖ = 1 := by
    have hsq : ‖w₁‖ ^ 2 = 1 := by
      rw [hnorm_lin, div_pow, div_pow]
      have hs1 : s1 ^ 2 = r₁ := Real.sq_sqrt hr₁pos.le
      rw [hs1, Real.sq_sqrt hx_pos.le, Real.sq_sqrt (mul_nonneg hδpos.le hy_pos.le), ← add_div]
      exact div_self hr₁pos.ne'
    nlinarith [norm_nonneg w₁]
  have hw₂ : ‖w₂‖ = 1 := by
    have hsq : ‖w₂‖ ^ 2 = 1 := by
      rw [hnorm_lin, neg_sq, div_pow, div_pow]
      have hs2 : s2 ^ 2 = r₂ := Real.sq_sqrt hr₂pos.le
      rw [hs2, Real.sq_sqrt hy_pos.le, Real.sq_sqrt (mul_nonneg hδpos.le hx_pos.le), ← add_div]
      exact div_self hr₂pos.ne'
    nlinarith [norm_nonneg w₂]
  set A₁ : H →L[ℂ] H := r₁ • rankOneProj w₁
  set A₂ : H →L[ℂ] H := r₂ • rankOneProj w₂
  have hA₁ : 0 ≤ A₁ := smul_nonneg hr₁pos.le (rankOneProj_nonneg w₁)
  have hA₂ : 0 ≤ A₂ := smul_nonneg hr₂pos.le (rankOneProj_nonneg w₂)
  have hinner_e : ∀ (a b c d : ℝ),
      ⟪a • e₁ + b • e₂, c • e₁ + d • e₂⟫_ℂ = ((a * c + b * d : ℝ) : ℂ) := by
    intro a b c d
    have horth' : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
    simp only [inner_add_left, inner_add_right, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      inner_self_eq_norm_sq_to_K, he₁, he₂, horth, horth',
      smul_zero, add_zero, zero_add, Complex.real_smul]
    push_cast; ring
  have havg : (1 / 2 : ℝ) • (A₁ + A₂) = (1 : ℝ) • rankOneProj e₁ + δ • rankOneProj e₂ :=
    avg_rankOne_eq hx_pos hy_pos hxy hδpos
  have hA₁p : CFC.rpow A₁ p = r₁ ^ p • rankOneProj w₁ :=
    rpow_smul_rankOneProj hw₁ hr₁pos.le hp0
  have hA₂p : CFC.rpow A₂ p = r₂ ^ p • rankOneProj w₂ :=
    rpow_smul_rankOneProj hw₂ hr₂pos.le hp0
  have havgp : CFC.rpow ((1 / 2 : ℝ) • (A₁ + A₂)) p =
      (1 : ℝ) • rankOneProj e₁ + δ ^ p • rankOneProj e₂ := by
    rw [havg, rpow_ortho_proj (rankOneProj_nonneg e₁) (rankOneProj_nonneg e₂)
      (rankOneProj_mul_self he₁) (rankOneProj_mul_self he₂)
      (rankOneProj_mul_eq_zero horth)
      (rankOneProj_mul_eq_zero (by rw [← inner_conj_symm, horth, map_zero]))
      zero_le_one hδpos.le hp0, Real.one_rpow]
  set D₁₁ : ℝ := (r₁ ^ (p - 1) * x + r₂ ^ (p - 1) * y) / 2 - 1
  set Bt : ℝ := (r₁ ^ (p - 1) - r₂ ^ (p - 1)) / 2 * Real.sqrt (x * y)
  set Ct : ℝ := (r₁ ^ (p - 1) * y + r₂ ^ (p - 1) * x) / 2 - δ ^ (p - 1)
  set D₁₂ : ℝ := Real.sqrt δ * Bt
  set v : H := (-D₁₂) • e₁ + D₁₁ • e₂
  have hv_sq : ‖v‖ ^ 2 = D₁₂ ^ 2 + D₁₁ ^ 2 := by
    have := hnorm_lin (-D₁₂) D₁₁
    rwa [neg_sq] at this
  have hv_pos : 0 < ‖v‖ := by
    have : 0 < ‖v‖ ^ 2 := by rw [hv_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg v) (fun h => by rw [← h] at this; norm_num at this)
  set u : H := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hquad_w1 : (⟪v, (r₁ ^ p • rankOneProj w₁) v⟫_ℂ).re =
      r₁ ^ (p - 1) * (-D₁₂ * Real.sqrt x + D₁₁ * Real.sqrt (δ * y)) ^ 2 := by
    rw [FunLike.coe_smul, Pi.smul_apply, rankOneProj_apply, inner_smul_right_eq_smul,
      inner_smul_right, ← inner_conj_symm w₁ v, hinner_e]
    have hmul : r₁ ^ p / r₁ = r₁ ^ (p - 1) := by
      rw [Real.rpow_sub hr₁pos, Real.rpow_one]
    have hs1_sq : s1 ^ 2 = r₁ := Real.sq_sqrt hr₁pos.le
    simp only [Complex.real_smul, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have halg : -D₁₂ * (Real.sqrt x / s1) + D₁₁ * (Real.sqrt (δ * y) / s1) =
        (-D₁₂ * Real.sqrt x + D₁₁ * Real.sqrt (δ * y)) / s1 := by ring
    rw [halg, div_mul_div_comm, ← sq, ← sq, hs1_sq]
    rw [show r₁ ^ p * ((-D₁₂ * Real.sqrt x + D₁₁ * Real.sqrt (δ * y)) ^ 2 / r₁) =
      (r₁ ^ p / r₁) * (-D₁₂ * Real.sqrt x + D₁₁ * Real.sqrt (δ * y)) ^ 2 by ring, hmul]
  have hquad_w2 : (⟪v, (r₂ ^ p • rankOneProj w₂) v⟫_ℂ).re =
      r₂ ^ (p - 1) * (-D₁₂ * Real.sqrt y - D₁₁ * Real.sqrt (δ * x)) ^ 2 := by
    rw [FunLike.coe_smul, Pi.smul_apply, rankOneProj_apply, inner_smul_right_eq_smul,
      inner_smul_right, ← inner_conj_symm w₂ v, hinner_e]
    have hmul : r₂ ^ p / r₂ = r₂ ^ (p - 1) := by
      rw [Real.rpow_sub hr₂pos, Real.rpow_one]
    have hs2_sq : s2 ^ 2 = r₂ := Real.sq_sqrt hr₂pos.le
    simp only [Complex.real_smul, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have halg : -D₁₂ * (Real.sqrt y / s2) + D₁₁ * -(Real.sqrt (δ * x) / s2) =
        (-D₁₂ * Real.sqrt y - D₁₁ * Real.sqrt (δ * x)) / s2 := by ring
    rw [halg, div_mul_div_comm, ← sq, ← sq, hs2_sq]
    rw [show r₂ ^ p * ((-D₁₂ * Real.sqrt y - D₁₁ * Real.sqrt (δ * x)) ^ 2 / r₂) =
      (r₂ ^ p / r₂) * (-D₁₂ * Real.sqrt y - D₁₁ * Real.sqrt (δ * x)) ^ 2 by ring, hmul]
  have hquad_avg : (⟪v, ((1 : ℝ) • rankOneProj e₁ + δ ^ p • rankOneProj e₂) v⟫_ℂ).re =
      D₁₂ ^ 2 + δ ^ p * D₁₁ ^ 2 := by
    have he1v : ⟪e₁, v⟫_ℂ = ((-D₁₂ : ℝ) : ℂ) := by
      have h := hinner_e 1 0 (-D₁₂) D₁₁
      simpa [v] using h
    have he2v : ⟪e₂, v⟫_ℂ = (D₁₁ : ℂ) := by
      have h := hinner_e 0 1 (-D₁₂) D₁₁
      simpa [v] using h
    have hTv : ((1 : ℝ) • rankOneProj e₁ + δ ^ p • rankOneProj e₂) v =
        (-D₁₂) • e₁ + (δ ^ p * D₁₁) • e₂ := by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        rankOneProj_apply, he1v, he2v, one_smul, Complex.coe_smul, smul_smul]
    rw [hTv, hinner_e, Complex.ofReal_re]
    ring
  have hquad_diff :
      ((⟪v, CFC.rpow A₁ p v⟫_ℂ).re + (⟪v, CFC.rpow A₂ p v⟫_ℂ).re) / 2 -
        (⟪v, CFC.rpow ((1 / 2 : ℝ) • (A₁ + A₂)) p v⟫_ℂ).re =
      D₁₁ * δ * (D₁₁ * Ct - Bt ^ 2) := by
    rw [hA₁p, hA₂p, havgp, hquad_w1, hquad_w2, hquad_avg]
    exact quad_diff_real hx_pos hy_pos hδpos
  have hneg_v :
      ((⟪v, CFC.rpow A₁ p v⟫_ℂ).re + (⟪v, CFC.rpow A₂ p v⟫_ℂ).re) / 2 <
        (⟪v, CFC.rpow ((1 / 2 : ℝ) • (A₁ + A₂)) p v⟫_ℂ).re := by
    have : D₁₁ * δ * (D₁₁ * Ct - Bt ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos hD₁₁δ hδpos) hFδ
    linarith
  refine ⟨A₁, A₂, u, hA₁, hA₂, hu, ?_⟩
  have hscale : ∀ T : H →L[ℂ] H, (⟪u, T u⟫_ℂ).re = (‖v‖⁻¹) ^ 2 * (⟪v, T v⟫_ℂ).re := by
    intro T
    rw [show u = ‖v‖⁻¹ • v from rfl, T.map_smul_of_tower, inner_smul_left_eq_smul,
      inner_smul_right_eq_smul, smul_smul, Complex.real_smul, Complex.re_ofReal_mul, sq]
  rw [hscale, hscale, hscale]
  have hinv_pos : 0 < (‖v‖⁻¹) ^ 2 := by positivity
  nlinarith

private lemma not_triangle_of_gt_two {e₁ e₂ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0) {p : ℝ} (hp2 : 2 < p) :
    ¬ (∀ A₁ B₁ A₂ B₂ : H →L[ℂ] H, 0 ≤ A₁ → 0 ≤ B₁ → 0 ≤ A₂ → 0 ≤ B₂ →
        tuplePNorm p (A₁ + A₂) (B₁ + B₂) ≤ tuplePNorm p A₁ B₁ + tuplePNorm p A₂ B₂) := by
  intro htri
  have hp0 : 0 < p := by linarith
  obtain ⟨A₁, A₂, u, hA₁, hA₂, hu, hfail⟩ := exists_rpow_convexity_failure he₁ he₂ horth hp2
  set μ₁ := (⟪u, CFC.rpow A₁ p u⟫_ℂ).re
  set μ₂ := (⟪u, CFC.rpow A₂ p u⟫_ℂ).re
  set μₘ := (⟪u, CFC.rpow ((1 / 2 : ℝ) • (A₁ + A₂)) p u⟫_ℂ).re
  set Δ := μₘ - (μ₁ + μ₂) / 2
  have hΔ : 0 < Δ := sub_pos.mpr hfail
  set K := max ‖CFC.rpow A₁ p‖ ‖CFC.rpow A₂ p‖ + 1
  have hK1 : ‖CFC.rpow A₁ p‖ ≤ K := by
    calc ‖CFC.rpow A₁ p‖ ≤ max ‖CFC.rpow A₁ p‖ ‖CFC.rpow A₂ p‖ := le_max_left _ _
      _ ≤ K := by linarith
  have hK2 : ‖CFC.rpow A₂ p‖ ≤ K := by
    calc ‖CFC.rpow A₂ p‖ ≤ max ‖CFC.rpow A₁ p‖ ‖CFC.rpow A₂ p‖ := le_max_right _ _
      _ ≤ K := by linarith
  have hKpos : 0 < K := by
    have : 0 ≤ max ‖CFC.rpow A₁ p‖ ‖CFC.rpow A₂ p‖ := (norm_nonneg _).trans (le_max_left _ _)
    linarith
  set M : ℝ := K + 2 * K ^ 2 / Δ
  have hKM : K < M := by
    have : 0 < 2 * K ^ 2 / Δ := by positivity
    linarith
  have hMpos : 0 < M := hKpos.trans hKM
  have heps : K ^ 2 / (M - K) < Δ := by
    have hMK : M - K = 2 * K ^ 2 / Δ := by ring
    rw [hMK]
    have : K ^ 2 / (2 * K ^ 2 / Δ) = Δ / 2 := by field_simp [hKpos.ne', hΔ.ne']
    rw [this]; linarith
  set c : ℝ := M ^ (1 / p)
  have hcpos : 0 < c := Real.rpow_pos_of_pos hMpos _
  have hcp : c ^ p = M := by
    rw [← Real.rpow_mul hMpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  set B : H →L[ℂ] H := c • rankOneProj u
  have hB : 0 ≤ B := smul_nonneg hcpos.le (rankOneProj_nonneg u)
  have hBp : CFC.rpow B p = M • rankOneProj u := by
    rw [rpow_smul_rankOneProj hu hcpos.le hp0, hcp]
  have hA₁p_nn : 0 ≤ CFC.rpow A₁ p := CFC.rpow_nonneg
  have hA₂p_nn : 0 ≤ CFC.rpow A₂ p := CFC.rpow_nonneg
  have hub1 : ‖CFC.rpow A₁ p + CFC.rpow B p‖ ≤ M + μ₁ + K ^ 2 / (M - K) := by
    rw [hBp]; exact norm_add_smul_rankOneProj_le hA₁p_nn hu hK1 hKM
  have hub2 : ‖CFC.rpow A₂ p + CFC.rpow B p‖ ≤ M + μ₂ + K ^ 2 / (M - K) := by
    rw [hBp]; exact norm_add_smul_rankOneProj_le hA₂p_nn hu hK2 hKM
  have hlb : M + μₘ ≤ ‖CFC.rpow ((1 / 2 : ℝ) • (A₁ + A₂)) p + CFC.rpow B p‖ := by
    have h1 := re_inner_le_norm_of_unit (T := CFC.rpow ((1 / 2 : ℝ) • (A₁ + A₂)) p + CFC.rpow B p) hu
    have hPu : (⟪u, rankOneProj u u⟫_ℂ).re = 1 := by
      simp [rankOneProj_apply, inner_self_eq_norm_sq_to_K, hu]
    have hval : (⟪u, (CFC.rpow ((1 / 2 : ℝ) • (A₁ + A₂)) p + CFC.rpow B p) u⟫_ℂ).re = M + μₘ := by
      rw [hBp]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        inner_add_right, inner_smul_right_eq_smul, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul, hPu, mul_one, μₘ]
      ring
    linarith
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => t ^ (1 / p)) :=
    Real.concaveOn_rpow (by positivity) (by rw [div_le_one hp0]; linarith)
  have hmid :
      (1 / 2 : ℝ) * tuplePNorm p A₁ B + (1 / 2 : ℝ) * tuplePNorm p A₂ B ≤
        ((‖CFC.rpow A₁ p + CFC.rpow B p‖ + ‖CFC.rpow A₂ p + CFC.rpow B p‖) / 2) ^ (1 / p) := by
    have h := hconc.2 (norm_nonneg (CFC.rpow A₁ p + CFC.rpow B p))
      (norm_nonneg (CFC.rpow A₂ p + CFC.rpow B p))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    unfold tuplePNorm
    rwa [show (1 / 2 : ℝ) * ‖CFC.rpow A₁ p + CFC.rpow B p‖ +
        (1 / 2 : ℝ) * ‖CFC.rpow A₂ p + CFC.rpow B p‖ =
        (‖CFC.rpow A₁ p + CFC.rpow B p‖ + ‖CFC.rpow A₂ p + CFC.rpow B p‖) / 2 by ring] at h
  have hstrict :
      (‖CFC.rpow A₁ p + CFC.rpow B p‖ + ‖CFC.rpow A₂ p + CFC.rpow B p‖) / 2 <
        ‖CFC.rpow ((1 / 2 : ℝ) • (A₁ + A₂)) p + CFC.rpow B p‖ := by
    linarith [show Δ = μₘ - (μ₁ + μ₂) / 2 from rfl]
  have hstrict_rpow :
      ((‖CFC.rpow A₁ p + CFC.rpow B p‖ + ‖CFC.rpow A₂ p + CFC.rpow B p‖) / 2) ^ (1 / p) <
        tuplePNorm p ((1 / 2 : ℝ) • (A₁ + A₂)) B := by
    unfold tuplePNorm
    exact Real.rpow_lt_rpow (by positivity) hstrict (by positivity)
  have havg_norm : tuplePNorm p (A₁ + A₂) (B + B) =
      2 * tuplePNorm p ((1 / 2 : ℝ) • (A₁ + A₂)) B := by
    have h1 : A₁ + A₂ = (2 : ℝ) • ((1 / 2 : ℝ) • (A₁ + A₂)) := by
      rw [smul_smul]; norm_num
    have h2 : B + B = (2 : ℝ) • B := (two_smul ℝ B).symm
    conv_lhs => rw [h1, h2]
    exact tuplePNorm_smul (by norm_num) hp0 (smul_nonneg (by norm_num) (add_nonneg hA₁ hA₂)) hB
  have htri_spec := htri A₁ B A₂ B hA₁ hB hA₂ hB
  rw [havg_norm] at htri_spec
  linarith

end Counterexamples

/-! ### Part 5: Main theorem -/

theorem solution_main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      2 ≤ Module.rank ℂ H →
      ∀ p : ℝ, 0 < p →
        ((∀ A₁ B₁ A₂ B₂ : H →L[ℂ] H,
            0 ≤ A₁ → 0 ≤ B₁ → 0 ≤ A₂ → 0 ≤ B₂ →
            tuplePNorm p (A₁ + A₂) (B₁ + B₂) ≤ tuplePNorm p A₁ B₁ + tuplePNorm p A₂ B₂) ↔
          1 ≤ p ∧ p ≤ 2) := by
  intro H _ _ _ hrank p hp
  constructor
  · intro htri
    obtain ⟨e₁, e₂, he₁, he₂, horth⟩ := exists_two_orthonormal hrank
    constructor
    · by_contra hlt
      exact not_triangle_of_lt_one he₁ hp (not_le.mp hlt) htri
    · by_contra hgt
      exact not_triangle_of_gt_two he₁ he₂ horth (not_le.mp hgt) htri
  · rintro ⟨hp1, hp2⟩ A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂
    exact tuplePNorm_triangle hp1 hp2 hA₁ hB₁ hA₂ hB₂

end MO366970Proof

theorem OMA.solution : type_of% @OMA.S_mo_366970.main := MO366970Proof.solution_main
