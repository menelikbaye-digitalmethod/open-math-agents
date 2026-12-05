import OMAStatements.S_mo_359887
import Mathlib

open OMA.S_mo_359887

noncomputable section

private def proj0 (n : ℕ) : (Fin (n + 2) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 2))

private lemma basisVec_apply {n : ℕ} (i j : Fin (n + 2)) :
    basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

private lemma sum_basisVec_mul {n : ℕ} (i j : Fin (n + 2)) :
    (∑ m : Fin (n + 2), basisVec i m * basisVec j m) = if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h; simp [basisVec]
    · simp [basisVec, h]
  · intro m _ hm
    simp [basisVec, Pi.single_apply, hm]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma metric_basisVec {n : ℕ} (κ : ℝ) (p : Fin (n + 2) → ℝ) (i j : Fin (n + 2)) :
    metric κ p (basisVec i) (basisVec j) = (if i = j then 1 else 0) / ((-κ) * (p 0) ^ 2) := by
  simp [metric, sum_basisVec_mul]

private lemma isOpen_upperHalfSpace (n : ℕ) : IsOpen (upperHalfSpace n) :=
  isOpen_lt continuous_const (continuous_apply 0)

private lemma hasFDerivAt_busemann {n : ℕ} (α β : ℝ) {p : Fin (n + 2) → ℝ}
    (hp : p ∈ upperHalfSpace n) :
    HasFDerivAt (fun q : Fin (n + 2) → ℝ => α * Real.log (q 0) + β)
      ((α * (p 0)⁻¹) • proj0 n) p := by
  have hp0 : p 0 ≠ 0 := ne_of_gt hp
  have hlog : HasFDerivAt (fun q : Fin (n + 2) → ℝ => Real.log (q 0))
      ((p 0)⁻¹ • proj0 n) p :=
    (proj0 n).hasFDerivAt.log hp0
  have hmul : HasFDerivAt (fun q : Fin (n + 2) → ℝ => α * Real.log (q 0))
      (α • ((p 0)⁻¹ • proj0 n)) p :=
    hlog.const_mul α
  have hadd := hmul.add_const β
  simpa [smul_smul] using hadd

private lemma fderiv_busemann_eq {n : ℕ} (α β : ℝ) {p : Fin (n + 2) → ℝ}
    (hp : p ∈ upperHalfSpace n) :
    fderiv ℝ (fun q : Fin (n + 2) → ℝ => α * Real.log (q 0) + β) p =
      (α * (p 0)⁻¹) • proj0 n :=
  (hasFDerivAt_busemann α β hp).fderiv

private lemma fderiv_fderiv_busemann_basis1 {n : ℕ} (α β : ℝ) :
    fderiv ℝ (fderiv ℝ (fun q : Fin (n + 2) → ℝ => α * Real.log (q 0) + β))
      (basisVec 0) (basisVec 1) (basisVec 1) = 0 := by
  let p0 : Fin (n + 2) → ℝ := basisVec 0
  have hp0 : p0 ∈ upperHalfSpace n := by
    simp [p0, upperHalfSpace, basisVec]
  have hmem : upperHalfSpace n ∈ nhds p0 :=
    (isOpen_upperHalfSpace n).mem_nhds hp0
  have hev : fderiv ℝ (fun q : Fin (n + 2) → ℝ => α * Real.log (q 0) + β) =ᶠ[nhds p0]
      (fun q : Fin (n + 2) → ℝ => (α * (q 0)⁻¹) • proj0 n) :=
    Filter.eventually_of_mem hmem (fun q hq => fderiv_busemann_eq α β hq)
  rw [hev.fderiv_eq]
  have hinv : HasFDerivAt (fun q : Fin (n + 2) → ℝ => (q 0)⁻¹)
      ((-(p0 0 ^ 2)⁻¹) • proj0 n) p0 := by
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(p0 0 ^ 2)⁻¹) (p0 0) :=
      hasDerivAt_inv (ne_of_gt hp0)
    exact h1.comp_hasFDerivAt p0 (proj0 n).hasFDerivAt
  have hcoeff : HasFDerivAt (fun q : Fin (n + 2) → ℝ => α * (q 0)⁻¹)
      (α • ((-(p0 0 ^ 2)⁻¹) • proj0 n)) p0 :=
    hinv.const_mul α
  have hg := hcoeff.smul_const (proj0 n)
  rw [hg.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, proj0, basisVec]

private lemma christoffel_011_at_basis0 {n : ℕ} {κ : ℝ} (hκ : κ < 0) :
    christoffel κ (basisVec (n := n) 0) 0 1 1 = 1 := by
  let p0 : Fin (n + 2) → ℝ := basisVec 0
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hκ0 : -κ ≠ 0 := ne_of_gt (neg_pos.mpr hκ)
  have hfun10 : (fun q : Fin (n + 2) → ℝ => metric κ q (basisVec 1) (basisVec 0)) =
      fun _ => (0 : ℝ) := by
    funext q
    simp [metric_basisVec, h10]
  have hfun11 : (fun q : Fin (n + 2) → ℝ => metric κ q (basisVec 1) (basisVec 1)) =
      fun q => (-κ)⁻¹ * ((q 0) ^ 2)⁻¹ := by
    funext q
    simp [metric_basisVec, div_eq_mul_inv]
    ring
  have hp00 : p0 0 = 1 := by simp [p0, basisVec]
  have hderiv11 : HasFDerivAt (fun q : Fin (n + 2) → ℝ => (-κ)⁻¹ * ((q 0) ^ 2)⁻¹)
      ((-κ)⁻¹ • ((-2 : ℝ) • proj0 n)) p0 := by
    have hsq : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-2 : ℝ) (p0 0) := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p0 0) (p0 0) := by
        simpa using (hasDerivAt_pow 2 (p0 0))
      have h2 := h1.inv (by simp [hp00])
      have heq : -(2 * p0 0) / (p0 0 ^ 2) ^ 2 = (-2 : ℝ) := by
        rw [hp00]
        norm_num
      rw [← heq]
      exact h2
    have hcomp := hsq.comp_hasFDerivAt p0 (proj0 n).hasFDerivAt
    exact hcomp.const_mul (-κ)⁻¹
  unfold christoffel
  rw [hfun10, hfun11, hderiv11.fderiv]
  simp [proj0, basisVec]
  field_simp [hκ0, ne_of_lt hκ]

theorem OMA.solution : type_of% @OMA.S_mo_359887.main := by
  intro n κ hκ ⟨lam, hlam⟩
  have hnegκ : 0 < -κ := neg_pos.mpr hκ
  set a : ℝ := Real.sqrt (-κ)
  have ha : 0 < a := Real.sqrt_pos.mpr hnegκ
  have ha0 : a ≠ 0 := ne_of_gt ha
  have ha2 : a ^ 2 = -κ := Real.sq_sqrt (le_of_lt hnegκ)
  set c : ℝ := max 1 (lam 1 / a + 1)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_gt : lam 1 / a < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hca_gt : lam 1 < c * a := by
    have := (div_lt_iff₀ ha).mp hc_gt
    linarith
  let u : ℝ → (Fin (n + 2) → ℝ) → ℝ :=
    fun s p => (-(c / a)) * Real.log (p 0) + (-(c ^ 2) * s)
  have hu_smooth : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin (n + 2) → ℝ) => u q.1 q.2)
      (Set.univ ×ˢ upperHalfSpace n) := by
    have hcoord : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin (n + 2) → ℝ) => q.2 0)
        (Set.univ ×ˢ upperHalfSpace n) :=
      ((proj0 n).comp (ContinuousLinearMap.snd ℝ ℝ (Fin (n + 2) → ℝ))).contDiff.contDiffOn
    have hlog : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin (n + 2) → ℝ) => Real.log (q.2 0))
        (Set.univ ×ˢ upperHalfSpace n) :=
      hcoord.log (fun q hq => ne_of_gt hq.2)
    have hterm1 : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin (n + 2) → ℝ) => (-(c / a)) * Real.log (q.2 0))
        (Set.univ ×ˢ upperHalfSpace n) :=
      contDiffOn_const.mul hlog
    have hfst : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin (n + 2) → ℝ) => q.1)
        (Set.univ ×ˢ upperHalfSpace n) :=
      (ContinuousLinearMap.fst ℝ ℝ (Fin (n + 2) → ℝ)).contDiff.contDiffOn
    have hterm2 : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin (n + 2) → ℝ) => -(c ^ 2) * q.1)
        (Set.univ ×ˢ upperHalfSpace n) :=
      contDiffOn_const.mul hfst
    exact hterm1.add hterm2
  have hgrad : ∀ t : ℝ, ∀ p ∈ upperHalfSpace n, gradNormSq κ (u t) p = c ^ 2 := by
    intro t p hp
    have hp0 : p 0 ≠ 0 := ne_of_gt hp
    have hfd : fderiv ℝ (u t) p = (-(c / a) * (p 0)⁻¹) • proj0 n :=
      fderiv_busemann_eq (-(c / a)) (-(c ^ 2) * t) hp
    unfold gradNormSq
    rw [hfd, Finset.sum_eq_single (0 : Fin (n + 2))]
    · simp only [FunLike.coe_smul, Pi.smul_apply, proj0, ContinuousLinearMap.proj_apply,
        smul_eq_mul, basisVec, Pi.single_eq_same, mul_one]
      rw [← ha2]
      field_simp [ha0, hp0]
    · intro i _ hi
      simp [proj0, basisVec, Pi.single_eq_of_ne (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hu_hj : ∀ t : ℝ, ∀ p ∈ upperHalfSpace n,
      deriv (fun s => u s p) t + gradNormSq κ (u t) p = 0 := by
    intro t p hp
    have hdt : HasDerivAt (fun s => u s p) (-(c ^ 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(c ^ 2) * s) (-(c ^ 2) * 1) t :=
        (hasDerivAt_id t).const_mul (-(c ^ 2))
      simpa [u] using h1.const_add (-(c / a) * Real.log (p 0))
    rw [hdt.deriv, hgrad t p hp]
    ring
  have hu_lip : ∃ L : ℝ, ∀ t : ℝ, ∀ p ∈ upperHalfSpace n, gradNormSq κ (u t) p ≤ L ^ 2 := by
    refine ⟨c, fun t p hp => ?_⟩
    rw [hgrad t p hp]
  have hp0_mem : basisVec (n := n) 0 ∈ upperHalfSpace n := by
    simp [upperHalfSpace, basisVec]
  have hbound := hlam u hu_smooth hu_hj hu_lip 1 zero_lt_one (basisVec 0) hp0_mem (basisVec 1)
  have hhess : riemHessian κ (u 1) (basisVec 0) (basisVec 1) = c / a := by
    unfold riemHessian
    have h1 : fderiv ℝ (fderiv ℝ (u 1)) (basisVec 0) (basisVec 1) (basisVec 1) = 0 :=
      fderiv_fderiv_busemann_basis1 (-(c / a)) (-(c ^ 2) * 1)
    rw [h1]
    have hfd0 : fderiv ℝ (u 1) (basisVec 0) = (-(c / a) * (basisVec (n := n) 0 0)⁻¹) • proj0 n :=
      fderiv_busemann_eq (-(c / a)) (-(c ^ 2) * 1) hp0_mem
    have hsum_k :
        (∑ k : Fin (n + 2),
          (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
            christoffel κ (basisVec 0) k i j * basisVec 1 i * basisVec 1 j) *
            fderiv ℝ (u 1) (basisVec 0) (basisVec k)) =
          christoffel κ (basisVec (n := n) 0) 0 1 1 * (-(c / a)) := by
      rw [Finset.sum_eq_single (0 : Fin (n + 2))]
      · rw [Finset.sum_eq_single (1 : Fin (n + 2))]
        · rw [Finset.sum_eq_single (1 : Fin (n + 2))]
          · rw [hfd0]
            simp [proj0, basisVec]
          · intro j _ hj; simp [basisVec, Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ 1) h
        · intro i _ hi
          apply Finset.sum_eq_zero
          intro j _
          simp [basisVec, Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ 1) h
      · intro k _ hk
        rw [hfd0]
        simp [proj0, basisVec, Pi.single_eq_of_ne (Ne.symm hk)]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hsum_k, christoffel_011_at_basis0 hκ]
    ring
  have hmet : metric κ (basisVec (n := n) 0) (basisVec 1) (basisVec 1) = 1 / (a ^ 2) := by
    rw [metric_basisVec]
    simp [basisVec, ha2]
  rw [hhess, hmet] at hbound
  have hmul : (c / a) * a ^ 2 ≤ (lam 1 * (1 / a ^ 2)) * a ^ 2 :=
    mul_le_mul_of_nonneg_right hbound (sq_nonneg a)
  have hlhs : (c / a) * a ^ 2 = c * a := by field_simp [ha0]
  have hrhs : (lam 1 * (1 / a ^ 2)) * a ^ 2 = lam 1 := by field_simp [ha0]
  linarith

end
