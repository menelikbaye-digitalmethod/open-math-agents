import OMAStatements.S_mo_168765

/-!
# Classification of antiholomorphic involutions of `ℂℙⁿ` (MO 168765)

Given `A ∈ GL_m(ℂ)` with `conj(A) * A = λ • I` (`λ ≠ 0`), we show:
1. `λ` is real and nonzero, so rescaling `A` by `|λ|^{-1/2}` reduces to `conj(B) * B = ± I`.
2. When `m = 2k + 1` is odd, taking determinants excludes `-I`, leaving only `conj(B) * B = I`.
3. If `conj(B) * B = I`, the fixed-point real subspace `V₊ = {v | conj(B v) = v}` has real
   dimension `m` and any real basis of `V₊` is a complex basis of `ℂᵐ` conjugating `B` to `I`.
4. If `conj(B) * B = -I` and `m = 2(k + 1)`, using a `T`-invariant positive-definite Hermitian
   form `H(u, v) = ⟨u, v⟩ + conj ⟨T u, T v⟩`, induction on `k` yields a complex basis of pairs
   `(vᵢ, -T vᵢ)` conjugating `B` to `stdSympMat (k + 1)`.
5. Finally, `I` and `stdSympMat (k + 1)` are never `PGL`-conjugate because `1 + |c|² > 0`.
-/

namespace OMA.P_mo_168765

open OMA.S_mo_168765

section Helpers

private lemma conjMat_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    conjMat (A * B) = conjMat A * conjMat B := by
  ext i j
  simp only [conjMat, Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma conjMat_one {m : ℕ} :
    conjMat (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]

private lemma conjMat_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    conjMat (-A) = -conjMat A := by
  ext i j
  simp [conjMat]

private lemma conjMat_conjMat {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    conjMat (conjMat A) = A := by
  ext i j
  simp [conjMat]

private lemma conjMat_smul {m : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    conjMat (c • A) = star c • conjMat A := by
  ext i j
  simp [conjMat]

private lemma conjMat_det {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    (conjMat A).det = star A.det := by
  have h : conjMat A = (starRingEnd ℂ).mapMatrix A := by
    ext i j; rfl
  rw [h, ← RingHom.map_det]
  rfl

private lemma conjMat_inv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : IsUnit A.det) :
    conjMat A⁻¹ = (conjMat A)⁻¹ := by
  have h1 : conjMat A⁻¹ * conjMat A = 1 := by
    rw [← conjMat_mul, Matrix.nonsing_inv_mul A hA, conjMat_one]
  have hcA : IsUnit (conjMat A).det := by
    rw [conjMat_det]
    exact hA.map (starRingEnd ℂ)
  calc conjMat A⁻¹ = (conjMat A⁻¹ * conjMat A) * (conjMat A)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hcA, Matrix.mul_one]
    _ = (conjMat A)⁻¹ := by rw [h1, Matrix.one_mul]

private lemma star_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    star (A.mulVec v) = (conjMat A).mulVec (star v) := by
  funext i
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, conjMat, Matrix.map_apply, star_sum, star_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma isUnit_det_of_mulVecLin_injective {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ)
    (hQ : Function.Injective Q.mulVecLin) : IsUnit Q.det := by
  have hsurj : Function.Surjective Q.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hQ
  let e := LinearEquiv.ofBijective Q.mulVecLin ⟨hQ, hsurj⟩
  let R : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hQR : Q * R = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have h1 : Q.mulVec (R.mulVec v) = v := by
      have hRv : R.mulVec v = e.symm v := by
        change (Matrix.toLin' R) v = e.symm v
        simp [R]
      rw [hRv]
      exact e.apply_symm_apply v
    change (Q * R).mulVec v = (1 : Matrix (Fin m) (Fin m) ℂ).mulVec v
    rw [← Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hdet : Q.det * R.det = 1 := by rw [← Matrix.det_mul, hQR, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

private lemma stdSympMat_conj {m : ℕ} :
    conjMat (stdSympMat m) = stdSympMat m := by
  ext i j
  simp only [conjMat, stdSympMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma stdSympMat_sq {m : ℕ} :
    stdSympMat m * stdSympMat m = -1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, stdSympMat, Matrix.of_apply]
  by_cases hi : i.val % 2 = 0
  · have hi1 : i.val + 1 < 2 * m := by omega
    let k0 : Fin (2 * m) := ⟨i.val + 1, hi1⟩
    rw [Finset.sum_eq_single k0]
    · have hk0_mod : k0.val % 2 = 1 := by simp [k0]; omega
      have hcond1 : i.val % 2 = 0 ∧ k0.val = i.val + 1 := ⟨hi, rfl⟩
      rw [if_pos hcond1, one_mul]
      by_cases hij : i = j
      · subst hij
        have hcond2 : ¬ (k0.val % 2 = 0 ∧ i.val = k0.val + 1) := by omega
        have hcond3 : k0.val % 2 = 1 ∧ k0.val = i.val + 1 := ⟨hk0_mod, rfl⟩
        rw [if_neg hcond2, if_pos hcond3, if_pos rfl]
      · have hne : k0.val ≠ j.val + 1 := fun h => hij (Fin.ext (by simp [k0] at h; omega))
        have hcond2 : ¬ (k0.val % 2 = 0 ∧ j.val = k0.val + 1) := by omega
        have hcond3 : ¬ (k0.val % 2 = 1 ∧ k0.val = j.val + 1) := fun h => hne h.2
        rw [if_neg hcond2, if_neg hcond3, if_neg hij, neg_zero]
    · intro k _ hk
      have hne : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
      have hc1 : ¬ (i.val % 2 = 0 ∧ k.val = i.val + 1) := fun h => hne h.2
      have hc2 : ¬ (i.val % 2 = 1 ∧ i.val = k.val + 1) := by omega
      rw [if_neg hc1, if_neg hc2, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · have hi_odd : i.val % 2 = 1 := by omega
    have hi_pos : 0 < i.val := by omega
    let k0 : Fin (2 * m) := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · have hk0_mod : k0.val % 2 = 0 := by simp [k0]; omega
      have hcond1 : ¬ (i.val % 2 = 0 ∧ k0.val = i.val + 1) := by omega
      have hcond2 : i.val % 2 = 1 ∧ i.val = k0.val + 1 := ⟨hi_odd, by simp [k0]; omega⟩
      rw [if_neg hcond1, if_pos hcond2]
      by_cases hij : i = j
      · subst hij
        have hcond3 : k0.val % 2 = 0 ∧ i.val = k0.val + 1 := ⟨hk0_mod, by simp [k0]; omega⟩
        rw [if_pos hcond3, if_pos rfl, mul_one]
      · have hne : j.val ≠ k0.val + 1 := fun h => hij (Fin.ext (by simp [k0] at h; omega))
        have hcond3 : ¬ (k0.val % 2 = 0 ∧ j.val = k0.val + 1) := fun h => hne h.2
        have hcond4 : ¬ (k0.val % 2 = 1 ∧ k0.val = j.val + 1) := by omega
        rw [if_neg hcond3, if_neg hcond4, if_neg hij, mul_zero, neg_zero]
    · intro k _ hk
      have hne : i.val ≠ k.val + 1 := fun h => hk (Fin.ext (by simp [k0]; omega))
      have hc1 : ¬ (i.val % 2 = 0 ∧ k.val = i.val + 1) := by omega
      have hc2 : ¬ (i.val % 2 = 1 ∧ i.val = k.val + 1) := fun h => hne h.2
      rw [if_neg hc1, if_neg hc2, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k0) h

/-- If `conj(A) * A = lam • 1` with `A` invertible and `m > 0`, then `lam` is real. -/
private lemma lam_real_of_sq {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : IsUnit A.det) (lam : ℂ) (hsq : conjMat A * A = lam • 1) :
    star lam = lam := by
  have h1 : A * conjMat A = star lam • 1 := by
    have := congr_arg conjMat hsq
    rwa [conjMat_mul, conjMat_conjMat, conjMat_smul, conjMat_one] at this
  have h2 : (lam - star lam) • A = 0 := by
    have hL : A * (conjMat A * A) = lam • A := by rw [hsq, Matrix.mul_smul, Matrix.mul_one]
    have hR : (A * conjMat A) * A = star lam • A := by rw [h1, Matrix.smul_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc] at hR
    rw [sub_smul, ← hL, ← hR, sub_self]
  have h3 : (lam - star lam) • (1 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
    have := congr_arg (· * A⁻¹) h2
    simpa [Matrix.smul_mul, Matrix.mul_nonsing_inv A hA] using this
  have h4 := congr_fun (congr_fun h3 ⟨0, hm⟩) ⟨0, hm⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h4
  exact (sub_eq_zero.mp h4).symm

/-- Rescaling `A` by a positive real scalar preserves `ProjConjEquiv`. -/
private lemma projConjEquiv_of_smul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    {r : ℂ} (hr : r ≠ 0) (h : ProjConjEquiv (r • A) B) : ProjConjEquiv A B := by
  rcases h with ⟨P, c, hP, hc, heq⟩
  refine ⟨P, c / r, hP, div_ne_zero hc hr, ?_⟩
  rw [Matrix.mul_smul] at heq
  calc conjMat P * A = r⁻¹ • (r • (conjMat P * A)) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    _ = r⁻¹ • (c • (B * P)) := by rw [heq]
    _ = (c / r) • (B * P) := by rw [smul_smul, div_eq_inv_mul]

/-- Any invertible `A` with `conj(A) * A = lam • 1` rescales to `B = r • A` with
`conj(B) * B = 1` or `conj(B) * B = -1`. -/
private lemma exists_rescaled_involution {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℂ) (hA : IsUnit A.det)
    (lam : ℂ) (hlam : lam ≠ 0) (hsq : conjMat A * A = lam • 1) :
    ∃ (r : ℂ), r ≠ 0 ∧
      (conjMat (r • A) * (r • A) = 1 ∨ conjMat (r • A) * (r • A) = -1) := by
  have hreal : star lam = lam := lam_real_of_sq hm A hA lam hsq
  have him : lam.im = 0 := by
    have := congr_arg Complex.im hreal
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hlam_eq : lam = (lam.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hre_ne : lam.re ≠ 0 := by
    intro h0; apply hlam; rw [hlam_eq, h0, Complex.ofReal_zero]
  let s : ℝ := (Real.sqrt |lam.re|)⁻¹
  have hs_pos : 0 < Real.sqrt |lam.re| := Real.sqrt_pos.mpr (abs_pos.mpr hre_ne)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt hs_pos))
  refine ⟨(s : ℂ), hs_ne, ?_⟩
  have hmul : conjMat ((s : ℂ) • A) * ((s : ℂ) • A) = ((s ^ 2 * lam.re : ℝ) : ℂ) • 1 := by
    rw [conjMat_smul, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul]
    congr 1
    rw [hlam_eq]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_re]
    ring
  rw [hmul]
  have hsq_s : s ^ 2 = |lam.re|⁻¹ := by
    simp only [s, inv_pow, Real.sq_sqrt (abs_nonneg lam.re)]
  rcases lt_or_gt_of_ne hre_ne with hneg | hpos
  · right
    have hval : s ^ 2 * lam.re = -1 := by
      rw [hsq_s, abs_of_neg hneg]
      have : -lam.re ≠ 0 := by linarith
      field_simp [this]
    rw [hval, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  · left
    have hval : s ^ 2 * lam.re = 1 := by
      rw [hsq_s, abs_of_pos hpos, inv_mul_cancel₀ (ne_of_gt hpos)]
    rw [hval, Complex.ofReal_one, one_smul]

private lemma star_mul_self_re (c : ℂ) : (star c * c).re = c.re ^ 2 + c.im ^ 2 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- For odd dimension `2k + 1`, `conj(B) * B = -1` is impossible. -/
private lemma not_sq_neg_one_odd (k : ℕ) (B : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ) :
    conjMat B * B ≠ -1 := by
  intro h
  have hdet := congr_arg Matrix.det h
  rw [Matrix.det_mul, conjMat_det, Matrix.det_neg, Matrix.det_one, Fintype.card_fin] at hdet
  have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by simp [pow_succ]
  rw [hpow, mul_one] at hdet
  have hre := congr_arg Complex.re hdet
  rw [star_mul_self_re] at hre
  simp only [Complex.neg_re, Complex.one_re] at hre
  nlinarith [sq_nonneg B.det.re, sq_nonneg B.det.im]

end Helpers

section RealStructure

/-- If `conj(B) * B = 1`, then `B` is `PGL`-conjugate to `1`. -/
private lemma projConjEquiv_one_of_sq_one {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (hsq : conjMat B * B = 1) : ProjConjEquiv B 1 := by
  let T : (Fin m → ℂ) → (Fin m → ℂ) := fun v => star (B.mulVec v)
  have hT_add : ∀ u v, T (u + v) = T u + T v := fun u v => by
    simp only [T, Matrix.mulVec_add, star_add]
  have hT_smul : ∀ (c : ℂ) v, T (c • v) = star c • T v := fun c v => by
    simp only [T, Matrix.mulVec_smul, star_smul]
  have hT_sq : ∀ v, T (T v) = v := fun v => by
    dsimp only [T]
    rw [star_mulVec, star_star, Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
  -- Real subspace of T-fixed vectors
  let Vp : Submodule ℝ (Fin m → ℂ) :=
    { carrier := { v | T v = v }
      add_mem' := fun {u v} hu hv => by rw [Set.mem_setOf_eq, hT_add, hu, hv]
      zero_mem' := by simp [T]
      smul_mem' := fun r {v} hv => by
        change T ((r : ℂ) • v) = (r : ℂ) • v
        rw [hT_smul, Complex.star_def, Complex.conj_ofReal, hv] }
  -- Equivalence Vp × Vp ≃ₗ[ℝ] (Fin m → ℂ) via (u, w) ↦ u + I • w
  let toFun : (Vp × Vp) → (Fin m → ℂ) := fun p => p.1.1 + Complex.I • p.2.1
  let invFun : (Fin m → ℂ) → (Vp × Vp) := fun v =>
    (⟨((1 / 2 : ℂ) • (v + T v)), by
        change T ((1 / 2 : ℂ) • (v + T v)) = (1 / 2 : ℂ) • (v + T v)
        rw [hT_smul, hT_add, hT_sq, add_comm]
        congr 1; simp⟩,
     ⟨((-Complex.I / 2 : ℂ) • (v - T v)), by
        change T ((-Complex.I / 2 : ℂ) • (v - T v)) = (-Complex.I / 2 : ℂ) • (v - T v)
        have hsub : v - T v = v + (-1 : ℂ) • T v := by simp [sub_eq_add_neg]
        rw [hT_smul, hsub, hT_add, hT_smul, hT_sq]
        funext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        have hst : star (-Complex.I / 2) = Complex.I / 2 := by
          simp [Complex.star_def]
        have hst1 : star (-1 : ℂ) = -1 := by simp
        rw [hst, hst1]
        ring⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    have hTu : T u = u := hu
    have hTw : T w = w := hw
    have hTsum : T (u + Complex.I • w) = u - Complex.I • w := by
      rw [hT_add, hT_smul, hTu, hTw]
      funext i; simp [Complex.star_def, sub_eq_add_neg]
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · simp only [invFun, toFun, hTsum, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    · simp only [invFun, toFun, hTsum, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (-w i) * hI2
  have hright : Function.RightInverse invFun toFun := by
    intro v
    funext i
    simp only [invFun, toFun, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(v i - T v i) / 2) * hI2
  let eR : (Vp × Vp) ≃ₗ[ℝ] (Fin m → ℂ) :=
    { toFun := toFun
      map_add' := fun p q => by
        funext i; simp only [toFun, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r p => by
        funext i; simp only [toFun, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul,
          Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]; ring
      invFun := invFun
      left_inv := hleft
      right_inv := hright }
  have hfinVp : Module.finrank ℝ Vp = m := by
    have h1 := eR.finrank_eq
    rw [Module.finrank_prod, Module.finrank_pi_fintype] at h1
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h1
    omega
  -- Choose an ℝ-basis of Vp and assemble its columns into Q
  let bVp : Module.Basis (Fin m) ℝ Vp := (Module.finBasis ℝ Vp).reindex (finCongr hfinVp)
  let Q : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => (bVp j : Fin m → ℂ) i
  -- Show Q is invertible
  have hQ_inj : Function.Injective Q.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let a : Fin m → ℝ := fun j => (c j).re
    let b : Fin m → ℝ := fun j => (c j).im
    let u : Vp := ∑ j : Fin m, a j • bVp j
    let w : Vp := ∑ j : Fin m, b j • bVp j
    have hto : toFun (u, w) = 0 := by
      funext i
      have hci := congr_fun hc i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply,
        Pi.zero_apply] at hci
      simp only [toFun, u, w, Submodule.coe_sum, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, Complex.real_smul, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Pi.zero_apply, ← hci]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcj : c j = (a j : ℂ) + (b j : ℂ) * Complex.I := (Complex.re_add_im (c j)).symm
      rw [hcj]; ring
    have huw : (u, w) = 0 := eR.injective (by
      change toFun (u, w) = toFun 0
      rw [hto]; simp [toFun])
    have hu0 : u = 0 := congr_arg Prod.fst huw
    have hw0 : w = 0 := congr_arg Prod.snd huw
    have ha0 : ∀ j, a j = 0 := fun j => Fintype.linearIndependent_iff.mp bVp.linearIndependent a hu0 j
    have hb0 : ∀ j, b j = 0 := fun j => Fintype.linearIndependent_iff.mp bVp.linearIndependent b hw0 j
    funext j
    exact Complex.ext (ha0 j) (hb0 j)
  have hQ_det : IsUnit Q.det := isUnit_det_of_mulVecLin_injective Q hQ_inj
  -- Check B * Q = conjMat Q
  have hBQ : B * Q = conjMat Q := by
    ext i j
    have hTbj : T (bVp j : Fin m → ℂ) = (bVp j : Fin m → ℂ) := (bVp j).2
    have hBj : B.mulVec (bVp j : Fin m → ℂ) = star (bVp j : Fin m → ℂ) := by
      have := congr_arg star hTbj
      simpa [T] using this
    have hBji := congr_fun hBj i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q, conjMat] using hBji
  -- Take P = Q⁻¹ and c = 1
  let P : Matrix (Fin m) (Fin m) ℂ := Q⁻¹
  have hP_det : IsUnit P.det := by
    have : P.det * Q.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul Q hQ_det, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  refine ⟨P, 1, hP_det, one_ne_zero, ?_⟩
  rw [one_smul, Matrix.one_mul]
  have hconjP : conjMat P = (conjMat Q)⁻¹ := conjMat_inv Q hQ_det
  have hconjQ_det : IsUnit (conjMat Q).det := by
    rw [conjMat_det]; exact hQ_det.map (starRingEnd ℂ)
  calc conjMat P * B = (conjMat Q)⁻¹ * B := by rw [hconjP]
    _ = ((conjMat Q)⁻¹ * B) * (Q * P) := by
        rw [Matrix.mul_nonsing_inv Q hQ_det, Matrix.mul_one]
    _ = ((conjMat Q)⁻¹ * (B * Q)) * P := by simp only [Matrix.mul_assoc]
    _ = ((conjMat Q)⁻¹ * conjMat Q) * P := by rw [hBQ]
    _ = P := by rw [Matrix.nonsing_inv_mul _ hconjQ_det, Matrix.one_mul]

end RealStructure

section QuaternionicStructure

/-- Existence of a symplectic `T`-adapted basis on any `2m`-dimensional `T`-invariant subspace `W`
when `T(v) = star (B * v)` satisfies `T² = -id`. -/
private lemma exists_symp_basis {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hsq : conjMat B * B = -1) :
    ∀ (m : ℕ) (W : Submodule ℂ (Fin N → ℂ)),
      (∀ w ∈ W, star (B.mulVec w) ∈ W) →
      Module.finrank ℂ W = 2 * m →
      ∃ e : Fin (2 * m) → (Fin N → ℂ),
        (∀ i, e i ∈ W) ∧
        LinearIndependent ℂ e ∧
        (∀ i : Fin m, star (B.mulVec (e ⟨2 * i.val, by omega⟩)) = -e ⟨2 * i.val + 1, by omega⟩) ∧
        (∀ i : Fin m, star (B.mulVec (e ⟨2 * i.val + 1, by omega⟩)) = e ⟨2 * i.val, by omega⟩) := by
  let T : (Fin N → ℂ) → (Fin N → ℂ) := fun v => star (B.mulVec v)
  have hT_add : ∀ u v, T (u + v) = T u + T v := fun u v => by
    simp only [T, Matrix.mulVec_add, star_add]
  have hT_smul : ∀ (c : ℂ) v, T (c • v) = star c • T v := fun c v => by
    simp only [T, Matrix.mulVec_smul, star_smul]
  have hT_neg : ∀ v, T (-v) = -T v := fun v => by
    have := hT_smul (-1) v; simpa using this
  have hT_sq : ∀ v, T (T v) = -v := fun v => by
    dsimp only [T]
    rw [star_mulVec, star_star, Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec, Matrix.one_mulVec]
  -- T-invariant positive-definite Hermitian form H(u, v) = ⟨u, v⟩ + conj ⟨T u, T v⟩
  let H : (Fin N → ℂ) → (Fin N → ℂ) → ℂ := fun u v =>
    (∑ a : Fin N, star (u a) * v a) + star (∑ a : Fin N, star (T u a) * T v a)
  have hH_add_right : ∀ u v₁ v₂, H u (v₁ + v₂) = H u v₁ + H u v₂ := fun u v₁ v₂ => by
    simp only [H, hT_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, star_add]; ring
  have hH_smul_right : ∀ u (c : ℂ) v, H u (c • v) = c * H u v := fun u c v => by
    simp only [H, hT_smul, Pi.smul_apply, smul_eq_mul, star_sum, star_mul, star_star]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring
  have hH_neg_left : ∀ u v, H (-u) v = -H u v := fun u v => by
    simp only [H, hT_neg, Pi.neg_apply, star_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  have hH_T : ∀ u v, H (T u) (T v) = star (H u v) := fun u v => by
    simp only [H, hT_sq, Pi.neg_apply, star_neg, neg_mul, mul_neg, neg_neg, star_add, star_star]
    ring
  have hH_self_pos : ∀ u : Fin N → ℂ, u ≠ 0 → 0 < (H u u).re := by
    intro u hu
    have h1 : (H u u).re = (∑ a : Fin N, ((u a).re ^ 2 + (u a).im ^ 2)) +
        ∑ a : Fin N, ((T u a).re ^ 2 + (T u a).im ^ 2) := by
      simp only [H, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.re_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;>
        exact star_mul_self_re _
    rw [h1]
    have hex : ∃ a : Fin N, u a ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    have ha₀_pos : 0 < (u a₀).re ^ 2 + (u a₀).im ^ 2 := by
      by_contra hle
      have hre0 : (u a₀).re = 0 := by nlinarith [sq_nonneg (u a₀).re, sq_nonneg (u a₀).im]
      have him0 : (u a₀).im = 0 := by nlinarith [sq_nonneg (u a₀).re, sq_nonneg (u a₀).im]
      exact ha₀ (Complex.ext hre0 him0)
    have hpos1 : 0 < ∑ a : Fin N, ((u a).re ^ 2 + (u a).im ^ 2) :=
      Finset.sum_pos' (fun a _ => by positivity) ⟨a₀, Finset.mem_univ a₀, ha₀_pos⟩
    have hnn2 : 0 ≤ ∑ a : Fin N, ((T u a).re ^ 2 + (T u a).im ^ 2) :=
      Finset.sum_nonneg fun a _ => by positivity
    linarith
  intro m
  induction m with
  | zero =>
    intro W _ _
    have : IsEmpty (Fin (2 * 0)) := ⟨fun i => by have := i.isLt; omega⟩
    exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, linearIndependent_empty_type,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro W hW_inv hW_dim
    have hW_pos : 0 < Module.finrank ℂ W := by omega
    have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) hW_pos
    obtain ⟨⟨v₀, hv₀W⟩, hv₀_ne⟩ := exists_ne (0 : W)
    have hv₀0 : v₀ ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
    let w₀ : Fin N → ℂ := -T v₀
    have hw₀W : w₀ ∈ W := W.neg_mem (hW_inv v₀ hv₀W)
    have hTv₀ : T v₀ = -w₀ := by simp [w₀]
    have hTw₀ : T w₀ = v₀ := by simp [w₀, hT_neg, hT_sq]
    -- v₀ and w₀ are ℂ-linearly independent
    have hvw_lin : LinearIndependent ℂ ![v₀, w₀] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • v₀ + g 1 • w₀ = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra hc
        have hw_eq : w₀ = (-(g 1)⁻¹ * g 0) • v₀ := by
          have h1 := congr_arg ((g 1)⁻¹ • ·) hg'
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at h1
          have h2 : w₀ = -(((g 1)⁻¹ * g 0) • v₀) := eq_neg_of_add_eq_zero_right h1
          simpa [← neg_smul] using h2
        set d : ℂ := -(g 1)⁻¹ * g 0
        have hTv : T v₀ = (-d) • v₀ := by rw [hTv₀, hw_eq, neg_smul]
        have hTT : T (T v₀) = (star (-d) * (-d)) • v₀ := by
          rw [hTv, hT_smul, hTv, smul_smul]
        rw [hT_sq] at hTT
        have hsum0 : (1 + star d * d) • v₀ = 0 := by
          have : (star (-d) * (-d)) • v₀ + v₀ = 0 := by rw [← hTT]; simp
          simpa [add_smul, add_comm] using this
        have hcoeff_ne : (1 : ℂ) + star d * d ≠ 0 := by
          intro h0
          have hre := congr_arg Complex.re h0
          simp only [Complex.add_re, Complex.one_re, star_mul_self_re, Complex.zero_re] at hre
          nlinarith [sq_nonneg d.re, sq_nonneg d.im]
        exact hv₀0 ((smul_eq_zero.mp hsum0).resolve_left hcoeff_ne)
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hg'
        exact (smul_eq_zero.mp hg').resolve_right hv₀0
      intro i; fin_cases i <;> assumption
    -- H-orthogonal complement W' = { x ∈ W | H v₀ x = 0 ∧ H w₀ x = 0 }
    let φ : W →ₗ[ℂ] (ℂ × ℂ) :=
      { toFun := fun x => (H v₀ x.1, H w₀ x.1)
        map_add' := fun x y => Prod.ext (hH_add_right v₀ x.1 y.1) (hH_add_right w₀ x.1 y.1)
        map_smul' := fun c x => Prod.ext (by simpa using hH_smul_right v₀ c x.1)
          (by simpa using hH_smul_right w₀ c x.1) }
    let W' : Submodule ℂ (Fin N → ℂ) := (LinearMap.ker φ).map W.subtype
    have hW'_le : W' ≤ W := by
      rintro _ ⟨x, _, rfl⟩; exact x.2
    have hW'_mem : ∀ x, x ∈ W' ↔ x ∈ W ∧ H v₀ x = 0 ∧ H w₀ x = 0 := by
      intro x
      constructor
      · rintro ⟨⟨y, hyW⟩, hyk, rfl⟩
        exact ⟨hyW, congr_arg Prod.fst hyk, congr_arg Prod.snd hyk⟩
      · rintro ⟨hxW, h1, h2⟩
        exact ⟨⟨x, hxW⟩, Prod.ext h1 h2, rfl⟩
    have hW'_inv : ∀ x ∈ W', T x ∈ W' := by
      intro x hx
      rw [hW'_mem] at hx ⊢
      refine ⟨hW_inv x hx.1, ?_, ?_⟩
      · calc H v₀ (T x) = H (T w₀) (T x) := by rw [hTw₀]
          _ = star (H w₀ x) := hH_T w₀ x
          _ = 0 := by rw [hx.2.2, star_zero]
      · calc H w₀ (T x) = H (-T v₀) (T x) := rfl
          _ = -H (T v₀) (T x) := hH_neg_left _ _
          _ = -star (H v₀ x) := by rw [hH_T]
          _ = 0 := by rw [hx.2.1, star_zero, neg_zero]
    let P2 : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ (Set.range ![v₀, w₀])
    have hP2_le : P2 ≤ W := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro i; fin_cases i <;> assumption
    have hP2_dim : Module.finrank ℂ P2 = 2 := by
      rw [finrank_span_eq_card hvw_lin, Fintype.card_fin]
    have hdisj : Disjoint P2 W' := by
      rw [Submodule.disjoint_def]
      intro x hxP hxW'
      rw [Submodule.mem_span_range_iff_exists_fun] at hxP
      rcases hxP with ⟨c, rfl⟩
      have hx_eq : ∑ i, c i • ![v₀, w₀] i = c 0 • v₀ + c 1 • w₀ := by
        simp [Fin.sum_univ_two]
      rw [hx_eq] at hxW' ⊢
      have h1 := (hW'_mem _).mp hxW'
      have hH_self : H (c 0 • v₀ + c 1 • w₀) (c 0 • v₀ + c 1 • w₀) = 0 := by
        have hlin_left : ∀ (a b : ℂ) (y : Fin N → ℂ),
            H (a • v₀ + b • w₀) y = star a * H v₀ y + star b * H w₀ y := by
          intro a b y
          simp only [H, hT_add, hT_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            star_sum, star_add, star_mul, star_star]
          have hA : (∑ k : Fin N, (star (v₀ k) * star a + star (w₀ k) * star b) * y k) =
              star a * (∑ k : Fin N, star (v₀ k) * y k) +
              star b * (∑ k : Fin N, star (w₀ k) * y k) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          have hB : (∑ k : Fin N, star (T y k) * (star a * T v₀ k + star b * T w₀ k)) =
              star a * (∑ k : Fin N, star (T y k) * T v₀ k) +
              star b * (∑ k : Fin N, star (T y k) * T w₀ k) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hA, hB]
          ring
        rw [hlin_left, h1.2.1, h1.2.2, mul_zero, mul_zero, add_zero]
      by_contra hx0
      have hpos := hH_self_pos _ hx0
      rw [hH_self, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    have hW'_dim : Module.finrank ℂ W' = 2 * m := by
      have hker_eq : Module.finrank ℂ W' = Module.finrank ℂ (LinearMap.ker φ) :=
        Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrange_le : Module.finrank ℂ (LinearMap.range φ) ≤ 2 := by
        have h := Submodule.finrank_le (LinearMap.range φ)
        simpa [Module.finrank_prod, Module.finrank_self] using h
      have hge : 2 * m ≤ Module.finrank ℂ W' := by omega
      have hsup_le : Module.finrank ℂ ↥(P2 ⊔ W') ≤ 2 * (m + 1) := by
        have h := Submodule.finrank_mono (sup_le hP2_le hW'_le)
        omega
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq P2 W'
      rw [hdisj.eq_bot, finrank_bot, add_zero, hP2_dim] at hadd
      omega
    obtain ⟨e', he'W', he'_lin, he'_even, he'_odd⟩ := ih W' hW'_inv hW'_dim
    let e : Fin (2 * (m + 1)) → (Fin N → ℂ) := fun k =>
      if h0 : k.val = 0 then v₀
      else if h1 : k.val = 1 then w₀
      else e' ⟨k.val - 2, by omega⟩
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp only [e]
      split_ifs
      · exact hv₀W
      · exact hw₀W
      · exact hW'_le (he'W' _)
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : (∑ k : Fin (2 * (m + 1)), g k • e k) =
          (g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀) +
          ∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ • e' j := by
        let cast2 : Fin (2 * m + 2) ≃ Fin (2 * (m + 1)) := finCongr (by ring)
        rw [← Equiv.sum_comp cast2, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h0 : cast2 0 = ⟨0, by omega⟩ := rfl
        have h1 : cast2 (Fin.succ 0) = ⟨1, by omega⟩ := rfl
        have h2 : ∀ j : Fin (2 * m), cast2 (Fin.succ (Fin.succ j)) = ⟨j.val + 2, by omega⟩ :=
          fun j => Fin.ext (by simp [cast2])
        simp only [h0, h1, h2]
        have he0 : e ⟨0, by omega⟩ = v₀ := by dsimp only [e]; rw [dif_pos rfl]
        have he1 : e ⟨1, by omega⟩ = w₀ := by
          dsimp only [e]; rw [dif_neg (by omega), dif_pos rfl]
        have he2 : ∀ j : Fin (2 * m), e ⟨j.val + 2, by omega⟩ = e' j := by
          intro j
          have ha : j.val + 2 ≠ 0 := by omega
          have hb : j.val + 2 ≠ 1 := by omega
          simp only [e, ha, hb, ↓reduceDIte]
          congr 1
        simp only [he0, he1, he2]
        abel
      rw [hsplit] at hg
      have hp_mem : g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀ ∈ P2 :=
        P2.add_mem (P2.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
          (P2.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
      have hw'_mem : ∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ • e' j ∈ W' :=
        W'.sum_mem fun j _ => W'.smul_mem _ (he'W' j)
      have hp0 : g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀ = 0 := by
        have hneg : -(g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀) ∈ W' := by
          have : -(g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀) =
              ∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ • e' j :=
            (eq_neg_of_add_eq_zero_right hg).symm
          rw [this]; exact hw'_mem
        have hmemW' : g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀ ∈ W' := by
          simpa using W'.neg_mem hneg
        exact Submodule.disjoint_def.mp hdisj _ hp_mem hmemW'
      have hw'0 : ∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ • e' j = 0 := by
        rwa [hp0, zero_add] at hg
      have hg01 : g ⟨0, by omega⟩ = 0 ∧ g ⟨1, by omega⟩ = 0 := by
        have h01 := Fintype.linearIndependent_iff.mp hvw_lin
          ![g ⟨0, by omega⟩, g ⟨1, by omega⟩] (by simpa [Fin.sum_univ_two] using hp0)
        exact ⟨h01 0, h01 1⟩
      have hge' : ∀ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ = 0 :=
        Fintype.linearIndependent_iff.mp he'_lin (fun j => g ⟨j.val + 2, by omega⟩) hw'0
      intro k
      have hklt := k.isLt
      by_cases hk0 : k.val = 0
      · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]; exact hg01.1
      · by_cases hk1 : k.val = 1
        · have : k = ⟨1, by omega⟩ := Fin.ext hk1; rw [this]; exact hg01.2
        · have : k = ⟨(k.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact hge' ⟨k.val - 2, by omega⟩
    · intro i
      have hilt := i.isLt
      by_cases hi : i.val = 0
      · have he0 : e ⟨2 * i.val, by omega⟩ = v₀ := by
          dsimp only [e]; rw [dif_pos (by omega)]
        have he1 : e ⟨2 * i.val + 1, by omega⟩ = w₀ := by
          dsimp only [e]; rw [dif_neg (by omega), dif_pos (by omega)]
        rw [he0, he1]; exact hTv₀
      · have h1 : 2 * i.val ≠ 0 := by omega
        have h2 : 2 * i.val ≠ 1 := by omega
        have h3 : 2 * i.val + 1 ≠ 0 := by omega
        have h4 : 2 * i.val + 1 ≠ 1 := by omega
        simp only [e, h1, h2, h3, h4, ↓reduceDIte]
        have hidx1 : (⟨2 * i.val - 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (i.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨2 * i.val + 1 - 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
        exact he'_even ⟨i.val - 1, by omega⟩
    · intro i
      have hilt := i.isLt
      by_cases hi : i.val = 0
      · have he0 : e ⟨2 * i.val, by omega⟩ = v₀ := by
          dsimp only [e]; rw [dif_pos (by omega)]
        have he1 : e ⟨2 * i.val + 1, by omega⟩ = w₀ := by
          dsimp only [e]; rw [dif_neg (by omega), dif_pos (by omega)]
        rw [he0, he1]; exact hTw₀
      · have h1 : 2 * i.val ≠ 0 := by omega
        have h2 : 2 * i.val ≠ 1 := by omega
        have h3 : 2 * i.val + 1 ≠ 0 := by omega
        have h4 : 2 * i.val + 1 ≠ 1 := by omega
        simp only [e, h1, h2, h3, h4, ↓reduceDIte]
        have hidx1 : (⟨2 * i.val - 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (i.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨2 * i.val + 1 - 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
        exact he'_odd ⟨i.val - 1, by omega⟩

/-- If `conj(B) * B = -1` in dimension `2m`, then `B` is `PGL`-conjugate to `stdSympMat m`. -/
private lemma projConjEquiv_symp_of_sq_neg_one (m : ℕ)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (hsq : conjMat B * B = -1) :
    ProjConjEquiv B (stdSympMat m) := by
  have htop_dim : Module.finrank ℂ (⊤ : Submodule ℂ (Fin (2 * m) → ℂ)) = 2 * m := by
    rw [finrank_top, Module.finrank_fin_fun]
  obtain ⟨e, _, he_lin, he_even, he_odd⟩ :=
    exists_symp_basis B hsq m ⊤ (fun _ _ => trivial) htop_dim
  let Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.of fun i j => e j i
  have hQ_inj : Function.Injective Q.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ j : Fin (2 * m), c j • e j = 0 := by
      funext i
      have hci := congr_fun hc i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hci
    funext j
    exact Fintype.linearIndependent_iff.mp he_lin c hsum j
  have hQ_det : IsUnit Q.det := isUnit_det_of_mulVecLin_injective Q hQ_inj
  -- Check B * Q = conjMat Q * stdSympMat m
  have hBQ : B * Q = conjMat Q * stdSympMat m := by
    ext i j
    simp only [Matrix.mul_apply, Q, conjMat, stdSympMat, Matrix.map_apply, Matrix.of_apply]
    by_cases hj : j.val % 2 = 0
    · let t : Fin m := ⟨j.val / 2, by omega⟩
      have hj_eq : j = ⟨2 * t.val, by omega⟩ := Fin.ext (by simp [t]; omega)
      have hnext_lt : j.val + 1 < 2 * m := by omega
      let k0 : Fin (2 * m) := ⟨j.val + 1, hnext_lt⟩
      have hk0_eq : k0 = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by simp [k0, t]; omega)
      have hR : ∑ k : Fin (2 * m), star (e k i) *
          (if k.val % 2 = 0 ∧ j.val = k.val + 1 then (1 : ℂ)
           else if k.val % 2 = 1 ∧ k.val = j.val + 1 then -1 else 0) = -star (e k0 i) := by
        rw [Finset.sum_eq_single k0]
        · have hc1 : ¬ (k0.val % 2 = 0 ∧ j.val = k0.val + 1) := by simp [k0]; omega
          have hc2 : k0.val % 2 = 1 ∧ k0.val = j.val + 1 := ⟨by simp [k0]; omega, rfl⟩
          rw [if_neg hc1, if_pos hc2, mul_neg_one]
        · intro k _ hk
          have hne : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
          have hc1 : ¬ (k.val % 2 = 0 ∧ j.val = k.val + 1) := by omega
          have hc2 : ¬ (k.val % 2 = 1 ∧ k.val = j.val + 1) := fun h => hne h.2
          rw [if_neg hc1, if_neg hc2, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k0) h
      rw [hR]
      have hst := congr_arg star (congr_fun (he_even t) i)
      simp only [Pi.star_apply, Pi.neg_apply, star_star, star_neg] at hst
      rw [hj_eq, hk0_eq]
      simpa [Matrix.mulVec, dotProduct] using hst
    · let t : Fin m := ⟨j.val / 2, by omega⟩
      have hj_eq : j = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by simp [t]; omega)
      let k0 : Fin (2 * m) := ⟨j.val - 1, by omega⟩
      have hk0_eq : k0 = ⟨2 * t.val, by omega⟩ := Fin.ext (by simp [k0, t]; omega)
      have hR : ∑ k : Fin (2 * m), star (e k i) *
          (if k.val % 2 = 0 ∧ j.val = k.val + 1 then (1 : ℂ)
           else if k.val % 2 = 1 ∧ k.val = j.val + 1 then -1 else 0) = star (e k0 i) := by
        rw [Finset.sum_eq_single k0]
        · have hc1 : k0.val % 2 = 0 ∧ j.val = k0.val + 1 :=
            ⟨by simp [k0]; omega, by simp [k0]; omega⟩
          rw [if_pos hc1, mul_one]
        · intro k _ hk
          have hne : j.val ≠ k.val + 1 := fun h => hk (Fin.ext (by simp [k0]; omega))
          have hc1 : ¬ (k.val % 2 = 0 ∧ j.val = k.val + 1) := fun h => hne h.2
          have hc2 : ¬ (k.val % 2 = 1 ∧ k.val = j.val + 1) := by omega
          rw [if_neg hc1, if_neg hc2, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k0) h
      rw [hR]
      have hst := congr_arg star (congr_fun (he_odd t) i)
      simp only [Pi.star_apply, star_star] at hst
      rw [hj_eq, hk0_eq]
      simpa [Matrix.mulVec, dotProduct] using hst
  -- Take P = Q⁻¹ and c = 1
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Q⁻¹
  have hP_det : IsUnit P.det := by
    have : P.det * Q.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul Q hQ_det, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  refine ⟨P, 1, hP_det, one_ne_zero, ?_⟩
  rw [one_smul]
  have hconjP : conjMat P = (conjMat Q)⁻¹ := conjMat_inv Q hQ_det
  have hconjQ_det : IsUnit (conjMat Q).det := by
    rw [conjMat_det]; exact hQ_det.map (starRingEnd ℂ)
  calc conjMat P * B = (conjMat Q)⁻¹ * B := by rw [hconjP]
    _ = ((conjMat Q)⁻¹ * B) * (Q * P) := by
        rw [Matrix.mul_nonsing_inv Q hQ_det, Matrix.mul_one]
    _ = ((conjMat Q)⁻¹ * (B * Q)) * P := by simp only [Matrix.mul_assoc]
    _ = ((conjMat Q)⁻¹ * (conjMat Q * stdSympMat m)) * P := by rw [hBQ]
    _ = ((conjMat Q)⁻¹ * conjMat Q) * (stdSympMat m * P) := by simp only [Matrix.mul_assoc]
    _ = stdSympMat m * P := by rw [Matrix.nonsing_inv_mul _ hconjQ_det, Matrix.one_mul]

/-- The identity involution `I` and the symplectic involution `stdSympMat (k + 1)` are not
`PGL`-conjugate. -/
private lemma not_projConjEquiv_one_symp (k : ℕ) :
    ¬ ProjConjEquiv (1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ)
        (stdSympMat (k + 1)) := by
  rintro ⟨P, c, hP, _, heq⟩
  rw [Matrix.mul_one] at heq
  have h1 : P = -(star c * c) • P := by
    have hconj := congr_arg conjMat heq
    rw [conjMat_conjMat, conjMat_smul, conjMat_mul, stdSympMat_conj, heq, Matrix.mul_smul,
      smul_smul, ← Matrix.mul_assoc, stdSympMat_sq, Matrix.neg_mul, Matrix.one_mul,
      smul_neg, ← neg_smul] at hconj
    exact hconj
  have h2 : (1 + star c * c) • P = 0 := by
    rw [add_smul, one_smul]
    nth_rw 1 [h1]
    rw [neg_smul, neg_add_cancel]
  have h3 : (1 + star c * c) • (1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ) = 0 := by
    have := congr_arg (· * P⁻¹) h2
    simpa [Matrix.smul_mul, Matrix.mul_nonsing_inv P hP] using this
  have h4 := congr_fun (congr_fun h3 ⟨0, by omega⟩) ⟨0, by omega⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h4
  have hre := congr_arg Complex.re h4
  simp only [Complex.add_re, Complex.one_re, star_mul_self_re, Complex.zero_re] at hre
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

end QuaternionicStructure

theorem proof_main :
    (∀ (k : ℕ) (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ),
      IsUnit A.det → (∃ lam : ℂ, lam ≠ 0 ∧ conjMat A * A = lam • 1) →
      ProjConjEquiv A 1) ∧
    (∀ (k : ℕ),
      (∀ (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ),
        IsUnit A.det → (∃ lam : ℂ, lam ≠ 0 ∧ conjMat A * A = lam • 1) →
        ProjConjEquiv A 1 ∨ ProjConjEquiv A (stdSympMat (k + 1))) ∧
      ¬ ProjConjEquiv (1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ)
        (stdSympMat (k + 1))) := by
  refine ⟨?_, fun k => ⟨?_, not_projConjEquiv_one_symp k⟩⟩
  · intro k A hA ⟨lam, hlam, hsq⟩
    obtain ⟨r, hr, hpos | hneg⟩ := exists_rescaled_involution (by omega) A hA lam hlam hsq
    · exact projConjEquiv_of_smul hr (projConjEquiv_one_of_sq_one (r • A) hpos)
    · exact absurd hneg (not_sq_neg_one_odd k (r • A))
  · intro A hA ⟨lam, hlam, hsq⟩
    obtain ⟨r, hr, hpos | hneg⟩ := exists_rescaled_involution (by omega) A hA lam hlam hsq
    · exact Or.inl (projConjEquiv_of_smul hr (projConjEquiv_one_of_sq_one (r • A) hpos))
    · exact Or.inr (projConjEquiv_of_smul hr (projConjEquiv_symp_of_sq_neg_one (k + 1) (r • A) hneg))

end OMA.P_mo_168765

theorem OMA.solution : type_of% @OMA.S_mo_168765.main := OMA.P_mo_168765.proof_main
