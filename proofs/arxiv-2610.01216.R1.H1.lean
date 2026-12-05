import OMAReductions.R_arxiv_2610_01216_R1

-- Step arxiv-2610.01216.R1.H1: hypothesis H1 of reduction arxiv-2610.01216.R1
-- Credit: @apullin


open Matrix BigOperators OMA.S_arxiv_2610_01216

namespace NeonMorley

/-! ### Part 1: Shared Matrix Criterion and Circulant Fourier Bridge -/

noncomputable def phi (z : ℝ) : ℝ := (3 * z - z ^ 3) / 2

lemma phi_taylor (a x : ℝ) :
    phi (a + x) = phi a + ((3 - 3 * a ^ 2) / 2) * x + (-3 * a / 2) * x ^ 2 + (-1 / 2) * x ^ 3 := by
  unfold phi; ring

lemma one_sub_phi (y : ℝ) :
    1 - phi y = (1 - y) ^ 2 * (y + 2) / 2 := by
  unfold phi; ring

/-- The centering projection P = I - (1/(n+1)) J on Fin (n+1). -/
noncomputable def centerProj (n : ℕ) : ShapeMatrix n :=
  fun i j => (if i = j then (1 : ℝ) else 0) - 1 / (n + 1 : ℝ)

lemma centeredWeight_eq_diag_mul_proj {n : ℕ} (d : Fin (n + 1) → ℝ) :
    centeredWeight d = diagonal d * centerProj n * diagonal d := by
  ext i j
  simp [centeredWeight, centerProj, Matrix.mul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; ring
  · ring

lemma centerProj_mulVec_one (n : ℕ) :
    (centerProj n).mulVec (fun _ => 1) = 0 := by
  ext i
  have hm : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Matrix.mulVec, dotProduct, centerProj, Pi.zero_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp [hm]
  ring

lemma centerProj_posSemidef (n : ℕ) : (centerProj n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, centerProj, eq_comm]
  · intro x
    let m : ℝ := (n + 1 : ℝ)
    have hm : 0 < m := by positivity
    let avg : ℝ := (∑ i : Fin (n + 1), x i) / m
    have hsq : 0 ≤ ∑ i : Fin (n + 1), (x i - avg) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hcalc : star x ⬝ᵥ (centerProj n).mulVec x = ∑ i : Fin (n + 1), (x i - avg) ^ 2 := by
      have h0 : star x ⬝ᵥ (centerProj n).mulVec x =
          (∑ i : Fin (n + 1), x i * x i) -
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * (1 / m * x j) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, centerProj, Finset.mul_sum,
          sub_mul, mul_sub, Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      have h1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * (1 / m * x j) =
          (∑ i : Fin (n + 1), x i) ^ 2 / m := by
        calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * (1 / m * x j)
            = ∑ i : Fin (n + 1), x i * (1 / m * ∑ j : Fin (n + 1), x j) := by
              congr 1; ext i; rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ = (∑ i : Fin (n + 1), x i) * (1 / m * ∑ j : Fin (n + 1), x j) := by
              rw [← Finset.sum_mul]
          _ = (∑ i : Fin (n + 1), x i) ^ 2 / m := by ring
      have h2 : ∑ i : Fin (n + 1), (x i - avg) ^ 2 =
          (∑ i : Fin (n + 1), x i * x i) - (∑ i : Fin (n + 1), x i) ^ 2 / m := by
        have hcard : (∑ _i : Fin (n + 1), (avg ^ 2 : ℝ)) = m * avg ^ 2 := by
          simp [m, nsmul_eq_mul]
        calc ∑ i : Fin (n + 1), (x i - avg) ^ 2
            = ∑ i : Fin (n + 1), (x i * x i - 2 * avg * x i + avg ^ 2) := by
              congr 1; ext i; ring
          _ = (∑ i : Fin (n + 1), x i * x i) - 2 * avg * (∑ i : Fin (n + 1), x i) +
              (∑ _i : Fin (n + 1), avg ^ 2) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = (∑ i : Fin (n + 1), x i * x i) - 2 * avg * (∑ i : Fin (n + 1), x i) +
              m * avg ^ 2 := by rw [hcard]
          _ = (∑ i : Fin (n + 1), x i * x i) - (∑ i : Fin (n + 1), x i) ^ 2 / m := by
              dsimp only [avg]
              field_simp [hm.ne']
              ring
      rw [h0, h1, h2]
    rw [hcalc]
    exact hsq

lemma centerProj_rank (n : ℕ) : (centerProj n).rank = n := by
  have hker : LinearMap.ker (centerProj n).mulVecLin =
      Submodule.span ℝ {(fun _ : Fin (n + 1) => (1 : ℝ))} := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      let c : ℝ := (∑ j : Fin (n + 1), x j) / (n + 1 : ℝ)
      refine ⟨c, ?_⟩
      ext i
      have hi := congrFun hx i
      simp only [Matrix.mulVec, dotProduct, centerProj, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum] at hi
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, c]
      linarith [show (1 / (n + 1 : ℝ)) * ∑ j : Fin (n + 1), x j =
        (∑ j : Fin (n + 1), x j) / (n + 1 : ℝ) by ring]
    · rintro ⟨c, rfl⟩
      rw [Matrix.mulVec_smul, centerProj_mulVec_one, smul_zero]
  have hdim_ker : Module.finrank ℝ (LinearMap.ker (centerProj n).mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton]
    intro h0
    have := congrFun h0 ⟨0, Nat.succ_pos n⟩
    norm_num at this
  have hrn := LinearMap.finrank_range_add_finrank_ker (centerProj n).mulVecLin
  rw [Module.finrank_fin_fun, hdim_ker] at hrn
  unfold Matrix.rank
  omega

lemma gram_psd_rank {n : ℕ} {K H : ShapeMatrix n} {d : Fin (n + 1) → ℝ}
    (hsym : ∀ i j, K i j = K j i)
    (hd : ∀ i, 0 < d i)
    (hinj : ∀ v : Fin (n + 1) → ℝ, K.mulVec v = 0 → v = 0)
    (hH : H = (4 : ℝ) • (K * centeredWeight d * K)) :
    H.PosSemidef ∧ H.rank = n := by
  let M : ShapeMatrix n := (2 : ℝ) • (K * diagonal d)
  have hKT : Kᵀ = K := by ext i j; exact hsym j i
  have hMT : Mᵀ = (2 : ℝ) • (diagonal d * K) := by
    simp [M, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.diagonal_transpose, hKT]
  have hHM : H = M * centerProj n * Mᵀ := by
    rw [hH, centeredWeight_eq_diag_mul_proj, hMT]
    simp only [M, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    norm_num
  have hM_inj : ∀ v : Fin (n + 1) → ℝ, M.mulVec v = 0 → v = 0 := by
    intro v hv
    have hv1 : K.mulVec ((diagonal d).mulVec v) = 0 := by
      have : (2 : ℝ) • K.mulVec ((diagonal d).mulVec v) = 0 := by
        simpa [M, Matrix.smul_mulVec, Matrix.mulVec_mulVec] using hv
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have hv2 := hinj _ hv1
    ext i
    have hi := congrFun hv2 i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left (hd i).ne'
  have hM_unit : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hM_inj v hv0)
  have hMT_unit : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  have hpsd : H.PosSemidef := by
    rw [hHM]
    have hP := centerProj_posSemidef n
    have hconj : M * centerProj n * Mᴴ = M * centerProj n * Mᵀ := rfl
    rw [← hconj]
    exact hP.mul_mul_conjTranspose_same M
  have hrank : H.rank = n := by
    rw [hHM]
    have h1 : (M * centerProj n * Mᵀ).rank = (M * centerProj n).rank :=
      Matrix.rank_mul_eq_left_of_isUnit_det Mᵀ (M * centerProj n) hMT_unit
    have h2 : (M * centerProj n).rank = (centerProj n).rank :=
      Matrix.rank_mul_eq_right_of_isUnit_det M (centerProj n) hM_unit
    rw [h1, h2, centerProj_rank]
  exact ⟨hpsd, hrank⟩

lemma gram_mulVec_eq_zero_of_mulVec_inv {n : ℕ} {K H : ShapeMatrix n}
    {d S : Fin (n + 1) → ℝ}
    (hd : ∀ i, 0 < d i)
    (hKS : K.mulVec S = fun i => (d i)⁻¹)
    (hH : H = (4 : ℝ) • (K * centeredWeight d * K)) :
    H.mulVec S = 0 := by
  rw [hH, centeredWeight_eq_diag_mul_proj, Matrix.smul_mulVec]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : (diagonal d).mulVec (K.mulVec S) = fun _ => 1 := by
    rw [hKS]
    ext i
    simp [Matrix.mulVec_diagonal, (hd i).ne']
  rw [h1, centerProj_mulVec_one, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]

lemma gram_mulVec_one_eq_zero {n : ℕ} {K H : ShapeMatrix n} {c d0 : ℝ}
    (hK1 : K.mulVec (fun _ => 1) = fun _ => c)
    (hH : H = (4 : ℝ) • (K * centeredWeight (fun _ => d0) * K)) :
    H.mulVec (fun _ => 1) = 0 := by
  rw [hH, centeredWeight_eq_diag_mul_proj, Matrix.smul_mulVec]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hK1]
  have h1 : (diagonal (fun _ : Fin (n + 1) => d0)).mulVec (fun _ => c) =
      (d0 * c) • (fun _ => 1) := by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [h1, Matrix.mulVec_smul, centerProj_mulVec_one, smul_zero,
    Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]

/-! ### Prime Circulant No-Reflection Criterion -/

lemma prime_circulant_noReflection {m : ℕ} [Fact m.Prime]
    (c : ZMod m → ℝ)
    (hnc : ∃ a b : ZMod m, a ≠ 0 ∧ b ≠ 0 ∧ c a ≠ c b) :
    ∀ i j : ZMod m, i ≠ j → ∃ k : ZMod m, k ≠ i ∧ k ≠ j ∧ c (k - i) ≠ c (k - j) := by
  intro i j hij
  by_contra h
  push Not at h
  set s : ZMod m := j - i
  have hs : s ≠ 0 := sub_ne_zero.mpr hij.symm
  have hstep : ∀ r : ℕ, 1 ≤ r → r < m → c ((r : ZMod m) * s) = c s := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro hr1 hrm
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hr_ge : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hr_lt : r < m := by omega
        let k : ZMod m := i + ((r + 1 : ℕ) : ZMod m) * s
        have hki : k - i = ((r + 1 : ℕ) : ZMod m) * s := by simp [k]
        have hkj : k - j = (r : ZMod m) * s := by
          simp only [k, s, Nat.cast_add, Nat.cast_one]
          ring
        have hr1_ne : ((r + 1 : ℕ) : ZMod m) ≠ 0 := by
          intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          have := Nat.le_of_dvd (by omega) h0
          omega
        have hr_ne : (r : ZMod m) ≠ 0 := by
          intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          have := Nat.le_of_dvd (by omega) h0
          omega
        have hk_ne_i : k ≠ i := by
          rw [← sub_ne_zero, hki]
          exact mul_ne_zero hr1_ne hs
        have hk_ne_j : k ≠ j := by
          rw [← sub_ne_zero, hkj]
          exact mul_ne_zero hr_ne hs
        have heq := h k hk_ne_i hk_ne_j
        rw [hki, hkj] at heq
        exact heq.trans (ih hr_ge hr_lt)
  have hall : ∀ x : ZMod m, x ≠ 0 → c x = c s := by
    intro x hx
    let q : ZMod m := x * s⁻¹
    have hq_ne : q ≠ 0 := mul_ne_zero hx (inv_ne_zero hs)
    have hq_pos : 1 ≤ q.val := by
      by_contra hle
      have h0 : q.val = 0 := by omega
      apply hq_ne
      rw [← ZMod.natCast_zmod_val q, h0, Nat.cast_zero]
    have hq_lt : q.val < m := ZMod.val_lt q
    have hxq : x = ((q.val : ℕ) : ZMod m) * s := by
      rw [ZMod.natCast_zmod_val]
      simp [q, hs]
    rw [hxq]
    exact hstep q.val hq_pos hq_lt
  obtain ⟨a, b, ha, hb, hab⟩ := hnc
  exact hab ((hall a ha).trans (hall b hb).symm)

/-! ### Convolution Algebra and Fourier Bridge on ZMod m -/

def conv {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  ∑ r : ZMod m, u r * v (k - r)

lemma conv_even {m : ℕ} [NeZero m] {u v : ZMod m → ℝ}
    (hu : ∀ k, u (-k) = u k) (hv : ∀ k, v (-k) = v k) :
    ∀ k, conv u v (-k) = conv u v k := by
  intro k
  unfold conv
  rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [Equiv.neg_apply, hu r]
  have hsub : -k - -r = -(k - r) := by ring
  rw [hsub, hv (k - r)]

noncomputable def zmodChar (m : ℕ) (k j : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val * j.val : ℕ) : ℂ) / (m : ℂ))

lemma zmodChar_eq_exp_mul (m : ℕ) [NeZero m] (k j : ZMod m) :
    zmodChar m k j = Complex.exp (2 * Real.pi * Complex.I * ((k * j).val : ℂ) / (m : ℂ)) := by
  unfold zmodChar
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [ZMod.val_mul]
  have hdiv : (k.val * j.val : ℕ) = (k.val * j.val) % m + m * ((k.val * j.val) / m) :=
    (Nat.mod_add_div _ _).symm
  conv_lhs => rw [hdiv]
  push_cast
  have hsplit : 2 * ↑Real.pi * Complex.I * (↑(k.val * j.val % m) + ↑m * ↑(k.val * j.val / m)) / ↑m =
      2 * ↑Real.pi * Complex.I * ↑(k.val * j.val % m) / ↑m +
      ↑(k.val * j.val / m) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hm]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma zmodChar_zero_left (m : ℕ) (j : ZMod m) : zmodChar m 0 j = 1 := by
  simp [zmodChar]

lemma zmodChar_zero_right (m : ℕ) (k : ZMod m) : zmodChar m k 0 = 1 := by
  simp [zmodChar]

lemma zmodChar_add_left (m : ℕ) [NeZero m] (k₁ k₂ j : ZMod m) :
    zmodChar m (k₁ + k₂) j = zmodChar m k₁ j * zmodChar m k₂ j := by
  rw [zmodChar_eq_exp_mul, zmodChar_eq_exp_mul, zmodChar_eq_exp_mul, ← Complex.exp_add]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmul : (k₁ + k₂) * j = k₁ * j + k₂ * j := add_mul k₁ k₂ j
  rw [hmul, ZMod.val_add]
  have hdiv : (k₁ * j).val + (k₂ * j).val =
      ((k₁ * j).val + (k₂ * j).val) % m + m * (((k₁ * j).val + (k₂ * j).val) / m) :=
    (Nat.mod_add_div _ _).symm
  have hdivC : ((k₁ * j).val : ℂ) + ((k₂ * j).val : ℂ) =
      ↑(((k₁ * j).val + (k₂ * j).val) % m) + ↑m * ↑(((k₁ * j).val + (k₂ * j).val) / m) := by
    exact_mod_cast hdiv
  have hsplit : 2 * ↑Real.pi * Complex.I * ↑(k₁ * j).val / ↑m +
      2 * ↑Real.pi * Complex.I * ↑(k₂ * j).val / ↑m =
      2 * ↑Real.pi * Complex.I * ↑(((k₁ * j).val + (k₂ * j).val) % m) / ↑m +
      ↑(((k₁ * j).val + (k₂ * j).val) / m) * (2 * ↑Real.pi * Complex.I) := by
    rw [← add_div, ← mul_add, hdivC]
    field_simp [hm]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma zmodChar_add_right (m : ℕ) [NeZero m] (k j₁ j₂ : ZMod m) :
    zmodChar m k (j₁ + j₂) = zmodChar m k j₁ * zmodChar m k j₂ := by
  have hcomm : ∀ a b : ZMod m, zmodChar m a b = zmodChar m b a := by
    intro a b; simp [zmodChar, mul_comm]
  rw [hcomm k (j₁ + j₂), zmodChar_add_left, hcomm j₁ k, hcomm j₂ k]

lemma zmodChar_neg_left (m : ℕ) [NeZero m] (k j : ZMod m) :
    zmodChar m (-k) j = (zmodChar m k j)⁻¹ := by
  have h := zmodChar_add_left m (-k) k j
  rw [neg_add_cancel, zmodChar_zero_left] at h
  exact eq_inv_of_mul_eq_one_left h.symm

lemma zmodChar_neg_right (m : ℕ) [NeZero m] (k j : ZMod m) :
    zmodChar m k (-j) = (zmodChar m k j)⁻¹ := by
  have h := zmodChar_add_right m k (-j) j
  rw [neg_add_cancel, zmodChar_zero_right] at h
  exact eq_inv_of_mul_eq_one_left h.symm

lemma zmodChar_sub_right (m : ℕ) [NeZero m] (k j₁ j₂ : ZMod m) :
    zmodChar m k (j₁ - j₂) = zmodChar m k j₁ * (zmodChar m k j₂)⁻¹ := by
  rw [sub_eq_add_neg, zmodChar_add_right, zmodChar_neg_right]

lemma zmodChar_norm (m : ℕ) (k j : ZMod m) : ‖zmodChar m k j‖ = 1 := by
  unfold zmodChar
  have h : 2 * ↑Real.pi * Complex.I * ↑(k.val * j.val) / ↑m =
      ↑(2 * Real.pi * ((k.val * j.val : ℕ) : ℝ) / (m : ℝ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma zmodChar_conj (m : ℕ) [NeZero m] (k j : ZMod m) :
    starRingEnd ℂ (zmodChar m k j) = zmodChar m (-k) j := by
  rw [zmodChar_neg_left]
  have hnorm : ‖zmodChar m k j‖ = 1 := zmodChar_norm m k j
  have hmul : zmodChar m k j * starRingEnd ℂ (zmodChar m k j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

lemma sum_zmodChar_eq (m : ℕ) [NeZero m] (k : ZMod m) :
    ∑ j : ZMod m, zmodChar m k j = if k = 0 then (m : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [zmodChar_zero_left]
  · have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 1 := by
        have := NeZero.ne m; omega
      subst hm1
      exact hk (Subsingleton.elim k 0)
    have : Fact (1 < m) := ⟨hm_gt1⟩
    have hne : zmodChar m k 1 ≠ 1 := by
      unfold zmodChar
      rw [ZMod.val_one, mul_one]
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : ((k.val : ℕ) : ℂ) = (t : ℂ) * (m : ℂ) := by
        have h' : 2 * ↑Real.pi * Complex.I * ↑k.val = ↑t * (2 * ↑Real.pi * Complex.I) * ↑m := by
          have := congrArg (· * (m : ℂ)) ht
          simpa [div_mul_cancel₀ _ hm] using this
        have h'' : 2 * ↑Real.pi * Complex.I * ↑k.val = 2 * ↑Real.pi * Complex.I * (↑t * ↑m) := by
          linear_combination h'
        exact mul_left_cancel₀ h2piI h''
      have hZ : (k.val : ℤ) = t * (m : ℤ) := by exact_mod_cast hmul
      have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun hv => hk (by rw [← ZMod.natCast_zmod_val k, hv]; simp))
      have hlt : k.val < m := ZMod.val_lt k
      have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
      have ht_pos : 0 < t := by nlinarith
      nlinarith
    have hshift : (∑ j : ZMod m, zmodChar m k j) * zmodChar m k 1 =
        ∑ j : ZMod m, zmodChar m k j := by
      rw [Finset.sum_mul]
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod m))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [zmodChar_add_right]
    have hzero : (∑ j : ZMod m, zmodChar m k j) * (zmodChar m k 1 - 1) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne)

/-- Real inverse Fourier transform of an even function u : ZMod m → ℝ. -/
noncomputable def idftReal {m : ℕ} [NeZero m] (u : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  (∑ k : ZMod m, (u k : ℂ) * zmodChar m k j).re

lemma idft_ofReal {m : ℕ} [NeZero m] {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) (j : ZMod m) :
    ((idftReal u j : ℝ) : ℂ) = ∑ k : ZMod m, (u k : ℂ) * zmodChar m k j := by
  let S : ℂ := ∑ k : ZMod m, (u k : ℂ) * zmodChar m k j
  have hconj : starRingEnd ℂ S = S := by
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, zmodChar_conj]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [hu k]
  have him : S.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  unfold idftReal
  change (S.re : ℂ) = S
  apply Complex.ext
  · simp
  · simp [him]

lemma idftReal_even {m : ℕ} [NeZero m] {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) (j : ZMod m) :
    idftReal u (-j) = idftReal u j := by
  have h1 : ((idftReal u (-j) : ℝ) : ℂ) = ((idftReal u j : ℝ) : ℂ) := by
    rw [idft_ofReal hu (-j), idft_ofReal hu j]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Equiv.neg_apply, hu k, zmodChar_neg_left, zmodChar_neg_right, inv_inv]
  exact_mod_cast h1

lemma idftReal_zero {m : ℕ} [NeZero m] (u : ZMod m → ℝ) :
    idftReal u 0 = ∑ k : ZMod m, u k := by
  unfold idftReal
  simp [zmodChar_zero_right]

lemma abs_idftReal_le {m : ℕ} [NeZero m] (u : ZMod m → ℝ) (j : ZMod m) :
    |idftReal u j| ≤ ∑ k : ZMod m, |u k| := by
  unfold idftReal
  calc |(∑ k : ZMod m, (u k : ℂ) * zmodChar m k j).re|
      ≤ ‖∑ k : ZMod m, (u k : ℂ) * zmodChar m k j‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ k : ZMod m, ‖(u k : ℂ) * zmodChar m k j‖ := norm_sum_le _ _
    _ = ∑ k : ZMod m, |u k| := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, zmodChar_norm, mul_one]

lemma idftReal_mul {m : ℕ} [NeZero m] {u v : ZMod m → ℝ}
    (hu : ∀ k, u (-k) = u k) (hv : ∀ k, v (-k) = v k) (j : ZMod m) :
    idftReal u j * idftReal v j = idftReal (conv u v) j := by
  have h : (((idftReal u j * idftReal v j : ℝ) : ℂ)) = ((idftReal (conv u v) j : ℝ) : ℂ) := by
    push_cast
    rw [idft_ofReal hu, idft_ofReal hv, idft_ofReal (conv_even hu hv)]
    rw [Finset.sum_mul_sum]
    simp only [conv, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft r)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [Equiv.coe_addLeft, add_sub_cancel_left, zmodChar_add_left]
    ring
  exact_mod_cast h

lemma dft_idftReal {m : ℕ} [NeZero m] {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) (k : ZMod m) :
    ∑ j : ZMod m, (idftReal u j : ℂ) * zmodChar m (-k) j = (m : ℂ) * (u k : ℂ) := by
  simp_rw [idft_ofReal hu, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ r : ZMod m, ∑ j : ZMod m, (u r : ℂ) * zmodChar m r j * zmodChar m (-k) j
      = ∑ r : ZMod m, (u r : ℂ) * ∑ j : ZMod m, zmodChar m (r - k) j := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [sub_eq_add_neg, zmodChar_add_left]
        ring
    _ = ∑ r : ZMod m, (u r : ℂ) * (if r - k = 0 then (m : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun r _ => by rw [sum_zmodChar_eq])
    _ = (m : ℂ) * (u k : ℂ) := by
        have h : ∀ r : ZMod m, (r - k = 0) ↔ (r = k) := fun r => sub_eq_zero
        simp [h, mul_comm]

/-- Main Fourier Bridge Theorem: any even solution of the fixed-point equations on ZMod m
    with the four elementary side inequalities yields a Morley simplex with no reflections. -/
theorem circulant_of_fixedPt {n : ℕ} (hm_prime : (n + 1).Prime) (hn6 : 6 ≤ n)
    (a : ℝ) (u : ZMod (n + 1) → ℝ)
    (heven : ∀ k, u (-k) = u k)
    (hfp0 : 1 + ((n + 1 : ℕ) : ℝ) * phi a - phi (a + (∑ k, u k) / (n + 1 : ℝ)) +
      ((3 - 3 * a ^ 2) / 2) * u 0 +
      ((-3 * a / 2) / (n + 1 : ℝ)) * conv u u 0 +
      ((-1 / 2) / ((n + 1 : ℝ) ^ 2)) * conv (conv u u) u 0 = 0)
    (hfp_ne : ∀ k : ZMod (n + 1), k ≠ 0 →
      ((3 - 3 * a ^ 2) / 2) * u k +
      ((-3 * a / 2) / (n + 1 : ℝ)) * conv u u k +
      ((-1 / 2) / ((n + 1 : ℝ) ^ 2)) * conv (conv u u) u k =
      ((a + (∑ r, u r) / (n + 1 : ℝ) + 2) / 2) *
        (2 * (1 - (a + (∑ r, u r) / (n + 1 : ℝ))) * u k + (u k) ^ 2))
    (hs_pos : 0 < (a + (∑ r, u r) / (n + 1 : ℝ) + 2) / 2)
    (hK_lo : 1 < a - (∑ k, |u k|) / (n + 1 : ℝ))
    (hK_hi : a + (∑ k, |u k|) / (n + 1 : ℝ) < 2)
    (hlam0_pos : 0 < 1 + (n : ℝ) * a + u 0 - (∑ r, u r) / (n + 1 : ℝ))
    (hlam_neg : ∀ k : ZMod (n + 1), k ≠ 0 → 1 - (a + (∑ r, u r) / (n + 1 : ℝ)) + u k < 0)
    (hneq : u 1 ≠ u 2) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  let m : ℕ := n + 1
  have : Fact m.Prime := ⟨hm_prime⟩
  have : NeZero m := ⟨Nat.succ_ne_zero n⟩
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let w : ZMod m → ℝ := idftReal u
  let c : ZMod m → ℝ := fun r => if r = 0 then 1 else a + w r / (m : ℝ)
  let e : Fin (n + 1) ≃ ZMod m := (ZMod.finEquiv m).toEquiv
  let K : ShapeMatrix n := fun i j => c (e i - e j)
  let H : ShapeMatrix n := normalGram K
  let w0 : ℝ := ∑ r : ZMod m, u r
  let y : ℝ := a + w0 / (m : ℝ)
  let s : ℝ := (y + 2) / 2
  have hs_pos' : 0 < s := by
    dsimp only [s, y, w0, m]; push_cast; exact hs_pos
  let d0 : ℝ := Real.sqrt s / 2
  have hd0_pos : 0 < d0 := by dsimp only [d0]; positivity
  have h4d0 : 4 * d0 ^ 2 = s := by
    dsimp only [d0]
    rw [div_pow, Real.sq_sqrt hs_pos'.le]
    ring
  have hc_even : ∀ r : ZMod m, c (-r) = c r := by
    intro r
    dsimp only [c]
    by_cases hr : r = 0
    · simp [hr]
    · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
      simp [hr, hnr, w, idftReal_even heven]
  have hK_sym : ∀ i j, K i j = K j i := by
    intro i j
    dsimp only [K]
    rw [← neg_sub, hc_even]
  have hK_diag : ∀ i, K i i = 1 := by
    intro i; simp [K, c]
  have hK_range : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2 := by
    intro i j hij
    have hne : e i - e j ≠ 0 := sub_ne_zero.mpr (fun h => hij (e.injective h))
    simp only [K, c, hne, ↓reduceIte]
    have habs : |w (e i - e j)| ≤ ∑ k : ZMod m, |u k| := abs_idftReal_le u _
    have hbd := abs_le.mp habs
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlo' : 1 < a - (∑ k, |u k|) / (m : ℝ) := by dsimp only [m]; push_cast; exact hK_lo
    have hhi' : a + (∑ k, |u k|) / (m : ℝ) < 2 := by dsimp only [m]; push_cast; exact hK_hi
    constructor
    · have : -((∑ k, |u k|) / (m : ℝ)) ≤ w (e i - e j) / (m : ℝ) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hbd.1 hm_pos.le
      linarith
    · have : w (e i - e j) / (m : ℝ) ≤ (∑ k, |u k|) / (m : ℝ) :=
        div_le_div_of_nonneg_right hbd.2 hm_pos.le
      linarith
  let lam : ZMod m → ℝ := fun k =>
    if k = 0 then 1 + (n : ℝ) * a + u 0 - w0 / (m : ℝ) else 1 - y + u k
  let mu : ZMod m → ℝ := fun k => if k = 0 then 0 else s * (lam k) ^ 2
  have hK_eig : ∀ k : ZMod m,
      ∑ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r = (lam k : ℂ) := by
    intro k
    have hsum_c : ∑ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r =
        (1 - a - w 0 / (m : ℝ) : ℂ) +
        (a : ℂ) * (∑ r : ZMod m, zmodChar m (-k) r) +
        (1 / (m : ℂ)) * (∑ r : ZMod m, (w r : ℂ) * zmodChar m (-k) r) := by
      have hterm : ∀ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r =
          (if r = 0 then ((1 - a - w 0 / (m : ℝ) : ℝ) : ℂ) else 0) +
          (a : ℂ) * zmodChar m (-k) r +
          (1 / (m : ℂ)) * ((w r : ℂ) * zmodChar m (-k) r) := by
        intro r
        by_cases hr : r = 0
        · subst hr
          simp only [c, ↓reduceIte, zmodChar_zero_right, mul_one, Complex.ofReal_sub,
            Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
          ring
        · simp only [c, hr, ↓reduceIte, zero_add, Complex.ofReal_add, Complex.ofReal_div,
            Complex.ofReal_natCast]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_ite_eq']
    rw [hsum_c, sum_zmodChar_eq, dft_idftReal heven]
    have hdivm : (1 / (m : ℂ)) * ((m : ℂ) * (u k : ℂ)) = (u k : ℂ) := by
      field_simp [hmC]
    rw [hdivm]
    have hw0 : w 0 = w0 := idftReal_zero u
    rw [hw0]
    by_cases hk : k = 0
    · subst hk
      simp only [neg_zero, ↓reduceIte, lam]
      have hm_n : (m : ℂ) = (n : ℂ) + 1 := by simp [m]
      rw [hm_n]
      push_cast
      ring
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp only [hnk, hk, ↓reduceIte, lam, y]
      push_cast
      ring
  have hH_eig : ∀ k : ZMod m,
      ∑ r : ZMod m, (phi (c r) : ℂ) * zmodChar m (-k) r = (mu k : ℂ) := by
    intro k
    let p0 : ℝ := phi a
    let p1 : ℝ := (3 - 3 * a ^ 2) / 2
    let p2 : ℝ := -3 * a / 2
    let p3 : ℝ := -1 / 2
    have hw2 : ∀ r, (w r) ^ 2 = idftReal (conv u u) r := by
      intro r; rw [sq, idftReal_mul heven heven]
    have hw3 : ∀ r, (w r) ^ 3 = idftReal (conv (conv u u) u) r := by
      intro r
      rw [pow_succ, hw2, idftReal_mul (conv_even heven heven) heven]
    have hterm : ∀ r : ZMod m, (phi (c r) : ℂ) * zmodChar m (-k) r =
        (if r = 0 then ((1 - phi (a + w 0 / (m : ℝ)) : ℝ) : ℂ) else 0) +
        (p0 : ℂ) * zmodChar m (-k) r +
        (p1 / (m : ℂ)) * ((w r : ℂ) * zmodChar m (-k) r) +
        (p2 / ((m : ℂ) ^ 2)) * (((w r) ^ 2 : ℝ) * zmodChar m (-k) r) +
        (p3 / ((m : ℂ) ^ 3)) * (((w r) ^ 3 : ℝ) * zmodChar m (-k) r) := by
      intro r
      by_cases hr : r = 0
      · subst hr
        have hphi1 : phi 1 = 1 := by unfold phi; norm_num
        have htyC := congrArg ((↑) : ℝ → ℂ) (phi_taylor a (w 0 / (m : ℝ)))
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_pow, Complex.ofReal_natCast] at htyC
        simp only [c, ↓reduceIte, hphi1, zmodChar_zero_right, mul_one, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_pow]
        rw [htyC]
        dsimp only [p0, p1, p2, p3]
        push_cast
        ring
      · simp only [c, hr, ↓reduceIte, zero_add]
        have htyC := congrArg ((↑) : ℝ → ℂ) (phi_taylor a (w r / (m : ℝ)))
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_pow, Complex.ofReal_natCast] at htyC
        rw [htyC]
        dsimp only [p0, p1, p2, p3]
        push_cast
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_zmodChar_eq]
    have h1 : ∑ r : ZMod m, (w r : ℂ) * zmodChar m (-k) r = (m : ℂ) * (u k : ℂ) :=
      dft_idftReal heven k
    have h2 : ∑ r : ZMod m, ((w r ^ 2 : ℝ) : ℂ) * zmodChar m (-k) r =
        (m : ℂ) * (conv u u k : ℂ) := by
      simp_rw [hw2]; exact dft_idftReal (conv_even heven heven) k
    have h3 : ∑ r : ZMod m, ((w r ^ 3 : ℝ) : ℂ) * zmodChar m (-k) r =
        (m : ℂ) * (conv (conv u u) u k : ℂ) := by
      simp_rw [hw3]
      exact dft_idftReal (conv_even (conv_even heven heven) heven) k
    rw [h1, h2, h3]
    have hw0 : w 0 = w0 := idftReal_zero u
    rw [hw0]
    have hsimp : (p1 : ℂ) / (m : ℂ) * ((m : ℂ) * (u k : ℂ)) +
        (p2 : ℂ) / (m : ℂ) ^ 2 * ((m : ℂ) * (conv u u k : ℂ)) +
        (p3 : ℂ) / (m : ℂ) ^ 3 * ((m : ℂ) * (conv (conv u u) u k : ℂ)) =
        (p1 : ℂ) * (u k : ℂ) + ((p2 : ℂ) / (m : ℂ)) * (conv u u k : ℂ) +
        ((p3 : ℂ) / (m : ℂ) ^ 2) * (conv (conv u u) u k : ℂ) := by
      field_simp [hmC]
    by_cases hk : k = 0
    · subst hk
      simp only [neg_zero, ↓reduceIte, mu]
      have hfp0R : 1 + (m : ℝ) * p0 - phi y + p1 * u 0 + (p2 / (m : ℝ)) * conv u u 0 +
          (p3 / (m : ℝ) ^ 2) * conv (conv u u) u 0 = 0 := by
        dsimp only [p0, p1, p2, p3, y, w0, m]; push_cast at hfp0 ⊢; exact hfp0
      have hfp0C := congrArg ((↑) : ℝ → ℂ) hfp0R
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero] at hfp0C
      have hy_eq : a + w0 / (m : ℝ) = y := rfl
      rw [hy_eq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero]
      linear_combination hsimp + hfp0C
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp only [hnk, hk, ↓reduceIte, mu, lam]
      have hfpkR : p1 * u k + (p2 / (m : ℝ)) * conv u u k +
          (p3 / (m : ℝ) ^ 2) * conv (conv u u) u k = s * (2 * (1 - y) * u k + (u k) ^ 2) := by
        dsimp only [p1, p2, p3, s, y, w0, m]; push_cast; exact hfp_ne k hk
      have hfpkC := congrArg ((↑) : ℝ → ℂ) hfpkR
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat] at hfpkC
      have h1subR : 1 - phi y = s * (1 - y) ^ 2 := by
        dsimp only [s]; linear_combination one_sub_phi y
      have h1subC := congrArg ((↑) : ℝ → ℂ) h1subR
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one] at h1subC
      have hy_eq : a + w0 / (m : ℝ) = y := rfl
      rw [hy_eq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_add]
      linear_combination h1subC + hsimp + hfpkC
  -- Prove H = 4 • (K * centeredWeight d * K) via Fourier expansion
  let d : Fin (n + 1) → ℝ := fun _ => d0
  have hK_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (K i j : ℂ) * zmodChar m k (e j) =
        (lam k : ℂ) * zmodChar m k (e i) := by
    intro k i
    rw [← Equiv.sum_comp e.symm]
    simp only [K, Equiv.apply_symm_apply]
    rw [← Equiv.sum_comp (Equiv.subLeft (e i))]
    have hterm : ∀ r : ZMod m, (c (e i - (e i - r)) : ℂ) * zmodChar m k (e i - r) =
        ((c r : ℂ) * zmodChar m (-k) r) * zmodChar m k (e i) := by
      intro r
      rw [sub_sub_cancel, zmodChar_sub_right, zmodChar_neg_left]
      ring
    simp_rw [Equiv.subLeft_apply, hterm, ← Finset.sum_mul, hK_eig]
  have hH_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (H i j : ℂ) * zmodChar m k (e j) =
        (mu k : ℂ) * zmodChar m k (e i) := by
    intro k i
    rw [← Equiv.sum_comp e.symm]
    simp only [H, normalGram, K, Equiv.apply_symm_apply]
    rw [← Equiv.sum_comp (Equiv.subLeft (e i))]
    have hterm : ∀ r : ZMod m, (phi (c (e i - (e i - r))) : ℂ) * zmodChar m k (e i - r) =
        ((phi (c r) : ℂ) * zmodChar m (-k) r) * zmodChar m k (e i) := by
      intro r
      rw [sub_sub_cancel, zmodChar_sub_right, zmodChar_neg_left]
      ring
    simp_rw [Equiv.subLeft_apply]
    have hphi_eq : ∀ r : ZMod m,
        ((3 * c (e i - (e i - r)) - c (e i - (e i - r)) ^ 3) / 2 : ℝ) =
        phi (c (e i - (e i - r))) := fun _ => rfl
    simp_rw [hphi_eq, hterm, ← Finset.sum_mul, hH_eig]
  have hP_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (centerProj n i j : ℂ) * zmodChar m k (e j) =
        (if k = 0 then (0 : ℂ) else 1) * zmodChar m k (e i) := by
    intro k i
    have hterm : ∀ j : Fin (n + 1), (centerProj n i j : ℂ) * zmodChar m k (e j) =
        (if i = j then zmodChar m k (e j) else 0) - (1 / (m : ℂ)) * zmodChar m k (e j) := by
      intro j
      dsimp only [centerProj, m]
      split_ifs with h <;> push_cast <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hsum : ∑ j : Fin (n + 1), zmodChar m k (e j) = if k = 0 then (m : ℂ) else 0 := by
      rw [← Equiv.sum_comp e.symm]
      simp only [Equiv.apply_symm_apply]
      exact sum_zmodChar_eq m k
    rw [hsum]
    split_ifs with hk
    · subst hk
      simp only [zmodChar_zero_left, zero_mul]
      field_simp [hmC]
      ring
    · simp
  have hRHS_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (((4 : ℝ) • (K * centeredWeight d * K)) i j : ℂ) * zmodChar m k (e j) =
        (mu k : ℂ) * zmodChar m k (e i) := by
    intro k i
    have hrew : (4 : ℝ) • (K * centeredWeight d * K) = s • (K * centerProj n * K) := by
      rw [centeredWeight_eq_diag_mul_proj]
      ext a' b'
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, d,
        mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [← h4d0]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => by ring)
    rw [hrew]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Complex.ofReal_mul,
      Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    have hstep1 : ∑ j : Fin (n + 1), ∑ x : Fin (n + 1), ∑ y' : Fin (n + 1),
            (s : ℂ) * ((K i y' : ℂ) * (centerProj n y' x : ℂ) * (K x j : ℂ)) * zmodChar m k (e j) =
        (s : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
            ∑ x : Fin (n + 1), (centerProj n y' x : ℂ) *
              ∑ j : Fin (n + 1), (K x j : ℂ) * zmodChar m k (e j) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hstep1]
    simp_rw [hK_char]
    have hstep2 : (s : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
          ∑ x : Fin (n + 1), (centerProj n y' x : ℂ) * ((lam k : ℂ) * zmodChar m k (e x)) =
        (s : ℂ) * (lam k : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
          ∑ x : Fin (n + 1), (centerProj n y' x : ℂ) * zmodChar m k (e x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hstep2]
    simp_rw [hP_char]
    have hstep3 : (s : ℂ) * (lam k : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
          ((if k = 0 then (0 : ℂ) else 1) * zmodChar m k (e y')) =
        (s : ℂ) * (lam k : ℂ) * (if k = 0 then (0 : ℂ) else 1) *
          ∑ y' : Fin (n + 1), (K i y' : ℂ) * zmodChar m k (e y') := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => by ring)
    rw [hstep3, hK_char]
    by_cases hk : k = 0
    · subst hk; simp [mu]
    · simp only [hk, ↓reduceIte, mu, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have hgram : H = (4 : ℝ) • (K * centeredWeight d * K) := by
    ext i j
    have hC : (H i j : ℂ) = (((4 : ℝ) • (K * centeredWeight d * K)) i j : ℂ) := by
      have hinv : ∀ (A : ShapeMatrix n),
          (m : ℂ) * (A i j : ℂ) =
          ∑ k : ZMod m, (∑ l : Fin (n + 1), (A i l : ℂ) * zmodChar m k (e l)) *
            zmodChar m (-k) (e j) := by
        intro A
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        calc (m : ℂ) * (A i j : ℂ)
            = ∑ l : Fin (n + 1), (A i l : ℂ) * (if e l - e j = 0 then (m : ℂ) else 0) := by
              have hiff : ∀ l : Fin (n + 1), (e l - e j = 0) ↔ (l = j) := by
                intro l; rw [sub_eq_zero]; exact e.injective.eq_iff
              simp [hiff, mul_comm]
          _ = ∑ l : Fin (n + 1), (A i l : ℂ) * ∑ k : ZMod m, zmodChar m k (e l - e j) := by
              refine Finset.sum_congr rfl (fun l _ => ?_)
              have hcomm : ∀ k : ZMod m, zmodChar m k (e l - e j) = zmodChar m (e l - e j) k := by
                intro k; simp [zmodChar, mul_comm]
              simp_rw [hcomm, sum_zmodChar_eq]
          _ = ∑ l : Fin (n + 1), ∑ k : ZMod m, (A i l : ℂ) * zmodChar m k (e l) *
                zmodChar m (-k) (e j) := by
              refine Finset.sum_congr rfl (fun l _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [zmodChar_sub_right, zmodChar_neg_left, mul_assoc]
      have h1 := hinv H
      have h2 := hinv ((4 : ℝ) • (K * centeredWeight d * K))
      simp_rw [hH_char] at h1
      simp_rw [hRHS_char] at h2
      exact mul_left_cancel₀ hmC (h1.trans h2.symm)
    exact_mod_cast hC
  have hK_inj : ∀ v : Fin (n + 1) → ℝ, K.mulVec v = 0 → v = 0 := by
    intro v hv
    have hvC : ∀ k : ZMod m, (lam k : ℂ) * (∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i)) = 0 := by
      intro k
      calc (lam k : ℂ) * (∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i))
          = ∑ i : Fin (n + 1), (v i : ℂ) * ((lam k : ℂ) * zmodChar m k (e i)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i : Fin (n + 1), (v i : ℂ) * ∑ j : Fin (n + 1), (K i j : ℂ) * zmodChar m k (e j) := by
            simp_rw [hK_char]
        _ = ∑ j : Fin (n + 1), (∑ i : Fin (n + 1), (K j i : ℂ) * (v i : ℂ)) * zmodChar m k (e j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
            rw [hK_sym i j]; ring
        _ = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            have hj := congrFun hv j
            have hjC : ∑ i : Fin (n + 1), (K j i : ℂ) * (v i : ℂ) = 0 := by
              exact_mod_cast hj
            rw [hjC, zero_mul]
    have hcoeff0 : ∀ k : ZMod m, ∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i) = 0 := by
      intro k
      have hlam_ne : lam k ≠ 0 := by
        by_cases hk : k = 0
        · subst hk; simp only [lam, ↓reduceIte]
          have hpos' : 0 < 1 + (n : ℝ) * a + u 0 - w0 / (m : ℝ) := by
            dsimp only [w0, m]; push_cast; exact hlam0_pos
          linarith
        · simp only [lam, hk, ↓reduceIte]
          have hneg' : 1 - y + u k < 0 := by
            dsimp only [y, w0, m]; push_cast; exact hlam_neg k hk
          exact hneg'.ne
      exact (mul_eq_zero.mp (hvC k)).resolve_left (Complex.ofReal_ne_zero.mpr hlam_ne)
    ext j
    have hvjC : (m : ℂ) * (v j : ℂ) = 0 := by
      calc (m : ℂ) * (v j : ℂ)
          = ∑ i : Fin (n + 1), (v i : ℂ) * (if e i - e j = 0 then (m : ℂ) else 0) := by
            have hiff : ∀ i : Fin (n + 1), (e i - e j = 0) ↔ (i = j) := by
              intro i; rw [sub_eq_zero]; exact e.injective.eq_iff
            simp [hiff, mul_comm]
        _ = ∑ i : Fin (n + 1), (v i : ℂ) * ∑ k : ZMod m, zmodChar m k (e i - e j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hcomm : ∀ k : ZMod m, zmodChar m k (e i - e j) = zmodChar m (e i - e j) k := by
              intro k; simp [zmodChar, mul_comm]
            simp_rw [hcomm, sum_zmodChar_eq]
        _ = ∑ k : ZMod m, (∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i)) *
              zmodChar m (-k) (e j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
            rw [zmodChar_sub_right, zmodChar_neg_left, mul_assoc]
        _ = 0 := Finset.sum_eq_zero (fun k _ => by rw [hcoeff0 k, zero_mul])
    have : (v j : ℂ) = 0 := (mul_eq_zero.mp hvjC).resolve_left hmC
    exact_mod_cast this
  obtain ⟨hpsd, hrank⟩ := gram_psd_rank hK_sym (fun _ => hd0_pos) hK_inj hgram
  have hK1 : K.mulVec (fun _ => 1) = fun _ => lam 0 := by
    ext i
    have hC := hK_char 0 i
    simp only [zmodChar_zero_left, mul_one] at hC
    have hR : ∑ j : Fin (n + 1), K i j = lam 0 := by exact_mod_cast hC
    simpa [Matrix.mulVec, dotProduct] using hR
  have hH1 : H.mulVec (fun _ => 1) = 0 := gram_mulVec_one_eq_zero hK1 hgram
  have hnc : ∃ a' b' : ZMod m, a' ≠ 0 ∧ b' ≠ 0 ∧ c a' ≠ c b' := by
    by_contra hall
    push Not at hall
    have h1_ne : (1 : ZMod m) ≠ 0 := one_ne_zero
    have h2_ne : (2 : ZMod m) ≠ 0 := by
      intro h0
      have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hconst : ∀ r : ZMod m, r ≠ 0 → c r = c 1 := fun r hr => hall r 1 hr h1_ne
    have hlam_eq : ∀ k : ZMod m, k ≠ 0 → (lam k : ℂ) = (1 - c 1 : ℂ) := by
      intro k hk
      rw [← hK_eig k]
      have hterm : ∀ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r =
          (if r = 0 then ((1 - c 1 : ℝ) : ℂ) else 0) + (c 1 : ℂ) * zmodChar m (-k) r := by
        intro r
        by_cases hr : r = 0
        · subst hr; simp [c, zmodChar_zero_right]
        · simp [hr, hconst r hr]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp [sum_zmodChar_eq, hnk]
    have h12C : (lam 1 : ℂ) = (lam 2 : ℂ) := (hlam_eq 1 h1_ne).trans (hlam_eq 2 h2_ne).symm
    have h12 : lam 1 = lam 2 := by exact_mod_cast h12C
    simp only [lam, h1_ne, h2_ne, ↓reduceIte] at h12
    exact hneq (by linarith)
  have hnoref : NoReflection K := by
    intro i j hij
    have heij : e i ≠ e j := fun h => hij (e.injective h)
    obtain ⟨k0, hki, hkj, hck⟩ := prime_circulant_noReflection c hnc (e i) (e j) heij
    refine ⟨e.symm k0, ?_, ?_, ?_⟩
    · intro h; apply hki; rw [← h, Equiv.apply_symm_apply]
    · intro h; apply hkj; rw [← h, Equiv.apply_symm_apply]
    · dsimp only [K]
      rw [Equiv.apply_symm_apply, ← neg_sub k0 (e i), ← neg_sub k0 (e j), hc_even, hc_even]
      exact hck
  exact ⟨K, ⟨hK_sym, hK_diag, hK_range, hpsd, hrank,
    ⟨fun _ => 1, fun _ => by norm_num, hH1⟩,
    ⟨d, fun _ => hd0_pos, hgram⟩⟩, hnoref⟩

def l1Norm {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : ℝ :=
  ∑ k : ZMod m, |u k|

lemma l1Norm_nonneg {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : 0 ≤ l1Norm u :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma abs_sum_le_l1Norm {m : ℕ} [NeZero m] (u : ZMod m → ℝ) :
    |∑ k : ZMod m, u k| ≤ l1Norm u :=
  Finset.abs_sum_le_sum_abs u Finset.univ

lemma l1Norm_add_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun k _ => abs_add_le (u k) (v k))

lemma l1Norm_sub_comm {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (u - v) = l1Norm (v - u) := by
  unfold l1Norm
  refine Finset.sum_congr rfl (fun k _ => abs_sub_comm (u k) (v k))

lemma l1Norm_conv_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (conv u v) ≤ l1Norm u * l1Norm v := by
  unfold l1Norm conv
  calc ∑ k : ZMod m, |∑ r : ZMod m, u r * v (k - r)|
      ≤ ∑ k : ZMod m, ∑ r : ZMod m, |u r * v (k - r)| :=
        Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ r : ZMod m, ∑ k : ZMod m, |u r| * |v (k - r)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun k _ => abs_mul _ _))
    _ = ∑ r : ZMod m, |u r| * ∑ k : ZMod m, |v (k - r)| := by
        refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
    _ = ∑ r : ZMod m, |u r| * ∑ k : ZMod m, |v k| := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        congr 1
        exact Equiv.sum_comp (Equiv.subRight r) (fun x => |v x|)
    _ = (∑ r : ZMod m, |u r|) * (∑ k : ZMod m, |v k|) := (Finset.sum_mul _ _ _).symm

lemma conv_comm {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) : conv u v = conv v u := by
  ext k
  unfold conv
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp [mul_comm]

lemma conv_sub_left {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv (u - v) w = conv u w - conv v w := by
  ext k
  simp [conv, sub_mul, Finset.sum_sub_distrib]

lemma conv_add_left {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv (u + v) w = conv u w + conv v w := by
  ext k
  simp [conv, add_mul, Finset.sum_add_distrib]

lemma conv_add_right {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv u (v + w) = conv u v + conv u w := by
  rw [conv_comm, conv_add_left, conv_comm v u, conv_comm w u]

lemma conv_sub_right {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv u (v - w) = conv u v - conv u w := by
  rw [conv_comm, conv_sub_left, conv_comm v u, conv_comm w u]

lemma conv_sq_sub {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    conv u u - conv v v = conv (u - v) (u + v) := by
  rw [conv_sub_left, conv_add_right, conv_add_right, conv_comm v u]
  ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma conv_cube_sub {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    conv (conv u u) u - conv (conv v v) v =
      conv (conv u u) (u - v) + conv (conv u v) (u - v) + conv (conv v v) (u - v) := by
  have h1 : conv (conv u u) u - conv (conv v v) v =
      conv (conv u u) (u - v) + conv (conv u u - conv v v) v := by
    rw [conv_sub_right, conv_sub_left]
    ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h2 : conv (conv u u - conv v v) v =
      conv (conv u v) (u - v) + conv (conv v v) (u - v) := by
    rw [conv_sq_sub]
    ext k
    simp only [conv, Pi.add_apply, Pi.sub_apply]
    have hA : ∑ r : ZMod m, (∑ s : ZMod m, (u s - v s) * (u (r - s) + v (r - s))) * v (k - r) =
        ∑ s : ZMod m, (u s - v s) *
          ∑ r : ZMod m, (u (r - s) * v (k - r) + v (r - s) * v (k - r)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => by ring))
    rw [hA]
    have hB : ∀ s : ZMod m,
        ∑ r : ZMod m, (u (r - s) * v (k - r) + v (r - s) * v (k - r)) =
        conv u v (k - s) + conv v v (k - s) := by
      intro s
      rw [Finset.sum_add_distrib]
      congr 1 <;> {
        unfold conv
        rw [← Equiv.sum_comp (Equiv.addRight s)]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        have : k - (t + s) = k - s - t := by ring
        rw [this]
      }
    simp_rw [hB, mul_add, Finset.sum_add_distrib]
    congr 1 <;> {
      rw [← Equiv.sum_comp (Equiv.subLeft k)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
      exact mul_comm _ _
    }
  rw [h1, h2, add_assoc]

lemma l1Norm_conv_sq_sub_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (conv u u - conv v v) ≤ (l1Norm u + l1Norm v) * l1Norm (u - v) := by
  rw [conv_sq_sub]
  calc l1Norm (conv (u - v) (u + v))
      ≤ l1Norm (u - v) * l1Norm (u + v) := l1Norm_conv_le _ _
    _ ≤ l1Norm (u - v) * (l1Norm u + l1Norm v) :=
        mul_le_mul_of_nonneg_left (l1Norm_add_le u v) (l1Norm_nonneg _)
    _ = (l1Norm u + l1Norm v) * l1Norm (u - v) := mul_comm _ _

lemma l1Norm_conv_cube_sub_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (conv (conv u u) u - conv (conv v v) v) ≤
      (l1Norm u ^ 2 + l1Norm u * l1Norm v + l1Norm v ^ 2) * l1Norm (u - v) := by
  rw [conv_cube_sub]
  have h1 := l1Norm_add_le (conv (conv u u) (u - v) + conv (conv u v) (u - v))
    (conv (conv v v) (u - v))
  have h2 := l1Norm_add_le (conv (conv u u) (u - v)) (conv (conv u v) (u - v))
  have ha : l1Norm (conv (conv u u) (u - v)) ≤ l1Norm u ^ 2 * l1Norm (u - v) := by
    calc l1Norm (conv (conv u u) (u - v))
        ≤ l1Norm (conv u u) * l1Norm (u - v) := l1Norm_conv_le _ _
      _ ≤ (l1Norm u * l1Norm u) * l1Norm (u - v) :=
          mul_le_mul_of_nonneg_right (l1Norm_conv_le u u) (l1Norm_nonneg _)
      _ = l1Norm u ^ 2 * l1Norm (u - v) := by ring
  have hb : l1Norm (conv (conv u v) (u - v)) ≤ l1Norm u * l1Norm v * l1Norm (u - v) :=
    (l1Norm_conv_le _ _).trans (mul_le_mul_of_nonneg_right (l1Norm_conv_le u v) (l1Norm_nonneg _))
  have hc : l1Norm (conv (conv v v) (u - v)) ≤ l1Norm v ^ 2 * l1Norm (u - v) := by
    calc l1Norm (conv (conv v v) (u - v))
        ≤ l1Norm (conv v v) * l1Norm (u - v) := l1Norm_conv_le _ _
      _ ≤ (l1Norm v * l1Norm v) * l1Norm (u - v) :=
          mul_le_mul_of_nonneg_right (l1Norm_conv_le v v) (l1Norm_nonneg _)
      _ = l1Norm v ^ 2 * l1Norm (u - v) := by ring
  linarith

/-! ### The Fixed-Point Operator Tmap on ZMod m → ℝ -/

noncomputable def w0Val {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : ℝ := ∑ k : ZMod m, u k

noncomputable def yVal {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) : ℝ :=
  a + w0Val u / (m : ℝ)

noncomputable def sVal {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) : ℝ :=
  (yVal a u + 2) / 2

noncomputable def p1Val (a : ℝ) : ℝ := (3 - 3 * a ^ 2) / 2
noncomputable def p2Val (a : ℝ) : ℝ := -3 * a / 2

noncomputable def denomVal {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) : ℝ :=
  -p1Val a + (yVal a u + 2) * (1 - yVal a u)

noncomputable def Rvec {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  (p2Val a / (m : ℝ)) * conv u u k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv u u) u k

lemma Rvec_even {m : ℕ} [NeZero m] (a : ℝ) {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) :
    ∀ k, Rvec a u (-k) = Rvec a u k := by
  intro k
  unfold Rvec
  rw [conv_even hu hu k, conv_even (conv_even hu hu) hu k]

noncomputable def Tmap {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  if k = 0 then
    -(1 + (m : ℝ) * phi a - phi (yVal a u) + Rvec a u 0) / p1Val a
  else if k = 1 ∨ k = -1 then
    (3 - 3 * a ^ 2) / (yVal a u + 2) - 2 * (1 - yVal a u) + Rvec a u 1 / (sVal a u * u 1)
  else
    (-sVal a u * (u k) ^ 2 + Rvec a u k) / denomVal a u

lemma Tmap_even {m : ℕ} [NeZero m] (a : ℝ) {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) :
    ∀ k, Tmap a u (-k) = Tmap a u k := by
  intro k
  unfold Tmap
  have h1 : (-k = 1 ∨ -k = -1) ↔ (k = 1 ∨ k = -1) := by
    constructor
    · rintro (h | h)
      · right; exact neg_eq_iff_eq_neg.mp h
      · left; exact neg_inj.mp h
    · rintro (rfl | rfl)
      · right; rfl
      · left; simp
  by_cases hk0 : k = 0
  · simp only [hk0, neg_zero, ↓reduceIte]
  · have hnk0 : -k ≠ 0 := neg_ne_zero.mpr hk0
    by_cases hk1 : k = 1 ∨ k = -1
    · have hnk1 : -k = 1 ∨ -k = -1 := h1.mpr hk1
      simp only [hk0, hnk0, hk1, hnk1, ↓reduceIte]
    · have hnk1 : ¬(-k = 1 ∨ -k = -1) := fun h => hk1 (h1.mp h)
      simp only [hk0, hnk0, hk1, hnk1, ↓reduceIte, hu k, Rvec_even a hu k]

lemma Tmap_fixedPt_eqs {m : ℕ} [NeZero m] (a : ℝ) {u : ZMod m → ℝ}
    (heven : ∀ k, u (-k) = u k)
    (hfix : Tmap a u = u)
    (hp1 : p1Val a ≠ 0)
    (hs : sVal a u ≠ 0)
    (hu1 : u 1 ≠ 0)
    (hden : denomVal a u ≠ 0) :
    (1 + (m : ℝ) * phi a - phi (yVal a u) + p1Val a * u 0 + Rvec a u 0 = 0) ∧
    (∀ k : ZMod m, k ≠ 0 →
      p1Val a * u k + Rvec a u k = sVal a u * (2 * (1 - yVal a u) * u k + (u k) ^ 2)) := by
  constructor
  · have h0 := congrFun hfix 0
    simp only [Tmap, ↓reduceIte] at h0
    have hmul := congrArg (· * p1Val a) h0
    rw [div_mul_cancel₀ _ hp1] at hmul
    linarith
  · intro k hk0
    by_cases hk1 : k = 1 ∨ k = -1
    · have h1_eq : Tmap a u 1 = u 1 := congrFun hfix 1
      have h1_ne0 : (1 : ZMod m) ≠ 0 := by
        rcases hk1 with rfl | rfl
        · exact hk0
        · exact fun h => hk0 (by simp [h])
      simp only [Tmap, h1_ne0, ↓reduceIte, true_or] at h1_eq
      have hy2 : yVal a u + 2 ≠ 0 := by
        intro h; apply hs; simp [sVal, h]
      have h1_res : p1Val a * u 1 + Rvec a u 1 =
          sVal a u * (2 * (1 - yVal a u) * u 1 + (u 1) ^ 2) := by
        have hmul := congrArg (· * (sVal a u * u 1)) h1_eq
        dsimp only [sVal, p1Val] at hmul ⊢
        field_simp [hy2, hu1] at hmul ⊢
        linarith
      rcases hk1 with rfl | rfl
      · exact h1_res
      · rw [heven 1, Rvec_even a heven 1]
        exact h1_res
    · have hk_eq := congrFun hfix k
      simp only [Tmap, hk0, hk1, ↓reduceIte] at hk_eq
      have hmul := congrArg (· * denomVal a u) hk_eq
      rw [div_mul_cancel₀ _ hden] at hmul
      have hden_eq : denomVal a u = -p1Val a + 2 * sVal a u * (1 - yVal a u) := by
        unfold denomVal sVal; ring
      rw [hden_eq] at hmul
      linarith

/-! ### Splitting Sums on ZMod m for odd m ≥ 7 -/

lemma zmod_one_ne_zero {m : ℕ} (hm : 7 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

lemma zmod_ne_neg_of_odd {m : ℕ} [NeZero m] (hodd : Odd m) {k : ZMod m} (hk : k ≠ 0) :
    k ≠ -k := by
  intro heq
  have h2k : (2 : ZMod m) * k = 0 := by
    have : k + k = 0 := by
      calc k + k = -k + k := by rw [← heq]
        _ = 0 := neg_add_cancel k
    linear_combination this
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hodd
  have h2u : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hcop
  exact hk (h2u.mul_right_eq_zero.mp h2k)

lemma zmod_one_ne_neg_one {m : ℕ} (hm : 7 ≤ m) : (1 : ZMod m) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    have : (1 : ZMod m) + 1 = 0 := by
      calc (1 : ZMod m) + 1 = -1 + 1 := by rw [← h]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h2)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

def tailSet (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun k => k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1)

lemma sum_split_even {m : ℕ} [NeZero m] (hm : 7 ≤ m) (f : ZMod m → ℝ)
    (heven : ∀ k, f (-k) = f k) :
    ∑ k : ZMod m, f k = f 0 + 2 * f 1 + ∑ k ∈ tailSet m, f k := by
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm
  have hn0 : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr h10
  have hdisj : Disjoint ({0, 1, -1} : Finset (ZMod m)) (tailSet m) := by
    rw [Finset.disjoint_left]
    intro x hx hxt
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hxt.1 rfl
    · exact hxt.2.1 rfl
    · exact hxt.2.2 rfl
  have hunion : ({0, 1, -1} : Finset (ZMod m)) ∪ tailSet m = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, tailSet,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  rw [← hunion, Finset.sum_union hdisj]
  have hhead : ∑ k ∈ ({0, 1, -1} : Finset (ZMod m)), f k = f 0 + 2 * f 1 := by
    rw [Finset.sum_insert (by simp [h10.symm, hn0.symm])]
    rw [Finset.sum_insert (by simp [h1n])]
    rw [Finset.sum_singleton, heven 1]
    ring
  rw [hhead]

lemma pair_abs_le_l1Norm {m : ℕ} [NeZero m] {f : ZMod m → ℝ}
    (heven : ∀ k, f (-k) = f k) (k : ZMod m) (hkn : k ≠ -k) :
    2 * |f k| ≤ l1Norm f := by
  unfold l1Norm
  have hsub : ({k, -k} : Finset (ZMod m)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |f j|) hsub
    (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_pair hkn, heven k] at hle
  linarith

/-! ### General Elementary Contraction Theorem for Tmap on B_1(u₀, ρ) -/

theorem Tmap_lipschitz_on_ball {m : ℕ} [NeZero m] (hm : 7 ≤ m) (hm_odd : Odd m)
    (a : ℝ) (ha : 1 ≤ a)
    (u₀ : ZMod m → ℝ) (hu₀_even : ∀ k, u₀ (-k) = u₀ k)
    (ρ : ℝ) (_hρ : 0 < ρ)
    (y_lo y_hi U u1_lo u1_hi denom_lo M2 S2_sq R_max R1_twice_max L : ℝ)
    (hylo_ge1 : 1 ≤ y_lo) (hylo_le : y_lo ≤ y_hi)
    (hy_lo_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → y_lo ≤ yVal a u)
    (hy_hi_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → yVal a u ≤ y_hi)
    (hU_bd : l1Norm u₀ + ρ ≤ U)
    (hu1_lo_pos : 0 < u1_lo)
    (hu1_lo_bd : u1_lo ≤ |u₀ 1| - ρ / 2)
    (hu1_hi_bd : |u₀ 1| + ρ / 2 ≤ u1_hi)
    (hden_pos : 0 < denom_lo)
    (hden_bd : denom_lo ≤ -p1Val a + (y_hi + 2) * (1 - y_hi))
    (hM2_nn : 0 ≤ M2)
    (hM2_bd : ∀ k ∈ tailSet m, |u₀ k| + ρ / 2 ≤ M2)
    (hS2_bd : M2 * ((∑ k ∈ tailSet m, |u₀ k|) + ρ) ≤ S2_sq)
    (hR_max_bd : (3 * a / (2 * (m : ℝ))) * U ^ 2 + (1 / (2 * (m : ℝ) ^ 2)) * U ^ 3 ≤ R_max)
    (hR1_bd : ∀ v, (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ → 2 * |Rvec a v 1| ≤ R1_twice_max)
    (hp1_ge3 : 3 ≤ -p1Val a)
    (hL_bd :
      let s_lo := (y_lo + 2) / 2
      let s_hi := (y_hi + 2) / 2
      let L_s := (1 : ℝ) / (2 * (m : ℝ))
      let L_den := (1 + 2 * y_hi) / (m : ℝ)
      let L_g0m := ((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)
      let L_R := (3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)
      let L1_lead := ((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)
      let R_w := max ((1 : ℝ) / 3) (max (1 / (s_lo * u1_lo)) (1 / denom_lo))
      let L_comm := L_g0m / (-p1Val a) + 2 * L1_lead +
          R1_twice_max * L_s * u1_hi / (s_lo * u1_lo) ^ 2 +
          L_s * S2_sq / denom_lo +
          (s_hi * S2_sq + R_max) * L_den / denom_lo ^ 2 +
          R_w * L_R
      let L_D1 := R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2
      let L_D2 := s_hi * (2 * M2) / denom_lo
      L_comm + max L_D1 L_D2 ≤ L) :
    ∀ u v, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ →
           (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ →
           l1Norm (Tmap a u - Tmap a v) ≤ L * l1Norm (u - v) := by
  intro u v hu_ev hu_ball hv_ev hv_ball
  revert hL_bd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hp1_pos : 0 < -p1Val a := by linarith only [hp1_ge3]
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm
  set D : ℝ := l1Norm (u - v)
  have hD_nn : 0 ≤ D := l1Norm_nonneg _
  have hu_norm : l1Norm u ≤ U := by
    have h1 : l1Norm u ≤ l1Norm (u - u₀) + l1Norm u₀ := by
      have h := l1Norm_add_le (u - u₀) u₀
      simpa using h
    linarith only [h1, hu_ball, hU_bd]
  have hv_norm : l1Norm v ≤ U := by
    have h1 : l1Norm v ≤ l1Norm (v - u₀) + l1Norm u₀ := by
      have h := l1Norm_add_le (v - u₀) u₀
      simpa using h
    linarith only [h1, hv_ball, hU_bd]
  have hU_nn : 0 ≤ U := le_trans (l1Norm_nonneg u) hu_norm
  set yu := yVal a u
  set yv := yVal a v
  have hyu_lo : y_lo ≤ yu := hy_lo_bd u hu_ev hu_ball
  have hyu_hi : yu ≤ y_hi := hy_hi_bd u hu_ev hu_ball
  have hyv_lo : y_lo ≤ yv := hy_lo_bd v hv_ev hv_ball
  have hyv_hi : yv ≤ y_hi := hy_hi_bd v hv_ev hv_ball
  have hy_diff : |yu - yv| ≤ D / (m : ℝ) := by
    have hsub : yu - yv = (∑ k : ZMod m, (u k - v k)) / (m : ℝ) := by
      dsimp only [yu, yv, yVal, w0Val]
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub, abs_div, abs_of_pos hm_pos]
    exact div_le_div_of_nonneg_right (abs_sum_le_l1Norm (u - v)) hm_pos.le
  set s_lo := (y_lo + 2) / 2
  set s_hi := (y_hi + 2) / 2
  have hs_lo_pos : 0 < s_lo := by dsimp only [s_lo]; linarith only [hylo_ge1]
  have hs_hi_pos : 0 < s_hi := by dsimp only [s_hi]; linarith only [hylo_ge1, hylo_le]
  have hsu_lo : s_lo ≤ sVal a u := by dsimp only [s_lo, sVal]; linarith only [hyu_lo]
  have hsu_hi : sVal a u ≤ s_hi := by dsimp only [s_hi, sVal]; linarith only [hyu_hi]
  have hsv_lo : s_lo ≤ sVal a v := by dsimp only [s_lo, sVal]; linarith only [hyv_lo]
  have hsv_hi : sVal a v ≤ s_hi := by dsimp only [s_hi, sVal]; linarith only [hyv_hi]
  have hs_diff : |sVal a u - sVal a v| ≤ (1 / (2 * (m : ℝ))) * D := by
    have hsub : sVal a u - sVal a v = (yu - yv) / 2 := by dsimp only [sVal, yu, yv]; ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := div_le_div_of_nonneg_right hy_diff (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : D / (m : ℝ) / 2 = (1 / (2 * (m : ℝ))) * D := by ring
    linarith only [h1, h2]
  have hdenu_lo : denom_lo ≤ denomVal a u := by
    have hquad : (y_hi + 2) * (1 - y_hi) ≤ (yu + 2) * (1 - yu) := by
      nlinarith only [hylo_ge1, hyu_lo, hyu_hi]
    dsimp only [denomVal]; linarith only [hden_bd, hquad]
  have hdenv_lo : denom_lo ≤ denomVal a v := by
    have hquad : (y_hi + 2) * (1 - y_hi) ≤ (yv + 2) * (1 - yv) := by
      nlinarith only [hylo_ge1, hyv_lo, hyv_hi]
    dsimp only [denomVal]; linarith only [hden_bd, hquad]
  have hden_diff : |denomVal a u - denomVal a v| ≤ ((1 + 2 * y_hi) / (m : ℝ)) * D := by
    have hsub : denomVal a u - denomVal a v = (yv - yu) * (1 + yu + yv) := by
      dsimp only [denomVal, yu, yv]; ring
    rw [hsub, abs_mul, abs_sub_comm yv yu]
    have h1 : |1 + yu + yv| ≤ 1 + 2 * y_hi := by
      rw [abs_of_nonneg (by linarith only [hylo_ge1, hyu_lo, hyv_lo])]
      linarith only [hyu_hi, hyv_hi]
    calc |yu - yv| * |1 + yu + yv|
        ≤ (D / (m : ℝ)) * (1 + 2 * y_hi) :=
          mul_le_mul hy_diff h1 (abs_nonneg _) (div_nonneg hD_nn hm_pos.le)
      _ = ((1 + 2 * y_hi) / (m : ℝ)) * D := by ring
  have hphi_diff : |phi yu - phi yv| ≤ (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) * D := by
    have hsub : phi yu - phi yv = (yv - yu) * ((yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2) := by
      unfold phi; ring
    rw [hsub, abs_mul, abs_sub_comm yv yu]
    have h1 : 0 ≤ (yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2 := by
      nlinarith only [hylo_ge1, hyu_lo, hyv_lo]
    have h2 : (yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2 ≤ (3 * y_hi ^ 2 - 3) / 2 := by
      nlinarith only [hylo_ge1, hyu_lo, hyu_hi, hyv_lo, hyv_hi]
    rw [abs_of_nonneg h1]
    calc |yu - yv| * ((yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2)
        ≤ (D / (m : ℝ)) * ((3 * y_hi ^ 2 - 3) / 2) :=
          mul_le_mul hy_diff h2 h1 (div_nonneg hD_nn hm_pos.le)
      _ = (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) * D := by ring
  have hu1_diff0 : 2 * |u 1 - u₀ 1| ≤ ρ := by
    have hev : ∀ k, (u - u₀) (-k) = (u - u₀) k := fun k => by
      simp only [Pi.sub_apply, hu_ev k, hu₀_even k]
    exact (pair_abs_le_l1Norm hev 1 h1n).trans hu_ball
  have hv1_diff0 : 2 * |v 1 - u₀ 1| ≤ ρ := by
    have hev : ∀ k, (v - u₀) (-k) = (v - u₀) k := fun k => by
      simp only [Pi.sub_apply, hv_ev k, hu₀_even k]
    exact (pair_abs_le_l1Norm hev 1 h1n).trans hv_ball
  have hu1_lo' : u1_lo ≤ |u 1| := by
    have h := abs_sub_abs_le_abs_sub (u₀ 1) (u 1); rw [abs_sub_comm] at h
    linarith only [h, hu1_diff0, hu1_lo_bd]
  have hv1_lo' : u1_lo ≤ |v 1| := by
    have h := abs_sub_abs_le_abs_sub (u₀ 1) (v 1); rw [abs_sub_comm] at h
    linarith only [h, hv1_diff0, hu1_lo_bd]
  have hu1_hi' : |u 1| ≤ u1_hi := by
    have h := abs_sub_abs_le_abs_sub (u 1) (u₀ 1)
    linarith only [h, hu1_diff0, hu1_hi_bd]
  have hR_norm_v : l1Norm (Rvec a v) ≤ R_max := by
    have hp2_abs : |p2Val a / (m : ℝ)| = 3 * a / (2 * (m : ℝ)) := by
      dsimp only [p2Val]
      have : -3 * a / 2 / (m : ℝ) = -(3 * a / (2 * (m : ℝ))) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hp3_abs : |(-1 / 2 : ℝ) / ((m : ℝ) ^ 2)| = 1 / (2 * (m : ℝ) ^ 2) := by
      have : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = -(1 / (2 * (m : ℝ) ^ 2)) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hsum : l1Norm (Rvec a v) ≤ (3 * a / (2 * (m : ℝ))) * l1Norm (conv v v) +
        (1 / (2 * (m : ℝ) ^ 2)) * l1Norm (conv (conv v v) v) := by
      unfold l1Norm Rvec
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      calc |(p2Val a / (m : ℝ)) * conv v v k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v k|
          ≤ |(p2Val a / (m : ℝ)) * conv v v k| + |((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v k| :=
            abs_add_le _ _
        _ = (3 * a / (2 * (m : ℝ))) * |conv v v k| +
            (1 / (2 * (m : ℝ) ^ 2)) * |conv (conv v v) v k| := by
            rw [abs_mul, abs_mul, hp2_abs, hp3_abs]
    have h2 : l1Norm (conv v v) ≤ U ^ 2 := by
      calc l1Norm (conv v v) ≤ l1Norm v * l1Norm v := l1Norm_conv_le v v
        _ ≤ U * U := mul_le_mul hv_norm hv_norm (l1Norm_nonneg v) hU_nn
        _ = U ^ 2 := by ring
    have h3 : l1Norm (conv (conv v v) v) ≤ U ^ 3 := by
      calc l1Norm (conv (conv v v) v) ≤ l1Norm (conv v v) * l1Norm v := l1Norm_conv_le _ _
        _ ≤ U ^ 2 * U := mul_le_mul h2 hv_norm (l1Norm_nonneg v) (sq_nonneg U)
        _ = U ^ 3 := by ring
    have hc1 : 0 ≤ 3 * a / (2 * (m : ℝ)) := by positivity
    have hc2 : 0 ≤ 1 / (2 * (m : ℝ) ^ 2) := by positivity
    nlinarith only [hsum, h2, h3, hR_max_bd, hc1, hc2]
  have hR_lip : l1Norm (Rvec a u - Rvec a v) ≤
      ((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D := by
    have hp2_abs : |p2Val a / (m : ℝ)| = 3 * a / (2 * (m : ℝ)) := by
      dsimp only [p2Val]
      have : -3 * a / 2 / (m : ℝ) = -(3 * a / (2 * (m : ℝ))) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hp3_abs : |(-1 / 2 : ℝ) / ((m : ℝ) ^ 2)| = 1 / (2 * (m : ℝ) ^ 2) := by
      have : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = -(1 / (2 * (m : ℝ) ^ 2)) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hsum : l1Norm (Rvec a u - Rvec a v) ≤
        (3 * a / (2 * (m : ℝ))) * l1Norm (conv u u - conv v v) +
        (1 / (2 * (m : ℝ) ^ 2)) * l1Norm (conv (conv u u) u - conv (conv v v) v) := by
      unfold l1Norm Rvec
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hrew : (p2Val a / (m : ℝ)) * conv u u k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv u u) u k -
          ((p2Val a / (m : ℝ)) * conv v v k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v k) =
          (p2Val a / (m : ℝ)) * (conv u u k - conv v v k) +
          ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * (conv (conv u u) u k - conv (conv v v) v k) := by ring
      simp only [Pi.sub_apply]
      rw [hrew]
      calc |(p2Val a / (m : ℝ)) * (conv u u k - conv v v k) +
            ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * (conv (conv u u) u k - conv (conv v v) v k)|
          ≤ |(p2Val a / (m : ℝ)) * (conv u u k - conv v v k)| +
            |((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * (conv (conv u u) u k - conv (conv v v) v k)| :=
            abs_add_le _ _
        _ = (3 * a / (2 * (m : ℝ))) * |conv u u k - conv v v k| +
            (1 / (2 * (m : ℝ) ^ 2)) * |conv (conv u u) u k - conv (conv v v) v k| := by
            rw [abs_mul, abs_mul, hp2_abs, hp3_abs]
    have h2 : l1Norm (conv u u - conv v v) ≤ 2 * U * D := by
      calc l1Norm (conv u u - conv v v)
          ≤ (l1Norm u + l1Norm v) * D := l1Norm_conv_sq_sub_le u v
        _ ≤ (2 * U) * D := mul_le_mul_of_nonneg_right (by linarith only [hu_norm, hv_norm]) hD_nn
    have h3 : l1Norm (conv (conv u u) u - conv (conv v v) v) ≤ 3 * U ^ 2 * D := by
      have hsq : l1Norm u ^ 2 + l1Norm u * l1Norm v + l1Norm v ^ 2 ≤ 3 * U ^ 2 := by
        have h1' : l1Norm u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (l1Norm_nonneg u) hu_norm 2
        have h2' : l1Norm u * l1Norm v ≤ U ^ 2 := by
          have hm' := mul_le_mul hu_norm hv_norm (l1Norm_nonneg v) hU_nn
          linarith only [hm', show U * U = U ^ 2 by ring]
        have h3' : l1Norm v ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (l1Norm_nonneg v) hv_norm 2
        linarith only [h1', h2', h3']
      calc l1Norm (conv (conv u u) u - conv (conv v v) v)
          ≤ (l1Norm u ^ 2 + l1Norm u * l1Norm v + l1Norm v ^ 2) * D := l1Norm_conv_cube_sub_le u v
        _ ≤ (3 * U ^ 2) * D := mul_le_mul_of_nonneg_right hsq hD_nn
    have hc1 : 0 ≤ 3 * a / (2 * (m : ℝ)) := by positivity
    have hc2 : 0 ≤ 1 / (2 * (m : ℝ) ^ 2) := by positivity
    nlinarith only [hsum, h2, h3, hc1, hc2]
  -- Split D = D0 + D1 + D2
  set D0 := |u 0 - v 0|
  set D1 := 2 * |u 1 - v 1|
  set D2 := ∑ k ∈ tailSet m, |u k - v k|
  have hD_split : D = D0 + D1 + D2 := by
    have hev : ∀ k, |(u - v) (-k)| = |(u - v) k| := fun k => by simp [hu_ev k, hv_ev k]
    exact sum_split_even hm (fun k => |(u - v) k|) hev
  have hD0_nn : 0 ≤ D0 := abs_nonneg _
  have hD1_nn : 0 ≤ D1 := by positivity
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set Rdiff0 := |Rvec a u 0 - Rvec a v 0|
  set Rdiff1 := 2 * |Rvec a u 1 - Rvec a v 1|
  set Rdiff2 := ∑ k ∈ tailSet m, |Rvec a u k - Rvec a v k|
  have hRdiff_split : l1Norm (Rvec a u - Rvec a v) = Rdiff0 + Rdiff1 + Rdiff2 := by
    have hev : ∀ k, |(Rvec a u - Rvec a v) (-k)| = |(Rvec a u - Rvec a v) k| := fun k => by
      simp [Rvec_even a hu_ev k, Rvec_even a hv_ev k]
    exact sum_split_even hm (fun k => |(Rvec a u - Rvec a v) k|) hev
  have hRdiff0_nn : 0 ≤ Rdiff0 := abs_nonneg _
  have hRdiff1_nn : 0 ≤ Rdiff1 := by positivity
  have hRdiff2_nn : 0 ≤ Rdiff2 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  -- Piece 0
  have hP0 : |Tmap a u 0 - Tmap a v 0| ≤
      (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) / (-p1Val a) * D + (1 / 3 : ℝ) * Rdiff0 := by
    have hsub : Tmap a u 0 - Tmap a v 0 =
        ((phi yu - phi yv) - (Rvec a u 0 - Rvec a v 0)) / p1Val a := by
      simp only [Tmap, ↓reduceIte, yu, yv]; ring
    rw [hsub, abs_div, abs_of_neg (by linarith only [hp1_pos] : p1Val a < 0)]
    have htri : |(phi yu - phi yv) - (Rvec a u 0 - Rvec a v 0)| ≤ |phi yu - phi yv| + Rdiff0 := by
      simpa [Rdiff0] using abs_sub (phi yu - phi yv) (Rvec a u 0 - Rvec a v 0)
    have hdiv := div_le_div_of_nonneg_right htri hp1_pos.le
    rw [add_div] at hdiv
    have h1 : |phi yu - phi yv| / (-p1Val a) ≤
        (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) / (-p1Val a) * D := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hphi_diff hp1_pos.le
    have h2 : Rdiff0 / (-p1Val a) ≤ (1 / 3 : ℝ) * Rdiff0 := by
      rw [div_eq_mul_inv, mul_comm]
      have hinv : (-p1Val a)⁻¹ ≤ 1 / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hp1_ge3
      exact mul_le_mul_of_nonneg_right hinv hRdiff0_nn
    linarith only [hdiv, h1, h2]
  -- Piece 1
  have hP1 : 2 * |Tmap a u 1 - Tmap a v 1| ≤
      2 * (((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)) * D +
      (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
      (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 +
      (1 / (s_lo * u1_lo)) * Rdiff1 := by
    have hrew : Tmap a u 1 - Tmap a v 1 =
        (((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) -
         ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv))) +
        (Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1)) := by
      simp only [Tmap, h10, ↓reduceIte, true_or, yu, yv]; ring
    rw [hrew]
    have htri := abs_add_le
      (((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) - ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv)))
      (Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1))
    have hlead : |((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) -
        ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv))| ≤
        (((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)) * D := by
      have hyu2 : 0 < yu + 2 := by linarith only [hylo_ge1, hyu_lo]
      have hyv2 : 0 < yv + 2 := by linarith only [hylo_ge1, hyv_lo]
      have hyl2 : 0 < y_lo + 2 := by linarith only [hylo_ge1]
      have hfac : ((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) -
          ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv)) =
          (yu - yv) * ((3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2) := by
        field_simp [hyu2.ne', hyv2.ne']; ring
      rw [hfac, abs_mul]
      have hpos_fac : 0 ≤ (3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2 := by
        have : 0 ≤ 3 * a ^ 2 - 3 := by nlinarith only [ha]
        positivity
      rw [abs_of_nonneg hpos_fac]
      have hle_fac : (3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2 ≤
          (3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2 := by
        have hnum : 0 ≤ 3 * a ^ 2 - 3 := by nlinarith only [ha]
        have hden : (y_lo + 2) ^ 2 ≤ (yu + 2) * (yv + 2) := by
          nlinarith only [hylo_ge1, hyu_lo, hyv_lo]
        have := div_le_div_of_nonneg_left hnum (sq_pos_of_pos hyl2) hden
        linarith only [this]
      calc |yu - yv| * ((3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2)
          ≤ (D / (m : ℝ)) * ((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) :=
            mul_le_mul hy_diff hle_fac hpos_fac (div_nonneg hD_nn hm_pos.le)
        _ = (((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)) * D := by ring
    have hsu_ge : s_lo * u1_lo ≤ |sVal a u * u 1| := by
      rw [abs_mul, abs_of_pos (by linarith only [hs_lo_pos, hsu_lo] : 0 < sVal a u)]
      exact mul_le_mul hsu_lo hu1_lo' hu1_lo_pos.le (by linarith only [hs_lo_pos, hsu_lo])
    have hsv_ge : s_lo * u1_lo ≤ |sVal a v * v 1| := by
      rw [abs_mul, abs_of_pos (by linarith only [hs_lo_pos, hsv_lo] : 0 < sVal a v)]
      exact mul_le_mul hsv_lo hv1_lo' hu1_lo_pos.le (by linarith only [hs_lo_pos, hsv_lo])
    have hsu_ne : sVal a u * u 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (mul_pos hs_lo_pos hu1_lo_pos) hsu_ge)
    have hsv_ne : sVal a v * v 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (mul_pos hs_lo_pos hu1_lo_pos) hsv_ge)
    have hq_rew : Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1) =
        (Rvec a u 1 - Rvec a v 1) / (sVal a u * u 1) +
        Rvec a v 1 * ((sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)) /
          ((sVal a u * u 1) * (sVal a v * v 1)) := by
      have h1' := left_ne_zero_of_mul hsu_ne
      have h2' := right_ne_zero_of_mul hsu_ne
      have h3' := left_ne_zero_of_mul hsv_ne
      have h4' := right_ne_zero_of_mul hsv_ne
      field_simp [h1', h2', h3', h4']; ring
    have hprod_ge : (s_lo * u1_lo) ^ 2 ≤ |(sVal a u * u 1) * (sVal a v * v 1)| := by
      rw [abs_mul, sq]
      exact mul_le_mul hsu_ge hsv_ge (mul_pos hs_lo_pos hu1_lo_pos).le (abs_nonneg _)
    have hq1 : |(Rvec a u 1 - Rvec a v 1) / (sVal a u * u 1)| ≤
        |Rvec a u 1 - Rvec a v 1| / (s_lo * u1_lo) := by
      rw [abs_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hs_lo_pos hu1_lo_pos) hsu_ge
    have hq2 : |Rvec a v 1 * ((sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)) /
        ((sVal a u * u 1) * (sVal a v * v 1))| ≤
        |Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) / (s_lo * u1_lo) ^ 2 := by
      rw [abs_div, abs_mul]
      have hnum : |(sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)| ≤
          (1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1| := by
        calc |(sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)|
            ≤ |(sVal a v - sVal a u) * u 1| + |sVal a v * (v 1 - u 1)| := abs_add_le _ _
          _ = |sVal a u - sVal a v| * |u 1| + sVal a v * |u 1 - v 1| := by
              rw [abs_mul, abs_mul, abs_sub_comm (sVal a v), abs_sub_comm (v 1),
                abs_of_pos (by linarith only [hs_lo_pos, hsv_lo] : 0 < sVal a v)]
          _ ≤ (1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1| := by
              have ha' := mul_le_mul hs_diff hu1_hi' (abs_nonneg _) (by positivity)
              have hb' := mul_le_mul_of_nonneg_right hsv_hi (abs_nonneg (u 1 - v 1))
              linarith only [ha', hb']
      have hmul_num := mul_le_mul_of_nonneg_left hnum (abs_nonneg (Rvec a v 1))
      calc |Rvec a v 1| * |(sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)| /
              |(sVal a u * u 1) * (sVal a v * v 1)|
          ≤ |Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
              |(sVal a u * u 1) * (sVal a v * v 1)| :=
            div_le_div_of_nonneg_right hmul_num (abs_nonneg _)
        _ ≤ |Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
              (s_lo * u1_lo) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (by
              have : 0 ≤ u1_hi := le_trans (abs_nonneg _) hu1_hi'; positivity))
              (sq_pos_of_pos (mul_pos hs_lo_pos hu1_lo_pos)) hprod_ge
    have hR1v : 2 * |Rvec a v 1| ≤ R1_twice_max := hR1_bd v hv_ev hv_ball
    have hq_tot : 2 * |Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1)| ≤
        (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
        (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 +
        (1 / (s_lo * u1_lo)) * Rdiff1 := by
      rw [hq_rew]
      have hqt := abs_add_le ((Rvec a u 1 - Rvec a v 1) / (sVal a u * u 1))
        (Rvec a v 1 * ((sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)) /
          ((sVal a u * u 1) * (sVal a v * v 1)))
      have hden_pos2 : 0 < (s_lo * u1_lo) ^ 2 := sq_pos_of_pos (mul_pos hs_lo_pos hu1_lo_pos)
      have h2q2 : 2 * (|Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
          (s_lo * u1_lo) ^ 2) ≤
          (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
          (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 := by
        have hfac : 2 * (|Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
            (s_lo * u1_lo) ^ 2) =
            (2 * |Rvec a v 1|) * ((1 / (2 * (m : ℝ))) * D * u1_hi + (s_hi / 2) * D1) /
            (s_lo * u1_lo) ^ 2 := by dsimp only [D1]; ring
        rw [hfac]
        have hrhs : (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
            (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 =
            R1_twice_max * ((1 / (2 * (m : ℝ))) * D * u1_hi + (s_hi / 2) * D1) /
            (s_lo * u1_lo) ^ 2 := by ring
        rw [hrhs]
        have hbr_nn : 0 ≤ (1 / (2 * (m : ℝ))) * D * u1_hi + (s_hi / 2) * D1 := by
          have : 0 ≤ u1_hi := le_trans (abs_nonneg _) hu1_hi'; positivity
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR1v hbr_nn) hden_pos2.le
      have h2q1 : 2 * (|Rvec a u 1 - Rvec a v 1| / (s_lo * u1_lo)) =
          (1 / (s_lo * u1_lo)) * Rdiff1 := by dsimp only [Rdiff1]; ring
      linarith only [hqt, hq1, hq2, h2q1, h2q2]
    linarith only [htri, hlead, hq_tot]
  -- Piece >= 2
  have htail_uk : ∀ k ∈ tailSet m, |u k| ≤ M2 := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2.1
    have hkn : k ≠ -k := zmod_ne_neg_of_odd hm_odd hk0
    have hev : ∀ j, (u - u₀) (-j) = (u - u₀) j := fun j => by
      simp only [Pi.sub_apply, hu_ev j, hu₀_even j]
    have hdiff : 2 * |u k - u₀ k| ≤ ρ := (pair_abs_le_l1Norm hev k hkn).trans hu_ball
    have htri := abs_sub_abs_le_abs_sub (u k) (u₀ k)
    have hM := hM2_bd k hk
    linarith only [hdiff, htri, hM]
  have htail_vk : ∀ k ∈ tailSet m, |v k| ≤ M2 := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2.1
    have hkn : k ≠ -k := zmod_ne_neg_of_odd hm_odd hk0
    have hev : ∀ j, (v - u₀) (-j) = (v - u₀) j := fun j => by
      simp only [Pi.sub_apply, hv_ev j, hu₀_even j]
    have hdiff : 2 * |v k - u₀ k| ≤ ρ := (pair_abs_le_l1Norm hev k hkn).trans hv_ball
    have htri := abs_sub_abs_le_abs_sub (v k) (u₀ k)
    have hM := hM2_bd k hk
    linarith only [hdiff, htri, hM]
  have htail_vsum : ∑ k ∈ tailSet m, |v k| ≤ (∑ k ∈ tailSet m, |u₀ k|) + ρ := by
    have h1 : ∑ k ∈ tailSet m, |v k| ≤ (∑ k ∈ tailSet m, |u₀ k|) + ∑ k ∈ tailSet m, |v k - u₀ k| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have h := abs_sub_abs_le_abs_sub (v k) (u₀ k); linarith only [h]
    have h2 : ∑ k ∈ tailSet m, |v k - u₀ k| ≤ l1Norm (v - u₀) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
    linarith only [h1, h2, hv_ball]
  have htail_vsq : ∑ k ∈ tailSet m, (v k) ^ 2 ≤ S2_sq := by
    have h1 : ∑ k ∈ tailSet m, (v k) ^ 2 ≤ M2 * ∑ k ∈ tailSet m, |v k| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (htail_vk k hk) (abs_nonneg _)
    have h2 : M2 * ∑ k ∈ tailSet m, |v k| ≤ M2 * ((∑ k ∈ tailSet m, |u₀ k|) + ρ) :=
      mul_le_mul_of_nonneg_left htail_vsum hM2_nn
    linarith only [h1, h2, hS2_bd]
  have hP2 : ∑ k ∈ tailSet m, |Tmap a u k - Tmap a v k| ≤
      ((1 / (2 * (m : ℝ))) * S2_sq / denom_lo) * D +
      (s_hi * (2 * M2) / denom_lo) * D2 +
      ((s_hi * S2_sq + R_max) * ((1 + 2 * y_hi) / (m : ℝ)) / denom_lo ^ 2) * D +
      (1 / denom_lo) * Rdiff2 := by
    have hdenu_pos : 0 < denomVal a u := lt_of_lt_of_le hden_pos hdenu_lo
    have hdenv_pos : 0 < denomVal a v := lt_of_lt_of_le hden_pos hdenv_lo
    have hterm : ∀ k ∈ tailSet m, |Tmap a u k - Tmap a v k| ≤
        ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
          |Rvec a u k - Rvec a v k|) / denom_lo +
        (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 := by
      intro k hk
      have hk_mem := (Finset.mem_filter.mp hk).2
      have hk0 : k ≠ 0 := hk_mem.1
      have hk1 : ¬(k = 1 ∨ k = -1) := by
        rintro (rfl | rfl)
        · exact hk_mem.2.1 rfl
        · exact hk_mem.2.2 rfl
      have hrew : Tmap a u k - Tmap a v k =
          ((-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)) / denomVal a u +
          (-sVal a v * (v k) ^ 2 + Rvec a v k) * (denomVal a v - denomVal a u) /
            (denomVal a u * denomVal a v) := by
        simp only [Tmap, hk0, hk1, ↓reduceIte]
        field_simp [hdenu_pos.ne', hdenv_pos.ne']; ring
      rw [hrew]
      have htri := abs_add_le
        (((-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)) / denomVal a u)
        ((-sVal a v * (v k) ^ 2 + Rvec a v k) * (denomVal a v - denomVal a u) /
          (denomVal a u * denomVal a v))
      have hA : |((-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)) / denomVal a u| ≤
          ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
            |Rvec a u k - Rvec a v k|) / denom_lo := by
        rw [abs_div, abs_of_pos hdenu_pos]
        have hnum_rew : (-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k) =
            (sVal a v - sVal a u) * (v k) ^ 2 + (-sVal a u) * ((u k - v k) * (u k + v k)) +
            (Rvec a u k - Rvec a v k) := by ring
        have hnum_le : |(-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)| ≤
            (1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
            |Rvec a u k - Rvec a v k| := by
          rw [hnum_rew]
          have h1 := abs_add_le ((sVal a v - sVal a u) * (v k) ^ 2 + (-sVal a u) * ((u k - v k) * (u k + v k)))
            (Rvec a u k - Rvec a v k)
          have h2 := abs_add_le ((sVal a v - sVal a u) * (v k) ^ 2) ((-sVal a u) * ((u k - v k) * (u k + v k)))
          have hp1 : |(sVal a v - sVal a u) * (v k) ^ 2| ≤ (1 / (2 * (m : ℝ))) * D * (v k) ^ 2 := by
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (sq_nonneg (v k))]
            exact mul_le_mul_of_nonneg_right hs_diff (sq_nonneg _)
          have hp2 : |(-sVal a u) * ((u k - v k) * (u k + v k))| ≤ s_hi * (2 * M2) * |u k - v k| := by
            rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hs_lo_pos, hsu_lo] : 0 < sVal a u), abs_mul]
            have huv : |u k + v k| ≤ 2 * M2 := by
              have h := abs_add_le (u k) (v k)
              have hu' := htail_uk k hk
              have hv' := htail_vk k hk
              linarith only [h, hu', hv']
            have hmul : sVal a u * (|u k - v k| * |u k + v k|) ≤ s_hi * (|u k - v k| * (2 * M2)) := by
              have h1' : |u k - v k| * |u k + v k| ≤ |u k - v k| * (2 * M2) :=
                mul_le_mul_of_nonneg_left huv (abs_nonneg _)
              exact mul_le_mul hsu_hi h1' (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hs_hi_pos.le
            linarith only [hmul, show s_hi * (|u k - v k| * (2 * M2)) = s_hi * (2 * M2) * |u k - v k| by ring]
          linarith only [h1, h2, hp1, hp2]
        calc |(-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)| / denomVal a u
            ≤ ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
                |Rvec a u k - Rvec a v k|) / denomVal a u :=
              div_le_div_of_nonneg_right hnum_le hdenu_pos.le
          _ ≤ ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
                |Rvec a u k - Rvec a v k|) / denom_lo :=
              div_le_div_of_nonneg_left
                (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hD_nn) (sq_nonneg _))
                  (mul_nonneg (mul_nonneg hs_hi_pos.le (mul_nonneg (by norm_num) hM2_nn)) (abs_nonneg _)))
                  (abs_nonneg _))
                hden_pos hdenu_lo
      have hB : |(-sVal a v * (v k) ^ 2 + Rvec a v k) * (denomVal a v - denomVal a u) /
          (denomVal a u * denomVal a v)| ≤
          (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hdenu_pos hdenv_pos), abs_sub_comm (denomVal a v)]
        have hnum1 : |-sVal a v * (v k) ^ 2 + Rvec a v k| ≤ s_hi * (v k) ^ 2 + |Rvec a v k| := by
          calc |-sVal a v * (v k) ^ 2 + Rvec a v k|
              ≤ |-sVal a v * (v k) ^ 2| + |Rvec a v k| := abs_add_le _ _
            _ = sVal a v * (v k) ^ 2 + |Rvec a v k| := by
                rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hs_lo_pos, hsv_lo] : 0 < sVal a v), abs_of_nonneg (sq_nonneg _)]
            _ ≤ s_hi * (v k) ^ 2 + |Rvec a v k| := by
                have h := mul_le_mul_of_nonneg_right hsv_hi (sq_nonneg (v k)); linarith only [h]
        have hsR_nn : 0 ≤ s_hi * (v k) ^ 2 + |Rvec a v k| :=
          add_nonneg (mul_nonneg hs_hi_pos.le (sq_nonneg _)) (abs_nonneg _)
        have hnum : |-sVal a v * (v k) ^ 2 + Rvec a v k| * |denomVal a u - denomVal a v| ≤
            (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) :=
          mul_le_mul hnum1 hden_diff (abs_nonneg _) hsR_nn
        have hden_ge : denom_lo ^ 2 ≤ denomVal a u * denomVal a v := by
          rw [sq]; exact mul_le_mul hdenu_lo hdenv_lo hden_pos.le hdenu_pos.le
        have h12y_nn : 0 ≤ ((1 + 2 * y_hi) / (m : ℝ)) * D :=
          mul_nonneg (div_nonneg (by linarith only [hylo_ge1, hylo_le]) hm_pos.le) hD_nn
        calc |-sVal a v * (v k) ^ 2 + Rvec a v k| * |denomVal a u - denomVal a v| /
                (denomVal a u * denomVal a v)
            ≤ (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) /
                (denomVal a u * denomVal a v) :=
              div_le_div_of_nonneg_right hnum (mul_pos hdenu_pos hdenv_pos).le
          _ ≤ (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg hsR_nn h12y_nn) (sq_pos_of_pos hden_pos) hden_ge
      linarith only [htri, hA, hB]
    have hsum := Finset.sum_le_sum hterm
    have hsum_R : ∑ k ∈ tailSet m, |Rvec a v k| ≤ R_max :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
        hR_norm_v
    have hsum_eval :
        ∑ k ∈ tailSet m,
          (((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
            |Rvec a u k - Rvec a v k|) / denom_lo +
          (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2) =
        ((1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) +
          s_hi * (2 * M2) * D2 + Rdiff2) / denom_lo +
        (s_hi * (∑ k ∈ tailSet m, (v k) ^ 2) + ∑ k ∈ tailSet m, |Rvec a v k|) *
          (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul,
        D2, Rdiff2]
    rw [hsum_eval] at hsum
    have h1 : ((1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) +
          s_hi * (2 * M2) * D2 + Rdiff2) / denom_lo ≤
        ((1 / (2 * (m : ℝ))) * S2_sq / denom_lo) * D +
        (s_hi * (2 * M2) / denom_lo) * D2 + (1 / denom_lo) * Rdiff2 := by
      have hnum : (1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) ≤
          (1 / (2 * (m : ℝ))) * D * S2_sq :=
        mul_le_mul_of_nonneg_left htail_vsq (by positivity)
      have hdiv := div_le_div_of_nonneg_right (by linarith only [hnum] :
        (1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) + s_hi * (2 * M2) * D2 + Rdiff2 ≤
        (1 / (2 * (m : ℝ))) * D * S2_sq + s_hi * (2 * M2) * D2 + Rdiff2) hden_pos.le
      have heq : ((1 / (2 * (m : ℝ))) * D * S2_sq + s_hi * (2 * M2) * D2 + Rdiff2) / denom_lo =
          ((1 / (2 * (m : ℝ))) * S2_sq / denom_lo) * D +
          (s_hi * (2 * M2) / denom_lo) * D2 + (1 / denom_lo) * Rdiff2 := by ring
      linarith only [hdiv, heq]
    have h2 : (s_hi * (∑ k ∈ tailSet m, (v k) ^ 2) + ∑ k ∈ tailSet m, |Rvec a v k|) *
          (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 ≤
        ((s_hi * S2_sq + R_max) * ((1 + 2 * y_hi) / (m : ℝ)) / denom_lo ^ 2) * D := by
      have hbr : s_hi * (∑ k ∈ tailSet m, (v k) ^ 2) + ∑ k ∈ tailSet m, |Rvec a v k| ≤
          s_hi * S2_sq + R_max := by
        have hm' := mul_le_mul_of_nonneg_left htail_vsq hs_hi_pos.le
        linarith only [hm', hsum_R]
      have hfac_nn : 0 ≤ ((1 + 2 * y_hi) / (m : ℝ)) * D :=
        mul_nonneg (div_nonneg (by linarith only [hylo_ge1, hylo_le]) hm_pos.le) hD_nn
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbr hfac_nn) (sq_nonneg denom_lo)
      have heq : (s_hi * S2_sq + R_max) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 =
          ((s_hi * S2_sq + R_max) * ((1 + 2 * y_hi) / (m : ℝ)) / denom_lo ^ 2) * D := by ring
      linarith only [hdiv, heq]
    linarith only [hsum, h1, h2]
  -- Combine all three pieces
  have hT_split : l1Norm (Tmap a u - Tmap a v) =
      |Tmap a u 0 - Tmap a v 0| + 2 * |Tmap a u 1 - Tmap a v 1| +
      ∑ k ∈ tailSet m, |Tmap a u k - Tmap a v k| := by
    have hev : ∀ k, |(Tmap a u - Tmap a v) (-k)| = |(Tmap a u - Tmap a v) k| := fun k => by
      simp only [Pi.sub_apply, Tmap_even a hu_ev k, Tmap_even a hv_ev k]
    exact sum_split_even hm (fun k => |(Tmap a u - Tmap a v) k|) hev
  set R_w := max ((1 : ℝ) / 3) (max (1 / (s_lo * u1_lo)) (1 / denom_lo))
  have hRw_nn : 0 ≤ R_w := le_trans (by norm_num) (le_max_left _ _)
  have hR_comb : (1 / 3 : ℝ) * Rdiff0 + (1 / (s_lo * u1_lo)) * Rdiff1 + (1 / denom_lo) * Rdiff2 ≤
      R_w * (((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D) := by
    have h1 : (1 / 3 : ℝ) * Rdiff0 ≤ R_w * Rdiff0 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hRdiff0_nn
    have h2 : (1 / (s_lo * u1_lo)) * Rdiff1 ≤ R_w * Rdiff1 :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hRdiff1_nn
    have h3 : (1 / denom_lo) * Rdiff2 ≤ R_w * Rdiff2 :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hRdiff2_nn
    have hsum : (1 / 3 : ℝ) * Rdiff0 + (1 / (s_lo * u1_lo)) * Rdiff1 + (1 / denom_lo) * Rdiff2 ≤
        R_w * l1Norm (Rvec a u - Rvec a v) := by
      rw [hRdiff_split]; linarith only [h1, h2, h3]
    exact hsum.trans (mul_le_mul_of_nonneg_left hR_lip hRw_nn)
  set L_D1 := R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2
  set L_D2 := s_hi * (2 * M2) / denom_lo
  have hD_comb : L_D1 * D1 + L_D2 * D2 ≤ max L_D1 L_D2 * D := by
    have hmax_nn : 0 ≤ max L_D1 L_D2 := by
      have : 0 ≤ L_D2 := by dsimp only [L_D2]; positivity
      exact le_trans this (le_max_right _ _)
    have h1 : L_D1 * D1 ≤ max L_D1 L_D2 * D1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hD1_nn
    have h2 : L_D2 * D2 ≤ max L_D1 L_D2 * D2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hD2_nn
    have h0 : 0 ≤ max L_D1 L_D2 * D0 := mul_nonneg hmax_nn hD0_nn
    rw [hD_split]; linarith only [h0, h1, h2]
  intro hL_bd
  have hL_mul := mul_le_mul_of_nonneg_right hL_bd hD_nn
  rw [hT_split]
  have hR_comb' : (1 / 3 : ℝ) * Rdiff0 + (1 / (s_lo * u1_lo)) * Rdiff1 + (1 / denom_lo) * Rdiff2 ≤
      R_w * ((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D := by
    linarith only [hR_comb, show R_w * (((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D) =
      R_w * ((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D by ring]
  linarith only [hP0, hP1, hP2, hR_comb', hD_comb, hL_mul]

/-- Banach Fixed Point Theorem on the closed ball of even functions in ℓ¹(ZMod m). -/
theorem exists_fixedPt_Tmap {m : ℕ} [NeZero m]
    (a : ℝ) (u₀ : ZMod m → ℝ) (hu₀_even : ∀ k, u₀ (-k) = u₀ k)
    (ρ L : ℝ) (hρ : 0 < ρ) (hL_nn : 0 ≤ L) (hL_lt : L < 1)
    (hstep : l1Norm (Tmap a u₀ - u₀) ≤ (1 - L) * ρ)
    (hlip : ∀ u v, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ →
                   (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ →
                   l1Norm (Tmap a u - Tmap a v) ≤ L * l1Norm (u - v)) :
    ∃ u : ZMod m → ℝ, (∀ k, u (-k) = u k) ∧ l1Norm (u - u₀) ≤ ρ ∧ Tmap a u = u := by
  let E := PiLp 1 (fun _ : ZMod m => ℝ)
  have hnorm_eq : ∀ x : E, ‖x‖ = l1Norm (fun k => x k) := by
    intro x
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [l1Norm]
  have hdist_eq : ∀ x y : E, dist x y = l1Norm (fun k => x k - y k) := by
    intro x y
    rw [dist_eq_norm, hnorm_eq]
    rfl
  let x₀ : E := WithLp.toLp 1 u₀
  let S : Set E := {x | (∀ k : ZMod m, x (-k) = x k) ∧ dist x x₀ ≤ ρ}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {x : E | ∀ k : ZMod m, x (-k) = x k} := by
      have : {x : E | ∀ k : ZMod m, x (-k) = x k} =
          ⋂ k : ZMod m, {x : E | x (-k) = x k} := by ext x; simp
      rw [this]
      exact isClosed_iInter (fun k => isClosed_eq (PiLp.continuous_apply 1 _ (-k))
        (PiLp.continuous_apply 1 _ k))
    have h2 : IsClosed {x : E | dist x x₀ ≤ ρ} := Metric.isClosed_closedBall
    exact h1.inter h2
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hx₀_mem : x₀ ∈ S := ⟨hu₀_even, by rw [dist_self]; exact hρ.le⟩
  have : Nonempty S := ⟨⟨x₀, hx₀_mem⟩⟩
  let f : S → S := fun ⟨x, hx⟩ =>
    ⟨WithLp.toLp 1 (Tmap a (fun k => x k)), by
      refine ⟨Tmap_even a hx.1, ?_⟩
      rw [hdist_eq]
      change l1Norm (Tmap a (fun k => x k) - u₀) ≤ ρ
      have htri : l1Norm (Tmap a (fun k => x k) - u₀) ≤
          l1Norm (Tmap a (fun k => x k) - Tmap a u₀) + l1Norm (Tmap a u₀ - u₀) := by
        have h := l1Norm_add_le (Tmap a (fun k => x k) - Tmap a u₀) (Tmap a u₀ - u₀)
        simpa [sub_add_sub_cancel] using h
      have hball : l1Norm ((fun k => x k) - u₀) ≤ ρ := by
        have := hx.2
        rwa [hdist_eq] at this
      have hball0 : l1Norm (u₀ - u₀) ≤ ρ := by
        simp [l1Norm, hρ.le]
      have hl := hlip (fun k => x k) u₀ hx.1 hball hu₀_even hball0
      have hl' : L * l1Norm ((fun k => x k) - u₀) ≤ L * ρ :=
        mul_le_mul_of_nonneg_left hball hL_nn
      linarith⟩
  let K : NNReal := ⟨L, hL_nn⟩
  have hK : K < 1 := by exact_mod_cast hL_lt
  have hcontr : ContractingWith K f := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul (fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_)⟩
    change dist (WithLp.toLp 1 (Tmap a (fun k => x k))) (WithLp.toLp 1 (Tmap a (fun k => y k))) ≤
      (K : ℝ) * dist x y
    rw [hdist_eq, hdist_eq]
    have hbx : l1Norm ((fun k => x k) - u₀) ≤ ρ := by have := hx.2; rwa [hdist_eq] at this
    have hby : l1Norm ((fun k => y k) - u₀) ≤ ρ := by have := hy.2; rwa [hdist_eq] at this
    exact hlip (fun k => x k) (fun k => y k) hx.1 hbx hy.1 hby
  let fp := ContractingWith.fixedPoint f hcontr
  have hfp := ContractingWith.fixedPoint_isFixedPt hcontr
  refine ⟨fun k => fp.1 k, fp.2.1, ?_, ?_⟩
  · have := fp.2.2; rwa [hdist_eq] at this
  · ext k
    have := congrArg (fun z : S => z.1 k) hfp
    exact this

lemma sqrt3_bounds : (173205 / 100000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (173206 / 100000 : ℝ) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

def oneHarm {m : ℕ} (c : ℝ) (k : ZMod m) : ℝ :=
  if k = 1 ∨ k = -1 then c else 0

lemma neg_mem_pair_iff {m : ℕ} (a k : ZMod m) :
    (-k = a ∨ -k = -a) ↔ (k = a ∨ k = -a) := by
  constructor
  · rintro (h | h)
    · right; exact neg_eq_iff_eq_neg.mp h
    · left; exact neg_inj.mp h
  · rintro (rfl | rfl)
    · right; rfl
    · left; exact neg_neg a

lemma oneHarm_even {m : ℕ} (c : ℝ) : ∀ k : ZMod m, oneHarm c (-k) = oneHarm c k := by
  intro k
  unfold oneHarm
  simp only [neg_mem_pair_iff]

lemma zmod_ne_of_lt {m : ℕ} (a b : ℕ) (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    (a : ZMod m) ≠ (b : ZMod m) := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  exact hab this

lemma zmod_ne_neg_of_add_lt {m : ℕ} (a b : ℕ) (h0 : 0 < a + b) (hlt : a + b < m) :
    (a : ZMod m) ≠ -(b : ZMod m) := by
  intro h
  have hsum : ((a + b : ℕ) : ZMod m) = 0 := by
    push_cast; rw [h]; ring
  rw [ZMod.natCast_eq_zero_iff] at hsum
  have := Nat.le_of_dvd h0 hsum
  omega

lemma oneHarm_w0 {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) :
    w0Val (oneHarm (m := m) c) = 2 * c := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  unfold w0Val oneHarm
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k : ZMod m => k = 1 ∨ k = -1) = {1, -1} := by
    ext k; simp
  rw [hfilt, Finset.sum_pair h1n]; ring

lemma oneHarm_l1Norm {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) :
    l1Norm (oneHarm (m := m) c) = 2 * |c| := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  unfold l1Norm oneHarm
  have hterm : ∀ k : ZMod m, |if k = 1 ∨ k = -1 then c else 0| =
      if k = 1 ∨ k = -1 then |c| else 0 := by
    intro k; split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k : ZMod m => k = 1 ∨ k = -1) = {1, -1} := by
    ext k; simp
  rw [hfilt, Finset.sum_pair h1n]; ring

lemma oneHarm_conv_sq {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) (k : ZMod m) :
    conv (oneHarm c) (oneHarm c) k =
      if k = 0 then 2 * c ^ 2 else if k = 2 ∨ k = -2 then c ^ 2 else 0 := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  unfold conv oneHarm
  have hsum : ∑ r : ZMod m, (if r = 1 ∨ r = -1 then c else 0) *
      (if k - r = 1 ∨ k - r = -1 then c else 0) =
      c * (if k - 1 = 1 ∨ k - 1 = -1 then c else 0) +
      c * (if k - (-1) = 1 ∨ k - (-1) = -1 then c else 0) := by
    have hfilt : ∀ r : ZMod m, (if r = 1 ∨ r = -1 then c else 0) *
        (if k - r = 1 ∨ k - r = -1 then c else 0) =
        if r = 1 ∨ r = -1 then c * (if k - r = 1 ∨ k - r = -1 then c else 0) else 0 := by
      intro r; split_ifs <;> simp
    simp_rw [hfilt, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun r : ZMod m => r = 1 ∨ r = -1) = {1, -1} := by
      ext r; simp
    rw [hf, Finset.sum_pair h1n]
  rw [hsum]
  have h1 : (k - 1 = 1) ↔ (k = 2) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = 1 + 1 := by rw [h]
        _ = 2 := by norm_num
    · rw [h]; norm_num
  have h2 : (k - 1 = -1) ↔ (k = 0) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = -1 + 1 := by rw [h]
        _ = 0 := by ring
    · rw [h]; ring
  have h3 : (k - (-1) = 1) ↔ (k = 0) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := by ring
    · rw [h]; ring
  have h4 : (k - (-1) = -1) ↔ (k = -2) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = -1 - 1 := by rw [h]
        _ = -2 := by norm_num
    · rw [h]; norm_num
  simp only [h1, h2, h3, h4]
  have h20 : (2 : ZMod m) ≠ 0 := by
    simpa using zmod_ne_of_lt (m := m) 2 0 (by omega) (by omega) (by decide)
  have hn20 : (-2 : ZMod m) ≠ 0 := neg_ne_zero.mpr h20
  have h2n2 : (2 : ZMod m) ≠ -2 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 2 2 (by omega) (by omega)
  by_cases hk0 : k = 0
  · subst hk0; simp [h20.symm, hn20.symm]; ring
  · by_cases hk2 : k = 2
    · subst hk2; simp [h20, h2n2]; ring
    · by_cases hkn2 : k = -2
      · subst hkn2; simp [hn20, h2n2.symm]; ring
      · simp [hk0, hk2, hkn2]

lemma oneHarm_conv_cube {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) (k : ZMod m) :
    conv (conv (oneHarm c) (oneHarm c)) (oneHarm c) k =
      if k = 1 ∨ k = -1 then 3 * c ^ 3 else if k = 3 ∨ k = -3 then c ^ 3 else 0 := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  change ∑ r : ZMod m, conv (oneHarm c) (oneHarm c) r * oneHarm c (k - r) = _
  simp_rw [oneHarm_conv_sq hm c]
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  have hfilt : ∀ r : ZMod m,
      (if k - r = 0 then 2 * c ^ 2 else if k - r = 2 ∨ k - r = -2 then c ^ 2 else 0) *
        oneHarm c r =
      if r = 1 ∨ r = -1 then
        (if k - r = 0 then 2 * c ^ 2 else if k - r = 2 ∨ k - r = -2 then c ^ 2 else 0) * c
      else 0 := by
    intro r; unfold oneHarm; split_ifs <;> simp
  simp_rw [hfilt, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun r : ZMod m => r = 1 ∨ r = -1) = {1, -1} := by
    ext r; simp
  rw [hf, Finset.sum_pair h1n]
  have h_eq1 : (k - 1 = 0) ↔ (k = 1) := sub_eq_zero
  have h_eq2 : (k - 1 = 2) ↔ (k = 3) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = 2 + 1 := by rw [h]
        _ = 3 := by norm_num
    · rw [h]; norm_num
  have h_eq3 : (k - 1 = -2) ↔ (k = -1) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = -2 + 1 := by rw [h]
        _ = -1 := by norm_num
    · rw [h]; norm_num
  have h_eq4 : (k - (-1) = 0) ↔ (k = -1) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = 0 - 1 := by rw [h]
        _ = -1 := by ring
    · rw [h]; ring
  have h_eq5 : (k - (-1) = 2) ↔ (k = 1) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = 2 - 1 := by rw [h]
        _ = 1 := by norm_num
    · rw [h]; norm_num
  have h_eq6 : (k - (-1) = -2) ↔ (k = -3) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = -2 - 1 := by rw [h]
        _ = -3 := by norm_num
    · rw [h]; norm_num
  simp only [h_eq1, h_eq2, h_eq3, h_eq4, h_eq5, h_eq6]
  have h31 : (3 : ZMod m) ≠ 1 := by
    simpa using zmod_ne_of_lt (m := m) 3 1 (by omega) (by omega) (by decide)
  have h3n1 : (3 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 3 1 (by omega) (by omega)
  have hn31 : (-3 : ZMod m) ≠ 1 := fun h => h3n1 (neg_eq_iff_eq_neg.mp h)
  have hn3n1 : (-3 : ZMod m) ≠ -1 := fun h => h31 (neg_inj.mp h)
  have h3n3 : (3 : ZMod m) ≠ -3 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 3 3 (by omega) (by omega)
  by_cases hk1 : k = 1
  · subst hk1; simp [h1n, hn31.symm]; ring
  · by_cases hkn1 : k = -1
    · subst hkn1; simp [h1n.symm, h3n1.symm]; ring
    · by_cases hk3 : k = 3
      · subst hk3; simp [h31, h3n1, h3n3]; ring
      · by_cases hkn3 : k = -3
        · subst hkn3; simp [hn31, hn3n1, h3n3.symm]; ring
        · simp [hk1, hkn1, hk3, hkn3]

-- Pure scalar helper bounds for m ≥ 53 (no ZMod in context!)
lemma large_B0_bound {r z : ℝ} (hr2 : r ^ 2 = 3)
    (hr_lo : 173205 / 100000 < r) (hr_hi : r < 173206 / 100000)
    (hz_pos : 0 < z) (hz_le : z ≤ 1 / 53) :
    let a := r + z / 3
    let u1 := (8 * r - 14) - (4 / 5 : ℝ) * z
    let y0 := a + 2 * u1 * z
    |(1 + (-1 - r * z / 6 - z ^ 2 / 54) - phi y0 + (-3 * a * z * u1 ^ 2))| ≤ (39 / 100 : ℝ) * z := by
  intro a u1 y0
  have hid : 1 + (-1 - r * z / 6 - z ^ 2 / 54) - phi y0 + (-3 * a * z * u1 ^ 2) =
      z * ((1933 - 6697 / 6 * r) +
        (-1150637 / 270 + 73709 / 30 * r) * z +
        (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 +
        (-276068 / 75 + 53216 / 25 * r) * z ^ 3 +
        (-2656 / 25 + 1536 / 25 * r) * z ^ 4 +
        (-256 / 125) * z ^ 5) := by
    dsimp only [phi, y0, a, u1]
    linear_combination
      ((1 / 2 : ℝ) * r + (1261 / 2 : ℝ) * z + (-168 : ℝ) * r * z + (-1356 : ℝ) * z ^ 2 +
        (384 : ℝ) * r * z ^ 2 + (-53504 / 5 : ℝ) * z ^ 3 + (2048 : ℝ) * r * z ^ 3 +
        (-3072 / 5 : ℝ) * z ^ 4) * hr2
  rw [hid, abs_mul, abs_of_pos hz_pos]
  have hc1 : |1933 - 6697 / 6 * r| ≤ 27 / 100 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |-1150637 / 270 + 73709 / 30 * r| ≤ 61 / 10 := by rw [abs_le]; constructor <;> linarith
  have hc3 : |-11532631 / 270 + 1849376 / 75 * r| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  have hc4 : |-276068 / 75 + 53216 / 25 * r| ≤ 7 := by rw [abs_le]; constructor <;> linarith
  have hc5 : |-2656 / 25 + 1536 / 25 * r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hz2 : z ^ 2 ≤ (1 / 53) ^ 2 := by nlinarith
  have hz3 : z ^ 3 ≤ (1 / 53) ^ 3 := by nlinarith
  have hz4 : z ^ 4 ≤ (1 / 53) ^ 4 := by nlinarith
  have hz5 : z ^ 5 ≤ (1 / 53) ^ 5 := by nlinarith
  have ha1 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
    (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 + (-276068 / 75 + 53216 / 25 * r) * z ^ 3 +
    (-2656 / 25 + 1536 / 25 * r) * z ^ 4) ((-256 / 125) * z ^ 5)
  have ha2 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
    (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 + (-276068 / 75 + 53216 / 25 * r) * z ^ 3)
    ((-2656 / 25 + 1536 / 25 * r) * z ^ 4)
  have ha3 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
    (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2) ((-276068 / 75 + 53216 / 25 * r) * z ^ 3)
  have ha4 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z)
    ((-11532631 / 270 + 1849376 / 75 * r) * z ^ 2)
  have ha5 := abs_add_le (1933 - 6697 / 6 * r) ((-1150637 / 270 + 73709 / 30 * r) * z)
  simp only [abs_mul, abs_of_pos hz_pos, abs_of_pos (pow_pos hz_pos _)] at ha1 ha2 ha3 ha4 ha5
  have h256 : |(-256 / 125 : ℝ)| = 256 / 125 := by norm_num
  rw [h256] at ha1
  have ht2 : |-1150637 / 270 + 73709 / 30 * r| * z ≤ (61 / 10 : ℝ) * (1 / 53) :=
    mul_le_mul hc2 hz_le hz_pos.le (by norm_num)
  have ht3 : |-11532631 / 270 + 1849376 / 75 * r| * z ^ 2 ≤ 5 * (1 / 53) ^ 2 :=
    mul_le_mul hc3 hz2 (sq_nonneg _) (by norm_num)
  have ht4 : |-276068 / 75 + 53216 / 25 * r| * z ^ 3 ≤ 7 * (1 / 53) ^ 3 :=
    mul_le_mul hc4 hz3 (pow_nonneg hz_pos.le 3) (by norm_num)
  have ht5 : |-2656 / 25 + 1536 / 25 * r| * z ^ 4 ≤ 1 * (1 / 53) ^ 4 :=
    mul_le_mul hc5 hz4 (pow_nonneg hz_pos.le 4) (by norm_num)
  have hpoly : |(1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
      (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 + (-276068 / 75 + 53216 / 25 * r) * z ^ 3 +
      (-2656 / 25 + 1536 / 25 * r) * z ^ 4 + (-256 / 125) * z ^ 5| ≤ 39 / 100 := by
    linarith only [ha1, ha2, ha3, ha4, ha5, hc1, ht2, ht3, ht4, ht5, hz5]
  nlinarith only [hpoly, hz_pos]

lemma large_N1_bound {r z : ℝ} (hr2 : r ^ 2 = 3)
    (hr_lo : 173205 / 100000 < r) (hr_hi : r < 173206 / 100000)
    (hz_pos : 0 < z) (hz_le : z ≤ 1 / 53) :
    let a := r + z / 3
    let u1 := (8 * r - 14) - (4 / 5 : ℝ) * z
    let y0 := a + 2 * u1 * z
    |(3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)| ≤ (346 / 1000 : ℝ) * z := by
  intro a u1 y0
  have hid : (3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2) =
      z * ((-9496 / 15 + 5482 / 15 * r) +
        (135847 / 45 - 26272 / 15 * r) * z +
        (13184 / 75 - 512 / 5 * r) * z ^ 2 +
        (128 / 25) * z ^ 3) := by
    dsimp only [y0, a, u1]
    linear_combination ((-9 : ℝ) + (-64 : ℝ) * z + (512 : ℝ) * z ^ 2) * hr2
  rw [hid, abs_mul, abs_of_pos hz_pos]
  have hc1 : |-9496 / 15 + 5482 / 15 * r| ≤ 62 / 1000 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |135847 / 45 - 26272 / 15 * r| ≤ 149 / 10 := by rw [abs_le]; constructor <;> linarith
  have hc3 : |13184 / 75 - 512 / 5 * r| ≤ 17 / 10 := by rw [abs_le]; constructor <;> linarith
  have hz2 : z ^ 2 ≤ (1 / 53) ^ 2 := by nlinarith
  have hz3 : z ^ 3 ≤ (1 / 53) ^ 3 := by nlinarith
  have ha1 := abs_add_le ((-9496 / 15 + 5482 / 15 * r) + (135847 / 45 - 26272 / 15 * r) * z +
    (13184 / 75 - 512 / 5 * r) * z ^ 2) ((128 / 25) * z ^ 3)
  have ha2 := abs_add_le ((-9496 / 15 + 5482 / 15 * r) + (135847 / 45 - 26272 / 15 * r) * z)
    ((13184 / 75 - 512 / 5 * r) * z ^ 2)
  have ha3 := abs_add_le (-9496 / 15 + 5482 / 15 * r) ((135847 / 45 - 26272 / 15 * r) * z)
  simp only [abs_mul, abs_of_pos hz_pos, abs_of_pos (pow_pos hz_pos _)] at ha1 ha2 ha3
  have h128 : |(128 / 25 : ℝ)| = 128 / 25 := by norm_num
  rw [h128] at ha1
  have ht2 : |135847 / 45 - 26272 / 15 * r| * z ≤ (149 / 10 : ℝ) * (1 / 53) :=
    mul_le_mul hc2 hz_le hz_pos.le (by norm_num)
  have ht3 : |13184 / 75 - 512 / 5 * r| * z ^ 2 ≤ (17 / 10 : ℝ) * (1 / 53) ^ 2 :=
    mul_le_mul hc3 hz2 (sq_nonneg _) (by norm_num)
  have hpoly : |(-9496 / 15 + 5482 / 15 * r) + (135847 / 45 - 26272 / 15 * r) * z +
      (13184 / 75 - 512 / 5 * r) * z ^ 2 + (128 / 25) * z ^ 3| ≤ 346 / 1000 := by
    linarith only [ha1, ha2, ha3, hc1, ht2, ht3, hz3]
  nlinarith only [hpoly, hz_pos]

/-- Step-0 residual bound for all m ≥ 53. -/
lemma large_step0_bound {m : ℕ} [NeZero m] (hm : 53 ≤ m) :
    let z : ℝ := 1 / (m : ℝ)
    let a : ℝ := Real.sqrt 3 + z / 3
    let u1 : ℝ := (8 * Real.sqrt 3 - 14) - (4 / 5 : ℝ) * z
    let u₀ : ZMod m → ℝ := oneHarm u1
    l1Norm (Tmap a u₀ - u₀) ≤ (4 / 5 : ℝ) * z := by
  intro z a u1 u₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm53 : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hz_pos : 0 < z := by positivity
  have hz_le : z ≤ 1 / 53 := by
    dsimp only [z]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hm53
  have hm7 : 7 ≤ m := by omega
  set r : ℝ := Real.sqrt 3
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hr_lo, hr_hi⟩ := sqrt3_bounds
  change (173205 / 100000 : ℝ) < r at hr_lo
  change r < (173206 / 100000 : ℝ) at hr_hi
  have ha_hi : a ≤ 173206 / 100000 + z / 3 := by dsimp only [a]; linarith only [hr_hi]
  have ha_pos : 0 < a := by dsimp only [a]; linarith only [hr_lo, hz_pos]
  have hu1_neg : u1 < 0 := by dsimp only [u1]; linarith only [hr_hi, hz_pos]
  have hu1_lo : -(16 / 100 : ℝ) ≤ u1 := by dsimp only [u1]; linarith only [hr_lo, hz_le]
  have hw0 : w0Val u₀ = 2 * u1 := oneHarm_w0 hm7 u1
  have hy0_eq : yVal a u₀ = a + 2 * u1 * z := by
    dsimp only [yVal, z]; rw [hw0]; ring
  set y0 : ℝ := yVal a u₀
  have hy0_lo : (1731 / 1000 : ℝ) ≤ y0 := by
    rw [hy0_eq]; dsimp only [a, u1]; nlinarith only [hr_lo, hr_hi, hz_pos, hz_le]
  have hy0_hi : y0 ≤ 1733 / 1000 := by
    rw [hy0_eq]; dsimp only [a, u1]; nlinarith only [hr_lo, hr_hi, hz_pos, hz_le]
  have hp1_eq : -p1Val a = 3 + r * z + z ^ 2 / 6 := by
    dsimp only [p1Val, a]; linear_combination (3 / 2 : ℝ) * hr2
  have hp1_ge3 : 3 ≤ -p1Val a := by rw [hp1_eq]; nlinarith only [hr_lo, hz_pos]
  have hden0_ge : (260 / 1000 : ℝ) + (173 / 100 : ℝ) * z ≤ denomVal a u₀ := by
    dsimp only [denomVal]
    change (260 / 1000 : ℝ) + (173 / 100 : ℝ) * z ≤ -p1Val a + (y0 + 2) * (1 - y0)
    rw [hp1_eq]
    nlinarith only [hr_lo, hz_pos, hy0_lo, hy0_hi]
  have hden0_pos : 0 < denomVal a u₀ := by linarith only [hden0_ge, hz_pos]
  have hR_eval : ∀ k : ZMod m, Rvec a u₀ k =
      (if k = 0 then (p2Val a * z) * (2 * u1 ^ 2)
       else if k = 2 ∨ k = -2 then (p2Val a * z) * u1 ^ 2
       else 0) +
      (if k = 1 ∨ k = -1 then ((-1 / 2 : ℝ) * z ^ 2) * (3 * u1 ^ 3)
       else if k = 3 ∨ k = -3 then ((-1 / 2 : ℝ) * z ^ 2) * u1 ^ 3
       else 0) := by
    intro k
    unfold Rvec
    rw [oneHarm_conv_sq hm7 u1 k, oneHarm_conv_cube hm7 u1 k]
    have hz1 : p2Val a / (m : ℝ) = p2Val a * z := by dsimp only [z]; ring
    have hz2 : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = (-1 / 2 : ℝ) * z ^ 2 := by dsimp only [z]; ring
    rw [hz1, hz2]
    congr 1 <;> split_ifs <;> ring
  have h10 : (1 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 1 0 (by omega) (by omega) (by decide)
  have h20 : (2 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 2 0 (by omega) (by omega) (by decide)
  have h30 : (3 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 3 0 (by omega) (by omega) (by decide)
  have h1n1 : (1 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  have h1n2 : (1 : ZMod m) ≠ -2 := by simpa using zmod_ne_neg_of_add_lt (m := m) 1 2 (by omega) (by omega)
  have h21 : (2 : ZMod m) ≠ 1 := by simpa using zmod_ne_of_lt (m := m) 2 1 (by omega) (by omega) (by decide)
  have h2n1 : (2 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 1 (by omega) (by omega)
  have h2n2 : (2 : ZMod m) ≠ -2 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 2 (by omega) (by omega)
  have h2n3 : (2 : ZMod m) ≠ -3 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 3 (by omega) (by omega)
  have h31 : (3 : ZMod m) ≠ 1 := by simpa using zmod_ne_of_lt (m := m) 3 1 (by omega) (by omega) (by decide)
  have h3n1 : (3 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 3 1 (by omega) (by omega)
  have h32 : (3 : ZMod m) ≠ 2 := by simpa using zmod_ne_of_lt (m := m) 3 2 (by omega) (by omega) (by decide)
  have h3n2 : (3 : ZMod m) ≠ -2 := by simpa using zmod_ne_neg_of_add_lt (m := m) 3 2 (by omega) (by omega)
  have h3n3 : (3 : ZMod m) ≠ -3 := by simpa using zmod_ne_neg_of_add_lt (m := m) 3 3 (by omega) (by omega)
  have hn10 : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr h10
  have hn20 : (-2 : ZMod m) ≠ 0 := neg_ne_zero.mpr h20
  have hn30 : (-3 : ZMod m) ≠ 0 := neg_ne_zero.mpr h30
  have hR0 : Rvec a u₀ 0 = -3 * a * z * u1 ^ 2 := by
    rw [hR_eval 0]
    simp only [↓reduceIte, h10.symm, hn10.symm, h30.symm, hn30.symm, or_self, add_zero, p2Val]
    ring
  have hR1 : Rvec a u₀ 1 = (-3 / 2 : ℝ) * z ^ 2 * u1 ^ 3 := by
    rw [hR_eval 1]
    simp only [h10, h21.symm, h1n2, or_self, ↓reduceIte, true_or, zero_add]
    ring
  have hR2 : Rvec a u₀ 2 = (-3 * a / 2) * z * u1 ^ 2 := by
    rw [hR_eval 2]
    simp only [h20, true_or, ↓reduceIte, h21, h2n1, h32.symm, h2n3, or_self, add_zero, p2Val]
  have hR3 : Rvec a u₀ 3 = (-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3 := by
    rw [hR_eval 3]
    simp only [h30, h32, h3n2, h31, h3n1, true_or, ↓reduceIte, or_self, zero_add]
  have hsupp : ∀ k : ZMod m, k ∉ ({0, 1, -1, 2, -2, 3, -3} : Finset (ZMod m)) →
      Tmap a u₀ k - u₀ k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hk with ⟨hk0, hk1, hkn1, hk2, hkn2, hk3, hkn3⟩
    have hR : Rvec a u₀ k = 0 := by
      rw [hR_eval k]; simp [hk0, hk1, hkn1, hk2, hkn2, hk3, hkn3]
    have hu : u₀ k = 0 := by simp [u₀, oneHarm, hk1, hkn1]
    simp [Tmap, hk0, hk1, hkn1, hu, hR]
  have hl1_eq : l1Norm (Tmap a u₀ - u₀) =
      |Tmap a u₀ 0 - u₀ 0| + 2 * |Tmap a u₀ 1 - u₀ 1| +
      2 * |Tmap a u₀ 2 - u₀ 2| + 2 * |Tmap a u₀ 3 - u₀ 3| := by
    unfold l1Norm
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, -1, 2, -2, 3, -3} : Finset (ZMod m)))
      (fun k _ hk => by simp [Pi.sub_apply, hsupp k hk])]
    have hev : ∀ k : ZMod m, |Tmap a u₀ (-k) - u₀ (-k)| = |Tmap a u₀ k - u₀ k| := by
      intro k
      have hu : u₀ (-k) = u₀ k := oneHarm_even u1 k
      have hT : Tmap a u₀ (-k) = Tmap a u₀ k := by
        unfold Tmap
        by_cases hk0 : k = 0
        · simp only [hk0, neg_zero, ↓reduceIte]
        · have hnk0 : -k ≠ 0 := neg_ne_zero.mpr hk0
          have h1 := neg_mem_pair_iff (1 : ZMod m) k
          by_cases hk1 : k = 1 ∨ k = -1
          · simp only [hk0, hnk0, hk1, h1.mpr hk1, ↓reduceIte]
          · have hnk1 : ¬(-k = 1 ∨ -k = -1) := fun h => hk1 (h1.mp h)
            have hRk : Rvec a u₀ (-k) = Rvec a u₀ k := by
              rw [hR_eval (-k), hR_eval k]
              simp only [hk0, hnk0, hk1, hnk1, neg_mem_pair_iff, ↓reduceIte]
            simp only [hk0, hnk0, hk1, hnk1, ↓reduceIte, hu, hRk]
      rw [hu, hT]
    have hn21 : (-2 : ZMod m) ≠ 1 := fun h => h2n1 (neg_eq_iff_eq_neg.mp h)
    have hn2n1 : (-2 : ZMod m) ≠ -1 := fun h => h21 (neg_inj.mp h)
    have hn31 : (-3 : ZMod m) ≠ 1 := fun h => h3n1 (neg_eq_iff_eq_neg.mp h)
    have hn3n1 : (-3 : ZMod m) ≠ -1 := fun h => h31 (neg_inj.mp h)
    have hn32 : (-3 : ZMod m) ≠ 2 := fun h => h3n2 (neg_eq_iff_eq_neg.mp h)
    have hn3n2 : (-3 : ZMod m) ≠ -2 := fun h => h32 (neg_inj.mp h)
    rw [Finset.sum_insert (by simp [h10.symm, hn10.symm, h20.symm, hn20.symm, h30.symm, hn30.symm])]
    rw [Finset.sum_insert (by simp [h1n1, h21.symm, hn21.symm, h31.symm, hn31.symm])]
    rw [Finset.sum_insert (by simp [h2n1.symm, hn2n1.symm, h3n1.symm, hn3n1.symm])]
    rw [Finset.sum_insert (by simp [h2n2, h32.symm, hn32.symm])]
    rw [Finset.sum_insert (by simp [h3n2.symm, hn3n2.symm])]
    rw [Finset.sum_insert (by simp [h3n3])]
    rw [Finset.sum_singleton]
    simp only [Pi.sub_apply]
    rw [hev 1, hev 2, hev 3]
    ring
  have hd0 : |Tmap a u₀ 0 - u₀ 0| ≤ (13 / 100 : ℝ) * z := by
    have hu0 : u₀ 0 = 0 := by simp [u₀, oneHarm, h10.symm, hn10.symm]
    have hT0 : Tmap a u₀ 0 - u₀ 0 = -(1 + (m : ℝ) * phi a - phi y0 + Rvec a u₀ 0) / p1Val a := by
      simp [Tmap, hu0, y0]
    rw [hT0, abs_div, abs_neg, abs_of_neg (by linarith only [hp1_ge3] : p1Val a < 0)]
    have hmz : (m : ℝ) * phi a = -1 - r * z / 6 - z ^ 2 / 54 := by
      have hm_inv : (m : ℝ) * z = 1 := by dsimp only [z]; field_simp [hm_pos.ne']
      have h1 : phi a = z * (-1 - r * z / 6 - z ^ 2 / 54) := by
        dsimp only [phi, a]; linear_combination (-(r / 2) - z / 2) * hr2
      rw [h1, ← mul_assoc, hm_inv, one_mul]
    have hB0_abs : |1 + (m : ℝ) * phi a - phi y0 + Rvec a u₀ 0| ≤ (39 / 100 : ℝ) * z := by
      rw [hmz, hR0, hy0_eq]
      exact large_B0_bound hr2 hr_lo hr_hi hz_pos hz_le
    calc |1 + (m : ℝ) * phi a - phi y0 + Rvec a u₀ 0| / (-p1Val a)
        ≤ ((39 / 100 : ℝ) * z) / (-p1Val a) := div_le_div_of_nonneg_right hB0_abs (by linarith only [hp1_ge3])
      _ ≤ ((39 / 100 : ℝ) * z) / 3 :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hz_pos.le) (by norm_num) hp1_ge3
      _ = (13 / 100 : ℝ) * z := by ring
  have hd1 : 2 * |Tmap a u₀ 1 - u₀ 1| ≤ (19 / 100 : ℝ) * z := by
    have hu1_eq : u₀ 1 = u1 := by simp [u₀, oneHarm]
    have hT1 : Tmap a u₀ 1 - u₀ 1 =
        ((3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1) + Rvec a u₀ 1 / (sVal a u₀ * u1) := by
      simp only [Tmap, h10, ↓reduceIte, true_or, hu1_eq, y0]; ring
    rw [hT1]
    have htri := abs_add_le ((3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1)
      (Rvec a u₀ 1 / (sVal a u₀ * u1))
    have hy02_pos : 0 < y0 + 2 := by linarith only [hy0_lo]
    have hlead_abs : |(3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1| ≤ (93 / 1000 : ℝ) * z := by
      have hfac : (3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1 =
          ((3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)) / (y0 + 2) := by
        field_simp [hy02_pos.ne']; ring
      rw [hfac, abs_div, abs_of_pos hy02_pos]
      have hN1 : |(3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)| ≤ (346 / 1000 : ℝ) * z := by
        rw [hy0_eq]; exact large_N1_bound hr2 hr_lo hr_hi hz_pos hz_le
      calc |(3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)| / (y0 + 2)
          ≤ ((346 / 1000 : ℝ) * z) / (y0 + 2) := div_le_div_of_nonneg_right hN1 hy02_pos.le
        _ ≤ ((346 / 1000 : ℝ) * z) / (3731 / 1000) :=
            div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hz_pos.le) (by norm_num) (by linarith only [hy0_lo])
        _ ≤ (93 / 1000 : ℝ) * z := by nlinarith only [hz_pos]
    have hR1_abs : |Rvec a u₀ 1 / (sVal a u₀ * u1)| ≤ (2 / 1000 : ℝ) * z := by
      rw [hR1]
      have hs0_ge : (186 / 100 : ℝ) ≤ sVal a u₀ := by
        dsimp only [sVal]; change (186 / 100 : ℝ) ≤ (y0 + 2) / 2; linarith only [hy0_lo]
      have hs0_pos : 0 < sVal a u₀ := by linarith only [hs0_ge]
      have hcancel : (-3 / 2 : ℝ) * z ^ 2 * u1 ^ 3 / (sVal a u₀ * u1) =
          (-3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 / sVal a u₀ := by
        field_simp [hs0_pos.ne', hu1_neg.ne]
      rw [hcancel, abs_div, abs_of_pos hs0_pos]
      have hnum : |(-3 / 2 : ℝ) * z ^ 2 * u1 ^ 2| = (3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z), abs_of_nonneg (sq_nonneg u1)]
        norm_num
      rw [hnum]
      have hle1 : (3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 ≤ (3 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 2 := by
        have h1 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
        have h2 : u1 ^ 2 ≤ (16 / 100) ^ 2 := by nlinarith only [hu1_neg, hu1_lo]
        nlinarith only [h1, h2, hz_pos]
      calc (3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 / sVal a u₀
          ≤ ((3 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 2) / sVal a u₀ :=
            div_le_div_of_nonneg_right hle1 hs0_pos.le
        _ ≤ ((3 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 2) / (186 / 100) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hz_pos])) (by norm_num))
              (by norm_num) hs0_ge
        _ ≤ (2 / 1000 : ℝ) * z := by nlinarith only [hz_pos]
    linarith only [htri, hlead_abs, hR1_abs]
  have hd2 : 2 * |Tmap a u₀ 2 - u₀ 2| ≤ (47 / 100 : ℝ) * z := by
    have hu2 : u₀ 2 = 0 := by simp [u₀, oneHarm, h21, h2n1]
    have hT2 : Tmap a u₀ 2 - u₀ 2 = Rvec a u₀ 2 / denomVal a u₀ := by
      simp [Tmap, h20, h21, h2n1, hu2]
    rw [hT2, hR2, abs_div, abs_of_pos hden0_pos]
    have hnum : |(-3 * a / 2) * z * u1 ^ 2| = (3 * a / 2) * z * u1 ^ 2 := by
      have : (-3 * a / 2) * z * u1 ^ 2 = -((3 * a / 2) * z * u1 ^ 2) := by ring
      rw [this, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith only [ha_pos]) hz_pos.le) (sq_nonneg _))]
    rw [hnum]
    have hmul : 2 * ((3 * a / 2) * z * u1 ^ 2 / denomVal a u₀) =
        (3 * a * u1 ^ 2 / denomVal a u₀) * z := by ring
    rw [hmul]
    have hfrac : 3 * a * u1 ^ 2 / denomVal a u₀ ≤ 47 / 100 := by
      rw [div_le_iff₀ hden0_pos]
      have hu1_sq : u1 ^ 2 ≤ (1436 / 10000 + (4 / 5 : ℝ) * z) ^ 2 := by
        have hneg : -u1 ≤ 1436 / 10000 + (4 / 5 : ℝ) * z := by dsimp only [u1]; linarith only [hr_lo]
        nlinarith only [hu1_neg, hneg]
      have h3a : 3 * a * u1 ^ 2 ≤ 3 * (173206 / 100000 + z / 3) * (1436 / 10000 + (4 / 5 : ℝ) * z) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hu1_sq (by linarith only [ha_pos] : 0 ≤ 3 * a)
        have h2 := mul_le_mul_of_nonneg_right (by linarith only [ha_hi] : 3 * a ≤ 3 * (173206 / 100000 + z / 3))
          (sq_nonneg (1436 / 10000 + (4 / 5 : ℝ) * z))
        linarith only [h1, h2]
      have hpoly : 3 * (173206 / 100000 + z / 3) * (1436 / 10000 + (4 / 5 : ℝ) * z) ^ 2 ≤
          (47 / 100 : ℝ) * (260 / 1000 + (173 / 100 : ℝ) * z) := by
        nlinarith only [hz_pos, hz_le, sq_nonneg z]
      linarith only [h3a, hpoly, hden0_ge]
    nlinarith only [hfrac, hz_pos]
  have hd3 : 2 * |Tmap a u₀ 3 - u₀ 3| ≤ (5 / 1000 : ℝ) * z := by
    have hu3 : u₀ 3 = 0 := by simp [u₀, oneHarm, h31, h3n1]
    have hT3 : Tmap a u₀ 3 - u₀ 3 = Rvec a u₀ 3 / denomVal a u₀ := by
      simp [Tmap, h30, h31, h3n1, hu3]
    rw [hT3, hR3, abs_div, abs_of_pos hden0_pos]
    have hnum : |(-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3| ≤ (1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z), abs_pow]
      have h12 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [h12]
      have habsu : |u1| ≤ 16 / 100 := by rw [abs_of_neg hu1_neg]; linarith only [hu1_lo]
      have hu3' : |u1| ^ 3 ≤ (16 / 100) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habsu 3
      have hz2' : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
      nlinarith only [hu3', hz2', hz_pos]
    have hden_ge : (26 / 100 : ℝ) ≤ denomVal a u₀ := by linarith only [hden0_ge, hz_pos]
    have hdiv : |(-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3| / denomVal a u₀ ≤
        ((1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3) / (26 / 100) := by
      calc |(-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3| / denomVal a u₀
          ≤ ((1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3) / denomVal a u₀ :=
            div_le_div_of_nonneg_right hnum hden0_pos.le
        _ ≤ ((1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3) / (26 / 100) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hz_pos])) (by norm_num))
              (by norm_num) hden_ge
    linarith only [hdiv, hz_pos]
  rw [hl1_eq]
  linarith only [hd0, hd1, hd2, hd3, hz_pos]

/-- Uniform proof for all primes m = n + 1 ≥ 53. -/
theorem large_primes {n : ℕ} (hn : 52 ≤ n) (hprime : (n + 1).Prime) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  let m : ℕ := n + 1
  have hm53 : 53 ≤ m := by omega
  have hm7 : 7 ≤ m := by omega
  have hm_odd : Odd m := hprime.odd_of_ne_two (by omega)
  have : NeZero m := ⟨Nat.succ_ne_zero n⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm53R : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm53
  let z : ℝ := 1 / (m : ℝ)
  have hz_pos : 0 < z := by positivity
  have hz_le : z ≤ 1 / 53 := by
    dsimp only [z]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hm53R
  let a : ℝ := Real.sqrt 3 + z / 3
  let u1 : ℝ := (8 * Real.sqrt 3 - 14) - (4 / 5 : ℝ) * z
  let u₀ : ZMod m → ℝ := oneHarm u1
  let ρ : ℝ := (8 / 5 : ℝ) * z
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨hr_lo, hr_hi⟩ := sqrt3_bounds
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_ge1 : 1 ≤ a := by dsimp only [a]; linarith only [hr_lo, hz_pos]
  have ha_lo : (173205 / 100000 : ℝ) ≤ a := by dsimp only [a]; linarith only [hr_lo, hz_pos]
  have ha_hi : a ≤ 174 / 100 := by dsimp only [a]; linarith only [hr_hi, hz_le]
  have hu1_neg : u1 < 0 := by dsimp only [u1]; linarith only [hr_hi, hz_pos]
  have hu1_abs_lo : (1435 / 10000 : ℝ) ≤ |u1| := by
    rw [abs_of_neg hu1_neg]; dsimp only [u1]; linarith only [hr_hi, hz_pos]
  have hu1_abs_hi : |u1| ≤ 16 / 100 := by
    rw [abs_of_neg hu1_neg]; dsimp only [u1]; linarith only [hr_lo, hz_le]
  have hu₀_even : ∀ k, u₀ (-k) = u₀ k := oneHarm_even u1
  have hu₀_1 : u₀ 1 = u1 := by simp [u₀, oneHarm]
  have hu₀_norm : l1Norm u₀ = 2 * |u1| := oneHarm_l1Norm hm7 u1
  have hu₀_w0 : w0Val u₀ = 2 * u1 := oneHarm_w0 hm7 u1
  have hp1_eq : -p1Val a = 3 + Real.sqrt 3 * z + z ^ 2 / 6 := by
    dsimp only [p1Val, a]; linear_combination (3 / 2 : ℝ) * hr2
  have hp1_ge3 : 3 ≤ -p1Val a := by rw [hp1_eq]; nlinarith only [hr_lo, hz_pos]
  -- Bounds on yVal a u in B_1(u₀, ρ)
  have hy_lo_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → (1731 / 1000 : ℝ) ≤ yVal a u := by
    intro u _ hball
    have hdiff : |w0Val u - w0Val u₀| ≤ ρ := by
      have hsub : w0Val u - w0Val u₀ = ∑ k : ZMod m, (u - u₀) k := by
        unfold w0Val; rw [← Finset.sum_sub_distrib]; rfl
      rw [hsub]; exact (abs_sum_le_l1Norm (u - u₀)).trans hball
    have hw_lo : 2 * u1 - ρ ≤ w0Val u := by rw [← hu₀_w0]; linarith only [(abs_le.mp hdiff).1]
    have hy_ge : a + (2 * u1 - ρ) * z ≤ yVal a u := by
      dsimp only [yVal, z]
      have : (2 * u1 - ρ) / (m : ℝ) ≤ w0Val u / (m : ℝ) :=
        div_le_div_of_nonneg_right hw_lo hm_pos.le
      linarith only [this, show (2 * u1 - ρ) * (1 / (m : ℝ)) = (2 * u1 - ρ) / (m : ℝ) by ring]
    dsimp only [a, u1, ρ] at hy_ge
    nlinarith only [hy_ge, hr_lo, hr_hi, hz_pos, hz_le]
  have hy_hi_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → yVal a u ≤ 1734 / 1000 := by
    intro u _ hball
    have hdiff : |w0Val u - w0Val u₀| ≤ ρ := by
      have hsub : w0Val u - w0Val u₀ = ∑ k : ZMod m, (u - u₀) k := by
        unfold w0Val; rw [← Finset.sum_sub_distrib]; rfl
      rw [hsub]; exact (abs_sum_le_l1Norm (u - u₀)).trans hball
    have hw_hi : w0Val u ≤ 2 * u1 + ρ := by rw [← hu₀_w0]; linarith only [(abs_le.mp hdiff).2]
    have hy_le : yVal a u ≤ a + (2 * u1 + ρ) * z := by
      dsimp only [yVal, z]
      have : w0Val u / (m : ℝ) ≤ (2 * u1 + ρ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hw_hi hm_pos.le
      linarith only [this, show (2 * u1 + ρ) * (1 / (m : ℝ)) = (2 * u1 + ρ) / (m : ℝ) by ring]
    dsimp only [a, u1, ρ] at hy_le
    nlinarith only [hy_le, hr_lo, hr_hi, hz_pos, hz_le]
  -- Bound on 2 * |Rvec a v 1| in B_1(u₀, ρ)
  have hR1_bd : ∀ v, (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ →
      2 * |Rvec a v 1| ≤ (29 / 10 : ℝ) * z ^ 2 := by
    intro v hv_ev hv_ball
    have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm7
    have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm7
    have h12 : (1 : ZMod m) ≠ 2 := by
      simpa using zmod_ne_of_lt (m := m) 1 2 (by omega) (by omega) (by decide)
    have h1n2 : (1 : ZMod m) ≠ -2 := by
      simpa using zmod_ne_neg_of_add_lt (m := m) 1 2 (by omega) (by omega)
    have hcu₀ : conv u₀ u₀ 1 = 0 := by
      rw [oneHarm_conv_sq hm7 u1 1]
      simp only [h10, h12, h1n2, or_self, ↓reduceIte]
    have hv_norm : l1Norm v ≤ 36 / 100 := by
      have h1 : l1Norm v ≤ l1Norm (v - u₀) + l1Norm u₀ := by
        simpa using l1Norm_add_le (v - u₀) u₀
      rw [hu₀_norm] at h1
      dsimp only [ρ] at hv_ball
      linarith only [h1, hv_ball, hu1_abs_hi, hz_le]
    have hcvv1 : 2 * |conv v v 1| ≤ (1088 / 1000 : ℝ) * z := by
      have heq : conv v v 1 = (conv v v - conv u₀ u₀) 1 := by simp [hcu₀]
      rw [heq]
      have hev_diff : ∀ k, (conv v v - conv u₀ u₀) (-k) = (conv v v - conv u₀ u₀) k := fun k => by
        simp only [Pi.sub_apply, conv_even hv_ev hv_ev k, conv_even hu₀_even hu₀_even k]
      have hpair := pair_abs_le_l1Norm hev_diff 1 h1n
      have hlip := l1Norm_conv_sq_sub_le v u₀
      have hsum_le : l1Norm v + l1Norm u₀ ≤ 68 / 100 := by
        rw [hu₀_norm]; linarith only [hv_norm, hu1_abs_hi]
      have hmul : (l1Norm v + l1Norm u₀) * l1Norm (v - u₀) ≤ (68 / 100 : ℝ) * ρ :=
        mul_le_mul hsum_le hv_ball (l1Norm_nonneg _) (by norm_num)
      dsimp only [ρ] at hmul
      linarith only [hpair, hlip, hmul]
    have hcvvv1 : 2 * |conv (conv v v) v 1| ≤ (36 / 100 : ℝ) ^ 3 := by
      have hev3 : ∀ k, conv (conv v v) v (-k) = conv (conv v v) v k :=
        conv_even (conv_even hv_ev hv_ev) hv_ev
      have hpair := pair_abs_le_l1Norm hev3 1 h1n
      have h2 : l1Norm (conv v v) ≤ (36 / 100 : ℝ) ^ 2 := by
        calc l1Norm (conv v v) ≤ l1Norm v * l1Norm v := l1Norm_conv_le v v
          _ ≤ (36 / 100) * (36 / 100) := mul_le_mul hv_norm hv_norm (l1Norm_nonneg v) (by norm_num)
          _ = (36 / 100) ^ 2 := by ring
      have h3 : l1Norm (conv (conv v v) v) ≤ (36 / 100 : ℝ) ^ 3 := by
        calc l1Norm (conv (conv v v) v) ≤ l1Norm (conv v v) * l1Norm v := l1Norm_conv_le _ _
          _ ≤ (36 / 100) ^ 2 * (36 / 100) := mul_le_mul h2 hv_norm (l1Norm_nonneg v) (by norm_num)
          _ = (36 / 100) ^ 3 := by ring
      linarith only [hpair, h3]
    have hR_tri : 2 * |Rvec a v 1| ≤
        (3 * a / 2) * z * (2 * |conv v v 1|) + (1 / 2 : ℝ) * z ^ 2 * (2 * |conv (conv v v) v 1|) := by
      unfold Rvec p2Val
      have h1 := abs_add_le ((-3 * a / 2 / (m : ℝ)) * conv v v 1)
        (((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v 1)
      rw [abs_mul, abs_mul] at h1
      have ha1 : |-3 * a / 2 / (m : ℝ)| = (3 * a / 2) * z := by
        have : -3 * a / 2 / (m : ℝ) = -((3 * a / 2) * z) := by dsimp only [z]; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      have ha2 : |(-1 / 2 : ℝ) / ((m : ℝ) ^ 2)| = (1 / 2 : ℝ) * z ^ 2 := by
        have : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = -((1 / 2 : ℝ) * z ^ 2) := by dsimp only [z]; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      rw [ha1, ha2] at h1
      linarith only [h1]
    have ht1 : (3 * a / 2) * z * (2 * |conv v v 1|) ≤ (3 * (174 / 100) / 2) * z * ((1088 / 1000 : ℝ) * z) := by
      have hc : (3 * a / 2) * z ≤ (3 * (174 / 100) / 2) * z := by nlinarith only [ha_hi, hz_pos]
      exact mul_le_mul hc hcvv1 (by positivity) (by positivity)
    have ht2 : (1 / 2 : ℝ) * z ^ 2 * (2 * |conv (conv v v) v 1|) ≤ (1 / 2 : ℝ) * z ^ 2 * (36 / 100 : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hcvvv1 (by positivity)
    nlinarith only [hR_tri, ht1, ht2, sq_nonneg z]
  -- Apply Tmap_lipschitz_on_ball with L = 1 / 2
  have htail_u₀ : ∀ k ∈ tailSet m, u₀ k = 0 := by
    intro k hk
    have hm' := (Finset.mem_filter.mp hk).2
    simp [u₀, oneHarm, hm'.2.1, hm'.2.2]
  have htail_sum : ∑ k ∈ tailSet m, |u₀ k| = 0 :=
    Finset.sum_eq_zero (fun k hk => by rw [htail_u₀ k hk, abs_zero])
  have hlip : ∀ u v, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ →
                     (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ →
                     l1Norm (Tmap a u - Tmap a v) ≤ (1 / 2 : ℝ) * l1Norm (u - v) := by
    refine Tmap_lipschitz_on_ball hm7 hm_odd a ha_ge1 u₀ hu₀_even ρ hρ_pos
      (1731 / 1000) (1734 / 1000) (36 / 100) (128 / 1000) (18 / 100) (259 / 1000)
      ((4 / 5 : ℝ) * z) ((32 / 25 : ℝ) * z ^ 2) ((34 / 100 : ℝ) * z) ((29 / 10 : ℝ) * z ^ 2)
      (1 / 2)
      (by norm_num) (by norm_num) hy_lo_bd hy_hi_bd
      ?_ (by norm_num) ?_ ?_ (by norm_num) ?_ (by positivity) ?_ ?_ ?_ hR1_bd hp1_ge3 ?_
    · rw [hu₀_norm]; dsimp only [ρ]; linarith only [hu1_abs_hi, hz_le]
    · rw [hu₀_1]; dsimp only [ρ]; linarith only [hu1_abs_lo, hz_le]
    · rw [hu₀_1]; dsimp only [ρ]; linarith only [hu1_abs_hi, hz_le]
    · linarith only [hp1_ge3]
    · intro k hk; rw [htail_u₀ k hk, abs_zero, zero_add]; dsimp only [ρ]; linarith
    · rw [htail_sum, zero_add]; dsimp only [ρ]; ring_nf; rfl
    · have h1 : (3 * a / (2 * (m : ℝ))) * (36 / 100 : ℝ) ^ 2 = (3 * a / 2) * (36 / 100 : ℝ) ^ 2 * z := by
        dsimp only [z]; ring
      have h2 : (1 / (2 * (m : ℝ) ^ 2)) * (36 / 100 : ℝ) ^ 3 = (1 / 2 : ℝ) * (36 / 100 : ℝ) ^ 3 * z ^ 2 := by
        dsimp only [z]; ring
      rw [h1, h2]
      have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
      nlinarith only [ha_hi, hz_pos, hz2]
    · -- Verify the scalar contraction inequality L_comm + max L_D1 L_D2 ≤ 1/2!
      dsimp only
      have hm_z : (1 : ℝ) / (m : ℝ) = z := rfl
      have h_ls : (1 : ℝ) / (2 * (m : ℝ)) = z / 2 := by dsimp only [z]; ring
      have h_lden : (1 + 2 * (1734 / 1000 : ℝ)) / (m : ℝ) = (4468 / 1000 : ℝ) * z := by
        dsimp only [z]; ring
      have h_lg0 : (3 * (1734 / 1000 : ℝ) ^ 2 - 3) / 2 / (m : ℝ) = (3010134 / 1000000 : ℝ) * z := by
        dsimp only [z]; ring
      have h_l1 : ((3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2) / (m : ℝ) ≤ (244 / 100 : ℝ) * z := by
        have h3a : 3 * a ^ 2 - 3 ≤ 3 * (174 / 100 : ℝ) ^ 2 - 3 := by nlinarith only [ha_lo, ha_hi]
        have hfrac : (3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2 ≤ 244 / 100 := by
          have := div_le_div_of_nonneg_right h3a (by norm_num : (0 : ℝ) ≤ (1731 / 1000 + 2 : ℝ) ^ 2)
          linarith only [this]
        have hrew : ((3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2) / (m : ℝ) =
            ((3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2) * z := by dsimp only [z]; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hfrac hz_pos.le
      have h_lr : (3 * a / (2 * (m : ℝ))) * (2 * (36 / 100 : ℝ)) +
          (1 / (2 * (m : ℝ) ^ 2)) * (3 * (36 / 100 : ℝ) ^ 2) ≤ (190 / 100 : ℝ) * z := by
        have hrew : (3 * a / (2 * (m : ℝ))) * (2 * (36 / 100 : ℝ)) +
            (1 / (2 * (m : ℝ) ^ 2)) * (3 * (36 / 100 : ℝ) ^ 2) =
            (3 * (36 / 100 : ℝ) * a) * z + (3 * (36 / 100 : ℝ) ^ 2 / 2) * z ^ 2 := by
          dsimp only [z]; ring
        rw [hrew]
        have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
        nlinarith only [ha_hi, hz_pos, hz2]
      have h_lg0_div : (3 * (1734 / 1000 : ℝ) ^ 2 - 3) / 2 / (m : ℝ) / (-p1Val a) ≤ (101 / 100 : ℝ) * z := by
        rw [h_lg0]
        calc (3010134 / 1000000 : ℝ) * z / (-p1Val a)
            ≤ ((3010134 / 1000000 : ℝ) * z) / 3 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hp1_ge3
          _ ≤ (101 / 100 : ℝ) * z := by linarith only [hz_pos]
      have h_rw : max ((1 : ℝ) / 3) (max (1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)))
          (1 / (259 / 1000))) = 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)) := by
        have h1 : (1 : ℝ) / (259 / 1000) ≤ 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)) := by norm_num
        have h2 : (1 : ℝ) / 3 ≤ 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)) := by norm_num
        rw [max_eq_left h1, max_eq_right h2]
      have h_rw_lr : max ((1 : ℝ) / 3) (max (1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)))
          (1 / (259 / 1000))) * ((3 * a / (2 * (m : ℝ))) * (2 * (36 / 100 : ℝ)) +
          (1 / (2 * (m : ℝ) ^ 2)) * (3 * (36 / 100 : ℝ) ^ 2)) ≤ (796 / 100 : ℝ) * z := by
        rw [h_rw]
        have hmul := mul_le_mul_of_nonneg_left h_lr (by norm_num : (0 : ℝ) ≤ 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)))
        linarith only [hmul, hz_pos]
      rw [h_ls, h_lden]
      have h_max_D : max ((29 / 10 : ℝ) * z ^ 2 * ((1734 / 1000 + 2) / 2 / 2) /
            ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2)
          ((1734 / 1000 + 2) / 2 * (2 * ((4 / 5 : ℝ) * z)) / (259 / 1000)) ≤ (116 / 10 : ℝ) * z := by
        apply max_le
        · have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
          have hrew : (29 / 10 : ℝ) * z ^ 2 * ((1734 / 1000 + 2) / 2 / 2) /
              ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2 =
              ((29 / 10 : ℝ) * ((1734 / 1000 + 2) / 2 / 2) /
                ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2) * z ^ 2 := by ring
          rw [hrew]; nlinarith only [hz2, hz_pos]
        · linarith only [hz_pos]
      have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
      have hz3 : z ^ 3 ≤ z / (53 ^ 2) := by nlinarith only [hz_pos, hz_le, hz2]
      have h_t3 : (29 / 10 : ℝ) * z ^ 2 * (z / 2) * (18 / 100) /
          ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2 ≤ (2 / 100 : ℝ) * z := by
        have hrew : (29 / 10 : ℝ) * z ^ 2 * (z / 2) * (18 / 100) /
            ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2 =
            ((29 / 10 : ℝ) / 2 * (18 / 100) / ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2) * z ^ 3 := by ring
        rw [hrew]; nlinarith only [hz3, hz_pos]
      have h_t4 : z / 2 * ((32 / 25 : ℝ) * z ^ 2) / (259 / 1000) ≤ (2 / 100 : ℝ) * z := by
        have hrew : z / 2 * ((32 / 25 : ℝ) * z ^ 2) / (259 / 1000) =
            ((16 / 25 : ℝ) / (259 / 1000)) * z ^ 3 := by ring
        rw [hrew]; nlinarith only [hz3, hz_pos]
      have h_t5 : ((1734 / 1000 + 2) / 2 * ((32 / 25 : ℝ) * z ^ 2) + (34 / 100 : ℝ) * z) *
          ((4468 / 1000 : ℝ) * z) / (259 / 1000) ^ 2 ≤ (50 / 100 : ℝ) * z := by
        have hrew : ((1734 / 1000 + 2) / 2 * ((32 / 25 : ℝ) * z ^ 2) + (34 / 100 : ℝ) * z) *
            ((4468 / 1000 : ℝ) * z) / (259 / 1000) ^ 2 =
            ((1734 / 1000 + 2) / 2 * (32 / 25 : ℝ) * (4468 / 1000) / (259 / 1000) ^ 2) * z ^ 3 +
            ((34 / 100 : ℝ) * (4468 / 1000) / (259 / 1000) ^ 2) * z ^ 2 := by ring
        rw [hrew]; nlinarith only [hz2, hz3, hz_pos]
      linarith only [h_lg0_div, h_l1, h_t3, h_t4, h_t5, h_rw_lr, h_max_D, hz_le, hz_pos]
  -- Apply exists_fixedPt_Tmap
  have hstep : l1Norm (Tmap a u₀ - u₀) ≤ (1 - 1 / 2) * ρ := by
    have h := large_step0_bound hm53
    dsimp only [ρ]
    linarith only [h]
  obtain ⟨u, hu_ev, hu_ball, hu_fix⟩ := exists_fixedPt_Tmap a u₀ hu₀_even ρ (1 / 2)
    hρ_pos (by norm_num) (by norm_num) hstep hlip
  -- Verify side conditions of circulant_of_fixedPt!
  have hy_lo : (1731 / 1000 : ℝ) ≤ yVal a u := hy_lo_bd u hu_ev hu_ball
  have hy_hi : yVal a u ≤ 1734 / 1000 := hy_hi_bd u hu_ev hu_ball
  have hs_pos : 0 < sVal a u := by dsimp only [sVal]; linarith only [hy_lo]
  have hu_norm : l1Norm u ≤ 36 / 100 := by
    have h1 : l1Norm u ≤ l1Norm (u - u₀) + l1Norm u₀ := by simpa using l1Norm_add_le (u - u₀) u₀
    rw [hu₀_norm] at h1; dsimp only [ρ] at hu_ball; linarith only [h1, hu_ball, hu1_abs_hi, hz_le]
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm7
  have hu1_diff : 2 * |u 1 - u₀ 1| ≤ ρ := by
    have hev : ∀ k, (u - u₀) (-k) = (u - u₀) k := fun k => by simp only [Pi.sub_apply, hu_ev k, hu₀_even k]
    exact (pair_abs_le_l1Norm hev 1 h1n).trans hu_ball
  have hu1_abs : (128 / 1000 : ℝ) ≤ |u 1| := by
    have h := abs_sub_abs_le_abs_sub (u₀ 1) (u 1); rw [abs_sub_comm, hu₀_1] at h
    rw [hu₀_1] at hu1_diff
    dsimp only [ρ] at hu1_diff; linarith only [h, hu1_diff, hu1_abs_lo, hz_le]
  have hu1_ne : u 1 ≠ 0 := abs_pos.mp (by linarith only [hu1_abs])
  have hden_pos : 0 < denomVal a u := by
    dsimp only [denomVal]
    nlinarith only [hp1_ge3, hy_lo, hy_hi]
  obtain ⟨hfp0, hfp_ne⟩ := Tmap_fixedPt_eqs a hu_ev hu_fix (by linarith only [hp1_ge3])
    hs_pos.ne' hu1_ne hden_pos.ne'
  have hu2_abs : |u 2| ≤ 2 / 100 := by
    have h20 : (2 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 2 0 (by omega) (by omega) (by decide)
    have h2n2 : (2 : ZMod m) ≠ -2 := zmod_ne_neg_of_odd hm_odd h20
    have h21 : (2 : ZMod m) ≠ 1 := by simpa using zmod_ne_of_lt (m := m) 2 1 (by omega) (by omega) (by decide)
    have h2n1 : (2 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 1 (by omega) (by omega)
    have hu₀2 : u₀ 2 = 0 := by simp [u₀, oneHarm, h21, h2n1]
    have hev : ∀ k, (u - u₀) (-k) = (u - u₀) k := fun k => by simp only [Pi.sub_apply, hu_ev k, hu₀_even k]
    have h2 := (pair_abs_le_l1Norm hev 2 h2n2).trans hu_ball
    simp only [Pi.sub_apply, hu₀2, sub_zero] at h2
    dsimp only [ρ] at h2; linarith only [h2, hz_le]
  have hneq : u 1 ≠ u 2 := by
    intro heq; rw [heq] at hu1_abs; linarith only [hu1_abs, hu2_abs]
  have hu_k_le : ∀ k : ZMod m, |u k| ≤ 36 / 100 := by
    intro k
    have h1 : |u k| ≤ l1Norm u := Finset.single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith only [h1, hu_norm]
  refine circulant_of_fixedPt hprime (by omega) a u hu_ev ?_ ?_ ?_ ?_ ?_ ?_ ?_ hneq
  · dsimp only [yVal, w0Val, p1Val, Rvec, p2Val, m] at hfp0; push_cast at hfp0 ⊢; linarith only [hfp0]
  · intro k hk
    have h := hfp_ne k hk
    dsimp only [yVal, w0Val, p1Val, sVal, Rvec, p2Val, m] at h; push_cast at h ⊢; linarith only [h]
  · dsimp only [sVal, yVal, w0Val, m] at hs_pos; push_cast at hs_pos ⊢; exact hs_pos
  · have hdiv : (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / 53 := by
      calc (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right hu_norm hm_pos.le
        _ ≤ (36 / 100 : ℝ) / 53 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm53R
    dsimp only [m] at hdiv; push_cast at hdiv ⊢; linarith only [ha_lo, hdiv]
  · have hdiv : (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / 53 := by
      calc (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right hu_norm hm_pos.le
        _ ≤ (36 / 100 : ℝ) / 53 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm53R
    dsimp only [m] at hdiv; push_cast at hdiv ⊢; linarith only [ha_hi, hdiv]
  · have hn52 : (52 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hw0_le : |w0Val u| ≤ 36 / 100 := (abs_sum_le_l1Norm u).trans hu_norm
    have hdiv : w0Val u / (m : ℝ) ≤ (36 / 100 : ℝ) / 53 := by
      calc w0Val u / (m : ℝ) ≤ (36 / 100 : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right (abs_le.mp hw0_le).2 hm_pos.le
        _ ≤ (36 / 100 : ℝ) / 53 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm53R
    have hu0_lo : -(36 / 100 : ℝ) ≤ u 0 := (abs_le.mp (hu_k_le 0)).1
    dsimp only [w0Val, m] at hdiv; push_cast at hdiv ⊢
    nlinarith only [hn52, ha_lo, hu0_lo, hdiv]
  · intro k _
    have huk : u k ≤ 36 / 100 := (abs_le.mp (hu_k_le k)).2
    dsimp only [yVal, w0Val, m] at hy_lo; push_cast at hy_lo ⊢
    linarith only [hy_lo, huk]

end NeonMorley



open Matrix OMA.S_arxiv_2610_01216

namespace MorleyPrime

/-- A nonconstant circulant profile over a prime field separates each pair of rows. -/
theorem circulant_separates {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hnon : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ f x ≠ f y)
    (i j : ZMod p) (hij : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ f (k - i) ≠ f (k - j) := by
  by_contra! h
  let a := j - i
  have ha : a ≠ 0 := sub_ne_zero.mpr hij.symm
  have step (t : ZMod p) (ht : t ≠ 0) (hta : t ≠ a) : f t = f (t - a) := by
    have hki : i + t ≠ i := by simpa using ht
    have hkj : i + t ≠ j := by
      intro he
      apply hta
      dsimp [a]
      rw [← he]
      abel
    have h1 : i + t - i = t := by abel
    have h2 : i + t - j = t - a := by dsimp [a]; abel
    simpa only [h1, h2] using h (i + t) hki hkj
  have chain : ∀ v : ℕ, v < p → v ≠ 0 → f ((v : ZMod p) * a) = f a := by
    intro v
    induction v with
    | zero => simp
    | succ v ih =>
      intro hv _
      by_cases h0 : v = 0
      · simp [h0]
      have hcast (u : ℕ) (hu : u < p) (hup : u ≠ 0) : (u : ZMod p) ≠ 0 := by
        intro he
        have he' := congrArg ZMod.val he
        rw [ZMod.val_natCast_of_lt hu, ZMod.val_zero] at he'
        exact hup he'
      have hv' : v < p := by omega
      have hmul : ((v + 1 : ℕ) : ZMod p) * a ≠ a := by
        push_cast
        rw [add_mul, one_mul]
        intro he
        exact (mul_ne_zero (hcast v hv' h0) ha) (add_eq_right.mp he)
      calc
        f ((↑(v + 1) : ZMod p) * a) = f ((↑(v + 1) : ZMod p) * a - a) :=
          step _ (mul_ne_zero (hcast (v+1) hv (by omega)) ha) hmul
        _ = f ((v : ZMod p) * a) := by push_cast; ring_nf
        _ = f a := ih hv' h0
  have all (x : ZMod p) (hx : x ≠ 0) : f x = f a := by
    let v := x / a
    have hv : v.val ≠ 0 := by
      intro he
      have hh : v = 0 := (ZMod.val_eq_zero v).mp he
      exact div_ne_zero hx ha hh
    simpa only [ZMod.natCast_zmod_val, v, div_mul_cancel₀ x ha] using chain v.val (ZMod.val_lt v) hv
  obtain ⟨x, y, hx, hy, hxy⟩ := hnon
  exact hxy ((all x hx).trans (all y hy).symm)

end MorleyPrime


open Matrix BigOperators
open scoped NNReal

namespace MorleyCert

structure Ball where
  mid : ℚ
  rad : ℚ

def Ball.has (b : Ball) (x : ℝ) : Prop := |x - b.mid| ≤ b.rad

def Ball.point (q : ℚ) : Ball := ⟨q, 0⟩

def Ball.add (a b : Ball) : Ball := ⟨a.mid + b.mid, a.rad + b.rad⟩

def Ball.neg (a : Ball) : Ball := ⟨-a.mid, a.rad⟩

def Ball.mul (a b : Ball) : Ball :=
  ⟨a.mid * b.mid, |a.mid| * b.rad + |b.mid| * a.rad + a.rad * b.rad⟩

def Ball.bound (b : Ball) : ℚ := |b.mid| + b.rad

theorem Ball.point_has (q : ℚ) : (point q).has (q : ℝ) := by simp [point, has]

theorem Ball.has_add {a b : Ball} {x y : ℝ} (hx : a.has x) (hy : b.has y) :
    (a.add b).has (x+y) := by
  unfold has add at *
  push_cast
  rw [show x + y - (↑a.mid + ↑b.mid) = (x-↑a.mid)+(y-↑b.mid) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

theorem Ball.has_neg {a : Ball} {x : ℝ} (hx : a.has x) : a.neg.has (-x) := by
  unfold has neg at *
  push_cast
  rw [show -x - -↑a.mid = -(x - ↑a.mid) by ring, abs_neg]
  exact hx

theorem Ball.has_mul {a b : Ball} {x y : ℝ} (hx : a.has x) (hy : b.has y) :
    (a.mul b).has (x*y) := by
  unfold has mul at *
  push_cast
  rw [show x*y - ↑a.mid*↑b.mid = ↑a.mid*(y-↑b.mid)+↑b.mid*(x-↑a.mid)+(x-↑a.mid)*(y-↑b.mid) by ring]
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem Ball.le_bound {a : Ball} {x : ℝ} (hx : a.has x) : |x| ≤ (a.bound : ℝ) := by
  unfold has bound at *
  push_cast
  rw [← sub_add_cancel x (a.mid : ℝ)]
  exact (abs_add_le ..).trans (by rw [add_comm]; exact add_le_add le_rfl hx)

def Ball.sumList : List Ball → Ball
  | [] => point 0
  | i :: is => i.add (sumList is)

theorem Ball.has_sumList (l : List Ball) (v : List ℝ)
    (h : List.Forall₂ Ball.has l v) : (sumList l).has v.sum := by
  induction h with
  | nil => simpa [sumList] using point_has 0
  | cons h _ ih => exact has_add h ih

def Ball.sum {n : ℕ} (b : Fin n → Ball) : Ball :=
  sumList (List.ofFn b)

theorem Ball.has_sum {n : ℕ} {b : Fin n → Ball} {v : Fin n → ℝ}
    (h : ∀ i, (b i).has (v i)) : (Ball.sum b).has (∑ i, v i) := by
  have hh : ∀ {m : ℕ} (f : Fin m → Ball) (g : Fin m → ℝ),
      (∀ i, (f i).has (g i)) → List.Forall₂ Ball.has (List.ofFn f) (List.ofFn g) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro f g hfg
      rw [List.ofFn_succ, List.ofFn_succ]
      exact .cons (hfg 0) (ih _ _ fun i => hfg i.succ)
  simpa only [Ball.sum, List.sum_ofFn] using has_sumList _ _ (hh b v h)

inductive Poly (ι : Type*) where
  | const (q : ℚ)
  | var (i : ι)
  | plus (a b : Poly ι)
  | opp (a : Poly ι)
  | times (a b : Poly ι)

instance {ι : Type*} : Add (Poly ι) := ⟨Poly.plus⟩
instance {ι : Type*} : Neg (Poly ι) := ⟨Poly.opp⟩
instance {ι : Type*} : Sub (Poly ι) := ⟨fun a b => a + -b⟩
instance {ι : Type*} : Mul (Poly ι) := ⟨Poly.times⟩
instance {ι : Type*} (n : ℕ) : OfNat (Poly ι) n := ⟨Poly.const n⟩

def Poly.sum {ι : Type*} {n : ℕ} (p : Fin n → Poly ι) : Poly ι :=
  (List.ofFn p).foldr (· + ·) 0

def Poly.eval {ι : Type*} {R : Type*} [Add R] [Neg R] [Mul R] [RatCast R]
    (x : ι → R) : Poly ι → R
  | .const q => q
  | .var i => x i
  | .plus a b => eval x a + eval x b
  | .opp a => -eval x a
  | .times a b => eval x a * eval x b

variable {ι : Type*}

@[simp] theorem Poly.eval_add (x : ι → ℝ) (a b : Poly ι) :
    eval x (a+b) = eval x a + eval x b := rfl
@[simp] theorem Poly.eval_neg (x : ι → ℝ) (a : Poly ι) : eval x (-a) = -eval x a := rfl
@[simp] theorem Poly.eval_sub (x : ι → ℝ) (a b : Poly ι) : eval x (a-b) = eval x a - eval x b := by
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem Poly.eval_mul (x : ι → ℝ) (a b : Poly ι) :
    eval x (a*b) = eval x a * eval x b := rfl
@[simp] theorem Poly.eval_num (x : ι → ℝ) (n : ℕ) [n.AtLeastTwo] :
    eval x (OfNat.ofNat n) = (OfNat.ofNat n : ℝ) := by
  change ((n : ℚ) : ℝ) = n
  simp
@[simp] theorem Poly.eval_two (x : ι → ℝ) : eval x 2 = 2 := by change ((2 : ℚ) : ℝ) = 2; norm_num
@[simp] theorem Poly.eval_three (x : ι → ℝ) : eval x 3 = 3 := by change ((3 : ℚ) : ℝ) = 3; norm_num
@[simp] theorem Poly.eval_four (x : ι → ℝ) : eval x 4 = 4 := by change ((4 : ℚ) : ℝ) = 4; norm_num
@[simp] theorem Poly.eval_zero (x : ι → ℝ) : eval x 0 = 0 := by change ((0 : ℚ) : ℝ) = 0; simp
@[simp] theorem Poly.eval_one (x : ι → ℝ) : eval x 1 = 1 := by change ((1 : ℚ) : ℝ) = 1; simp
@[simp] theorem Poly.eval_const (x : ι → ℝ) (q : ℚ) : eval x (const q) = q := rfl
@[simp] theorem Poly.eval_var (x : ι → ℝ) (i : ι) : eval x (var i) = x i := rfl
@[simp] theorem Poly.eval_sum {n : ℕ} (x : ι → ℝ) (p : Fin n → Poly ι) :
    eval x (Poly.sum p) = ∑ i, eval x (p i) := by
  induction n with
  | zero => simp [Poly.sum]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Poly.sum, List.ofFn_succ, List.foldr_cons, eval_add]
    exact congrArg (eval x (p 0) + ·) (ih _)

def Poly.encl (I : ι → Ball) : Poly ι → Ball
  | .const q => Ball.point q
  | .var i => I i
  | .plus a b => (encl I a).add (encl I b)
  | .opp a => (encl I a).neg
  | .times a b => (encl I a).mul (encl I b)

theorem Poly.encl_correct (I : ι → Ball) (x : ι → ℝ) (hx : ∀ i, (I i).has (x i))
    (f : Poly ι) : (encl I f).has (eval x f) := by
  induction f with
  | const q => exact Ball.point_has q
  | var i => exact hx i
  | plus a b ha hb => exact Ball.has_add ha hb
  | opp a ha => exact Ball.has_neg ha
  | times a b ha hb => exact Ball.has_mul ha hb

theorem Poly.eval_rat (x : ι → ℚ) (f : Poly ι) :
    eval (fun i => (x i : ℝ)) f = (eval x f : ℚ) := by
  induction f <;> simp [eval, *, Rat.cast_add, Rat.cast_mul, Rat.cast_neg]

variable [DecidableEq ι]

def Poly.slope (x y : ι → ℝ) (i : ι) : Poly ι → ℝ
  | .const _ => 0
  | .var j => if j = i then 1 else 0
  | .plus a b => slope x y i a + slope x y i b
  | .opp a => -slope x y i a
  | .times a b => slope x y i a * eval x b + eval y a * slope x y i b

def Poly.slopeEncl (I : ι → Ball) (i : ι) : Poly ι → Ball
  | .const _ => Ball.point 0
  | .var j => Ball.point (if j = i then 1 else 0)
  | .plus a b => (slopeEncl I i a).add (slopeEncl I i b)
  | .opp a => (slopeEncl I i a).neg
  | .times a b =>
    ((slopeEncl I i a).mul (encl I b)).add ((encl I a).mul (slopeEncl I i b))

theorem Poly.slopeEncl_correct (I : ι → Ball) (x y : ι → ℝ)
    (hx : ∀ i, (I i).has (x i)) (hy : ∀ i, (I i).has (y i)) (i : ι) (f : Poly ι) :
    (slopeEncl I i f).has (slope x y i f) := by
  induction f with
  | const q => simpa [slopeEncl, slope] using Ball.point_has 0
  | var j => by_cases h : j = i <;> simp [slopeEncl, slope, h, Ball.has, Ball.point]
  | plus a b ha hb => exact Ball.has_add ha hb
  | opp a ha => exact Ball.has_neg ha
  | times a b ha hb =>
    exact Ball.has_add (Ball.has_mul ha (encl_correct I x hx b))
      (Ball.has_mul (encl_correct I y hy a) hb)

theorem Poly.eval_sub_eval [Fintype ι] (x y : ι → ℝ) (f : Poly ι) :
    eval x f - eval y f = ∑ i, slope x y i f * (x i - y i) := by
  induction f with
  | const q => simp [eval, slope]
  | var j => simp [eval, slope, ite_mul, Finset.sum_ite_eq]
  | plus a b ha hb =>
    simp only [eval, slope, add_mul, Finset.sum_add_distrib, ← ha, ← hb]
    ring
  | opp a ha =>
    simp only [eval, slope, neg_mul, Finset.sum_neg_distrib, ← ha]
    ring
  | times a b ha hb =>
    calc
      _ = (eval x a - eval y a) * eval x b + eval y a * (eval x b - eval y b) := by
        simp only [eval]; ring
      _ = _ := by
        rw [ha, hb, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [slope]
        ring

end MorleyCert

namespace MorleyCert

theorem row_mulVec_bound {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ)
    (i : ι) : |(A *ᵥ v) i| ≤ (∑ j, |A i j|) * ‖v‖ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j

theorem unit_of_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : ∀ i, (∑ j, |(1-A) i j|) ≤ 1/2) : IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hvw
  let u := v-w
  have hu : A *ᵥ u = 0 := by
    rw [show u = v-w by rfl, Matrix.mulVec_sub, hvw, sub_self]
  have he : (1-A) *ᵥ u = u := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hu, sub_zero]
  have hh : ‖u‖ ≤ (1/2)*‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [Real.norm_eq_abs]
    calc
      |u i| = |((1-A) *ᵥ u) i| := by rw [he]
      _ ≤ (1/2)*‖u‖ := (row_mulVec_bound _ _ _).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  have hz : u = 0 := norm_eq_zero.mp (by linarith [norm_nonneg u])
  exact sub_eq_zero.mp hz

theorem root_of_contraction {m : ℕ} (g : (Fin m → ℝ) → (Fin m → ℝ)) (c : Fin m → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hres : dist (g c) c ≤ r/2)
    (hlip : ∀ u v, dist u c ≤ r → dist v c ≤ r → dist (g u) (g v) ≤ (1/2)*dist u v) :
    ∃ u, dist u c ≤ r ∧ g u = u := by
  let s : Set (Fin m → ℝ) := Metric.closedBall c r
  have hc : c ∈ s := Metric.mem_closedBall_self hr
  have hm : Set.MapsTo g s s := by
    intro u hu
    change dist u c ≤ r at hu
    change dist (g u) c ≤ r
    have H := dist_triangle (g u) (g c) c
    linarith [hlip u c hu (by simpa using hr)]
  have ht : ContractingWith (1/2 : ℝ≥0) (hm.restrict g s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (g u.val) (g v.val) ≤ _ * dist u.val v.val
    simpa using hlip u.val v.val u.property v.property
  obtain ⟨u, hu, hu', _⟩ := ht.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hc (edist_ne_top _ _)
  exact ⟨u, hu, hu'⟩

structure Newton (m : ℕ) where
  inverse : Matrix (Fin m) (Fin m) ℚ
  param : ℚ
  delta : ℚ
  center : Fin m → ℚ
  velocity : Fin m → ℚ
  radius : ℚ

variable {m : ℕ}

def Newton.position (d : Newton m) : Option (Fin m) → ℚ
  | none => d.param
  | some i => d.center i

def Newton.direction (d : Newton m) : Option (Fin m) → ℚ
  | none => 1
  | some i => d.velocity i

def Newton.box (d : Newton m) (r : ℚ) : Option (Fin m) → Ball
  | none => ⟨d.param, d.delta⟩
  | some i => ⟨d.center i, |d.velocity i| * d.delta + r⟩

def Newton.target (d : Newton m) (s : ℝ) (i : Fin m) : ℝ :=
  d.center i + (d.velocity i : ℝ) * (s - d.param)

def Newton.input (s : ℝ) (u : Fin m → ℝ) : Option (Fin m) → ℝ
  | none => s
  | some i => u i

def Newton.preEncl (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    (r : ℚ) (i : Fin m) (a : Option (Fin m)) : Ball :=
  Ball.sum fun j => (Ball.point (d.inverse i j)).mul (Poly.slopeEncl (d.box r) a (F j))

def Newton.identityMinus (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    (i j : Fin m) : Ball :=
  (Ball.point (if i = j then 1 else 0)).add ((d.preEncl F d.radius i (some j)).neg)

def Newton.residual (d : Newton m) (F : Fin m → Poly (Option (Fin m))) (i : Fin m) : ℚ :=
  (List.ofFn fun j => d.inverse i j * Poly.eval d.position (F j)).sum

def Newton.resSlope (d : Newton m) (F : Fin m → Poly (Option (Fin m))) (i : Fin m) : Ball :=
  (d.preEncl F 0 i none).add <|
    Ball.sum fun j => (d.preEncl F 0 i (some j)).mul (Ball.point (d.velocity j))

def Newton.Valid (d : Newton m) (F : Fin m → Poly (Option (Fin m))) : Prop :=
  0 ≤ d.delta ∧ 0 ≤ d.radius ∧
    (∀ i, (List.ofFn fun j => (d.identityMinus F i j).bound).sum ≤ 1/2) ∧
    (∀ i, |d.residual F i| + d.delta * (d.resSlope F i).bound ≤ d.radius/2)

instance (d : Newton m) (F : Fin m → Poly (Option (Fin m))) :
    Decidable (d.Valid F) := by unfold Newton.Valid; infer_instance

theorem Newton.box_correct (d : Newton m) {s : ℝ} (hs : |s - d.param| ≤ d.delta)
    {u : Fin m → ℝ} {r : ℚ} (hu : ∀ i, |u i - d.target s i| ≤ r) :
    ∀ a, (d.box r a).has (Newton.input s u a) := by
  rintro (_ | i)
  · exact hs
  · unfold Ball.has Newton.box Newton.input
    push_cast
    rw [show u i - ↑(d.center i) = (u i - d.target s i) +
        (d.velocity i : ℝ) * (s - d.param) by unfold target; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (hu i)

theorem Newton.preEncl_correct (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    {r : ℚ} {x y : Option (Fin m) → ℝ} (hx : ∀ a, (d.box r a).has (x a))
    (hy : ∀ a, (d.box r a).has (y a)) (i : Fin m) (a : Option (Fin m)) :
    (d.preEncl F r i a).has (∑ j, (d.inverse i j : ℝ) * Poly.slope x y a (F j)) := by
  apply Ball.has_sum
  intro j
  exact Ball.has_mul (Ball.point_has _) (Poly.slopeEncl_correct _ _ _ hx hy _ _)

theorem Newton.pre_sub (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    (x y : Option (Fin m) → ℝ) (i : Fin m) :
    (∑ j, (d.inverse i j : ℝ) * Poly.eval x (F j)) -
      (∑ j, (d.inverse i j : ℝ) * Poly.eval y (F j)) =
        ∑ a, (∑ j, (d.inverse i j : ℝ) * Poly.slope x y a (F j)) * (x a - y a) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, Poly.eval_sub_eval, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem Newton.have_root (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    (hv : d.Valid F) (s : ℝ) (hs : |s - d.param| ≤ d.delta) :
    ∃ u : Fin m → ℝ, (∀ i, |u i - d.target s i| ≤ d.radius) ∧
      ∀ i, Poly.eval (Newton.input s u) (F i) = 0 := by
  rcases hv with ⟨hdel, hrad, hsmall, hres⟩
  have hr : (0 : ℝ) ≤ d.radius := by exact_mod_cast hrad
  let c := d.target s
  let B : Matrix (Fin m) (Fin m) ℝ := fun i j => d.inverse i j
  let f (u : Fin m → ℝ) : Fin m → ℝ := fun i => Poly.eval (Newton.input s u) (F i)
  let g (u : Fin m → ℝ) := u - B *ᵥ f u
  let J (u v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
    fun i j => Poly.slope (Newton.input s u) (Newton.input s v) (some j) (F i)
  have w {u : Fin m → ℝ} (hu : dist u c ≤ d.radius) (i : Fin m) :
      |u i - c i| ≤ d.radius := by
    rw [dist_pi_le_iff hr] at hu
    exact hu i
  have hrow (u v : Fin m → ℝ) (hu : dist u c ≤ d.radius) (hv : dist v c ≤ d.radius) (i : Fin m) :
      (∑ j, |(1 - B * J u v) i j|) ≤ 1/2 := by
    calc
      _ ≤ ∑ j, ((d.identityMinus F i j).bound : ℝ) := Finset.sum_le_sum (fun j _ => ?_)
      _ ≤ _ := ?_
    · apply Ball.le_bound (a := d.identityMinus F i j)
      simp only [identityMinus, Matrix.sub_apply, Matrix.one_apply, B, J]
      rw [sub_eq_add_neg]
      apply Ball.has_add
      · by_cases h : i = j <;> simp [h, Ball.has, Ball.point]
      · exact Ball.has_neg (d.preEncl_correct F (d.box_correct hs (w hu)) (d.box_correct hs (w hv)) _ _)
    · have hh := hsmall i
      rw [List.sum_ofFn] at hh
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hh
  have hdiff (u v : Fin m → ℝ) : g u - g v = (1 - B * J u v) *ᵥ (u-v) := by
    funext i
    have hh := d.pre_sub F (Newton.input s u) (Newton.input s v) i
    rw [Fintype.sum_option] at hh
    simp only [Newton.input, sub_self, mul_zero, zero_add] at hh
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have h1 : ((B * J u v) *ᵥ (u-v)) i =
        ∑ a : Fin m, (∑ j, (d.inverse i j : ℝ) * Poly.slope (Newton.input s u)
          (Newton.input s v) (some a) (F j)) * (u a-v a) := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      apply Finset.sum_congr rfl
      intro a _
      rw [Matrix.mul_apply]
    simp only [g, Pi.sub_apply, h1, ← hh]
    change u i - (∑ j, (d.inverse i j : ℝ) * Poly.eval (Newton.input s u) (F j)) - _ = _
    change _ = u i - v i - _
    simp only [B, f, Matrix.mulVec, dotProduct]
    ring
  have hres' : dist (g c) c ≤ (d.radius : ℝ)/2 := by
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    have hcc : ∀ i, |c i - d.target s i| ≤ (0 : ℝ) := by simp [c]
    have h0 : ∀ a, (d.box 0 a).has (d.position a : ℝ) := by
      have hdelR : (0 : ℝ) ≤ d.delta := by exact_mod_cast hdel
      rintro (_ | j)
      · simpa [Newton.position, Newton.box, Ball.has] using hdelR
      · simp [Newton.position, Newton.box, Ball.has]
        positivity
    let x := Newton.input s c
    let y := fun a => (d.position a : ℝ)
    have hdif (a : Option (Fin m)) : x a - y a = (d.direction a : ℝ)*(s-d.param) := by
      cases a <;> simp [x, y, Newton.input, Newton.position, Newton.direction, c, Newton.target]
    have hb := d.pre_sub F x y i
    simp_rw [hdif, ← mul_assoc, ← Finset.sum_mul] at hb
    simp only [Fintype.sum_option, Newton.direction, Rat.cast_one, mul_one] at hb
    have hbb : (d.resSlope F i).has
        ((∑ j, (d.inverse i j : ℝ) * Poly.slope x y none (F j)) +
         ∑ a : Fin m, (∑ j, (d.inverse i j : ℝ) * Poly.slope x y (some a) (F j)) *
           (d.velocity a : ℝ)) := by
      apply Ball.has_add
      · exact d.preEncl_correct F (d.box_correct hs (by simpa using hcc)) h0 _ _
      · apply Ball.has_sum
        intro a
        exact Ball.has_mul (d.preEncl_correct F (d.box_correct hs (by simpa using hcc)) h0 _ _)
          (Ball.point_has _)
    have hbase : (∑ j, (d.inverse i j : ℝ) * Poly.eval y (F j)) = (d.residual F i : ℝ) := by
      simp [y, Poly.eval_rat, residual, List.sum_ofFn, Rat.cast_sum, Rat.cast_mul]
    have hcalc :
        (B *ᵥ f c) i = (d.residual F i : ℝ) +
          (((∑ j, (d.inverse i j : ℝ) * Poly.slope x y none (F j)) +
            ∑ a : Fin m, (∑ j, (d.inverse i j : ℝ) * Poly.slope x y (some a) (F j)) *
              (d.velocity a : ℝ))) * (s - d.param) := by
      rw [hbase] at hb
      change (∑ j, (d.inverse i j : ℝ) * Poly.eval x (F j)) = _
      linarith only [hb]
    rw [Real.dist_eq]
    simp only [g, Pi.sub_apply, sub_sub_cancel_left, abs_neg]
    rw [hcalc]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have hresR : |(d.residual F i : ℝ)| +
        (d.delta : ℝ) * (d.resSlope F i).bound ≤ (d.radius : ℝ)/2 := by
      exact_mod_cast hres i
    refine (add_le_add_right (mul_le_mul (Ball.le_bound hbb) hs (abs_nonneg _)
        ((abs_nonneg _).trans (Ball.le_bound hbb))) _).trans ?_
    simpa only [mul_comm (↑(d.resSlope F i).bound : ℝ)] using hresR
  have hlip u v (hu : dist u c ≤ d.radius) (hv : dist v c ≤ d.radius) :
      dist (g u) (g v) ≤ (1/2)*dist u v := by
    rw [dist_eq_norm, dist_eq_norm, hdiff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (row_mulVec_bound _ _ _).trans (mul_le_mul_of_nonneg_right (hrow u v hu hv i) (norm_nonneg _))
  obtain ⟨u, hu, hfu⟩ := root_of_contraction g c hr hres' hlip
  have hunit : IsUnit B := isUnit_of_mul_isUnit_left (unit_of_row_bound _ (hrow u u hu hu))
  have hz : B *ᵥ f u = 0 := by
    have he : u - B *ᵥ f u = u := hfu
    exact (sub_eq_self.mp he)
  have hh : f u = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    (by rw [hz, Matrix.mulVec_zero])
  exact ⟨u, w hu, fun i => congrFun hh i⟩

end MorleyCert


open Matrix BigOperators OMA.S_arxiv_2610_01216

namespace MorleyPrime

noncomputable def projection (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)

theorem projection_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    projection ι i j = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ := by
  simp [projection, Matrix.one_apply]

theorem projection_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    (projection ι *ᵥ u) i = u i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, u j := by
  rw [projection, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

theorem projection_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    projection ι *ᵥ (1 : ι → ℝ) = 0 := by
  ext i
  rw [projection_mulVec]
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul, hc]

theorem projection_rank {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (projection ι).rank = Fintype.card ι - 1 := by
  have he : (projection ι).mulVecLin.ker = Submodule.span ℝ {(1 : ι → ℝ)} := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i, ?_⟩
      ext i
      have hh := congrFun hx i
      rw [projection_mulVec] at hh
      simpa using (sub_eq_zero.mp hh).symm
    · rintro ⟨a, rfl⟩
      rw [Matrix.mulVec_smul, projection_one, smul_zero]
  have h := (projection ι).mulVecLin.finrank_range_add_finrank_ker
  rw [he, finrank_span_singleton one_ne_zero, Module.finrank_fintype_fun_eq_card] at h
  change (projection ι).rank + 1 = Fintype.card ι at h
  omega

theorem projection_psd {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (projection ι).PosSemidef := by
  let J : Matrix ι ι ℝ := Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)
  have hJ : J*J=J := by
    ext i j
    rw [Matrix.mul_apply]
    simp [J, nsmul_eq_mul, show (Fintype.card ι : ℝ) ≠ 0 by positivity]
  have hid : projection ι * projection ι = projection ι := by
    change (1-J)*(1-J)=1-J
    simp [sub_mul, mul_sub, hJ]
  have hs : (projection ι).conjTranspose = projection ι := by
    ext i j
    simp [Matrix.conjTranspose_apply, projection_entry, eq_comm]
  simpa only [hs, hid] using Matrix.posSemidef_conjTranspose_mul_self (projection ι)

theorem gram_rank {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℝ} (hu : IsUnit U) {l : ℝ} (hl : 0 < l) :
    let H := l • (U.conjTranspose * projection ι * U)
    H.PosSemidef ∧ H.rank = Fintype.card ι - 1 := by
  dsimp only
  have hdet : U.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hdett : U.conjTranspose.det ≠ 0 := by simpa [Matrix.det_conjTranspose] using hdet
  refine ⟨((projection_psd (ι := ι)).conjTranspose_mul_mul_same U).smul hl.le, ?_⟩
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hl.ne'),
    Matrix.rank_mul_eq_left_of_det_ne_zero U _ hdet,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdett, projection_rank]

noncomputable def weighted (ι : Type*) [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  (4 : ℝ) • ((K * diagonal d) * projection ι * (diagonal d * K))

theorem weighted_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (d : ι → ℝ) (i j : ι) :
    weighted ι K d i j =
      4 * ((∑ k, K i k * d k ^ 2 * K k j) -
        (∑ k, K i k * d k) * (∑ k, d k * K k j) / (Fintype.card ι : ℝ)) := by
  unfold weighted projection
  rw [mul_sub, sub_mul, mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  congr 1
  apply congrArg₂ Sub.sub
  · rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, pow_two]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · let q := (Fintype.card ι : ℝ)⁻¹
    let J : Matrix ι ι ℝ := Matrix.of (fun _ _ => q)
    change ((K * diagonal d * J) * (diagonal d * K)) i j =
        ((∑ k, K i k * d k) * (∑ k, d k * K k j)) / (Fintype.card ι : ℝ)
    have h (k : ι) : (K * diagonal d * J) i k = (∑ a, K i a * d a) * q := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      simp only [Matrix.mul_diagonal, J, Matrix.of_apply]
    rw [Matrix.mul_apply]
    simp only [h, Matrix.diagonal_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, div_eq_mul_inv]
    ring

theorem weighted_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (d : ι → ℝ) (h : ∀ i j, K i j = K j i) (i j : ι) :
    weighted ι K d i j = weighted ι K d j i := by
  rw [weighted_entry, weighted_entry]
  have H : (∑ k, K i k*d k^2*K k j) = ∑ k, K j k*d k^2*K k i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [h k j, h k i]
    ring
  have H' (a : ι) : (∑ k, d k * K k a) = ∑ k, K a k * d k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [h k a, mul_comm]
  rw [H, H' j, H' i]
  ring

theorem assemble_weighted {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : Fin (n+1) ≃ ι) (K : Matrix ι ι ℝ) (d S : ι → ℝ)
    (hsym : ∀ i j, K i j = K j i) (hdiag : ∀ i, K i i = 1)
    (hrange : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hinv : IsUnit K) (hd : ∀ i, 0 < d i) (hS : ∀ i, 0 < S i)
    (hgram : ∀ i j, weighted ι K d i j = (3*K i j - K i j ^ 3)/2)
    (hker : weighted ι K d *ᵥ S = 0)
    (hsep : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ K i k ≠ K j k) :
    ∃ T : ShapeMatrix n, HasRegularMorley T ∧ NoReflection T := by
  let H := weighted ι K d
  let U := diagonal d * K
  have hU : IsUnit U := by
    apply IsUnit.mul _ hinv
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i => isUnit_iff_ne_zero.mpr (hd i).ne'
  have hH : H = (4 : ℝ) • (U.conjTranspose * projection ι * U) := by
    have hs : K.conjTranspose = K := by ext i j; exact hsym j i
    have hds : (diagonal d).conjTranspose = diagonal d := by simp
    rw [show U = diagonal d * K by rfl, Matrix.conjTranspose_mul, hs, hds]
    rfl
  obtain ⟨hpsd, hrank⟩ := gram_rank hU (by norm_num : (0 : ℝ) < 4)
  rw [← hH] at hpsd hrank
  let T : ShapeMatrix n := K.submatrix e e
  have hg : normalGram T = H.submatrix e e := by
    ext i j
    exact (hgram (e i) (e j)).symm
  have hcard : n+1 = Fintype.card ι := by simpa using Fintype.card_congr e
  refine ⟨T, ?_, ?_⟩
  · unfold HasRegularMorley
    rw [hg]
    refine ⟨fun i j => hsym _ _, fun i => hdiag _, fun i j hij => hrange _ _ (e.injective.ne hij),
      (Matrix.posSemidef_submatrix_equiv e).mpr hpsd, ?_, ?_, ?_⟩
    · rw [Matrix.rank_submatrix, hrank, ← hcard]
      omega
    · refine ⟨S ∘ e, fun i => hS _, ?_⟩
      rw [Matrix.submatrix_mulVec_equiv]
      have hSe : (S ∘ e) ∘ e.symm = S := by ext x; simp
      rw [hSe, show H *ᵥ S = 0 from hker]
      rfl
    · refine ⟨d ∘ e, fun i => hd _, ?_⟩
      have hm : centeredWeight (d ∘ e) =
          (diagonal d * projection ι * diagonal d).submatrix e e := by
        have hc : ((n : ℝ) + 1) = (Fintype.card ι : ℝ) := by exact_mod_cast hcard
        ext i j
        simp only [centeredWeight, Function.comp_apply, Matrix.submatrix_apply, Matrix.mul_diagonal,
          Matrix.diagonal_mul, projection_entry]
        rw [hc]
        by_cases he : i = j
        · subst j
          simp
          ring
        · simp [he, e.injective.ne he]
          ring
      rw [hm]
      change H.submatrix e e =
        (4 : ℝ) • ((K.submatrix e e) * (diagonal d * projection ι * diagonal d).submatrix e e *
          (K.submatrix e e))
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      have hdw : H = (4 : ℝ) • (K * (diagonal d * projection ι * diagonal d) * K) := by
        unfold H weighted
        simp only [mul_assoc]
      rw [hdw]
      rfl
  · intro i j hij
    obtain ⟨k, hki, hkj, hk⟩ := hsep (e i) (e j) (e.injective.ne hij)
    exact ⟨e.symm k, fun h => hki (by simpa using congrArg e h), fun h => hkj (by simpa using congrArg e h), by simpa [T] using hk⟩

end MorleyPrime


open Matrix BigOperators OMA.S_arxiv_2610_01216 MorleyCert

namespace MorleyPrime

open scoped Matrix

theorem weighted_kills {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (K : Matrix ι ι ℝ) (d S : ι → ℝ) (c : ℝ)
    (h : (diagonal d * K) *ᵥ S = fun _ => c) :
    weighted ι K d *ᵥ S = 0 := by
  have he : (fun _ : ι => c) = c • (1 : ι → ℝ) := by ext i; simp
  rw [weighted, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, he,
    Matrix.mulVec_smul, projection_one, smul_zero, Matrix.mulVec_zero, smul_zero]

theorem bounds_at {q r : ℚ} {u : ℝ} (h : |u - q| ≤ r) :
    ((q-r : ℚ) : ℝ) ≤ u ∧ u ≤ ((q+r : ℚ) : ℝ) := by
  rcases abs_le.mp h with ⟨hl,hh⟩
  push_cast
  constructor <;> linarith

theorem lower_at {q r l : ℚ} {u : ℝ} (h : |u - q| ≤ r) (hl : l < q-r) : (l : ℝ) < u :=
  (Rat.cast_lt (K := ℝ)).mpr hl |>.trans_le (bounds_at h).1

theorem upper_at {q r l : ℚ} {u : ℝ} (h : |u - q| ≤ r) (hl : q+r < l) : u < (l : ℝ) :=
  (bounds_at h).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr hl)

def phiPoly {ι : Type*} (a : MorleyCert.Poly ι) : MorleyCert.Poly ι :=
  MorleyCert.Poly.const (1/2) * (3*a - a*a*a)

@[simp] theorem eval_phiPoly {ι : Type*} (x : ι → ℝ) (a : MorleyCert.Poly ι) :
    MorleyCert.Poly.eval x (phiPoly a) = (3*MorleyCert.Poly.eval x a - MorleyCert.Poly.eval x a ^ 3) / 2 := by
  simp [phiPoly]
  ring

section Circulant

variable {p : ℕ} [NeZero p]

abbrev CircVars (p : ℕ) := Fin (p/2+1)

def short (z : ZMod p) : CircVars p := ⟨min z.val (p-z.val), by omega⟩

theorem short_neg (z : ZMod p) : short (-z) = short z := by
  by_cases h : z = 0
  · simp [h]
  letI : NeZero z := ⟨h⟩
  apply Fin.ext
  change min (-z).val (p-(-z).val) = min z.val (p-z.val)
  rw [ZMod.val_neg_of_ne_zero z, Nat.sub_sub_self (ZMod.val_lt z).le, min_comm]

theorem short_nat (i : CircVars p) : short ((i.val : ℕ) : ZMod p) = i := by
  have h := i.isLt
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  apply Fin.ext
  change min (↑i.val : ZMod p).val (p-(↑i.val : ZMod p).val) = i.val
  rw [ZMod.val_natCast_of_lt (by omega), min_eq_left (by omega)]

theorem zmod_eq_short (z : ZMod p) :
    z = ((short z).val : ZMod p) ∨ z = -((short z).val : ZMod p) := by
  by_cases h : z.val ≤ p-z.val
  · left
    simpa only [short, min_eq_left h] using (ZMod.natCast_zmod_val z).symm
  · right
    have hh : p-z.val ≤ z.val := by omega
    have hz : z ≠ 0 := by
      intro he
      simp [he] at h
    letI : NeZero z := ⟨hz⟩
    have h' : ((p-z.val : ℕ) : ZMod p) = -z := by
      rw [← ZMod.val_neg_of_ne_zero z, ZMod.natCast_zmod_val]
    change z = -((min z.val (p-z.val) : ℕ) : ZMod p)
    rw [min_eq_right hh, h', neg_neg]

def circTerm (z : ZMod p) : MorleyCert.Poly (Option (CircVars p)) :=
  if z = 0 then 1 else MorleyCert.Poly.var (some (short z))

theorem circTerm_neg (z : ZMod p) : circTerm (-z) = circTerm z := by
  simp [circTerm, short_neg]

def circEq (p : ℕ) [NeZero p] (i : CircVars p) : MorleyCert.Poly (Option (CircVars p)) :=
  let circ := fun j : Fin p => circTerm (ZMod.finEquiv p j)
  let σ := MorleyCert.Poly.sum circ
  let s := MorleyCert.Poly.sum fun j : Fin p =>
    circ j * circTerm (ZMod.finEquiv p j - (i.val : ZMod p))
  4 * MorleyCert.Poly.var (some 0) * (s - MorleyCert.Poly.const ((p : ℚ)⁻¹) * σ * σ) -
    phiPoly (circTerm (i.val : ZMod p))

def circCenter (c : CircVars p → ℚ) (z : ZMod p) : ℚ :=
  if z=0 then 1 else c (short z)

def CircGood (p : ℕ) [NeZero p] (d : Newton (p/2+1)) (i j : CircVars p) : Prop :=
  0 < d.center 0 - d.radius ∧
  (∀ k : CircVars p, k ≠ 0 → 1 < d.center k - d.radius ∧ d.center k + d.radius < 2) ∧
  i ≠ 0 ∧ j ≠ 0 ∧ d.center i + d.radius < d.center j - d.radius ∧
  ∀ k : Fin p, (ZMod.finEquiv p k) ≠ 0 →
    let z := ZMod.finEquiv p k
    4*d.radius < 2*circCenter d.center z - circCenter d.center (z-1) - circCenter d.center (z+1)

instance (d : Newton (p/2+1)) (i j : CircVars p) :
    Decidable (CircGood p d i j) := by unfold CircGood; infer_instance

set_option maxHeartbeats 800000 in
theorem circ_unit_discrete (f : ZMod p → ℝ) (hpos : ∀ z, 0 < f z)
    (hs : ∀ z, z ≠ 0 → 0 < 2*f z - f (z-1) - f (z+1)) :
    IsUnit (Matrix.circulant f) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let w := u-v
  have hw : Matrix.circulant f *ᵥ w = 0 := by rw [show w=u-v by rfl,Matrix.mulVec_sub,huv,sub_self]
  let g (z : ZMod p) : ℝ := 2*f z - f (z-1) - f (z+1)
  have fx (i j : ZMod p) : g (i-j) = 2*f (i-j)-f (i-1-j)-f (i+1-j) := by
    unfold g
    rw [show i-j-1=i-1-j by abel,show i-j+1=i+1-j by abel]
  let S := ∑ z, f z
  have row (i : ZMod p) : (∑ j, f (i-j)) = S :=
    Equiv.sum_comp (Equiv.subLeft i) f
  have gz (i : ZMod p) : (∑ j, g (i-j)) = 0 := by
    simp_rw [fx,Finset.sum_sub_distrib,← Finset.mul_sum,row]
    ring
  have wzero (i : ZMod p) : (∑ j, f (i-j)*w j)=0 := congrFun hw i
  have wg (i : ZMod p) : (∑ j, g (i-j)*w j)=0 := by
    simp_rw [fx,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,wzero]
    ring
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)) w (by simp)
  have hvz : (∑ j, g (i-j)*(w i-w j))=0 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,gz,wg,zero_mul,sub_self]
  have term_nonnegative (j : ZMod p) (_ : j ∈ Finset.univ) : 0 ≤ g (i-j)*(w i-w j) := by
    by_cases hj : i=j
    · subst j; simp
    · exact mul_nonneg (hs _ (sub_ne_zero.mpr hj)).le (sub_nonneg.mpr (hi _ (Finset.mem_univ _)))
  have hwconst (j : ZMod p) : w j = w i := by
    by_cases hj : i=j
    · exact hj.symm ▸ rfl
    have h := (Finset.sum_eq_zero_iff_of_nonneg term_nonnegative).mp hvz j (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hs _ (sub_ne_zero.mpr hj)).ne')).symm
  have h := wzero i
  simp_rw [hwconst,← Finset.sum_mul,row] at h
  have hS : 0 < S := Finset.sum_pos (fun z _ => hpos z) Finset.univ_nonempty
  have hwi := (mul_eq_zero.mp h).resolve_left hS.ne'
  apply sub_eq_zero.mp
  funext j
  exact (hwconst j).trans hwi

theorem sum_fin_to_zmod (g : ZMod p → ℝ) :
    (∑ i : Fin p, g (ZMod.finEquiv p i)) = ∑ i : ZMod p, g i :=
  Equiv.sum_comp (ZMod.finEquiv p).toEquiv g

theorem circ_of_data {n : ℕ} {p : ℕ} [Fact p.Prime] (hcard : n+1=p)
    (d : Newton (p/2+1)) (i j : CircVars p)
    (hv : d.Valid (circEq p)) (hg : CircGood p d i j) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpd : (p : ℝ) ≠ 0 := by positivity
  have hs : |(d.param : ℝ) - d.param| ≤ d.delta := by
    simpa only [sub_self, abs_zero] using (show (0:ℝ) ≤ d.delta by exact_mod_cast hv.1)
  obtain ⟨x, hx0, hroot⟩ := d.have_root (circEq p) hv d.param hs
  have hx (a : CircVars p) : |x a - d.center a| ≤ d.radius := by simpa [Newton.target] using hx0 a
  rcases hg with ⟨hT, hinterval, hi, hj, hij, hconvex⟩
  let f (z : ZMod p) := MorleyCert.Poly.eval (Newton.input d.param x) (circTerm z)
  have hf0 : f 0 = 1 := by simp [f,circTerm]
  have hfe (z : ZMod p) : f (-z) = f z := by unfold f; rw [circTerm_neg]
  have hf (z : ZMod p) (hz : z ≠ 0) : f z = x (short z) := by simp [f,circTerm,hz,Newton.input]
  let K : Matrix (ZMod p) (ZMod p) ℝ := Matrix.circulant f
  have heven (s t : ZMod p) : f (s-t) = f (t-s) := by rw [← hfe (t-s)]; congr 1; abel
  have hsym (s t : ZMod p) : K s t = K t s := heven s t
  have hd (s : ZMod p) : K s s = 1 := by simp [K, hf0]
  have hrange (s t : ZMod p) (hst : s ≠ t) : 1 < K s t ∧ K s t < 2 := by
    change 1 < f (s-t) ∧ f (s-t) < 2
    have hz : s-t ≠ 0 := sub_ne_zero.mpr hst
    have hh : short (s-t) ≠ 0 := by
      intro hh
      rcases zmod_eq_short (s-t) with he | he <;> simp [hh, hz] at he
    rw [hf _ hz]
    obtain ⟨lo, up⟩ := hinterval _ hh
    exact ⟨by simpa using lower_at (hx _) lo, by simpa using upper_at (hx _) up⟩
  have hfpos (z : ZMod p) : 0 < f z := by
    by_cases h : z=0
    · simp [h,hf0]
    · have hh := (hrange z 0 h).1
      exact (by simpa [K] using (show 0 < K z 0 by linarith))
  have hclose (z : ZMod p) : |f z - (circCenter d.center z : ℝ)| ≤ d.radius := by
    by_cases h : z=0
    · have hρ : (0:ℝ) ≤ d.radius := by exact_mod_cast hv.2.1
      simpa [circCenter,h,hf0] using hρ
    · simpa [circCenter,h,hf z h] using hx (short z)
  have hdiff (z : ZMod p) (hz : z≠0) : 0 < 2*f z-f (z-1)-f (z+1) := by
    let e := ZMod.finEquiv p
    have h : 4*d.radius < 2*circCenter d.center z - circCenter d.center (z-1) -
        circCenter d.center (z+1) := by simpa [e] using hconvex (e.symm z) (by simpa [e] using hz)
    have hh : (4:ℝ)*d.radius < 2*(circCenter d.center z : ℝ) - (circCenter d.center (z-1) : ℝ) -
        (circCenter d.center (z+1) : ℝ) := by exact_mod_cast h
    have hq := abs_le.mp (hclose z)
    have hq₁ := abs_le.mp (hclose (z-1))
    have hq₂ := abs_le.mp (hclose (z+1))
    linarith only [hq.1,hq₁.2,hq₂.2,hh]
  have hunit : IsUnit K := circ_unit_discrete f hfpos hdiff
  let T := x 0
  have hpT : 0 < T := by simpa [T] using lower_at (hx 0) hT
  let w : ZMod p → ℝ := fun _ => Real.sqrt T
  have hw (_ : ZMod p) : 0 < Real.sqrt T := Real.sqrt_pos.mpr hpT
  let σ := ∑ z, f z
  let corr (v : ZMod p) : ℝ := ∑ z, f z * f (z-v)
  have E (i : CircVars p) : 4*T*(corr (i.val : ZMod p) - σ^2/(p:ℝ)) =
      (3*f (i.val : ZMod p) - f (i.val : ZMod p)^3)/2 := by
    have hh := hroot i
    simp only [circEq, MorleyCert.Poly.eval_sub, MorleyCert.Poly.eval_mul, MorleyCert.Poly.eval_four, MorleyCert.Poly.eval_const, MorleyCert.Poly.eval_var,
      MorleyCert.Poly.eval_sum, eval_phiPoly, Newton.input] at hh
    change 4*T*((∑ k : Fin p, f (ZMod.finEquiv p k)*f (ZMod.finEquiv p k-i.val)) -
      ((↑((p:ℚ)⁻¹) : ℝ)*(∑ k : Fin p,f (ZMod.finEquiv p k)))*(∑ k : Fin p,f (ZMod.finEquiv p k))) -
      (3*f _ - f _ ^ 3)/2 = 0 at hh
    rw [sum_fin_to_zmod f, sum_fin_to_zmod (fun v => f v*f (v-i.val)), Rat.cast_inv, Rat.cast_natCast] at hh
    dsimp [corr, σ]
    linear_combination hh
  have ce (z : ZMod p) : corr (-z) = corr z := by
    unfold corr
    calc
      _ = ∑ v : ZMod p, f (-v) * f (-v-z) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hfe v, show -v-z = -(v-(-z)) by abel, hfe]
      _ = _ := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun v => f v*f (v-z))
  have E' (z : ZMod p) : 4*T*(corr z - σ^2/(p:ℝ)) = (3*f z - f z^3)/2 := by
    rcases zmod_eq_short z with h | h
    · nth_rw 1 2 3 [h]
      exact E _
    · nth_rw 1 2 3 [h]
      rw [ce, hfe]
      exact E _
  have rsum (s : ZMod p) : (∑ k, K s k) = σ := by
    simpa [K,σ,Matrix.circulant_apply, Equiv.subLeft_apply] using Equiv.sum_comp (Equiv.subLeft s) f
  have csum (s : ZMod p) : (∑ k, K k s) = σ := by
    simp_rw [hsym _ s]
    exact rsum _
  have prod (s t : ZMod p) : (∑ k, K s k * K k t) = corr (t-s) := by
    unfold corr
    calc
      _ = ∑ k : ZMod p, f (k-s)*f ((k-s)-(t-s)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show k-s-(t-s) = k-t by abel]
        exact congrArg (fun a => a * f (k-t)) (heven s k)
      _ = _ := Equiv.sum_comp (Equiv.subRight s) (fun k => f k*f (k-(t-s)))
  have hg (s t : ZMod p) : weighted (ZMod p) K w s t = (3*K s t - K s t^3)/2 := by
    rw [weighted_entry]
    simp only [w, Real.sq_sqrt hpT.le]
    simp_rw [show ∀ k, K s k * T * K k t = T * (K s k * K k t) by intro; ring,
      mul_comm (Real.sqrt T) (K _ _)]
    rw [← Finset.mul_sum, prod, ← Finset.sum_mul, ← Finset.sum_mul, rsum, csum]
    simp only [ZMod.card]
    rw [show K s t = f (t-s) from heven s t, ← E']
    have he : σ*Real.sqrt T*(σ*Real.sqrt T) = T*σ^2 := by
      calc
        _ = (Real.sqrt T)^2*σ^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hpT.le]
    rw [he]
    ring
  have hk0 : weighted (ZMod p) K w *ᵥ 1 = 0 := by
    apply weighted_kills _ _ _ (Real.sqrt T * σ)
    rw [← Matrix.mulVec_mulVec]
    ext z
    rw [Matrix.mulVec_diagonal]
    change Real.sqrt T * (∑ k, K z k * 1) = _
    simp [rsum]
  have hni : (i.val : ZMod p) ≠ 0 := by
    intro h
    have hh := short_nat i
    rw [h] at hh
    exact hi (by simpa [short] using hh.symm)
  have hnj : (j.val : ZMod p) ≠ 0 := by
    intro h
    have hh := short_nat j
    rw [h] at hh
    exact hj (by simpa [short] using hh.symm)
  have hlt : x i < x j :=
    (bounds_at (hx i)).2.trans_lt (((Rat.cast_lt (K := ℝ)).mpr hij).trans_le (bounds_at (hx j)).1)
  have hn : ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ f a ≠ f b := by
    refine ⟨(i.val : ZMod p), (j.val : ZMod p), hni, hnj, ?_⟩
    rw [hf _ hni, hf _ hnj, short_nat, short_nat]
    exact hlt.ne
  refine assemble_weighted ((finCongr hcard).trans (ZMod.finEquiv p).toEquiv) K w 1
    hsym hd hrange hunit hw (fun _ => by simp) hg hk0 ?_
  intro s t hst
  obtain ⟨v,hvs,hvt,hf⟩ := circulant_separates f hn s t hst
  exact ⟨v,hvs,hvt,by simpa only [K, Matrix.circulant_apply, heven s v, heven t v] using hf⟩

end Circulant
end MorleyPrime




open Matrix BigOperators MorleyCert OMA.S_arxiv_2610_01216

namespace MorleyPrime

abbrev Seven := Fin 7
abbrev Sat := Fin 28

def sevenSlot (i j : Seven) : Sat :=
  let u := min i.val j.val
  let v := max i.val j.val
  let o := u*(13-u)/2 + (v-u-1)
  ⟨o % 28, Nat.mod_lt _ (by decide)⟩

def sevenWeight (i : Seven) : Sat := ⟨21+i.val, by have := i.isLt; omega⟩

def sevenPair (i : Sat) : Seven × Seven :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
    (1,1),(1,2),(1,3),(1,4),(1,5),(1,6),
    (2,2),(2,3),(2,4),(2,5),(2,6),
    (3,3),(3,4),(3,5),(3,6),
    (4,4),(4,5),(4,6),
    (5,5),(5,6),(6,6)] i

theorem sevenPair_surj_ordered (i j : Seven) (h : i ≤ j) :
    ∃ a, sevenPair a = (i,j) := by
  revert i j
  decide +kernel

def sevenK (i j : Seven) : MorleyCert.Poly (Option Sat) :=
  if i = j then 1 else MorleyCert.Poly.var (some (sevenSlot i j))

theorem sevenK_sym (i j : Seven) : sevenK i j = sevenK j i := by
  simp [sevenK, sevenSlot, min_comm, max_comm, eq_comm]

def sevenD (i : Seven) : MorleyCert.Poly (Option Sat) := MorleyCert.Poly.var (some (sevenWeight i))

def sevenEq (i : Sat) : MorleyCert.Poly (Option Sat) :=
  let a := (sevenPair i).1
  let b := (sevenPair i).2
  let h (i : Seven) := MorleyCert.Poly.sum fun j => sevenK i j * sevenD j
  4 * MorleyCert.Poly.sum (fun k => sevenK a k * sevenD k * sevenD k * sevenK b k) -
    MorleyCert.Poly.const (4/7) * h a * h b - phiPoly (sevenK a b)

def sevenLeft (d : Newton 28) (i j : Seven) : Ball :=
  MorleyCert.Poly.encl (d.box d.radius) (sevenD i * sevenK i j)

def sevenPre (d : Newton 28) (b : Matrix Seven Seven ℚ) (i j : Seven) : Ball :=
  Ball.sum fun k => (Ball.point (b i k)).mul (sevenLeft d k j)

def SevenGood (d : Newton 28) (b : Matrix Seven Seven ℚ) (S : Seven → ℚ) : Prop :=
  (∀ i j : Seven, i ≠ j → 1 < d.center (sevenSlot i j) - d.radius ∧
    d.center (sevenSlot i j) + d.radius < 2) ∧
  (∀ i : Seven, 0 < d.center (sevenWeight i) - d.radius) ∧
  (∀ i j : Seven, i ≠ j → ∃ k : Seven, k ≠ i ∧ k ≠ j ∧
    2*d.radius < |d.center (sevenSlot i k) - d.center (sevenSlot j k)|) ∧
  (∀ i, (List.ofFn fun j =>
    ((Ball.point (if i=j then 1 else 0)).add (sevenPre d b i j).neg).bound).sum ≤ 1/2) ∧
  (∀ i, 1/1000 < S i ∧
    ((Ball.sum fun j => (Ball.point (b i j)).add ((Ball.point (S j)).mul (sevenPre d b i j)).neg)).bound ≤ 1/2000)

instance (d : Newton 28) (b : Matrix Seven Seven ℚ) (S : Seven → ℚ) :
    Decidable (SevenGood d b S) := by unfold SevenGood; infer_instance

set_option maxHeartbeats 2000000 in
theorem seven_of_data (d : Newton 28) (b : Matrix Seven Seven ℚ) (S₀ : Seven → ℚ)
    (hvalid : d.Valid sevenEq) (hgood : SevenGood d b S₀) :
    ∃ K : ShapeMatrix 6, HasRegularMorley K ∧ NoReflection K := by
  have hs : |(d.param : ℝ)-d.param| ≤ d.delta := by
    simpa using (show (0:ℝ) ≤ d.delta by exact_mod_cast hvalid.1)
  obtain ⟨x,hx,he⟩ := d.have_root sevenEq hvalid d.param hs
  rcases hgood with ⟨hentries,hweight,hsep,hclose,hresid⟩
  have hx' (i : Sat) : |x i-d.center i| ≤ d.radius := by simpa [Newton.target] using hx i
  let eval := MorleyCert.Poly.eval (Newton.input d.param x)
  let K : Matrix Seven Seven ℝ := fun i j => eval (sevenK i j)
  let w : Seven → ℝ := fun i => x (sevenWeight i)
  have hsym (i j : Seven) : K i j = K j i := congrArg eval (sevenK_sym i j)
  have hdiag (i : Seven) : K i i = 1 := by simp [K,eval,sevenK]
  have hK (i j : Seven) (hn : i ≠ j) : K i j = x (sevenSlot i j) := by
    simp [K,eval,sevenK,hn,Newton.input]
  have hrange (i j : Seven) (hn : i ≠ j) : 1 < K i j ∧ K i j < 2 := by
    rw [hK i j hn]
    obtain ⟨lo,hi⟩ := hentries i j hn
    exact ⟨by simpa using lower_at (hx' _) lo, by simpa using upper_at (hx' _) hi⟩
  have hw (i : Seven) : 0 < w i := by simpa [w] using lower_at (hx' _) (hweight i)
  let U := diagonal w * K
  let B : Matrix Seven Seven ℝ := fun i j => b i j
  let V := B * U
  have hP (i j : Seven) : (sevenPre d b i j).has (V i j) := by
    rw [show V i j = ∑ k, (b i k : ℝ) * (w k * K k j) by rw [show V = B*U by rfl,Matrix.mul_apply]; simp only [U,Matrix.diagonal_mul,B]]
    apply Ball.has_sum
    intro k
    apply Ball.has_mul (Ball.point_has _)
    have h := MorleyCert.Poly.encl_correct (d.box d.radius) _ (d.box_correct hs hx) (sevenD k * sevenK k j)
    simpa [sevenLeft,sevenD,Newton.input,K,eval,w] using h
  have hnorm (i : Seven) : ∑ j, |(1-V) i j| ≤ 1/2 := by
    calc
      _ ≤ ∑ j, (((Ball.point (if i=j then 1 else 0)).add (sevenPre d b i j).neg).bound : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        apply Ball.le_bound
        rw [Matrix.sub_apply, Matrix.one_apply, sub_eq_add_neg]
        apply Ball.has_add
        · by_cases h : i=j <;> simp [h, Ball.has, Ball.point]
        · exact Ball.has_neg (hP _ _)
      _ ≤ _ := by
        have h := hclose i
        rw [List.sum_ofFn] at h
        simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr h
  have hVU : IsUnit V := unit_of_row_bound V hnorm
  have hB : IsUnit B := isUnit_of_mul_isUnit_left hVU
  have hU : IsUnit U := isUnit_of_mul_isUnit_right hVU
  have hUnit : IsUnit K := isUnit_of_mul_isUnit_right hU
  let c : Seven → ℝ := fun i => S₀ i
  let g (y : Seven → ℝ) := y + B *ᵥ 1 - V *ᵥ y
  have hG (y : Seven → ℝ) : g y = (1-V) *ᵥ y + B *ᵥ 1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    unfold g
    abel
  have hlip y z (_ : dist y c ≤ 1/1000) (_ : dist z c ≤ 1/1000) :
      dist (g y) (g z) ≤ (1/2)*dist y z := by
    rw [dist_eq_norm, dist_eq_norm, hG, hG, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [Real.norm_eq_abs]
    exact (row_mulVec_bound _ _ _).trans (mul_le_mul_of_nonneg_right (hnorm i) (norm_nonneg _))
  have hei : dist (g c) c ≤ (1/1000 : ℝ)/2 := by
    refine (dist_pi_le_iff (by norm_num)).2 fun i => ?_
    rw [Real.dist_eq]
    have heq : g c i - c i = ∑ j, ((b i j : ℝ) - (S₀ j : ℝ) * V i j) := by
      simp only [g,Pi.sub_apply,Pi.add_apply,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,B,c]
      rw [Finset.sum_sub_distrib]
      simp only [mul_comm (S₀ _ : ℝ)]
      ring
    rw [heq]
    have h₁ : ((Ball.sum fun j => (Ball.point (b i j)).add
        ((Ball.point (S₀ j)).mul (sevenPre d b i j)).neg)).has
        (∑ j, ((b i j : ℝ) - (S₀ j : ℝ) * V i j)) := by
      apply Ball.has_sum
      intro j
      exact Ball.has_add (Ball.point_has _) (Ball.has_neg (Ball.has_mul (Ball.point_has _) (hP i j)))
    refine (Ball.le_bound h₁).trans ?_
    have hh := (Rat.cast_le (K := ℝ)).mpr (hresid i).2
    norm_num at hh ⊢
    exact hh
  obtain ⟨S,hS,hfix⟩ := root_of_contraction g c (by norm_num) hei hlip
  have hSpos (i : Seven) : 0 < S i := by
    rw [dist_pi_le_iff (by norm_num)] at hS
    have hi := hS i
    rw [Real.dist_eq] at hi
    have h := abs_le.mp hi
    have hh : (1/1000 : ℝ) < S₀ i := by simpa using (Rat.cast_lt (K := ℝ)).mpr (hresid i).1
    dsimp [c] at h
    linarith only [h.1,hh]
  have hUS : U *ᵥ S = 1 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hB
    have hh : V *ᵥ S = B *ᵥ 1 := by
      have he : S + B *ᵥ 1 - V *ᵥ S = S := hfix
      have hh : S+(B *ᵥ 1 - V *ᵥ S) = S+0 := by rw [← add_sub_assoc,he,add_zero]
      exact (sub_eq_zero.mp (add_left_cancel hh)).symm
    rw [Matrix.mulVec_mulVec]
    exact hh
  have hker : weighted Seven K w *ᵥ S = 0 :=
    weighted_kills K w S 1 hUS
  let W := weighted Seven K w
  have hordered (i j : Seven) (h : i ≤ j) : W i j = (3*K i j-K i j^3)/2 := by
    obtain ⟨u,hu⟩ := sevenPair_surj_ordered i j h
    have H := he u
    simp only [sevenEq,hu,MorleyCert.Poly.eval_add,MorleyCert.Poly.eval_sub,MorleyCert.Poly.eval_mul,
      MorleyCert.Poly.eval_sum,MorleyCert.Poly.eval_const,MorleyCert.Poly.eval_four,eval_phiPoly,
      sevenD,Newton.input,MorleyCert.Poly.eval_var,Prod.fst,Prod.snd] at H
    change 4*(∑ k, K i k*w k*w k*K j k) - (↑(4/7 : ℚ):ℝ)*(∑ k,K i k*w k)*(∑ k,K j k*w k) -
      (3*K i j-K i j^3)/2 = 0 at H
    norm_num at H
    rw [show W i j = weighted Seven K w i j by rfl, weighted_entry]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hc (k : Seven) : K k j = K j k := hsym k j
    have hw' : (∑ k, w k * K k j) = ∑ k, K j k*w k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hc k,mul_comm]
    rw [hw']
    have hw'' : (∑ k, K i k*w k^2*K k j) = ∑ k, K i k*w k^2*K j k := by
      exact Finset.sum_congr rfl (fun k _ => by rw [hc k])
    rw [hw'']
    have heq : (∑ k, K i k*w k^2*K j k) = ∑ k, K i k*w k*w k*K j k := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [heq]
    linear_combination H
  have hgram (i j : Seven) : W i j = (3*K i j - K i j^3)/2 := by
    by_cases h : i ≤ j
    · exact hordered _ _ h
    · rw [show W i j = W j i from weighted_symmetric K w hsym i j, hsym i j]
      exact hordered _ _ (le_of_not_ge h)
  refine assemble_weighted (Equiv.refl Seven) K w S hsym hdiag hrange hUnit hw hSpos hgram hker ?_
  intro i j h
  obtain ⟨k,hi,hj,hdif⟩ := hsep i j h
  refine ⟨k,hi,hj,?_⟩
  rw [hK _ _ hi.symm,hK _ _ hj.symm]
  intro heq
  have hxi := hx' (sevenSlot i k)
  have hxj := hx' (sevenSlot j k)
  rw [← heq] at hxj
  have h : |(d.center (sevenSlot i k) : ℝ) - d.center (sevenSlot j k)| ≤ 2*d.radius := by
    rw [show (d.center (sevenSlot i k) : ℝ) - d.center (sevenSlot j k) =
      -(x (sevenSlot i k)-d.center (sevenSlot i k)) + (x (sevenSlot i k)-d.center (sevenSlot j k)) by ring]
    exact (abs_add_le ..).trans (by rw [abs_neg,two_mul]; exact add_le_add hxi hxj)
  exact (not_lt_of_ge h) (by exact_mod_cast hdif)

end MorleyPrime


open BigOperators Matrix

namespace MorleyCert

structure Ball.Budget (r : ℚ) (b : Ball) (v : ℚ) : Prop where
  mid : |b.mid| ≤ v
  rad_nonneg : 0 ≤ b.rad
  rad : b.rad ≤ r*v

theorem Ball.Budget.point {r : ℚ} (hr : 0 ≤ r) (x : ℚ) : Budget r (Ball.point x) |x| :=
  ⟨le_rfl, le_rfl, mul_nonneg hr (abs_nonneg _)⟩

theorem Ball.Budget.add {r a b : ℚ} {u v : Ball} (ha : Budget r u a) (hb : Budget r v b) :
    Budget r (u.add v) (a+b) := by
  refine ⟨(abs_add_le ..).trans (add_le_add ha.mid hb.mid), add_nonneg ha.rad_nonneg hb.rad_nonneg, ?_⟩
  simpa [Ball.add,mul_add] using add_le_add ha.rad hb.rad

theorem Ball.Budget.neg {r a : ℚ} {u : Ball} (ha : Budget r u a) : Budget r u.neg a :=
  ⟨by simpa [Ball.neg] using ha.mid,ha.rad_nonneg,ha.rad⟩

theorem Ball.Budget.mul {r a b : ℚ} {u v : Ball} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (ha : Budget r u a) (hb : Budget r v b) :
    Budget r (u.mul v) (3*a*b) := by
  have ha₀ := (abs_nonneg u.mid).trans ha.mid
  have hb₀ := (abs_nonneg v.mid).trans hb.mid
  have h₁ := mul_le_mul ha.mid hb.rad hb.rad_nonneg ha₀
  have h₂ := mul_le_mul hb.mid ha.rad ha.rad_nonneg hb₀
  have h₃ := mul_le_mul ha.rad hb.rad hb.rad_nonneg (mul_nonneg hr ha₀)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr hr₁) (mul_nonneg ha₀ hb₀)
  refine ⟨?_,by
    exact add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hb.rad_nonneg)
      (mul_nonneg (abs_nonneg _) ha.rad_nonneg)) (mul_nonneg ha.rad_nonneg hb.rad_nonneg),?_⟩
  · simp only [Ball.mul,abs_mul]
    have hh := mul_le_mul ha.mid hb.mid (abs_nonneg _) ha₀
    nlinarith only [hh,mul_nonneg ha₀ hb₀]
  · change |u.mid| *v.rad+|v.mid| *u.rad+u.rad*v.rad ≤ _
    nlinarith only [h₁,h₂,h₃,h₄]

theorem Ball.Budget.mono {r a b : ℚ} {u : Ball} (hr : 0 ≤ r) (ha : Budget r u a) (h : a ≤ b) :
    Budget r u b :=
  ⟨ha.mid.trans h,ha.rad_nonneg,ha.rad.trans (mul_le_mul_of_nonneg_left h hr)⟩

variable {ι : Type*}

def Poly.valueBudget : Poly ι → ℚ
  | .const q => |q|
  | .var _ => 2
  | .plus a b => valueBudget a + valueBudget b
  | .opp a => valueBudget a
  | .times a b => 3 * valueBudget a * valueBudget b

def Poly.slopeBudget : Poly ι → ℚ
  | .const _ => 0
  | .var _ => 1
  | .plus a b => slopeBudget a + slopeBudget b
  | .opp a => slopeBudget a
  | .times a b => 3 * slopeBudget a * valueBudget b + 3 * valueBudget a * slopeBudget b

theorem Poly.value_budget {r : ℚ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (I : ι → Ball)
    (hI : ∀ i, Ball.Budget r (I i) 2) (f : Poly ι) :
    Ball.Budget r (f.encl I) f.valueBudget := by
  induction f with
  | const q => exact Ball.Budget.point hr q
  | var i => exact hI i
  | plus a b ha hb => exact ha.add hb
  | opp a ha => exact ha.neg
  | times a b ha hb => exact Ball.Budget.mul hr hr₁ ha hb

theorem Poly.slope_budget [DecidableEq ι] {r : ℚ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (I : ι → Ball)
    (hI : ∀ i, Ball.Budget r (I i) 2) (f : Poly ι) (j : ι) :
    Ball.Budget r (f.slopeEncl I j) f.slopeBudget := by
  induction f with
  | const q => simpa [slopeEncl,slopeBudget] using Ball.Budget.point hr 0
  | var i =>
    have h := Ball.Budget.point hr (if i=j then 1 else 0)
    apply Ball.Budget.mono hr h
    split_ifs <;> norm_num [slopeBudget]
  | plus a b ha hb => exact ha.add hb
  | opp a ha => exact ha.neg
  | times a b ha hb =>
    exact (Ball.Budget.mul hr hr₁ ha (b.value_budget hr hr₁ I hI)).add
      (Ball.Budget.mul hr hr₁ (a.value_budget hr hr₁ I hI) hb)

theorem Poly.encl_mid {I J : ι → Ball} (h : ∀ i, (I i).mid = (J i).mid) (f : Poly ι) :
    (f.encl I).mid = (f.encl J).mid := by
  induction f <;> simp [encl,Ball.add,Ball.neg,Ball.mul, *]

theorem Poly.slope_mid [DecidableEq ι] {I J : ι → Ball} (h : ∀ i, (I i).mid = (J i).mid)
    (f : Poly ι) (j : ι) : (f.slopeEncl I j).mid = (f.slopeEncl J j).mid := by
  induction f <;> simp [slopeEncl,Ball.add,Ball.neg,Ball.mul,encl_mid h, *]

theorem Ball.sum_mid {m : ℕ} (x : Fin m → Ball) :
    (Ball.sum x).mid = ∑ k, (x k).mid := by
  have h (l : List Ball) : (Ball.sumList l).mid = (l.map Ball.mid).sum := by
    induction l with
    | nil => rfl
    | cons z l ih => simp [Ball.sumList,Ball.add,ih]
  rw [Ball.sum,h,List.map_ofFn,List.sum_ofFn]
  rfl

theorem Ball.sum_rad {m : ℕ} (x : Fin m → Ball) :
    (Ball.sum x).rad = ∑ k, (x k).rad := by
  have h (l : List Ball) : (Ball.sumList l).rad = (l.map Ball.rad).sum := by
    induction l with
    | nil => rfl
    | cons z l ih => simp [Ball.sumList,Ball.add,ih]
  rw [Ball.sum,h,List.map_ofFn,List.sum_ofFn]
  rfl

def intDot : ℕ → List ℤ → List ℤ → ℤ
  | n+1, a::as, b::bs => a*b + intDot n as bs
  | _, _, _ => 0

theorem intDot_sum (m : ℕ) (a b : List ℤ) :
    intDot m a b = ∑ i : Fin m, a[i.val]?.getD 0 * b[i.val]?.getD 0 := by
  induction m generalizing a b with
  | zero => simp [intDot]
  | succ m ih =>
    cases a <;> cases b <;> simp [intDot,Fin.sum_univ_succ,ih]

def qCap (m : ℕ) : ℕ := if m=28 then 100 else 16

def jQuant (m : ℕ) : ℕ := if m=28 then 10000 else 2000

def etaDen (m : ℕ) : ℕ := if m=28 then 18000 else 3990

theorem etaDen_pos (m : ℕ) : 0 < etaDen m := by unfold etaDen; split_ifs <;> decide

structure Quick (m : ℕ) where
  c : Fin m → List ℤ
  j : Fin m → List ℤ
  cd : ℕ
  jd : ℕ
  center : Fin m → ℚ
  radius : ℚ

variable {m : ℕ}

def Quick.cNum (d : Quick m) (i k : Fin m) : ℤ := (d.c i)[k.val]?.getD 0
def Quick.jNum (d : Quick m) (k j : Fin m) : ℤ := (d.j j)[k.val]?.getD 0

def Quick.newton (d : Quick m) : Newton m where
  inverse := fun i k => (d.cNum i k : ℚ)/(d.cd : ℚ)
  param := 0
  delta := 0
  center := d.center
  velocity := fun _ => 0
  radius := d.radius

def Quick.intError (d : Quick m) (i j : Fin m) : ℤ :=
  (if i=j then (d.cd : ℤ)*(d.jd : ℤ) else 0) - intDot m (d.c i) (d.j j)

def Quick.Cert (d : Quick m) : Prop :=
  0 < d.cd ∧ 0 < d.jd ∧
    (∀ i, 4 * (List.ofFn fun j => |d.intError i j|).sum ≤ (d.cd : ℤ)*(d.jd : ℤ)) ∧
    ∀ i, (List.ofFn fun j => |d.cNum i j|).sum ≤ (qCap m : ℤ) * (d.cd : ℤ)

instance (d : Quick m) : Decidable d.Cert := by unfold Quick.Cert; infer_instance

def Quick.jError (d : Quick m) (F : Fin m → Poly (Option (Fin m))) (i j : Fin m) : ℚ :=
  |(Poly.slopeEncl (fun a => Ball.point (d.newton.position a)) (some j) (F i)).mid -
    (d.jNum i j : ℚ)/(d.jd : ℚ)|

def Quick.Basic (d : Quick m) (F : Fin m → Poly (Option (Fin m))) : Prop :=
  0 ≤ d.radius ∧ d.radius ≤ 1 ∧ (m : ℚ) * (d.radius * 1000000000 + 1/(etaDen m : ℚ)) * (qCap m : ℚ) ≤ 1/4 ∧
  (∀ i, |d.center i| ≤ 2 ∧ (F i).slopeBudget ≤ 1000000000 ∧
    |Poly.eval d.newton.position (F i)| * (qCap m : ℚ) ≤ d.radius/2)

instance (d : Quick m) (F : Fin m → Poly (Option (Fin m))) : Decidable (d.Basic F) := by
  unfold Quick.Basic
  infer_instance

def Quick.Approx (d : Quick m) (F : Fin m → Poly (Option (Fin m))) : Prop :=
  d.Basic F ∧ ∀ i j, d.jError F i j ≤ 1/(etaDen m : ℚ)

instance (d : Quick m) (F : Fin m → Poly (Option (Fin m))) : Decidable (d.Approx F) := by
  unfold Quick.Approx
  infer_instance

set_option maxHeartbeats 1500000 in
theorem Quick.valid_of_fast (d : Quick m) (F : Fin m → Poly (Option (Fin m)))
    (hc : d.Cert) (hf : d.Approx F) : d.newton.Valid F := by
  rcases hc with ⟨hcd,hjd,hest,hnorm⟩
  rcases hf with ⟨⟨hr,hr₁,hsize,hB⟩,hJ⟩
  let n := d.newton
  let J (k j : Fin m) : ℚ := (d.jNum k j : ℚ)/(d.jd : ℚ)
  let η : ℚ := 1/(etaDen m : ℚ)
  have h1 : (0 : ℚ) < d.cd := by exact_mod_cast hcd
  have h2 : (0 : ℚ) < d.jd := by exact_mod_cast hjd
  have hM (i : Fin m) : (∑ j, |n.inverse i j|) ≤ (qCap m : ℚ) := by
    have hh := hnorm i
    rw [List.sum_ofFn] at hh
    have hh' : (∑ j, (|(d.cNum i j)| : ℚ)) ≤ (qCap m : ℚ)*(d.cd : ℚ) := by exact_mod_cast hh
    simp only [n,Quick.newton,abs_div,abs_of_pos h1,← Finset.sum_div]
    exact (div_le_iff₀ h1).mpr (by push_cast at hh'; exact hh')
  have hE (i : Fin m) : (∑ j, |(if i=j then 1 else 0) - ∑ k, n.inverse i k * J k j|) ≤ 1/4 := by
    have hh := hest i
    rw [List.sum_ofFn] at hh
    have hh' : (4 : ℚ)*(∑ j, (|d.intError i j| : ℚ)) ≤ (d.cd : ℚ)*(d.jd : ℚ) := by exact_mod_cast hh
    have h (j : Fin m) : (if i=j then 1 else 0) - ∑ k, n.inverse i k * J k j =
        (d.intError i j : ℚ)/((d.cd : ℚ)*(d.jd : ℚ)) := by
      unfold Quick.intError
      rw [intDot_sum]
      push_cast
      change (if i=j then 1 else 0) - (∑ k, (d.cNum i k : ℚ)/(d.cd : ℚ) *
        ((d.jNum k j : ℚ)/(d.jd : ℚ))) = _
      simp_rw [div_mul_div_comm, ← Finset.sum_div, Quick.cNum, Quick.jNum]
      split_ifs <;> field_simp <;> ring
    simp_rw [h,abs_div,abs_of_pos (mul_pos h1 h2),← Finset.sum_div]
    apply (div_le_iff₀ (mul_pos h1 h2)).mpr
    push_cast at hh'
    linarith only [hh']
  have hI (a : Option (Fin m)) : Ball.Budget d.radius (n.box n.radius a) 2 := by
    cases a with
    | none => constructor <;> norm_num [n,Quick.newton,Newton.box,hr]
    | some i =>
      refine ⟨(hB i).1,?_,?_⟩
      · simpa [n,Quick.newton,Newton.box] using hr
      · simp [n,Quick.newton,Newton.box]
        linarith only [hr]
  have hSlopeMid (k j : Fin m) :
      |(Poly.slopeEncl (n.box n.radius) (some j) (F k)).mid - J k j| ≤ η := by
    rw [Poly.slope_mid (J := fun a => Ball.point (n.position a)) (by intro a; cases a <;> rfl)]
    exact hJ k j
  let C := n.inverse
  let A (k j : Fin m) := Poly.slopeEncl (n.box n.radius) (some j) (F k)
  have hS (i j : Fin m) :
      (n.identityMinus F i j).bound ≤
        |(if i=j then 1 else 0) - ∑ k, C i k * J k j| +
          (d.radius*1000000000+η) * ∑ k, |C i k| := by
    have hSrad (k : Fin m) : (A k j).rad ≤ d.radius*1000000000 :=
      ((F k).slope_budget hr hr₁ _ hI _).rad.trans <| mul_le_mul_of_nonneg_left (hB k).2.1 hr
    have hm' : |∑ k, C i k * (J k j - (A k j).mid)| ≤ η * ∑ k, |C i k| := by
      rw [Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, mul_comm η, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hSlopeMid k j) (abs_nonneg _)
    have hm (k : Fin m) : 0 ≤ |C i k| := abs_nonneg _
    unfold Newton.identityMinus Ball.bound Newton.preEncl
    simp only [Ball.add,Ball.neg,Ball.point,Ball.sum_mid,Ball.sum_rad,Ball.mul,mul_zero,zero_mul,zero_add,add_zero]
    change |(if i=j then 1 else 0) + -(∑ k, C i k * (A k j).mid)| +
      (∑ k, |C i k| * (A k j).rad) ≤ _
    rw [show ((if i=j then 1 else 0) : ℚ) + -(∑ k, C i k * (A k j).mid) =
       ((if i=j then 1 else 0) - ∑ k, C i k * J k j) + ∑ k, C i k*(J k j-(A k j).mid)
       by simp_rw [mul_sub,Finset.sum_sub_distrib]; ring]
    have hrad : (∑ k, |C i k| * (A k j).rad) ≤ (d.radius*1000000000)*(∑ k, |C i k|) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (hSrad k) (hm k)).trans_eq (mul_comm ..)
    have h1' : |((if i=j then 1 else 0) - ∑ k, C i k * J k j) +
        ∑ k, C i k*(J k j-(A k j).mid)| ≤
        |(if i=j then 1 else 0) - ∑ k, C i k * J k j|+η*(∑ k, |C i k|) :=
      (abs_add_le ..).trans (add_le_add_right hm' _)
    exact (add_le_add h1' hrad).trans_eq (by ring)
  refine ⟨le_rfl,hr,?_,?_⟩
  · intro i
    rw [List.sum_ofFn]
    apply (Finset.sum_le_sum fun j _ => hS i j).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hη : 0 ≤ (m : ℚ) * (d.radius*1000000000+η) := by positivity
    have hQ := mul_le_mul_of_nonneg_left (hM i) hη
    dsimp [η] at hQ
    nlinarith only [hE i,hQ,hsize]
  · intro i
    change |n.residual F i| + 0*(n.resSlope F i).bound ≤ d.radius/2
    rw [zero_mul,add_zero]
    unfold Newton.residual
    rw [List.sum_ofFn]
    have hp : ∀ k, |Poly.eval n.position (F k)| ≤ d.radius/2/(qCap m : ℚ) :=
      fun k => (le_div_iff₀ (by unfold qCap; split_ifs <;> norm_num)).mpr (hB k).2.2
    calc
      _ ≤ ∑ k, |n.inverse i k * Poly.eval n.position (F k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |n.inverse i k| * (d.radius/2/(qCap m : ℚ)) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hp k) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have hp₀ : (0 : ℚ) < qCap m := by unfold qCap; split_ifs <;> norm_num
          -- This bound is positive in both table formats.
        refine (mul_le_mul_of_nonneg_right (hM i) (by positivity)).trans_eq ?_
        field_simp

end MorleyCert


open BigOperators Matrix

namespace MorleyCert

def packDigit (b x k : ℕ) : ℕ := x / b^k % b

def hexNat {m : ℕ} (bits value : ℕ) (i : Fin m) : ℕ :=
  packDigit (2^bits) value i.val

def hexRat {m : ℕ} (bits value shift scale : ℕ) (i : Fin m) : ℚ :=
  ((hexNat bits value i : ℚ) - shift) / scale

def assembleDigits (b n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, f k * b^k

theorem assemble_succ (b n : ℕ) (f : ℕ → ℕ) :
    assembleDigits b (n+1) f = f 0 + b * assembleDigits b n (fun k => f (k+1)) := by
  unfold assembleDigits
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero,mul_one]
  have he : (∑ k ∈ Finset.range n, f (k+1)*b^(k+1)) =
      ∑ k ∈ Finset.range n, b*(f (k+1)*b^k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  rw [he,add_comm]

theorem unpack_assemble {b n : ℕ} (hb : 0 < b) (f : ℕ → ℕ)
    (hf : ∀ k < n, f k < b) {i : ℕ} (hi : i < n) :
    packDigit b (assembleDigits b n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [assemble_succ]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [packDigit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ i =>
      have hh : (f 0 + b*assembleDigits b n (fun k => f (k+1)))/b =
          assembleDigits b n (fun k => f (k+1)) := by
        rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt h0,zero_add]
      unfold packDigit
      rw [pow_succ',← Nat.div_div_eq_div_mul,hh]
      exact ih _ (fun k hk => hf (k+1) (by omega)) (by omega)

private theorem assemble_unpack {b n x : ℕ} (hb : 0 < b) (hx : x < b^n) :
    assembleDigits b n (packDigit b x) = x := by
  induction n generalizing x with
  | zero =>
    have h : x = 0 := by simpa using hx
    simp [assembleDigits,h]
  | succ n ih =>
    rw [assemble_succ]
    have step (k : ℕ) : packDigit b x (k+1) = packDigit b (x/b) k := by
      unfold packDigit
      rw [pow_succ',Nat.div_div_eq_div_mul]
    simp_rw [step]
    have hn : x/b < b^n := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using hx)
    rw [ih hn]
    simpa [packDigit] using Nat.mod_add_div x b

def packCoeff (n : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ z ∈ ((Finset.range n ×ˢ Finset.range n).filter fun z : ℕ × ℕ => z.1+z.2=k),
    f z.1 * g z.2

theorem mul_assemble (b n : ℕ) (f g : ℕ → ℕ) :
    assembleDigits b n f * assembleDigits b n g =
      assembleDigits b (2*n) (packCoeff n f g) := by
  unfold assembleDigits packCoeff
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S := Finset.range n ×ˢ Finset.range n
  have h : ∀ z ∈ S, (z : ℕ × ℕ).1+z.2 ∈ Finset.range (2*n) := by
    intro z hz
    simp [S] at hz ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  rw [← (Finset.mem_filter.mp hz).2,pow_add]
  ring

private theorem packCoeff_middle (n : ℕ) (hn : 0 < n) (f g : ℕ → ℕ) :
    packCoeff n f g (n-1) = ∑ i ∈ Finset.range n, f i * g (n-1-i) := by
  symm
  unfold packCoeff
  refine Finset.sum_bij (fun i _ => (i,n-1-i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    simp at ha ⊢
    omega
  · intro a _ b _ he
    exact congrArg Prod.fst he
  · intro z hz
    simp at hz
    refine ⟨z.1, by simp [hz.1.1], Prod.ext rfl ?_⟩
    omega

private theorem dot_via_digits {b n x y M₁ M₂ : ℕ}
    (hb : 0 < b) (hn : 0 < n) (hp : n*n*M₁*M₂ < b)
    (hx : x < b^n) (hy : y < b^n)
    (h₁ : ∀ k < n, packDigit b x k ≤ M₁) (h₂ : ∀ k < n, packDigit b y k ≤ M₂) :
    packDigit b (x*y) (n-1) = ∑ k ∈ Finset.range n, packDigit b x k * packDigit b y (n-1-k) := by
  nth_rw 1 [← assemble_unpack hb hx, ← assemble_unpack hb hy]
  rw [mul_assemble]
  have hl (k : ℕ) (_ : k < 2*n) :
      packCoeff n (packDigit b x) (packDigit b y) k < b := by
    let T := (Finset.range n ×ˢ Finset.range n).filter (fun z : ℕ × ℕ => z.1+z.2=k)
    have hcard : T.card ≤ n*n := by
      calc
        _ ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
        _ = _ := by simp
    have hsum : packCoeff n (packDigit b x) (packDigit b y) k ≤ T.card * (M₁*M₂) := by
      unfold packCoeff
      change (∑ z ∈ T, packDigit b x z.1 * packDigit b y z.2) ≤ _
      refine (Finset.sum_le_sum (g := fun _ => M₁*M₂) fun z hz => ?_).trans_eq (by simp)
      have hh := (Finset.mem_filter.mp hz).1
      simp at hh
      exact Nat.mul_le_mul (h₁ _ hh.1) (h₂ _ hh.2)
    exact hsum.trans_lt ((Nat.mul_le_mul_right (M₁*M₂) hcard).trans_lt (by simpa [mul_assoc] using hp))
  rw [unpack_assemble hb _ hl (by omega), packCoeff_middle n hn]

structure Packed (m : ℕ) where
  cPack : Fin m → ℕ
  jPack : Fin m → ℕ
  cShift : ℕ
  jShift : ℕ
  cSum : Fin m → ℕ
  jSum : Fin m → ℕ
  center : Fin m → ℚ
  radius : ℚ

def packedBase : ℕ := 10^15
def packedC : ℕ := 10^4
def packedJ : ℕ := 10^6

variable {m : ℕ}

def Packed.cDigit (d : Packed m) (i : Fin m) (k : ℕ) : ℕ := packDigit packedBase (d.cPack i) k
def Packed.jDigit (d : Packed m) (j : Fin m) (k : ℕ) : ℕ := packDigit packedBase (d.jPack j) k

def Packed.quick (d : Packed m) : Quick m where
  c := fun i => List.ofFn (fun k : Fin m => (d.cDigit i k.val : ℤ) - d.cShift)
  j := fun j => List.ofFn (fun k : Fin m => (d.jDigit j (m-1-k.val) : ℤ) - d.jShift)
  cd := 10^3
  jd := jQuant m
  center := d.center
  radius := d.radius

def Packed.fastDot (d : Packed m) (i j : Fin m) : ℤ :=
  (packDigit packedBase (d.cPack i * d.jPack j) (m-1) : ℤ) -
    (d.cShift : ℤ)*d.jSum j - (d.jShift : ℤ)*d.cSum i + (m : ℤ)*d.cShift*d.jShift

def Packed.Error (d : Packed m) (i j : Fin m) : ℤ :=
  (if i=j then (d.quick.cd : ℤ)*(d.quick.jd : ℤ) else 0) - d.fastDot i j

def Packed.Good (d : Packed m) : Prop :=
  0 < m ∧ m ≤ 60 ∧
  (∀ i, d.cPack i < packedBase^m ∧ d.jPack i < packedBase^m) ∧
  (∀ i k : Fin m, d.cDigit i k.val ≤ 2*packedC ∧ d.jDigit i k.val ≤ 2*packedJ) ∧
  (∀ i, d.cSum i = (List.ofFn fun k : Fin m => d.cDigit i k.val).sum ∧
       d.jSum i = (List.ofFn fun k : Fin m => d.jDigit i (m-1-k.val)).sum) ∧
  (∀ i, 4*(List.ofFn fun j => |d.Error i j|).sum ≤ (d.quick.cd : ℤ)*(d.quick.jd : ℤ)) ∧
  ∀ i, (List.ofFn fun k => |d.quick.cNum i k|).sum ≤ (qCap m : ℤ) * (d.quick.cd : ℤ)

instance (d : Packed m) : Decidable d.Good := by unfold Packed.Good; infer_instance

theorem Packed.cNum_eq (d : Packed m) (i k : Fin m) :
    d.quick.cNum i k = (d.cDigit i k.val : ℤ)-d.cShift := by
  simp [Packed.quick, Quick.cNum, List.getElem?_ofFn, k.isLt]

theorem Packed.jNum_eq (d : Packed m) (k j : Fin m) :
    d.quick.jNum k j = (d.jDigit j (m-1-k.val) : ℤ)-d.jShift := by
  simp [Packed.quick, Quick.jNum, List.getElem?_ofFn, k.isLt]

set_option maxHeartbeats 1000000 in
theorem Packed.cert (d : Packed m) (hg : d.Good) : d.quick.Cert := by
  rcases hg with ⟨hpos,hm,hsize,hd,hadd,herr,hnorm⟩
  refine ⟨by norm_num [quick], by unfold quick jQuant; split_ifs <;> norm_num, ?_, hnorm⟩
  have hFact : m*m*(2*packedC)*(2*packedJ) < packedBase := by
    have h : m*m ≤ 60*60 := Nat.mul_le_mul hm hm
    unfold packedC packedJ packedBase at *
    norm_num at *
    omega
  have hdot (i j : Fin m) : intDot m (d.quick.c i) (d.quick.j j) = d.fastDot i j := by
    have h1 (k : ℕ) (hk : k < m) : d.cDigit i k ≤ 2*packedC := (hd i ⟨k,hk⟩).1
    have h2 (k : ℕ) (hk : k < m) : d.jDigit j k ≤ 2*packedJ := (hd j ⟨k,hk⟩).2
    have hD := dot_via_digits (by norm_num [packedBase]) hpos hFact
      (hsize i).1 (hsize j).2 h1 h2
    rw [← Fin.sum_univ_eq_sum_range] at hD
    have hn : (packDigit packedBase (d.cPack i*d.jPack j) (m-1) : ℤ) =
        ∑ k : Fin m, (d.cDigit i k.val : ℤ)*(d.jDigit j (m-1-k.val) : ℤ) := by
      exact_mod_cast hD
    have hCsum : (d.cSum i : ℤ) = ∑ k : Fin m,(d.cDigit i k.val : ℤ) := by
      exact_mod_cast (by simpa only [List.sum_ofFn] using (hadd i).1)
    have hJsum : (d.jSum j : ℤ) = ∑ k : Fin m,(d.jDigit j (m-1-k.val) : ℤ) := by
      exact_mod_cast (by simpa only [List.sum_ofFn] using (hadd j).2)
    rw [intDot_sum]
    change (∑ k, d.quick.cNum i k * d.quick.jNum k j) = _
    simp only [Packed.cNum_eq,Packed.jNum_eq,fastDot,hn,hCsum,hJsum]
    simp_rw [sub_mul,mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hEq (i j : Fin m) : d.quick.intError i j = d.Error i j := by
    unfold Quick.intError Packed.Error
    rw [hdot]
  simpa only [hEq] using herr

end MorleyCert


open BigOperators Matrix

namespace MorleyCert

def packedPad (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => w % b + packedBase * packedPad b n (w / b)

private theorem packedPad_eq (b n w : ℕ) :
    packedPad b n w = ∑ i ∈ Finset.range n, packDigit b w i * packedBase^i := by
  induction n generalizing w with
  | zero => simp [packedPad]
  | succ n ih =>
    rw [packedPad,ih,Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,mul_one]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      unfold packDigit
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      ring
    · simp [packDigit]

theorem packedPad_digit {b n w : ℕ} (hb₀ : 0 < b) (hb : b < packedBase)
    {k : ℕ} (hk : k < n) :
    packDigit packedBase (packedPad b n w) k = packDigit b w k := by
  rw [packedPad_eq]
  apply unpack_assemble (by norm_num [packedBase]) _ _ hk
  intro i _
  exact (Nat.mod_lt _ hb₀).trans hb

def forceNat (w : ℕ) (k : ℕ → Bool) : Bool :=
  match w with
  | 0 => k 0
  | w+1 => k (w+1)

theorem forceNat_eq (w : ℕ) (k : ℕ → Bool) : forceNat w k = k w := by cases w <;> rfl

def padList (b n : ℕ) : List ℕ → (List ℕ → Bool) → Bool
  | [], k => k []
  | a::as, k => forceNat (packedPad b n a) (fun x => padList b n as (fun xs => k (x::xs)))

theorem padList_eq (b n : ℕ) (l : List ℕ) (k : List ℕ → Bool) :
    padList b n l k = k (l.map (packedPad b n)) := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    rw [padList,forceNat_eq,ih,List.map_cons]

theorem packedPad_zero (b n : ℕ) : packedPad b n 0 = 0 := by
  induction n <;> simp [packedPad, *]

def getNat {m : ℕ} (l : List ℕ) (i : Fin m) : ℕ := l[i.val]?.getD 0

theorem getNat_mapPad {m : ℕ} (b n : ℕ) (l : List ℕ) (i : Fin m) :
    getNat (l.map (packedPad b n)) i = packedPad b n (getNat l i) := by
  unfold getNat
  rw [List.getElem?_map]
  cases l[i.val]? <;> simp [packedPad_zero]

structure Compact (m : ℕ) where
  cBits : ℕ
  jBits : ℕ
  cRaw : List ℕ
  jRaw : List ℕ
  cShift : ℕ
  jShift : ℕ
  cSum : Fin m → ℕ
  jSum : Fin m → ℕ
  center : Fin m → ℚ
  radius : ℚ

variable {m : ℕ}

def Compact.fromLists (d : Compact m) (cs js : List ℕ) : Packed m where
  cPack := getNat cs
  jPack := getNat js
  cShift := d.cShift
  jShift := d.jShift
  cSum := d.cSum
  jSum := d.jSum
  center := d.center
  radius := d.radius

def Compact.packed (d : Compact m) : Packed m :=
  d.fromLists (d.cRaw.map (packedPad (2^d.cBits) m)) (d.jRaw.map (packedPad (2^d.jBits) m))

def Compact.check (d : Compact m) : Bool :=
  padList (2^d.cBits) m d.cRaw fun cs =>
    padList (2^d.jBits) m d.jRaw fun js =>
      decide (d.fromLists cs js).Good

def Compact.quick (d : Compact m) : Quick m where
  c := fun i => List.ofFn fun k : Fin m =>
    (packDigit (2^d.cBits) (getNat d.cRaw i) k.val : ℤ)-d.cShift
  j := fun j => List.ofFn fun k : Fin m =>
    (packDigit (2^d.jBits) (getNat d.jRaw j) (m-1-k.val) : ℤ)-d.jShift
  cd := 10^3
  jd := jQuant m
  center := d.center
  radius := d.radius

def Compact.jVal (d : Compact m) (i j : Fin m) : ℤ :=
  (packDigit (2^d.jBits) (getNat d.jRaw j) (m-1-i.val) : ℤ)-d.jShift

theorem Compact.jVal_eq (d : Compact m) (i j : Fin m) :
    d.quick.jNum i j = d.jVal i j := by
  simp [Quick.jNum,Compact.quick,Compact.jVal,i.isLt]

theorem Compact.quick_eq (d : Compact m)
    (hc : 2^d.cBits < packedBase) (hj : 2^d.jBits < packedBase) :
    d.packed.quick = d.quick := by
  have h₁ (i k : Fin m) :
      d.packed.cDigit i k.val = packDigit (2^d.cBits) (getNat d.cRaw i) k.val := by
    change packDigit packedBase (getNat (d.cRaw.map (packedPad (2^d.cBits) m)) i) k.val = _
    rw [getNat_mapPad,packedPad_digit (by positivity) hc k.isLt]
  have h₂ (j k : Fin m) :
      d.packed.jDigit j (m-1-k.val) = packDigit (2^d.jBits) (getNat d.jRaw j) (m-1-k.val) := by
    change packDigit packedBase (getNat (d.jRaw.map (packedPad (2^d.jBits) m)) j) (m-1-k.val) = _
    rw [getNat_mapPad,packedPad_digit (by positivity) hj (by have := k.isLt; omega)]
  unfold Compact.quick Packed.quick
  simp only [h₁,h₂]
  rfl

theorem Compact.cert (d : Compact m) (hc : 2^d.cBits < packedBase)
    (hj : 2^d.jBits < packedBase) (h : d.check=true) : d.quick.Cert := by
  rw [← d.quick_eq hc hj]
  apply Packed.cert
  unfold Compact.check at h
  rw [padList_eq,padList_eq] at h
  exact of_decide_eq_true h

end MorleyCert


open Matrix BigOperators MorleyCert

namespace MorleyCert

def Poly.midSlope {ι : Type*} [DecidableEq ι] (x : ι → ℚ) (i : ι) (p : Poly ι) : ℚ :=
  (p.slopeEncl (fun j => Ball.point (x j)) i).mid

variable {ι : Type*}

theorem Poly.encl_point_mid (x : ι → ℚ) (p : Poly ι) :
    (p.encl (fun i => Ball.point (x i))).mid = p.eval x := by
  induction p with
  | const q => rfl
  | var i => rfl
  | plus a b ha hb => exact congrArg₂ (· + ·) ha hb
  | opp a ha => exact congrArg Neg.neg ha
  | times a b ha hb => exact congrArg₂ (· * ·) ha hb

@[simp] theorem Poly.mids_add [DecidableEq ι] (x : ι → ℚ) (j : ι) (a b : Poly ι) :
    midSlope x j (a+b) = midSlope x j a + midSlope x j b := rfl
@[simp] theorem Poly.mids_sub [DecidableEq ι] (x : ι → ℚ) (j : ι) (a b : Poly ι) :
    midSlope x j (a-b) = midSlope x j a - midSlope x j b := by
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem Poly.mids_mul [DecidableEq ι] (x : ι → ℚ) (j : ι) (a b : Poly ι) :
    midSlope x j (a*b) = midSlope x j a * b.eval x + a.eval x * midSlope x j b := by
  unfold midSlope
  change _ * (b.encl _).mid + (a.encl _).mid * _ = _
  rw [encl_point_mid,encl_point_mid]
@[simp] theorem Poly.mids_const [DecidableEq ι] (x : ι → ℚ) (j : ι) (c : ℚ) :
    midSlope x j (Poly.const c) = 0 := rfl
@[simp] theorem Poly.mids_var [DecidableEq ι] (x : ι → ℚ) (i j : ι) :
    midSlope x j (Poly.var i) = (if i=j then 1 else 0) := rfl
@[simp] theorem Poly.mids_0 [DecidableEq ι] (x : ι → ℚ) (j : ι) : midSlope x j 0 = 0 := rfl
@[simp] theorem Poly.mids_1 [DecidableEq ι] (x : ι → ℚ) (j : ι) : midSlope x j 1 = 0 := rfl
@[simp] theorem Poly.mids_3 [DecidableEq ι] (x : ι → ℚ) (j : ι) : midSlope x j 3 = 0 := rfl
@[simp] theorem Poly.mids_4 [DecidableEq ι] (x : ι → ℚ) (j : ι) : midSlope x j 4 = 0 := rfl
@[simp] theorem Poly.evq_add (x : ι → ℚ) (a b : Poly ι) :
    eval x (a+b) = eval x a + eval x b := rfl
@[simp] theorem Poly.evq_sub (x : ι → ℚ) (a b : Poly ι) :
    eval x (a-b) = eval x a - eval x b := by
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem Poly.evq_mul (x : ι → ℚ) (a b : Poly ι) :
    eval x (a*b) = eval x a * eval x b := rfl
@[simp] theorem Poly.evq_const (x : ι → ℚ) (a : ℚ) : eval x (Poly.const a) = a := rfl
@[simp] theorem Poly.evq_var (x : ι → ℚ) (i : ι) : eval x (Poly.var i) = x i := rfl
@[simp] theorem Poly.evq_0 (x : ι → ℚ) : eval x 0 = 0 := rfl
@[simp] theorem Poly.evq_1 (x : ι → ℚ) : eval x 1 = 1 := rfl
@[simp] theorem Poly.evq_3 (x : ι → ℚ) : eval x 3 = 3 := rfl
@[simp] theorem Poly.evq_4 (x : ι → ℚ) : eval x 4 = 4 := rfl
@[simp] theorem Poly.mids_sum [DecidableEq ι] {m : ℕ} (x : ι → ℚ) (j : ι) (p : Fin m → Poly ι) :
    midSlope x j (Poly.sum p) = ∑ i, midSlope x j (p i) := by
  induction m with
  | zero => simp [Poly.sum]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Poly.sum,List.ofFn_succ,List.foldr_cons,mids_add]
    exact congrArg (midSlope x j (p 0) + ·) (ih _)
@[simp] theorem Poly.evq_sum {m : ℕ} (x : ι → ℚ) (p : Fin m → Poly ι) :
    eval x (Poly.sum p) = ∑ i, eval x (p i) := by
  induction m with
  | zero => simp [Poly.sum]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Poly.sum,List.ofFn_succ,List.foldr_cons,evq_add]
    exact congrArg (eval x (p 0) + ·) (ih _)

end MorleyCert

namespace MorleyPrime

variable {p : ℕ} [NeZero p]

def qprof (c : CircVars p → ℚ) (a : ZMod p) : ℚ := if a=0 then 1 else c (short a)

theorem qprof_neg (c : CircVars p → ℚ) (a : ZMod p) : qprof c (-a) = qprof c a := by
  simp [qprof,short_neg]

def circSigma (c : CircVars p → ℚ) : ℚ :=
  (List.ofFn fun j : Fin p => qprof c (ZMod.finEquiv p j)).sum

theorem qprof_eval (d : Quick (p/2+1)) (a : ZMod p) :
    MorleyCert.Poly.eval d.newton.position (circTerm a) = qprof d.center a := by
  by_cases h : a=0 <;> simp [circTerm,qprof,h,Quick.newton,Newton.position]

theorem short_ne_of_ne {a : ZMod p} (h : a ≠ 0) : short a ≠ 0 := by
  intro ha
  rcases zmod_eq_short a with hh | hh <;> simp [ha,h] at hh

theorem cast_ne_of_ne {i : CircVars p} (hi : i ≠ 0) : ((i.val:ℕ) : ZMod p) ≠ 0 := by
  intro h
  have hh := short_nat i
  rw [h] at hh
  exact hi (by simpa [short] using hh.symm)

theorem circ_slope_support {p : ℕ} [Fact p.Prime] (hp : 2 < p) (d : Quick (p/2+1))
    (j : CircVars p) (hj : j ≠ 0) (a : ZMod p) :
    MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm a) =
      (if a=(j.val:ZMod p) then 1 else 0) + (if a=-(j.val:ZMod p) then 1 else 0) := by
  let jz : ZMod p := j.val
  have hj0 : jz ≠ 0 := cast_ne_of_ne hj
  have hn : jz ≠ -jz := by
    intro he
    have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro hh
      have hh' := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt hp,ZMod.val_zero] at hh'
      omega
    have heq : (2:ZMod p)*jz=0 := by rw [two_mul]; nth_rw 2 [he]; exact add_neg_cancel jz
    exact mul_ne_zero h2 hj0 heq
  have hn' : (-jz : ZMod p) ≠ jz := Ne.symm hn
  change _ = (if a=jz then 1 else 0) + (if a=-jz then 1 else 0)
  by_cases h : a=0
  · subst a
    simp [circTerm,Ne.symm hj0,show (0:ZMod p) ≠ -jz by simp [hj0]]
  by_cases h1 : a=jz
  · subst a
    simp [circTerm,hj0,hn,jz,short_nat]
  by_cases h2 : a=-jz
  · subst a
    simp [circTerm,hj0,hn',jz,short_nat,short_neg]
  have h3 : short a ≠ j := by
    intro he
    rcases zmod_eq_short a with hh|hh
    · exact h1 (by simpa [he,jz] using hh)
    · exact h2 (by simpa [he,jz] using hh)
  simp [circTerm,h,h1,h2,h3]

theorem circ_slope_entry (d : Quick (p/2+1)) (i j : CircVars p) (hj : j ≠ 0) :
    MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm (i.val : ZMod p)) =
      if i=j then 1 else 0 := by
  by_cases h : i=0
  · subst i
    simp [circTerm,Ne.symm hj]
  · simp [circTerm,cast_ne_of_ne h,short_nat]

theorem sum_fin_to_zmodQ (g : ZMod p → ℚ) :
    (∑ i : Fin p, g (ZMod.finEquiv p i)) = ∑ i : ZMod p, g i :=
  Equiv.sum_comp (ZMod.finEquiv p).toEquiv g

def circJacNZ (c : CircVars p → ℚ) (σ : ℚ) (i j : CircVars p) : ℚ :=
  4*c 0*(2*(qprof c ((j.val:ZMod p)-i.val)+qprof c ((j.val:ZMod p)+i.val)) -
    4*σ/(p:ℚ)) -
    (if i=j then (3-3*(qprof c (i.val : ZMod p))^2)/2 else 0)

set_option maxHeartbeats 1000000 in
theorem circJNZ {p : ℕ} [Fact p.Prime] (hp : 2 < p) (d : Quick (p/2+1))
    (i j : CircVars p) (hj : j ≠ 0) :
    MorleyCert.Poly.midSlope d.newton.position (some j) (circEq p i) =
      circJacNZ d.center (circSigma d.center) i j := by
  let u : ZMod p := i.val
  let jz : ZMod p := j.val
  let g := qprof d.center
  let δ (a : ZMod p) : ℚ := (if a=jz then 1 else 0) + (if a= -jz then 1 else 0)
  have hδ (v : ZMod p) : MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm v) = δ v :=
    circ_slope_support hp d j hj v
  have hd (f : ZMod p → ℚ) : ∑ v, δ v * f v = f jz + f (-jz) := by
    simp [δ,add_mul,Finset.sum_add_distrib,ite_mul]
  have hS : (∑ v, δ v) = 2 := by simpa [one_add_one_eq_two] using hd (fun _ => 1)
  have hK : (∑ v, δ v*g (v-u)) = g (jz-u)+g (jz+u) := by
    rw [hd]
    rw [show -jz-u = -(jz+u) by abel]
    rw [show g (-(jz+u)) = g (jz+u) from qprof_neg _ _]
  have hL : (∑ v, g v*δ (v-u)) = g (jz-u)+g (jz+u) := by
    calc
      _ = ∑ v : ZMod p, δ v * g (v+u) := by
        rw [← Equiv.sum_comp (Equiv.addRight u) (fun v => g v*δ (v-u))]
        apply Finset.sum_congr rfl
        intro v _
        change g (v+u)*δ (v+u-u) = _
        rw [add_sub_cancel_right,mul_comm]
      _ = _ := by
        rw [hd, show -jz+u = -(jz-u) by abel]
        rw [show g (-(jz-u)) = g (jz-u) from qprof_neg _ _]
        exact add_comm _ _
  have h₁ : ∑ v : Fin p, δ (ZMod.finEquiv p v) = 2 := by rw [sum_fin_to_zmodQ,hS]
  have h₂ : ∑ v : Fin p, δ (ZMod.finEquiv p v)*g (ZMod.finEquiv p v-u) = _ :=
    (sum_fin_to_zmodQ (fun v => δ v*g (v-u))).trans hK
  have h₃ : ∑ v : Fin p, g (ZMod.finEquiv p v)*δ (ZMod.finEquiv p v-u) = _ :=
    (sum_fin_to_zmodQ (fun v => g v*δ (v-u))).trans hL
  have hphi : MorleyCert.Poly.midSlope d.newton.position (some j) (phiPoly (circTerm u)) =
      (if i=j then (3-3*(g u)^2)/2 else 0) := by
    unfold phiPoly
    have hentry := circ_slope_entry d i j hj
    change MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm u) = _ at hentry
    simp only [MorleyCert.Poly.mids_mul,MorleyCert.Poly.mids_sub,MorleyCert.Poly.mids_const,
      MorleyCert.Poly.mids_3,MorleyCert.Poly.evq_3,MorleyCert.Poly.evq_mul,MorleyCert.Poly.evq_const,
      qprof_eval,hentry,zero_mul,mul_zero,zero_add,add_zero]
    split_ifs <;> (try dsimp [g]) <;> ring
  have htime : d.newton.position (some (0 : CircVars p)) = d.center 0 := rfl
  unfold circEq circJacNZ circSigma
  change MorleyCert.Poly.midSlope d.newton.position (some j)
    (4 * MorleyCert.Poly.var (some 0) *
      (MorleyCert.Poly.sum (fun v : Fin p => circTerm (ZMod.finEquiv p v) * circTerm (ZMod.finEquiv p v-u)) -
        MorleyCert.Poly.const ((p : ℚ)⁻¹) *
          MorleyCert.Poly.sum (fun v : Fin p => circTerm (ZMod.finEquiv p v)) *
          MorleyCert.Poly.sum (fun v : Fin p => circTerm (ZMod.finEquiv p v))) -
       phiPoly (circTerm u)) = _
  simp only [MorleyCert.Poly.mids_add,MorleyCert.Poly.mids_sub,MorleyCert.Poly.mids_mul,
    MorleyCert.Poly.evq_mul,MorleyCert.Poly.evq_const,MorleyCert.Poly.mids_const,
    MorleyCert.Poly.mids_4,MorleyCert.Poly.mids_var,MorleyCert.Poly.evq_4,
    MorleyCert.Poly.evq_var,MorleyCert.Poly.mids_sum,MorleyCert.Poly.evq_sum,
    hphi,qprof_eval,hδ,htime,
    Option.some.injEq,Ne.symm hj,if_false,mul_zero,zero_add,add_zero,zero_mul,
    Finset.sum_add_distrib,List.sum_ofFn,MorleyCert.Poly.evq_sub]
  change _ = 4*d.center 0*(2*(g (jz-u)+g (jz+u))-4*(∑ v : Fin p, g (ZMod.finEquiv p v))/(p:ℚ)) -
    (if i=j then (3-3*(g u)^2)/2 else 0)
  rw [h₁,h₂,h₃]
  ring

end MorleyPrime


open Matrix BigOperators MorleyCert

namespace MorleyPrime

variable {p : ℕ} [NeZero p]

def crNum (scale : ℕ) (u : CircVars p → ℕ) (k : ZMod p) : ℤ :=
  if k=0 then (scale:ℤ) else (u (short k) : ℤ)

def crNumNat (p scale : ℕ) (u : CircVars p → ℕ) (k : ℕ) : ℤ :=
  let z := k%p
  if z=0 then (scale:ℤ) else (u ⟨min z (p-z), by omega⟩ : ℤ)

theorem crNum_natCast (scale : ℕ) (u : CircVars p → ℕ) (k : ℕ) :
    crNum scale u (k:ZMod p) = crNumNat p scale u k := by
  have he : ((k:ZMod p)=0) ↔ k%p=0 := by
    rw [← ZMod.val_natCast p k,ZMod.val_eq_zero]
  by_cases hz : k%p=0 <;>
    simp [crNum,crNumNat,he,hz,short,ZMod.val_natCast]

theorem zmod_fin_cast (k : Fin p) : ZMod.finEquiv p k = (k.val : ZMod p) := by
  cases p
  · exact (NeZero.ne 0 rfl).elim
  · apply Fin.ext
    exact (ZMod.val_natCast_of_lt k.isLt).symm

theorem fintype_offset (k : Fin p) (i : CircVars p) :
    ZMod.finEquiv p k - (i.val : ZMod p) = ((k.val+p-i.val : ℕ) : ZMod p) := by
  have hh : i.val ≤ k.val+p := by have := i.isLt; omega
  rw [Nat.cast_sub hh,Nat.cast_add,ZMod.natCast_self,add_zero,zmod_fin_cast]

def crSum (scale : ℕ) (u : CircVars p → ℕ) : ℤ :=
  (List.ofFn fun k : Fin p => crNumNat p scale u k.val).sum

def crCorr (scale : ℕ) (u : CircVars p → ℕ) (i : CircVars p) : ℤ :=
  (List.ofFn fun k : Fin p => crNumNat p scale u k.val *
    crNumNat p scale u (k.val+p-i.val)).sum

def crF (scale : ℕ) (u : CircVars p → ℕ) (σ : ℤ) (i : CircVars p)
    (corr : ℤ := crCorr scale u i) : ℤ :=
  let a : ℤ := crNumNat p scale u i.val
  8*(u 0 : ℤ)*((p:ℤ)*corr-σ^2) -
    (p:ℤ)*(3*a*(scale:ℤ)^2-a^3)

def crJ (scale : ℕ) (u : CircVars p → ℕ) (σ : ℤ) (i j : CircVars p) : ℤ :=
  if j=0 then 8*((p:ℤ)*crCorr scale u i-σ^2)
  else
    let a := crNumNat p scale u i.val
    let b := crNumNat p scale u (j.val+p-i.val)
    let c := crNumNat p scale u (j.val+i.val)
    16*(u 0 : ℤ)*((p:ℤ)*(b+c)-2*σ) -
      (if i=j then (p:ℤ)*(3*(scale:ℤ)^2 - 3*a^2) else 0)

def crPhi (scale : ℕ) (u : CircVars p → ℕ) (i : CircVars p) : ℤ :=
  let a := crNumNat p scale u i.val
  3*a*(scale:ℤ)^2-a^3

def cirIntCheck (p : ℕ) [NeZero p] (d : Quick (p/2+1))
    (scale : ℕ) (u : CircVars p → ℕ) (σ : ℤ) (J : CircVars p → CircVars p → ℤ)
    (corr : CircVars p → ℤ := crCorr scale u) : Prop :=
  0 < scale ∧ 0 < d.jd ∧ 0 ≤ d.radius ∧ d.radius ≤ 1 ∧
  ((p/2+1 : ℕ) : ℚ) * (d.radius * 1000000000 + 1/(etaDen (p/2+1):ℚ)) * (qCap (p/2+1):ℚ) ≤ 1/4 ∧
  σ = crSum scale u ∧ scale ≤ 1000*u 0 ∧
  (∀ i, u i ≤ 2*scale ∧ (circEq p i).slopeBudget ≤ 1000000000 ∧
    |crF scale u σ i (corr i)| * (qCap (p/2+1):ℤ) * (2*10^22) ≤ 2*(p:ℤ)*(scale:ℤ)^3) ∧
  (∀ i, ((etaDen (p/2+1):ℤ)+1) * |crPhi scale u i * (d.jd:ℤ) -
    J i 0 * (2*(u 0:ℤ)*(scale:ℤ)^2)| ≤ 2*(u 0:ℤ)*(scale:ℤ)^2*(d.jd:ℤ)) ∧
  ∀ i j, j ≠ 0 → (etaDen (p/2+1):ℤ) * |crJ scale u σ i j * (d.jd:ℤ) -
    J i j * (2*(p:ℤ)*(scale:ℤ)^2)| ≤ 2*(p:ℤ)*(scale:ℤ)^2*(d.jd:ℤ)

instance (p : ℕ) [NeZero p] (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ) (σ : ℤ) (J : CircVars p → CircVars p → ℤ)
    (corr : CircVars p → ℤ) :
    Decidable (cirIntCheck p d scale u σ J corr) := by unfold cirIntCheck; infer_instance

theorem cr_qprof (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0)
    (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ)) (z : ZMod p) :
    qprof d.center z = (crNum scale u z : ℚ)/(scale:ℚ) := by
  by_cases h : z=0
  · simp [qprof,crNum,h,hscale]
  · simp [qprof,crNum,h,hc]

theorem sum_cr (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0) (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ))
    (σ : ℤ) (hσ : σ = crSum scale u) :
    circSigma d.center = (σ:ℚ)/(scale:ℚ) := by
  unfold circSigma
  rw [hσ,crSum,List.sum_ofFn,List.sum_ofFn,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [cr_qprof d scale u hscale hc,zmod_fin_cast,crNum_natCast]

theorem corr_cr (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0) (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ))
    (i : CircVars p) :
    (∑ k : Fin p, qprof d.center (ZMod.finEquiv p k) *
      qprof d.center (ZMod.finEquiv p k-(i.val:ZMod p))) =
      (crCorr scale u i : ℚ)/(scale:ℚ)^2 := by
  unfold crCorr
  rw [List.sum_ofFn,Int.cast_sum]
  simp_rw [cr_qprof d scale u hscale hc,div_mul_div_comm,pow_two,Int.cast_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [fintype_offset,zmod_fin_cast,crNum_natCast,crNum_natCast]

theorem eval_circQ (d : Quick (p/2+1)) (i : CircVars p) :
    MorleyCert.Poly.eval d.newton.position (circEq p i) =
       4*d.center 0*
         ((∑ k : Fin p, qprof d.center (ZMod.finEquiv p k) *
           qprof d.center (ZMod.finEquiv p k - (i.val : ZMod p))) -
           (circSigma d.center)^2/(p:ℚ)) -
       (3*qprof d.center (i.val:ZMod p)-(qprof d.center (i.val:ZMod p))^3)/2 := by
  have h : d.newton.position (some (0 : CircVars p)) = d.center 0 := rfl
  unfold circEq phiPoly circSigma
  simp only [MorleyCert.Poly.evq_mul,MorleyCert.Poly.evq_sub,MorleyCert.Poly.evq_3,
    MorleyCert.Poly.evq_4,MorleyCert.Poly.evq_const,MorleyCert.Poly.evq_var,MorleyCert.Poly.evq_sum,
    qprof_eval,List.sum_ofFn,h]
  ring

theorem circJZero (d : Quick (p/2+1)) (i : CircVars p) :
    MorleyCert.Poly.midSlope d.newton.position (some 0) (circEq p i) =
        4*((∑ k : Fin p, qprof d.center (ZMod.finEquiv p k) *
           qprof d.center (ZMod.finEquiv p k - (i.val : ZMod p))) -
           (circSigma d.center)^2/(p:ℚ)) := by
  have h (z : ZMod p) : MorleyCert.Poly.midSlope d.newton.position (some 0) (circTerm z) = 0 := by
    by_cases hz : z=0
    · simp [circTerm,hz]
    · simp [circTerm,hz,short_ne_of_ne hz]
  unfold circEq phiPoly circSigma
  simp only [MorleyCert.Poly.mids_mul,MorleyCert.Poly.mids_sub,MorleyCert.Poly.mids_const,
    MorleyCert.Poly.mids_3,MorleyCert.Poly.mids_4,MorleyCert.Poly.mids_sum,MorleyCert.Poly.mids_var,
    MorleyCert.Poly.evq_3,MorleyCert.Poly.evq_4,MorleyCert.Poly.evq_mul,MorleyCert.Poly.evq_const,
    MorleyCert.Poly.evq_sum,MorleyCert.Poly.evq_sub,h,qprof_eval,List.sum_ofFn,
    Option.some.injEq,if_true,mul_zero,zero_mul,zero_add,add_zero,mul_one,Finset.sum_const_zero]
  ring

theorem value_from_int (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0) (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ))
    (σ : ℤ) (hσ : σ = crSum scale u) (i : CircVars p) :
    MorleyCert.Poly.eval d.newton.position (circEq p i) =
      (crF scale u σ i : ℚ)/(2*(p:ℚ)*(scale:ℚ)^3) := by
  have hp : (p:ℚ)≠0 := by exact_mod_cast NeZero.ne p
  rw [eval_circQ,corr_cr d scale u hscale hc,sum_cr d scale u hscale hc σ hσ,hc,
    cr_qprof d scale u hscale hc]
  unfold crF
  rw [crNum_natCast]
  push_cast
  field_simp
  <;> ring

theorem jac_from_int {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0) (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ))
    (σ : ℤ) (hσ : σ = crSum scale u) (i j : CircVars p) :
    MorleyCert.Poly.midSlope d.newton.position (some j) (circEq p i) =
      (crJ scale u σ i j : ℚ)/(2*(p:ℚ)*(scale:ℚ)^2) := by
  have hpn : (p:ℚ)≠0 := by positivity
  by_cases hj : j=0
  · subst j
    rw [circJZero,corr_cr d scale u hscale hc,sum_cr d scale u hscale hc σ hσ]
    simp only [crJ,if_true]
    push_cast
    field_simp
    <;> ring
  · rw [circJNZ hp d i j hj]
    unfold circJacNZ
    rw [sum_cr d scale u hscale hc σ hσ,hc]
    simp only [cr_qprof d scale u hscale hc,crJ,hj,if_false]
    have he : (↑j.val : ZMod p) - ↑i.val = ((j.val+p-i.val : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by have := i.isLt; omega),Nat.cast_add,ZMod.natCast_self,add_zero]
    rw [he,← Nat.cast_add,crNum_natCast,crNum_natCast,crNum_natCast]
    by_cases h : i=j <;> simp only [h,if_true,if_false] <;> push_cast <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem cirInt_approx {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ)) (hr : d.radius = 1/10^22)
    (σ : ℤ) (J : CircVars p → CircVars p → ℤ) (hJnum : d.jNum = J)
    (hh : cirIntCheck p d scale u σ J) : d.Approx (circEq p) := by
  subst J
  rcases hh with ⟨hs,hjd,hρ,hρ',hB,hσ,hTime,hF,hJ0,hJ⟩
  have hpR : (0:ℚ)<p := by positivity
  have hsR : (0:ℚ)<scale := by exact_mod_cast hs
  have hdR : (0:ℚ)<d.jd := by exact_mod_cast hjd
  let F (i : CircVars p) := MorleyCert.Poly.eval d.newton.position (circEq p i)
  have hb (i : CircVars p) : |F i| * (qCap (p/2+1):ℚ) ≤ d.radius/2 := by
    have hD : 0 < 2 * (p:ℚ) * (scale:ℚ)^3 := mul_pos (mul_pos (by norm_num) hpR) (pow_pos hsR _)
    dsimp only [F]
    rw [hr,value_from_int d scale u hsR.ne' hc σ hσ, abs_div,abs_of_pos hD]
    have H : |(crF scale u σ i : ℚ)| * (qCap (p/2+1):ℚ) * (2*10^22) ≤
        2*(p:ℚ)*(scale:ℚ)^3 := by exact_mod_cast (hF i).2.2
    rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    calc
      _ ≤ (2*(p:ℚ)*(scale:ℚ)^3)/(2*10^22) :=
        (le_div_iff₀ (by positivity : (0:ℚ)<2*10^22)).mpr H
      _ = _ := by ring
  have hQ : (1:ℚ) ≤ qCap (p/2+1) := by unfold qCap; split_ifs <;> norm_num
  have hT : (1/1000:ℚ) ≤ d.center 0 := by
    rw [hc,le_div_iff₀ hsR]
    have ht : (scale:ℚ) ≤ 1000*(u 0:ℚ) := by exact_mod_cast hTime
    linarith only [ht]
  have hTd : 0 < d.center 0 := lt_of_lt_of_le (by norm_num) hT
  have huu : (0:ℚ)<u 0 := by
    have h := hc 0
    have ht : 0 < d.center 0 * (scale:ℚ) := mul_pos hTd hsR
    rw [h,div_mul_cancel₀ _ hsR.ne'] at ht
    exact ht
  refine ⟨⟨hρ,hρ',hB,?_⟩,?_⟩
  · intro i
    have hg : (u i : ℚ) ≤ 2*scale := by exact_mod_cast (hF i).1
    refine ⟨?_,(hF i).2.1,hb i⟩
    rw [hc,abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ hsR).mpr hg
  · intro i j
    by_cases hj : j=0
    · subst j
      let a := qprof d.center (i.val : ZMod p)
      let φ := (3*a-a^3)/2
      have he : MorleyCert.Poly.midSlope d.newton.position (some 0) (circEq p i) =
          (F i + φ)/d.center 0 := by
        dsimp only [F,φ,a]
        rw [circJZero,eval_circQ]
        field_simp [hTd.ne']
        ring
      have hφ : φ/d.center 0 = (crPhi scale u i : ℚ)/(2*(u 0:ℚ)*(scale:ℚ)^2) := by
        dsimp only [φ,a]
        rw [cr_qprof d scale u hsR.ne' hc,hc]
        unfold crPhi
        rw [crNum_natCast]
        push_cast
        field_simp [hsR.ne',huu.ne']
        <;> ring
      have hnum : ((etaDen (p/2+1):ℚ)+1)*|(crPhi scale u i:ℚ)*(d.jd:ℚ) -
          (d.jNum i 0:ℚ)*(2*(u 0:ℚ)*(scale:ℚ)^2)| ≤
          2*(u 0:ℚ)*(scale:ℚ)^2*(d.jd:ℚ) := by exact_mod_cast hJ0 i
      have hden : 0 < 2*(u 0:ℚ)*(scale:ℚ)^2*(d.jd:ℚ) :=
        mul_pos (mul_pos (mul_pos (by norm_num) huu) (pow_pos hsR _)) hdR
      have hh₀ : |φ/d.center 0 - (d.jNum i 0:ℚ)/(d.jd:ℚ)| ≤
          1/((etaDen (p/2+1):ℚ)+1) := by
        rw [hφ,show (crPhi scale u i:ℚ)/(2*(u 0:ℚ)*(scale:ℚ)^2) -
          (d.jNum i 0:ℚ)/(d.jd:ℚ) =
          ((crPhi scale u i:ℚ)*(d.jd:ℚ) -
          (d.jNum i 0:ℚ)*(2*(u 0:ℚ)*(scale:ℚ)^2))/
          (2*(u 0:ℚ)*(scale:ℚ)^2*(d.jd:ℚ)) by field_simp [huu.ne',hsR.ne',hdR.ne'] <;> ring]
        rw [abs_div,abs_of_pos hden,div_le_iff₀ hden]
        rw [show (1/((etaDen (p/2+1):ℚ)+1))*(2*(u 0:ℚ)*(scale:ℚ)^2*(d.jd:ℚ)) =
          (2*(u 0:ℚ)*(scale:ℚ)^2*(d.jd:ℚ))/((etaDen (p/2+1):ℚ)+1) by ring]
        apply (le_div_iff₀ (by positivity)).mpr
        exact (mul_comm _ _).le.trans hnum
      have hres : |F i| ≤ 1/10^22/2 := by
        have he' := hb i
        rw [hr] at he'
        exact (le_mul_of_one_le_right (abs_nonneg _) hQ).trans he'
      have hdif : |F i/d.center 0| ≤ 1/10^12 := by
        rw [abs_div,abs_of_pos hTd,div_le_iff₀ hTd]
        nlinarith only [hres,hT]
      unfold Quick.jError
      change |MorleyCert.Poly.midSlope d.newton.position (some 0) (circEq p i) -
        (d.jNum i 0:ℚ)/(d.jd:ℚ)| ≤ _
      rw [he,add_div,add_sub_assoc]
      refine (abs_add_le ..).trans ((add_le_add hdif hh₀).trans ?_)
      unfold etaDen
      split_ifs <;> norm_num
    · have H : (etaDen (p/2+1):ℚ)*|(crJ scale u σ i j : ℚ)*(d.jd:ℚ) -
          (d.jNum i j:ℚ)*(2*(p:ℚ)*(scale:ℚ)^2)| ≤
            2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ) := by exact_mod_cast hJ i j hj
      unfold Quick.jError
      change |MorleyCert.Poly.midSlope d.newton.position (some j) (circEq p i) -
        (d.jNum i j:ℚ)/(d.jd:ℚ)| ≤ _
      rw [jac_from_int hp d scale u hsR.ne' hc σ hσ]
      have he : (crJ scale u σ i j : ℚ)/(2*(p:ℚ)*(scale:ℚ)^2) -
          (d.jNum i j:ℚ)/(d.jd:ℚ) =
          ((crJ scale u σ i j : ℚ)*(d.jd:ℚ) -
            (d.jNum i j:ℚ)*(2*(p:ℚ)*(scale:ℚ)^2))/
            (2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ)) := by field_simp <;> ring
      have hD : 0 < 2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hpR) (pow_pos hsR _)) hdR
      have hE : (0:ℚ) < etaDen (p/2+1) := by exact_mod_cast etaDen_pos (p/2+1)
      rw [he,abs_div,abs_of_pos hD,div_le_iff₀ hD]
      rw [show (1/(etaDen (p/2+1):ℚ))*(2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ)) =
        (2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ))/(etaDen (p/2+1):ℚ) by ring]
      apply (le_div_iff₀ hE).mpr
      exact (mul_comm _ _).le.trans H

open OMA.S_arxiv_2610_01216

theorem compact_circ_morley {n p : ℕ} [Fact p.Prime] (h : n+1=p) (hp : 2<p)
    (c : Compact (p/2+1)) (s : ℕ) (u : CircVars p → ℕ) (σ : ℤ)
    (hc : ∀ i, c.quick.center i = (u i:ℚ)/(s:ℚ)) (hr : c.radius = 1/10^22)
    (hg : 2^c.cBits < packedBase ∧ 2^c.jBits < packedBase ∧ c.check=true ∧
        cirIntCheck p c.quick s u σ c.jVal ∧ CircGood p c.quick.newton 1 2) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  rcases hg with ⟨h₁,h₂,hc',hJ,hK⟩
  have hv : c.quick.newton.Valid (circEq p) := c.quick.valid_of_fast (circEq p)
    (c.cert h₁ h₂ hc') (cirInt_approx hp c.quick s u hc hr σ c.jVal
      (by funext i j; exact c.jVal_eq i j) hJ)
  exact circ_of_data h c.quick.newton 1 2 hv hK

end MorleyPrime


open Matrix BigOperators MorleyCert OMA.S_arxiv_2610_01216

namespace MorleyCert

def encodeNat (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + b * encodeNat b n (fun k => f (k+1))

theorem encodeNat_eq (b n : ℕ) (f : ℕ → ℕ) :
    encodeNat b n f = assembleDigits b n f := by
  induction n generalizing f with
  | zero => simp [encodeNat,assembleDigits]
  | succ n ih => rw [encodeNat,ih,assemble_succ]

theorem mod_pair {n a b k : ℕ} (ha : a<n) (hb : b<n) (hk : k<n) :
    (a+b)%n=k ↔ a+b=k ∨ a+b=k+n := by
  by_cases h : a+b<n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n≤a+b),Nat.mod_eq_of_lt (by omega : a+b-n<n)]
    omega

private theorem packCoeff_circular (n k : ℕ) (hk : k<n) (f g : ℕ → ℕ) :
    packCoeff n f g k + packCoeff n f g (k+n) =
      ∑ i ∈ Finset.range n, f i * g ((k+n-i)%n) := by
  classical
  let A := (Finset.range n ×ˢ Finset.range n)
  let T := A.filter fun z : ℕ × ℕ => (z.1+z.2)%n=k
  let Q (a : ℕ) := A.filter fun z : ℕ × ℕ => z.1+z.2=a
  have hQ : Disjoint (Q k) (Q (k+n)) := by
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    simp only [Q,Finset.mem_filter] at h1 h2
    omega
  have hU : Q k ∪ Q (k+n)=T := by
    ext z
    simp only [T,Q,Finset.mem_union,Finset.mem_filter,← and_or_left]
    refine and_congr_right fun hz => ?_
    have hh := Finset.mem_product.mp hz
    exact (mod_pair (Finset.mem_range.mp hh.1) (Finset.mem_range.mp hh.2) hk).symm
  have hS : packCoeff n f g k + packCoeff n f g (k+n) = ∑ z ∈ T, f z.1*g z.2 := by
    rw [← hU,Finset.sum_union hQ]
    rfl
  have hn : 0<n := by omega
  have aux (i : ℕ) (hi : i<n) : (i+(k+n-i)%n)%n=k := by
    by_cases hh : i≤k
    · have he : k+n-i = (k-i)+n := by omega
      rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : k-i<n)]
      rw [show i+(k-i)=k by omega,Nat.mod_eq_of_lt hk]
    · have hv : k+n-i<n := by omega
      rw [Nat.mod_eq_of_lt hv,show i+(k+n-i)=k+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hk]
  rw [hS]
  symm
  refine Finset.sum_bij (fun i _ => (i,(k+n-i)%n)) ?_ ?_ ?_ (fun _ _=>rfl)
  · intro i hi
    have h := Finset.mem_range.mp hi
    simp only [T,A,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    exact ⟨⟨h,Nat.mod_lt _ hn⟩,aux i h⟩
  · intro a _ b _ h
    exact congrArg Prod.fst h
  · intro z hz
    simp only [T,A,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hz
    refine ⟨z.1,Finset.mem_range.mpr hz.1.1,Prod.ext rfl ?_⟩
    rcases (mod_pair hz.1.1 hz.1.2 hk).mp hz.2 with he|he
    · rw [show k+n-z.1=z.2+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hz.1.2]
    · rw [show k+n-z.1=z.2 by omega,Nat.mod_eq_of_lt hz.1.2]

theorem circDigits {n k : ℕ} (hk : k<n) (f g : ℕ → ℕ) (M : ℕ)
    (hf : ∀ i < n, f i ≤ M) (hg : ∀ i < n, g i ≤ M) :
    let b := n*n*M*M+1
    let w := encodeNat b n f * encodeNat b n g
    packDigit b w k + packDigit b w (k+n) = ∑ i ∈ Finset.range n, f i * g ((k+n-i)%n) := by
  let b := n*n*M*M+1
  change packDigit b (encodeNat b n f*encodeNat b n g) k +
      packDigit b (encodeNat b n f*encodeNat b n g) (k+n) = _
  rw [encodeNat_eq,encodeNat_eq,mul_assemble]
  have hc (i : ℕ) (_ : i<2*n) : packCoeff n f g i < b := by
    let T := (Finset.range n ×ˢ Finset.range n).filter fun z : ℕ × ℕ => z.1+z.2=i
    have hcard : T.card ≤ n*n := by
      calc
        _ ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
        _ = _ := by simp
    have hsum : packCoeff n f g i ≤ T.card*(M*M) := by
      unfold packCoeff
      change (∑ z ∈ T, f z.1*g z.2) ≤ _
      refine (Finset.sum_le_sum (g := fun _ => M*M) fun z hz => ?_).trans_eq (by simp)
      have h := (Finset.mem_filter.mp hz).1
      simp [T] at h
      exact Nat.mul_le_mul (hf _ h.1) (hg _ h.2)
    unfold b
    exact (hsum.trans (by simpa [mul_assoc] using Nat.mul_le_mul_right (M*M) hcard)).trans_lt (Nat.lt_succ_self _)
  have hb : 0<b := by dsimp [b]; positivity
  rw [unpack_assemble hb _ hc (by omega),unpack_assemble hb _ hc (by omega)]
  exact packCoeff_circular n k hk f g

end MorleyCert

namespace MorleyPrime

variable {p : ℕ}

def posEntry (p s : ℕ) (u : CircVars p → ℕ) (k : ℕ) : ℕ :=
  (crNumNat p s u k).toNat

theorem cast_posEntry (s : ℕ) (u : CircVars p → ℕ) (k : ℕ) :
    (posEntry p s u k : ℤ) = crNumNat p s u k := by
  by_cases h : k%p=0 <;> simp [posEntry,crNumNat,h]

def convRadix (p s : ℕ) : ℕ := p*p*(2*s)*(2*s)+1

def packedShape (s : ℕ) (u : CircVars p → ℕ) : ℕ :=
  let w := encodeNat (convRadix p s) p (posEntry p s u)
  w*w

def fastIntCorr (p s V : ℕ) (i : CircVars p) : ℤ :=
  (packDigit (convRadix p s) V i.val : ℤ) + packDigit (convRadix p s) V (i.val+p)

theorem crNumSymm [NeZero p] (s : ℕ) (u : CircVars p → ℕ) (z : ZMod p) :
    crNum s u (-z) = crNum s u z := by
  simp [crNum,short_neg]

set_option maxHeartbeats 800000 in
theorem corr_is_fast [NeZero p] (hp : 2 < p) (s : ℕ) (u : CircVars p → ℕ)
    (hu : ∀ i, u i ≤ 2*s) :
    fastIntCorr p s (packedShape s u) = crCorr s u := by
  funext i
  let R := posEntry p s u
  have hb (k : ℕ) (_ : k<p) : R k ≤ 2*s := by
    by_cases h : k%p=0
    · simp [R,posEntry,crNumNat,h]; omega
    · simpa [R,posEntry,crNumNat,h] using hu _
  have hn : i.val<p := by have := i.isLt; omega
  have H := circDigits hn R R (2*s) hb hb
  change packDigit (convRadix p s) (packedShape s u) i.val +
    packDigit (convRadix p s) (packedShape s u) (i.val+p) =
    ∑ k ∈ Finset.range p, R k * R ((i.val+p-k)%p) at H
  rw [← Fin.sum_univ_eq_sum_range] at H
  have H' : fastIntCorr p s (packedShape s u) i =
    ∑ k : Fin p, (R k.val : ℤ)*(R ((i.val+p-k.val)%p) : ℤ) := by
    unfold fastIntCorr
    exact_mod_cast H
  rw [H']
  unfold crCorr
  rw [List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  simp only [R,cast_posEntry]
  congr 1
  have hv (a : ℕ) : crNumNat p s u (a%p) = crNumNat p s u a := by simp [crNumNat,Nat.mod_mod]
  rw [hv,← crNum_natCast,← crNum_natCast]
  rw [Nat.cast_sub (by omega : k.val ≤ i.val+p),Nat.cast_sub (by omega : i.val ≤ k.val+p),
    Nat.cast_add,Nat.cast_add,ZMod.natCast_self,add_zero,add_zero,← neg_sub,crNumSymm]

def fastCirCheck (p : ℕ) [NeZero p] (c : Compact (p/2+1)) (s : ℕ)
    (u : CircVars p → ℕ) (σ : ℤ) : Bool :=
  forceNat (packedShape s u) fun V =>
    decide (cirIntCheck p c.quick s u σ c.jVal (fastIntCorr p s V))

theorem check_corr_works {n p : ℕ} [Fact p.Prime] (h : n+1=p) (hp : 2<p)
    (c : Compact (p/2+1)) (s : ℕ) (u : CircVars p → ℕ) (σ : ℤ)
    (hc : ∀ i, c.quick.center i = (u i:ℚ)/(s:ℚ)) (hr : c.radius = 1/10^22)
    (hg : 2^c.cBits < packedBase ∧ 2^c.jBits < packedBase ∧ c.check=true ∧
        fastCirCheck p c s u σ=true ∧ CircGood p c.quick.newton 1 2) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  rcases hg with ⟨h₁,h₂,hc',hFast,hK⟩
  unfold fastCirCheck at hFast
  rw [forceNat_eq] at hFast
  have hval : cirIntCheck p c.quick s u σ c.jVal (fastIntCorr p s (packedShape s u)) :=
    of_decide_eq_true hFast
  have hu : ∀ i, u i ≤ 2*s := by
    rcases hval with ⟨_,_,_,_,_,_,_,h,_⟩
    exact fun i => (h i).1
  rw [corr_is_fast hp s u hu] at hval
  exact compact_circ_morley h hp c s u σ hc hr ⟨h₁,h₂,hc',hval,hK⟩

end MorleyPrime


open BigOperators Matrix MorleyCert OMA.S_arxiv_2610_01216

namespace MorleyCert

def everyFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, f => f 0 && everyFin n (fun i => f i.succ)

theorem everyFin_true {n : ℕ} (f : Fin n → Bool) :
    everyFin n f = true ↔ ∀ i, f i=true := by
  induction n with
  | zero => simp [everyFin]
  | succ n ih => rw [everyFin,Bool.and_eq_true,ih,Fin.forall_fin_succ]

def Packed.goodBool {m : ℕ} (d : Packed m) : Bool :=
  decide (0 < m ∧ m ≤ 60) &&
  everyFin m (fun i => decide (d.cPack i < packedBase^m ∧ d.jPack i < packedBase^m)) &&
  everyFin m (fun i => everyFin m (fun k =>
    decide (d.cDigit i k.val ≤ 2*packedC ∧ d.jDigit i k.val ≤ 2*packedJ))) &&
  everyFin m (fun i => decide (d.cSum i = (List.ofFn fun k : Fin m => d.cDigit i k.val).sum ∧
       d.jSum i = (List.ofFn fun k : Fin m => d.jDigit i (m-1-k.val)).sum)) &&
  everyFin m (fun i => decide (4*(List.ofFn fun j => |d.Error i j|).sum ≤
      (d.quick.cd : ℤ)*(d.quick.jd : ℤ))) &&
  everyFin m (fun i => decide ((List.ofFn fun k => |d.quick.cNum i k|).sum ≤
      (qCap m:ℤ)*(d.quick.cd : ℤ)))

theorem Packed.goodBool_true {m : ℕ} (d : Packed m) : d.goodBool=true ↔ d.Good := by
  simp only [Packed.goodBool,Packed.Good,Bool.and_eq_true,everyFin_true,decide_eq_true_eq,and_assoc]

def Compact.checkBool {m : ℕ} (d : Compact m) : Bool :=
  padList (2^d.cBits) m d.cRaw fun cs =>
    padList (2^d.jBits) m d.jRaw fun js => (d.fromLists cs js).goodBool

theorem Compact.checkBool_imp {m : ℕ} (d : Compact m) (h : d.checkBool=true) : d.check=true := by
  unfold Compact.checkBool at h
  rw [padList_eq,padList_eq] at h
  unfold Compact.check
  rw [padList_eq,padList_eq]
  exact decide_eq_true ((Packed.goodBool_true _).mp h)

end MorleyCert

namespace MorleyPrime

def circIntBool (p : ℕ) [NeZero p] (d : Quick (p/2+1))
    (scale : ℕ) (u : CircVars p → ℕ) (σ : ℤ) (J : CircVars p → CircVars p → ℤ)
    (corr : CircVars p → ℤ) : Bool :=
  decide (0 < scale ∧ 0 < d.jd ∧ 0 ≤ d.radius ∧ d.radius ≤ 1 ∧
    ((p/2+1 : ℕ) : ℚ) * (d.radius * 1000000000 + 1/(etaDen (p/2+1):ℚ)) *
      (qCap (p/2+1):ℚ) ≤ 1/4 ∧
    σ = crSum scale u ∧ scale ≤ 1000*u 0) &&
  everyFin (p/2+1) (fun i =>
    decide (u i ≤ 2*scale ∧ (circEq p i).slopeBudget ≤ 1000000000 ∧
      |crF scale u σ i (corr i)| * (qCap (p/2+1):ℤ) * (2*10^22) ≤ 2*(p:ℤ)*(scale:ℤ)^3)) &&
  everyFin (p/2+1) (fun i =>
    decide (((etaDen (p/2+1):ℤ)+1) * |crPhi scale u i * (d.jd:ℤ) -
      J i 0 * (2*(u 0:ℤ)*(scale:ℤ)^2)| ≤ 2*(u 0:ℤ)*(scale:ℤ)^2*(d.jd:ℤ))) &&
  everyFin (p/2+1) (fun i => everyFin (p/2+1) (fun j =>
    decide (j ≠ 0 → (etaDen (p/2+1):ℤ) * |crJ scale u σ i j * (d.jd:ℤ) -
      J i j * (2*(p:ℤ)*(scale:ℤ)^2)| ≤ 2*(p:ℤ)*(scale:ℤ)^2*(d.jd:ℤ))))

theorem circIntBool_true (p : ℕ) [NeZero p] (d : Quick (p/2+1)) (s : ℕ)
    (u : CircVars p → ℕ) (σ : ℤ) (J : CircVars p → CircVars p → ℤ)
    (corr : CircVars p → ℤ) :
    circIntBool p d s u σ J corr=true ↔ cirIntCheck p d s u σ J corr := by
  simp only [circIntBool,cirIntCheck,Bool.and_eq_true,everyFin_true,decide_eq_true_eq,and_assoc]

def fastCirBool (p : ℕ) [NeZero p] (c : Compact (p/2+1)) (s : ℕ)
    (u : CircVars p → ℕ) (σ : ℤ) : Bool :=
  forceNat (packedShape s u) fun v =>
    circIntBool p c.quick s u σ c.jVal (fastIntCorr p s v)

theorem fastCirBool_imp (p : ℕ) [NeZero p] (c : Compact (p/2+1)) (s : ℕ)
    (u : CircVars p → ℕ) (σ : ℤ) (h : fastCirBool p c s u σ=true) :
    fastCirCheck p c s u σ=true := by
  unfold fastCirBool at h
  rw [forceNat_eq] at h
  unfold fastCirCheck
  rw [forceNat_eq]
  exact decide_eq_true ((circIntBool_true ..).mp h)

theorem check_bool_works {n p : ℕ} [Fact p.Prime] (h : n+1=p) (hp : 2<p)
    (c : Compact (p/2+1)) (s : ℕ) (u : CircVars p → ℕ) (σ : ℤ)
    (hc : ∀ i, c.quick.center i = (u i:ℚ)/(s:ℚ)) (hr : c.radius = 1/10^22)
    (hg : 2^c.cBits < packedBase ∧ 2^c.jBits < packedBase ∧ c.checkBool=true ∧
        fastCirBool p c s u σ=true ∧ CircGood p c.quick.newton 1 2) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  exact check_corr_works h hp c s u σ hc hr
    ⟨hg.1,hg.2.1,c.checkBool_imp hg.2.2.1,fastCirBool_imp p c s u σ hg.2.2.2.1,hg.2.2.2.2⟩

end MorleyPrime




open Matrix MorleyCert OMA.S_arxiv_2610_01216
namespace MorleyPrime

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp7 : Compact 28 where
  cBits := 15
  jBits := 17
  cRaw := [0x80a69eb065f27c02548d621bfbaa2a4ca048316f14cd434986b8d5ec03c13790df158bd24ce3e104b01b1b227a55fe48a9edda76e,0x197c9eb2029aa2a6fee483095227c04ca0d620de403c162f4df14f844cd45bc46b8cd2624ce57b0d8d89602aff44f4f6ec915276e,0x23509f79e3729af690455009d8a5de497ed0fcf778aeb62d2d97ce94467558ae7544d9e26d255a0cc40b022a0c4de8d7b8a6ba8ac,0x78dc9f788d425de2762d0fda4129af497e550162bc675367875455680aeb3dded97d8b4a6d23a50581198826f45418535daf728ac,0x3e749535a922b104e0c6e90d1d273e4ea291fd0a5a00a56a8c67d122b81a48a895dd271a5084db2aa70fa629b3526ca440eec29a1,0x6a489534f9d273e347491fd3832b104ea26e9122a381a49c695dd36ca00a4296c67d5aa2508448a7d3154e29365366776148829a1,0x4d12974d344a6cc4de09efd37826cc4d9c9efd2d3a48f4c5e8b614ad248f4b4e8b61317a90852b4a07940f26df4dbe9a31346230d,0x3c80996565224fe5eea97790e9a0464b4ec0ad35219ac5430b1c11722bf655526a5d234273b59eab9b520b27404594ada510423dc,0x525691dcd6aa2505432ded1a3f1f2e4d1aa7c181aaa1240ca6b6d6848fc153b87f895f32bfb451a9b217cb9f75412c723da2125d6,0x3ada804199a26f4594493e4fbba3d4513aa42d3331cfd55e0b03928bb06f555e5a01252a59a5b24c138fd128bc4c309f1911324e7,0x59649145171203d497698713d124f654bc99853192a0254e68bd145da83d4e6675913a3a4fd56f291f54ffabae4a0a865d362a5c8,0x35aa91dd4959f2e68fca7c150ca2504d1aded14ee0fc157cc7f89146aa12606a6b6d032abfb5a12be5d36420963eead108e47a5d6,0x59489964f20204643a6c0ad7baa4fe4b4e9779554abf648d06a5d67a99ac4d48b1c150c273b45c89059736a2ca4e8088215b4a3dc,0x45c4914565924f64f44998525da03d54bc9871399a83d4e8e75915bcaa024c648bd1539a4fd5176a7fd23ea505575c9b150cba5c8,0x66688040eb6a3d43eeea42d65126f4513a93e5557b06f494a5a016c91cfd4cccb039578259a4a2e7e898272618517888993e324e7,0x46309f7d18c1ca458aebcad62b9ca44e2abcad6601f8148c698b52fb9f81598098b5231a84d4beeac6158c21f643ec9c85390a513,0x18bca481cd8221d7b428028cda99e64ebac7a134285d45cb0e52109b3d3e640a4c10f8ca5a85fa2e430cbc253949e8c390b35a877,0x4aa2853122b21b55c2e96bd5bb9d7b4c82c1ed3b69d8b5296a101272283c5ece85b9127a6e05392a3a15b525d94352a68d062a6bd,0x48ac85312a89d7b56eec1ed70ba1b54c8296bd7b3a83c449e85b94e49d8b4edaa1014a5a6e049c8ada947421a94bb283154d1a6bd,0x7360a48062f19e6336ac7a1ed0a21d4eba8029902bd3e3e324c117e885d44d0ae52172c25a8426c65e1c8624f44a7259ad8722877,0x49507a3d25427db4bf89a312fe27db54049a313d12a6b50da7fb94b8aa6b4f447fb9436a5a252e2a4e949d25974b2e8a6514ca965,0x4c449995311262b4dba9a7936ea62b4d149a7936726514cd09965341a6514d9c996533426594d06992932525fe4bfc98b93172732,0x4ed498d122ca66b4d3aa2a143825d04d86988d3d3a7fb4b58934539f22d04c1e939d36f26844ed697553f825674c30940942b2651,0x48b298d13b525d050e0988d34ea66b4d86a2a1307a2d04dbc939d3b5a7fb4f4e93452d626844e7c9fc12eaa6184acea1592812651,0x41c49c4d45ea4a4592498a92a1a3894b06b5853931d7c5150a165203a9d0546a878118da7cd5154a92d27025634784a9e918e26d9,0x517a9c4d07123894a86b58564924a44b0698a951aa9d0463687814551d7c4e4ca16545427cd480e9381525a3c24ac68c7153d26d9,0x415893816c0a75e525e94c516c246d4f1a98d1335a25c4f70a46d3332c204cd6882d348a5dc5054aa8d12aa6214f029bc91d6276b,0x5b029381056246d45b098d1497a75e4f1a94c5335ac204d22882d415225c4cd6a46d3dc25dc4ccc8955551a7814c428eb1379276b]
  jRaw := [0x534eb0a3d4028a00a48d2277093278b871520ca9a8d4d46a9015480a3f011f808fc047e023f011f808fc047e023f011f808fc047e023f011f808fc0,0x534ea8051851e91a45005264f13b848fc0520ca3f011f808fc047e02e1c54d46a6a35480aa4051f808fc047e023f011f808fc047e023f011f808fc0,0x4eaba63b516b8c3204bdfa353127388fc047e0290651f808fc047e023f0148328fc047e023f017b0aa6a35480aa4051f808fc047e023f011f808fc0,0x4eaba2d7131da97bf619024e711a988fc047e023f0148328fc047e023f011f80a41947e023f011f80a6a347e023f017b0aa9015480a3f011f808fc0,0x4d7724e051eb28a3b4832b174d11fe8fc047e023f011f80a41947e023f011f808fc0520ca3f011f808fc05351a3f011f80a6a347e03090952028fc0,0x4d7723d6527029065451da23fd8ba68fc047e023f011f808fc0520ca3f011f808fc047e0290651f808fc047e029a8d1f808fc05351a3f015202c242,0x47e026cbd365e8fc047e023f011f80b06862e0246914014993c4ee12c1a1401491a44ee1264f11f808fc047e023f011f808fc047e023f011f808fc0,0x47e025a311f809b2f47e023f011f80a21a45ae2fac52f7e8d4c49ce23f0140288fc047e023f0160a891a44ee1264f11f808fc047e023f011f808fc0,0x47e025a311f808fc04d97a3f011f8086f94c76a5efd2c40939c46a623f011f80a01447e023f011f80a00a47e023f01270e9dc24c9e23f011f808fc0,0x47e02555d1f808fc047e026cbd1f80974347aca28ed20cab3e0447fa3f011f808fc0500a23f011f808fc0500523f011f8091a447e02af0d32788fc0,0x47e02555d1f808fc047e023f01365e8ef249c0a4195147688ff5388a3f011f808fc047e0280511f808fc047e0280291f808fc048d223f013b84a2b9,0x47e023f012d189b2f47e023f011f808fc04c76a80511f808fc047e021be52c4097bf46a624e71270ea00a4c9e277091f808fc047e023f011f808fc0,0x47e023f012d188fc04d97a3f011f808fc045ae23f0140288fc047e0288692f7ebeb149ce235311f8091a447e023f0160a8993c4ee123f011f808fc0,0x47e023f012aae8fc047e026cbd1f808fc049c0a3f011f80a01447e023bc9147690655388a23fd1f808fc048d223f011f80a00a47e028ae53b848fc0,0x47e023f012aae8fc047e023f01365e8fc047aca3f011f808fc0500a25d0d20ca8a3b447facf811f808fc047e0246911f808fc0500523f013278abc3,0x47e023f011f80968c4b4623f011f808fc047e022d7131da8fc047e023f0131da8b5c47e023f013f7cb41149ce235313f7c8d4c49ce23f011f808fc0,0x47e023f011f80955747e025a311f808fc047e024e051f8098ed47e023f011eb28fc045ae23f01096c906548f2223fd1f8097bf47e022b5d27388fc0,0x47e023f011f80955747e023f012d188fc047e023d651f808fc04c76a3f0127028fc047e022d7122128a3b447fa8ec51f808fc04bdfa3f011a989777,0x47e023f011f808fc04aaba5a311f808fc047e023f0127028b5c47e023f011f808f594c76a3f011f808a3b4bdfa3f012212a3b1447fa5ddd1a988fc0,0x47e023f011f808fc04aaba3f012d188fc047e023f011eb28fc045ae23f011f80938147e0263b51f80906547e025efd096c88ff48f223f0127388ad7,0x47e023f011f808fc047e02555d2aae8fc047e023f011f808f5949c0a3f011f808fc049c0a3d651f808fc04832a28ed1f808a3b4832a08f515d4823d,0x9ce44e722b7215b90ba045d02fda77ed3c112608930ad4856a3f69e08930449856a42b5215b90adc88b34459a15b9116688b345fe62ff317f9,0x677209579b88cdb6f581f350858d240b7716938bfd05000307f16ffba629d0c6bbe77056b4ad9ce7abbb06fd7348093188b614558eb621596ecbf40,0x6772371184abcb03e6db7b1a49a842e98a1693aef9dd0c6d2b6705682ddc50002ff416ff8c1fd3188bbb0558ead851ce7ad2026fd72fd0196ecd885,0x5b21af239280821e75c492643557d4c2884d150a1757cce9eea58d91e8ac418297ac3f9ba38681c842a8c13408a82d74fe9c51572ba10052582a351,0x5b21a5011791cb89210f3aafa9321a7a2b4d1525eb041828e1a3f9bb0a217cce285d58d927ba974fe2a8c572ba71441c842a0b1340a8d4525828401,0x57f3aa6c53a608d694ff908bad12e8a4194c3ba2791364426e943232369d00ba9066123f1f4b0ea0a832412291c9b9261a27e83ff60464c4aca7006,0x57f3a74c153629ff246b4a25d045d68da74c3ba419900ba7d2c123f29065364489e4432309ba5261a83243ff609fa0ea0a726e12291c0184aca1193]
  cShift := 9834
  jShift := 36800
  cSum := hexNat 19 0x867430ce8619d1433a2867550ceaa19de43434868ab0d2161a42c34558697d0d2c61a45434dd868970d22a1a58c344b869bb0d3fa1a9ec353d86a790d4f21aa1c3543
  jSum := hexNat 21 0x64811b2408dc85a8e42d48ec7e4763f2dcbb0fa1467e2bb3f8ef1fc778fc57680ba3c0c68a0384d05bd380ba5c0709a063450174b82de9c26a1a1286b0943585401c2a00e1b3fd0d9fe
  center := hexRat 104 0x51b9893cbb461ba5b0fa56921d51b9893cbb461ba5b0fa56921d52b4ef6c01bc9bac2343ea5ce752b4ef6c01bc9bac2343ea5ce7553663210f4bff157e292cf11e553663210f4bff157e292cf11e5721fba88ade35cf9ad9f32b6abfe8552740972b08d981f8f70bc5df7490581b4ec425e18079b8d1bf9c9e8cb2184113c96fbbaed1bf9c9e8cb2184113c96fbbaec5df7490581b4ec425e18079b8dd13693bd58640e5ff382cd0b5dd5c12c7d6a6f2926ca703748bd559295dc3b9c55e0b64aa9827e4d80a9bcc0fe70f2a5fcf9449cb52a7e8a264eb9e25e2b28659d559295dc3b9c55e0b64aa9827dd5c12c7d6a6f2926ca703748bcb52a7e8a264eb9e25e2b28659e4d80a9bcc0fe70f2a5fcf9449ea4be221b122f2a93627b00dedeb027804b1e8eab32feb92fdc9eb027804b1e8eab32feb92fdc9ea5c23867567842e898e3e454eea5c23867567842e898e3e454eeb523e15aef3832b532f3fa06beb523e15aef3832b532f3fa06b 0 10000000000000000000000000000000
  radius := 1/10^22
def inv7 : Matrix (Fin 7) (Fin 7) ℚ := !![(-121995842530209/100000000000000), (32977581432526/100000000000000), (32977581432526/100000000000000), (24795595335654/100000000000000), (24795595335654/100000000000000), (16947189334205/100000000000000), (16947189334205/100000000000000);
  (32250797005786/100000000000000), (-166119024165472/100000000000000), (19258567689116/100000000000000), (16209113461777/100000000000000), (65801180910058/100000000000000), (187987290775/1000000000000), (33298634331783/100000000000000);
  (32250797005786/100000000000000), (19258567689116/100000000000000), (-166119024165472/100000000000000), (65801180910058/100000000000000), (16209113461777/100000000000000), (33298634331783/100000000000000), (187987290775/1000000000000);
  (23536085962696/100000000000000), (15732484536087/100000000000000), (63866297411325/100000000000000), (-204063472708925/100000000000000), (16575990508957/100000000000000), (63439649264253/100000000000000), (29193250932359/100000000000000);
  (23536085962696/100000000000000), (63866297411325/100000000000000), (15732484536087/100000000000000), (16575990508957/100000000000000), (-204063472708926/100000000000000), (29193250932359/100000000000000), (63439649264253/100000000000000);
  (15895342183134/100000000000000), (18029307203734/100000000000000), (31935739132019/100000000000000), (6268639166055/10000000000000), (28846621679256/100000000000000), (-229176847346873/100000000000000), (75531697174326/100000000000000);
  (15895342183134/100000000000000), (31935739132019/100000000000000), (18029307203734/100000000000000), (28846621679256/100000000000000), (6268639166055/10000000000000), (75531697174326/100000000000000), (-229176847346873/100000000000000)]
def kernel7 : Fin 7 → ℚ := ![(2744488967456/10000000000000), (1949799831055/10000000000000), (1949799831055/10000000000000), (828028590675/10000000000000), (828028590675/10000000000000), (374825168615/10000000000000), (374825168615/10000000000000)]
def quick7 : Quick 28 := comp7.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem certificateC7 : quick7.Cert := Compact.cert comp7 (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem certificateA7 : quick7.Approx sevenEq := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley7 : ∃ K : ShapeMatrix 6, HasRegularMorley K ∧ NoReflection K := by
  exact seven_of_data quick7.newton inv7 kernel7 (Quick.valid_of_fast quick7 sevenEq certificateC7 certificateA7) (by decide +kernel)

def u11 : Fin 6 → ℕ := getNat [3054722306573200393386115284216,14349007837417249306569133206952,16465774066502232642408277026949,17926093571374767266981531375304,18851081101925747875078134217740,19300595657762628252925750942697]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp11 : Compact 6 where
  cBits := 12
  jBits := 14
  cRaw := [0x5855e86b57f79a7456,0x5936016e584cd4c0ba,0x5f36486fa9d27194f9,0x66669b8586b062f714,0x6e481266d5f05e6831,0x8716ca62359b5d28af]
  jRaw := [0xcc9aad77ea14ae30e87ad,0x42458b75d99d34836a29e,0x629976693a9a057841ffe,0x78e9d346816ba864a9b70,0x870a0da784192ab41549c,0x8dea29e7ff9b705272833]
  cShift := 1702
  jShift := 6547
  cSum := hexNat 14 0xa5ea96aa532919a32e816
  jSum := hexNat 16 0xbe55bb77b5b5ad09a15aa63a
  center := fun i => (u11 i : ℚ)/10^31
  radius := 1/10^22
def quick11 : Quick 6 := comp11.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley11 : ∃ K : ShapeMatrix 10, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact check_bool_works (n := 10) (p := 11) rfl (by decide) comp11 (10^31) u11 183785104469965250687925653539284 (fun _ => rfl) rfl (by decide +kernel)

def u13 : Fin 7 → ℕ := getNat [2560989652446191422599192889928,13648007021278076752791468088257,15740400772003711370458197956649,17279917181962683307458392749354,18371177500488846387173005759897,19072144685346819150567062344167,19415260173326996864630779610755]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp13 : Compact 7 where
  cBits := 12
  jBits := 14
  cRaw := [0x4fe52857f6076c47a33d0,0x51754359e62c6f3b5a008,0x52b5575b26408ef5a53c7,0x55857d5c97a55fc546584,0x5975b070b5a856d559672,0x5e26f459854b5215806f2,0x72f5d457351f4ff59972a]
  jRaw := [0x3d02d8bab0c7b813ff2fd87b7,0x14bf7175a8f7e9e33e96266a9,0x1b726a3e7c875b61538f2a4fd,0x205f7e9dd6dbda5dfa831e21e,0x23dd8cfa15377eb36c7139de8,0x261c96263ca831dc4ece85818,0x27359aa64fd8879de86062f5d]
  cShift := 1453
  jShift := 7809
  cSum := hexNat 14 0x2957a532932a4268cfa1e67e3
  jSum := hexNat 16 0xfa56f83df40aedbbe550dac2e4c8
  center := fun i => (u13 i : ℚ)/10^31
  radius := 1/10^22
def quick13 : Quick 7 := comp13.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley13 : ∃ K : ShapeMatrix 12, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact check_bool_works (n := 12) (p := 13) rfl (by decide) comp13 (10^31) u13 217053814668814267666157813018158 (fun _ => rfl) rfl (by decide +kernel)

def u17 : Fin 9 → ℕ := getNat [1942533901283134033094546947748,12782246683206881836303299332095,14662647752338680821740639287696,16153551349939820098080777592031,17325773844491002849176289629299,18223412386254247040414011954414,18875411935730106965924963213604,19300642117634502840807749803157,19510548326884140143648860083549]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp17 : Compact 9 where
  cBits := 12
  jBits := 15
  cRaw := [0x5ae5ba5d45fc63367a6cf71f49b,0x5c05cd5e761064768f6e6ba1000,0x5b75c75e761965e6b897f5573c9,0x5be5ce5f062466b87266453555d,0x5d15e05ff62e7c564d60a57d62a,0x5ed5fa61375e61d5fd5e05d9698,0x61161a7346055e35ca5cc62c6d4,0x63b7376105e35be5ab5c46676f3,0x75a6366025d25ac59d5c1686700]
  jRaw := [0x507096ab0521a74282838ea4b6c6098892,0x1ebd4a248b553452970574eb5097272ed2,0x234e45aab9692ac286b557eb1b16c1ae0d,0x26ed4d149561acf26a75262ac01615acbe,0x29c552e0a1ad353bafd4dd0a3c151daadc,0x2bf3574eaafd498a6e87cf2988d3d0a859,0x2d895a84b1b158028f04c470001220a51d,0x2e915c9cb60d615aa3b4f429105fb22106,0x2f145da4b83565f2adc50b294750833c40]
  cShift := 1545
  jShift := 10296
  cSum := hexNat 14 0x37f4dfb37dddf0f7a1ddcf733db8766e
  jSum := hexNat 17 0x18e49c68a62aa30e118233be175d3eed94f7e12
  center := fun i => (u17 i : ℚ)/10^31
  radius := 1/10^22
def quick17 : Quick 9 := comp17.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley17 : ∃ K : ShapeMatrix 16, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact check_bool_works (n := 16) (p := 17) rfl (by decide) comp17 (10^31) u17 283668468792958765192193181791690 (fun _ => rfl) rfl (by decide +kernel)

def u19 : Fin 10 → ℕ := getNat [1734407916015329593517587773391,12490926593021777318965543454561,14258287269599191855053161822177,15693772458783288654966897894034,16855693653996034914622396429725,17781732597633812849453713593912,18497594200927411687866469103760,19020991419302058138696875878727,19363835137890499078945525407098,19533493706382746789440081502286]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp19 : Compact 10 where
  cBits := 12
  jBits := 15
  cRaw := [0x61962163164966b6966cc70973b515,0x62863064065967b6a66dd71bc37000,0x61c62663c65c6896c370b9f75723f6,0x61d62863f6636946d38f36ac552591,0x62763264966b69b8496b366059e65b,0x6396436576767d968b66c6416026c5,0x65265a66a79966a65263e6376626fc,0x66f67578166064362b6216366af719,0x69178866e64962961360f6376e5726,0x7a568d66563e61d60760763970172c]
  jRaw := [0x2d0b558c9833001d989a68f36f44a4862d092a,0x11fa29bc4edaaa69694af326188c7a9955330a,0x13e4a76d642ea6c1630ae816044c54990cb27b,0x15732a9a5360e3a15842d525e1ec145891b18b,0x16b52d2958c2ac21f23ab965b02bb817e1b033,0x17b62f325d02b5495cb423956ceb3c96f82e6b,0x187d30c46044bc3d6c0ab67896ca9dd5cdac28,0x190e31ea62a4c1457702cf254ef16ad457a957,0x196d32aa6432c48d7e1adf05736a2be27925de,0x199cb30a64f6c62d819ae6b5850a55d2ef423f]
  cShift := 1632
  jShift := 11531
  cSum := hexNat 15 0x20b3415d82a504fa090c0fd81a10242020bfda
  jSum := hexNat 17 0x3cd07e58df1d1f831fb9e9d830e94072f9f88e9d8f4
  center := fun i => (u19 i : ℚ)/10^31
  radius := 1/10^22
def quick19 : Quick 10 := comp19.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley19 : ∃ K : ShapeMatrix 18, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact check_bool_works (n := 18) (p := 19) rfl (by decide) comp19 (10^31) u19 316992654075073642576021330172560 (fun _ => rfl) rfl (by decide +kernel)

def u23 : Fin 12 → ℕ := getNat [1429098536652187857155326833323,12061981900702203723145667000927,13626487100514438209796837894658,14942361535913926429835519819281,16050106510708507778500179344744,16977381627906799817244296260836,17744051954337667758189233477664,18364679897443614272686075912441,18849984952703410970475138887009,19207752296895693253942638809840,19443412313568937886887156217521,19560407056733839569407525932159]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp23 : Compact 12 where
  cBits := 12
  jBits := 15
  cRaw := [0x6fb6fe70571071f73274a7667867a87bb614,0x70570971071b72a73d7557717927b5db5000,0x6f96fe70871872d74976b7947c3b0e5e346d,0x6f46fa7067197327527797a9a047505b8626,0x6f66fd70971c73775878295f7817125fe6fa,0x6fe70471072373c75d8eb770748700664765,0x70a70f71a72b74389a75273f7257026cd798,0x71971e72773686573b72b71c71070c72c7af,0x72c72f73784972f71d70d70370271977b7b6,0x74174384273171b7086f86f16fa7257b97b6,0x75884a73f72670e6fa6eb6e66f572e7e27b4,0x85f75673b7207086f36e46e16f37327f77b2]
  jRaw := [0xdaada67309fd6019288f0857bba3f7345449e46988a80,0x5cd6cd3987eb3606ac2dc39c38398e74dcec4ddbfbbb5,0x626cc3f5d1732cf69c8da7dc05b931742ceaf9d96bb65,0x6720cd81967c0196818d785bafb8927302e8c5d523add,0x6b16d585a72340c8a38d335b3437b0715ae59dcf03a1c,0x6e66dc39b4fb5e1699b24e9a8eb6836f2ae175c6fb91f,0x7122e1c1c05b75f6cd0d476639b5036c64dc39bce37e2,0x735ae639c98b8926f60da0da81cec368f6d5c9b08b65f,0x7516e9b9d0b3981715ade55b19347ba040cdf9a1a348d,0x765eec4dd5f3a3172cee175b87357266fd41ed8fdb263,0x7734edfdd96baa473c0e37dbce36116868c7ee7ddafd1,0x77a0eed5db2badd7438e47dbf1365f691ac98d7e8cdb2]
  cShift := 1834
  jShift := 13995
  cSum := hexNat 15 0xaf3d5e66bc8d783aee55d62b9d5713adcb5ab6b31560c
  jSum := hexNat 18 0xacedab311ac732afdeab552aa24a9962a1eda73a69755a44e2ab59
  center := fun i => (u23 i : ℚ)/10^31
  radius := 1/10^22
def quick23 : Quick 12 := comp23.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley23 : ∃ K : ShapeMatrix 22, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact check_bool_works (n := 22) (p := 23) rfl (by decide) comp23 (10^31) u23 383657214294858079340220539114160 (fun _ => rfl) rfl (by decide +kernel)

def u29 : Fin 15 → ℕ := getNat [1131224168928657228237882935987,11640647552813242132205863845602,12964599578476142651182199887048,14116635603161474570055961681080,15121726724289928867652064949764,15997933488683990180317028280117,16758882572491522593276575868911,17415078235845972942989575782322,17974719590006915800650107084977,18444240562565781270368680081760,18828678841182853909770365897174,19131933136787468064135649638742,19356944058760556519451865957020,19505820372242532675315050707968,19579924291882074230478285224343]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp29 : Compact 15 where
  cBits := 13
  jBits := 16
  cRaw := [0x21850c4865434a1bd0ec87f444a2591488b3462234d1a679e,0x21a10d286c43821d90fa88644822751568bb46623720b4000,0x21750be86343521cd0fc88c44e22bd18a8de47c33bcdc453a,0x215d0b285f433a1c9100891452a2f11b08f65dda1bcd42739,0x21550b085e433a1cd104895455a3191c8b0f46120d8da882d,0x21590b285f43421d510a89945823315328cc44a20a4e5c8a7,0x21690ba86343621e511289c459a90517e8a543da0c4f248e2,0x21810c6869438a1f511a89f4ffa2b113c88a4372110fe88f8,0x21a10d687043c220d1229ce44ca23d108877434a16909e8fa,0x21c90e8879440222935888c44121e50e086a433a1c113e8f1,0x21f9100883444a66110a87a438219d0c286043422151c68e4,0x222d11888f4c7a2190f286c43121690ac859435225d2328d6,0x226513498f44621f50de86242ba14109c85543622912868c9,0x22a132c898443a1dd0d285b4282125092852436a2b92bc8c0,0x269114e896442a1d50ca858426a11908c85143722cd2d88bb]
  jRaw := [0x8a20872f801f76296a505d685024431636bb2b77219e197013230edb0cb1,0x3df041e03fb0415642c54405451a460946d54780480c487a48cc4902491d,0x3fd03fb047384105427e43c644e145d446a4475147df484f48a248d948f5,0x4171415641054c084205435a4480457b4651470347954808485d489548b1,0x42dc42c5427e4205505642c043f544fc45db4695472c47a247fa48344851,0x441a440543c6435a42c05422433c44554540460346a2471e477a47b747d5,0x452d451a44e1448043f5433c576e4380447d454d45f6467a46db471b473a,0x461b460945d4457b44fc445543805a37438d4470452545b2461a465e4680,0x46e546d546a4465145db4540447d438d5c7c4365442c44c54536457f45a4,0x478f47804751470346954603454d447043655e39430543af442b447c44a3,0x481a480c47df4795472c46a245f64525442c43055f6a426b42f5434f437b,0x4888487a484f480847a2471e467a45b244c543af426b6009418f41f54227,0x48da48cc48a2485d47fa477a46db461a4536442b42f5418f600d406640a0,0x490f490248d94895483447b7471b465e457f447c434f41f540665f663ee0,0x492a491d48f548b1485147d5473a468045a444a3437b422740a03ee05dfd]
  cShift := 2174
  jShift := 17680
  cSum := hexNat 16 0x810a8105810280fb80ed80dd80cc80b7809c807c8059802c7ff77fbb7f73
  jSum := hexNat 19 0x10bcce176742e06859b10ad2214aa426ff8488f084c60eddc19e882b85045260644c2e78
  center := fun i => (u29 i : ℚ)/10^31
  radius := 1/10^22
def quick29 : Quick 15 := comp29.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley29 : ∃ K : ShapeMatrix 28, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact check_bool_works (n := 28) (p := 29) rfl (by decide) comp29 (10^31) u29 483675529218380912815698549773656 (fun _ => rfl) rfl (by decide +kernel)

def u31 : Fin 16 → ℕ := getNat [1057822475834873235228603354995,11536282336829452034906274176749,12794398412891754994036801135134,13898404315030288334451122258951,14869874453376509937135433754451,15724648522270737790018124492890,16474828704936681767914169699633,17129856116385333791107398337334,17697192607333505501149629527306,18182777860128930199310779161775,18591346228281843638196610995378,18926651220964162034295420837032,19191626581265477924963611029091,19388502141903903116151567388406,19518886149998635759099908931080,19583821634187980100275249142566]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp31 : Compact 16 where
  cBits := 13
  jBits := 16
  cRaw := [0x46e23751be8e247323b11e48fa481a43923492749aa50127c823,0x470a38d1ca8e847623c91f0900485245124092e49e2522292000,0x46ba3651b88e247423c51f890848ba4a12769504b33668e8a582,0x468a3511b08de473a3c51fe90e490a4d929c96962a235cdfa799,0x467a3451ac8dd473a3cd20491449425012b6ba2498a274e5489b,0x467a3451ac8de47423d520a918496a51d6549424822244efc91d,0x46923511b28e1475a3e121091b498ab4527291d476a268fbe95c,0x46b23611ba8e5477a3ed21691d546a4a523490447122b507e974,0x46e237d1c68ea479a3fd21ca5948c24392048f246fa311134976,0x47223991d48f147ca411466909480a3e11de8e746fa3711d896c,0x47723bd1e68f848028652008f7477a39d1c28de47123cd26895c,0x47c23e51f890150523f11e48e847023651ac8d9472a4212e094b,0x482241520ea0347f23c91ce8dd46a233d19c8d5474a46534293a,0x488244540890547ba3a91be8d446623211908d2476249938a92d,0x48ea82d21e901479a3951b28cf463a30d18a8d147724bd3ba923,0x50ba47521c8ff478238d1ac8cc46223011868d0477a4d13d491e]
  jRaw := [0x93b690f68a4180b0752c687a5b3e4e03413c354d2a86212b197013810f7b0d74,0x430f46c0449e46184763488749864a654b264bcb4c564cc84d224d654d924da8,0x44b8449e4bb645d34727485149554a384afc4ba44c314ca44d004d434d704d87,0x462e461845d3503946c147f6490349ed4ab64b624bf24c684cc54d0b4d384d4f,0x47774763472746c1544f4773488e49814a524b044b994c134c734cbb4cea4d01,0x48984887485147f6477357f747f148f349cf4a8a4b254ba44c084c524c834c9b,0x4996498649554903488e47f15b314840492b49f04a954b1a4b834bd14c044c1e,0x4a744a654a3849ed498148f348405dfd4861493649e54a744ae34b354b6b4b86,0x4b344b264afc4ab64a5249cf492b486160584856491449ae4a264a7d4ab74ad4,0x4bd84bcb4ba44b624b044a8a49f0493648566242481e48c6494849a849e64a05,0x4c634c564c314bf24b994b254a9549e54914481e63b647b9484848b148f54917,0x4cd44cc84ca44c684c134ba44b1a4a7449ae48c647b964b24721479647e24808,0x4d2e4d224d004cc54c734c084b834ae34a26494848484721652f465246a846d3,0x4d714d654d434d0b4cbb4c524bd14b354a7d49a848b147964652652545434573,0x4d9d4d924d704d384cea4c834c044b6b4ab749e648f547e246a84543648843e3,0x4db34da84d874d4f4d014c9b4c1e4b864ad44a054917480846d3457343e36344]
  cShift := 2293
  jShift := 18907
  cSum := hexNat 16 0x90f890f590f090ea90de90d290c090ae90989080905e903b900f8fdc8fa08f60
  jSum := hexNat 19 0x981ad301f65fe84bec997adb2eeea5cda4b757969512c69257274aaae94d8528a4e4f154c29e
  center := fun i => (u31 i : ℚ)/10^31
  radius := 1/10^22
def quick31 : Quick 16 := comp31.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley31 : ∃ K : ShapeMatrix 30, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact check_bool_works (n := 30) (p := 31) rfl (by decide) comp31 (10^31) u31 517018194571570393846024201735552 (fun _ => rfl) rfl (by decide +kernel)

def u37 : Fin 19 → ℕ := getNat [885568216179372339291779533939,11290402349621182378260721265546,12383639610369660553042184702014,13362261854676474240951835132901,14240713438953301908103877702673,15029999304846617833749791461370,15738791125529845039140185698210,16374048886345395044822346390314,16941430983688968742289191986678,17445579312278753377149612763342,17890323658449978865172489753221,18278831521938637836260558795861,18613719762670170100969445896794,18897138771075069087438159328100,19130836338509388954956126778266,19316206140241793349641649346731,19454324238456234136232630782117,19545975979715357606569313621596,19591674927512008191501126438404]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp37 : Compact 19 where
  cBits := 13
  jBits := 16
  cRaw := [0x294d4a8a5552b29614b6a5e53129994d6a7153c29fd50ca8e54b2a6d5289b5,0x295d4b0a5952da9754bea6253329ad4e0a7653e2a0d516a9354daa86866000,0x293d4a0a5252a29614b8a6253429bd4f0a815462a5d548ab255fbec911265a,0x2929496a4d528a9554b6a6253529cd4fca8a54c2a9d56eac9717288905c8c1,0x291d490a4b52729514b4a62535a9d9506a91550aac958cd6454427950909ee,0x291548ea49527294d4b4a63536a9e550ea965542aed9c6aa752f275911ca8b,0x291948ea4a52729514b8a65537a9f1514a9a5563215554a8652527791c6ada,0x291d492a4b52829594baa67538a9f9518a9d61eaa8d51ea7152127c5278afc,0x2929496a4e529a9614c0a69539aa0151cc0454baa2d4f6a64520a825328b03,0x293949ea5252b29714c6a6c53b2a097aca8a54129e54d8a5c522a8913ccafa,0x294d4a8a5752da9814cca6f53c2ecd4fca78538a9a94c2a5752628fd464ae8,0x29654b4a5c53029914d4a725cc29d54dea6953229794b2a54529a9614ecad0,0x297d4c0a62532a9a94deb84537a9a54c6a5d52c29514a4a5352da9c1564ab8,0x29994cea6953629bd6eea6c532a97d4b0a53527a93149aa535312a155cca9f,0x29b94dea70539adc14daa6552ea9594a0a4b523a91d494a54534aa5d622a8a,0x29dd4eea785b729c54d0a5f52ba941492a44520a90948ea54537aa95666a77,0x2a01500b7053ba9b54c8a5b529292d488a3f51ea8fd48aa55539aac169aa68,0x2a256eca7f53aa9ad4c2a58527a91d482a3c51da8f5488a5553b2add6bca5e,0x2df9512a7e53a29a94c0a56527291947ea3b51ca8ed488a5553baaed6cca59]
  jRaw := [0xb070ae24a8539fcd954789587c856f4161ed54df48633cb63210289f208819ec14e1117b0fc5,0x5242555e5367547e5579565a572457d9587a5909598859f65a565aa65ae95b1d5b445b5e5b6b,0x53775367596d545355535637570457bc585f58f0597059df5a405a915ad45b095b315b4b5b58,0x548d547e54535d35551255fd56cf578b583258c5594859b95a1b5a6d5ab15ae75b105b2a5b37,0x558655795553551260b755aa5684574557f15889590f598359e75a3b5a815ab85ae15afc5b0a,0x5665565a563755fd55aa63f3562056ea579d583a58c5593d59a459fa5a425a7a5aa45ac05ace,0x572e5724570456cf5684562066e85677573357d8586858e5595059aa59f45a2e5a5a5a775a85,0x57e257d957bc578b574556ea5677699556b3576157f9587c58ec594a599759d35a015a1e5a2d,0x5883587a585f583257f1579d573356b36bfa56d3577557ff587558d859295969599859b759c7,0x5912590958f058c55889583a57d8576156d36e1556da576e57ec585558aa58ee591f59405951,0x5990598859705948590f58c5586857f9577556da6fe656c6574e57be58195861589658b958ca,0x59fe59f659df59b95983593d58e5587c57ff576e56c6716b56985712577557c257fb58205833,0x5a5d5a565a405a1b59e759a4595058ec587557ec574e569872a3564f56bb570e574c57745788,0x5aad5aa65a915a6d5a3b59fa59aa594a58d8585557be5712564f738a55e95645568856b456ca,0x5aef5ae95ad45ab15a815a4259f45997592958aa5819577556bb55e9741e556255ad55dd55f5,0x5b245b1d5b095ae75ab85a7a5a2e59d3596958ee586157c2570e56455562745c54b854ee5509,0x5b4b5b445b315b105ae15aa45a5a5a015998591f589657fb574c568855ad54b8743f53e45402,0x5b655b5e5b4b5b2a5afc5ac05a775a1e59b7594058b95820577456b455dd54ee53e473be52dc,0x5b725b6b5b585b375b0a5ace5a855a2d59c7595158ca5833578856ca55f55509540252dc72ce]
  cShift := 2661
  jShift := 22584
  cSum := hexNat 16 0xc725c724c721c71cc717c70ac701c6f4c6e7c6d4c6bec6a8c68fc670c64dc628c5f8c5c4c58c
  jSum := hexNat 19 0x1abc1f57656ae56d5b3dab2bf55c26aa1fd50f5a9a7f5242ea238d3f65a73cb4cffe96dcd270ba40234632eb842
  center := fun i => (u37 i : ℚ)/10^31
  radius := 1/10^22
def quick37 : Quick 19 := comp37.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley37 : ∃ K : ShapeMatrix 36, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact check_bool_works (n := 36) (p := 37) rfl (by decide) comp37 (10^31) u37 617051796409757674492502495688276 (fun _ => rfl) rfl (by decide +kernel)

def u41 : Fin 21 → ℕ := getNat [798897326607345289513031327610,11166138509519665219657067882056,12170828500070258003637684957288,13079347497736561976182391370357,13903048042854851836212199288161,14650752281261574773223779192839,15329527517519854580839836347458,15945131076295571176973708089860,16502310415474322780369404269603,17005015941357945150123529759981,17456556348851287037872030698246,17859714426520388266425736358180,18216834819157271176070119463557,18529891393410377035027235574495,18800539432945347301897939232043,19030156311939355633747829527460,19219873236116392300852278771039,19370599910050482034419541473612,19483043473036535344150546446979,19557722670985541092343539058676,19594977951454740255214191654270]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp41 : Compact 21 where
  cBits := 13
  jBits := 16
  cRaw := [0xb545aa2d556acb575acad6d6bab605b1ad9d6d6b705baade9700b865c5ae3970cac3,0xb575abad616b2b5a5ae2d796c2b645b3adad6deb745bcadf9708b8a5c82e4ec66000,0xb505a8ad496a6b565acad716c0b655b5adc56f0b805c4ae49738ba65d7c4952e26ec,0xb4b5a62d356a0b535ab2d6d6c2b675b72ddd700b8a5caae8575cbbc7baac31218989,0xb485a4ad2969ab515aaad6d6c2b695b8aded70cb925cfaeb577ae995bb2b35238ad4,0xb465a3ad25698b505aaad6d6c4b6a5ba2df9714b985d32ed9c1cb9a5a62aed2b0b84,0xb455a32d25698b505aaad716c6b6c5bb2e0571cb9c5d636ad748b7b59cab0534cbe0,0xb465a3ad25698b515ab2d756cab6e5bc2e11722b9f6b02e85714b68598ab4d3f2c0c,0xb485a4ad2d69cb525ac2d796ccb6f5bd2e19726d255ccae2d6f0b5c5992ba949ac19,0xb4a5a5ad356a0b555ad2d816d0b715bdae1d9eab8e5c32ded6d6b5659bac1553ac13,0xb4d5a72d416a6b575aead8d6d4b735beb339706b7e5bb2db56c4b5359f2c815d2c01,0xb515a92d516aeb5b5b02d996dab75657ade96eab705b52d8d6b6b525a3aced65cbe9,0xb565abad616b6b5f5b1ada56dec975b92db96d2b645afad696acb525a8ad556dabce,0xb5b5ae2d756c0b635b3adb1908b6d5b42d8d6bcb5a5ab2d4d6a4b535ad2db174abb2,0xb615b0ad8d6cab685b5b1dd6d4b645afad696aab525a7ad3969eb555b1ae057acb96,0xb675b42da56d4b6d6372da56c6b5d5ac2d4969cb4b5a4ad2969cb575b5ae51800b7d,0xb6e5b72dbd6e0c6a5b5ad916bcb575a8ad31690b455a22d19698b595b92e8d844b67,0xb755baadd98d2b6f5b42d816b2b535a6ad1d686b415a0ad11698b5b5bc2ec187cb55,0xb7c5be31ad6eab6d5b2ad756acb4f5a4ad11680b3e59f2d09696b5d5be2ee58a6b47,0xb846382df16e6b6b5b1ad6d6a8b4d5a3ad0567cb3c59e2d05696b5d5bfaf018c2b3d,0xc775c22ded6e6b6a5b12d696a6b4c5a2ad01678b3b59e2d01696b5e5c0af0d8d0b38]
  jRaw := [0xc396c183bc2cb43faa559ef092858577781f6acc5dc1513a456c3a8330a627f720921a8d15f912e51159,0x5c4a5f1a5d3f5e295efc5fbc606b610961976218628c62f4634f639f63e5642064506477649464a764b0,0x5d4b5d3f62b75e085edf5fa2605260f261826205627a62e2633e638f63d56410644164686485649864a2,0x5e335e295e08661d5ead5f75602960cc615f61e4625a62c46322637463bb63f764286450646d6480648a,0x5f065efc5edf5ead694e5f355fef6096612d61b5622e629a62fa634d639563d26405642d644b645f6468,0x5fc55fbc5fa25f755f356c495fa2605060ec617861f5626462c6631b636563a463d76400641f6433643d,0x6073606b605260295fef5fa26f0c5ff8609b612c61ae6220628662de632a636a639f63c963e863fd6407,0x6110610960f260cc609660505ff87198603760d0615861cf6238629462e36325635c638763a763bd63c7,0x619e61976182615f612d60ec609b603773ec606360f2616f61dd623d628f62d4630d633a635c6372637d,0x621f6218620561e461b56178612c60d060637607607b6100617461d9622f627762b362e26304631c6327,0x6292628c627a625a622e61f561ae615860f2607b77e9608060fb616661c1620d624c627d62a262ba62c6,0x62f962f462e262c4629a6264622061cf616f61006080798f607160e36144619561d8620c6232624c6259,0x6355634f633e632262fa62c66286623861dd617460fb60717afa605060b8610f6155618d61b661d161df,0x63a5639f638f6374634d631b62de6294623d61d9616660e360507c27601a607860c46100612c61496157,0x63ea63e563d563bb63956365632a62e3628f622f61c1614460b8601a7d165fcf60226063609260b260c1,0x64256420641063f763d263a4636a632562d46277620d6195610f60785fcf7dc55f6e5fb55fe9600b601c,0x6455645064416428640563d7639f635c630d62b3624c61d8615560c460225f6e7e325ef45f2e5f535f66,0x647c647764686450642d640063c96387633a62e2627d620c618d610060635fb55ef47e595e5e5e885e9d,0x649864946485646d644b641f63e863a7635c630462a2623261b6612c60925fe95f2e5e5e7e365da85dbf,0x64ac64a764986480645f643363fd63bd6372631c62ba624c61d1614960b2600b5f535e885da87dc55ccb,0x64b564b064a2648a6468643d640763c7637d632762c6625961df615760c1601c5f665e9d5dbf5ccb7cfc]
  cShift := 2914
  jShift := 25035
  cSum := hexNat 16 0xf0b3f0b1f0aef0abf0a0f09df093f089f080f072f05ef04df039f021f007efe9efccefa5ef78ef48ef17
  jSum := hexNat 20 0x8286382835827d1827428267f8258c8246a823198219881fe681e0b81bfd819c08175d814cf8121580f3280c308090b805cc8368d
  center := fun i => (u41 i : ℚ)/10^31
  radius := 1/10^22
def quick41 : Quick 21 := comp41.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley41 : ∃ K : ShapeMatrix 40, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact check_bool_works (n := 40) (p := 41) rfl (by decide) comp41 (10^31) u41 683744019513116645950481178832320 (fun _ => rfl) rfl (by decide +kernel)

def u43 : Fin 22 → ℕ := getNat [761636712296447962912538538815,11112597050970045015206697412434,12078052622171007463057716733114,12954930152832930263674044370122,13753363026837948616241812396833,14481295408134206491678947004879,15145138164785087478306078618237,15750148349358994751208156425236,16300687771778385274203624702541,16800408012455566960639852283450,17252386562983811772878997691354,17659229077686906020763473554467,18023147423294956390669884189681,18346020027580254621673712438604,18629439007679734762448094544252,18874747231764050631626984366452,19083067571064056774382015789942,19255325978454227194475746500967,19392269590053819569062048092711,19494480727646905199546602807752,19562387443071453231124934324279,19596271064925594926798341394674]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp43 : Compact 22 where
  cBits := 13
  jBits := 16
  cRaw := [0x17a8bd45eaaf597aebd85ed2f717bcbe15f22f9d7d6bef5fa2fe17fac02603b025800b49,0x17aebd75ec2f657b4bdb5eeaf7d7c2be45f3afad7dcbf35fbaff1802c06605b03ae6a000,0x17a0bd15e92f4d7aabd85edaf797c4be75f62fc97f0bff603b03d830c21614c7853d0734,0x1798bcc5e72f417a4bd55ecaf797c6be95f82fe1800c0a60a307d854c3680d2e092fa9ec,0x1792bc95e5af357a0bd45ec2f797c8beb5f9aff580ec1260f30ad870f345f72d09312b46,0x178ebc75e4af3179ebd35ec2f797cabed5fb3001818c18612b0d1d48c145e22cc1382c00,0x178cbc75e4af2d79ebd35ecaf7d7cebef5fcb011820c1d615b8fd840bf65d8acd1416c63,0x178cbc75e4af3179ebd45ed2f817d0bf15fdb019824c206f93081810be35d4ad154b8c94,0x178ebc85e52f357a2bd55edaf897d4bf35feb02182adb560cb02d7ecbd85d52d7155aca4,0x1792bca5e62f3d7a4bd75eeaf8d7d6bf45ff3025b08c10603afed7d4bd25d7add95f8ca0,0x1798bcd5e72f457aabd95efaf957dabf65ffb57180cc005fc2fb97c2bd05dbae4968ec90,0x179ebd05e92f517b0bdc5f0af9d7debf769daff17f0bf25f62f917b6bcf5e0aeb5718c78,0x17a6bd45eaaf617b6bdf5f22fa97e2d215faafc17d8be75f12f717acbd05e5af1d798c5c,0x17aebd85ecaf717bebe25f3afb1a1abee5f52f997c2bdd5ecaf597a6bd25eaaf7d80ac3f,0x17b8bdd5ef2f817c6be65f533f57d4be65f0af757b2bd55e92f457a2bd55ef2fd5870c22,0x17c4be25f1af957cebea6792fa17c6bde5ecaf557a2bce5e6af357a0bd85f3b0258c8c06,0x17cebe85f4afa97d8ceb5f4af8d7babd85e9af3d796bc95e42f2979ebda5f7b069914bed,0x17dabee5f7afc19d0beb5f22f797b0bd35e6af2578cbc45e22f1d79ebdd5fb30a5954bd8,0x17e8bf45fab39d7debe85f0af697a8bce5e4af15784bc15e12f1979cbdf5fe30d1986bc6,0x17f6bfb6752fd17dabe55ef2f617a2bcb5e32f0977ebbe5dfaf1179cbe060030f59acbb8,0x1804cee5fd2fcd7d6be45eeaf5979ebc95e22f0177abbc5df2f1179cbe1601b10d9c4baf,0x19e8c025fd2fc97d6be35ee2f5579cbc85e1aefd778bbc5deaf0d79cbe2602b1199d2baa]
  jRaw := [0xcd26cb2dc60bbe64b4c3a9a39d6f9086833d75de68a85bd84f9e4429399d301e27c720b01aed168e139d1223,0x614763f6622762fe63c26474651765ab663166ab671a677d67d66825686a68a668d969036925693e694e6956,0x62326227676262e163a8645d65016597661f669a6709676e67c76817685c689968cc68f6691869316942694a,0x630862fe62e16a9e637c643564dd657565ff667c66ee675367ae67fe6845688268b668e16903691c692d6935,0x63cb63c263a8637c6daa63fc64a9654565d3665366c6672e678a67dc68246862689768c268e568ff69106918,0x647c6474645d643563fc7087646565076599661d669366fe675c67b067f96839686f689b68be68d868ea68f3,0x651e6517650164dd64a96465733364b8655165d9665466c26723677a67c56806683d686a688f68a968bb68c4,0x65b165ab659765756545650764b875ad64f965886608667a66df6738678667c968026831685668716884688d,0x66376631661f65ff65d36599655164f977f6652765ae6625668e66eb673c678267bd67ed681368306843684c,0x66b166ab669a667c6653661d65d9658865277a0c654465c26631669366e76730676d679f67c767e567f96803,0x671f671a670966ee66c666936654660865ae65447bee655165c6662d668666d2671367476771679067a567af,0x6783677d676e6753672e66fe66c2667a662565c265517d9d654d65ba6618666966ad66e46710673167466751,0x67db67d667c767ae678a675c672366df668e663165c6654d7f166538659d65f3663b667566a466c666dd66e8,0x682a6825681767fe67dc67b0677a673866eb6693662d65ba653880596512656e65bb65fa662c665066686674,0x686f686a685c6845682467f967c56786673c66e766866618659d6512816564db652e657265a765ce65e765f4,0x68ab68a66899688268626839680667c96782673066d2666965f3656e64db8239649164da6514653e655a6567,0x68de68d968cc68b66897686f683d680267bd676d671366ad663b65bb652e649182d26433647264a064be64cd,0x6908690368f668e168c2689b686a683167ed679f674766e4667565fa657264da6433833063bf63f264136423,0x692969256918690368e568be688f6856681367c76771671066a4662c65a76514647263bf834e633263576369,0x6942693e6931691c68ff68d868a96871683067e56790673166c6665065ce653e64a063f26332832b6289629d,0x6952694e6942692d691068ea68bb6884684367f967a5674666dd666865e7655a64be64136357628982c061bd,0x695b6956694a6935691868f368c4688d684c680367af675166e8667465f4656764cd64236369629d61bd8208]
  cShift := 3041
  jShift := 26259
  cSum := hexNat 17 0x20dff06fc837cc1bde0de506eb8370c1b660d9b06c4835a41a960d21067e83334193a0c5b061082f5416fe0b210560
  jSum := hexNat 20 0x8f34d8f3238f2cb8f2488f1968f0bf8efb68ee828ed258eb9d8e9ef8e8108e60b8e3df8e18d8df128dc738d9b08d6cf8d3d38d0bb903ec
  center := fun i => (u43 i : ℚ)/10^31
  radius := 1/10^22
def quick43 : Quick 22 := comp43.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley43 : ∃ K : ShapeMatrix 42, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 43) := ⟨by decide⟩
  exact check_bool_works (n := 42) (p := 43) rfl (by decide) comp43 (10^31) u43 717090784531059886819335531283962 (fun _ => rfl) rfl (by decide +kernel)

def u47 : Fin 24 → ℕ := getNat [696665426512305222940307653042,11019059414367052222159507057964,11914405157480737178024571993597,12733886644068943571616796254419,13485675798127245097788783120184,14176280705274595452341575819483,14811023204811972813751599216952,15394319170736396931387333643758,15929872963087952612263448722482,16420818862446501811172784178204,16869826686979815133720396096683,17279182194626911118392769255990,17650849240965992229548786043520,17986518445495302944991878529034,18287645691387234931990039788305,18555482832610888473979352751864,18791102331729997875581662247151,18995417096720771817769892792366,19169196460614327251820719853338,19313079011885071952341691389107,19427582808838728136794974631620,19513113379356226981107945295839,19569969805545382311957474799167,19598349112220733393945087418551]
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
def comp47 : Compact 24 where
  cBits := 13
  jBits := 16
  cRaw := [0x66bb35d9b0cd866cb3699b6cdd66f33819c4ce5673b3a99dacf067a33e19f8cff681340d9f4c57,0x66d33699b4cdb66e33759bccdf670b38d9cace767533b59e0cf367bb3ed9fed03683342327c000,0x66a33519aacd666bb3659b6cde67033919ceceb67833d59f4d006833435a28d1b690cd795b67c5,0x66833419a2cd266a335d9b2cdd67033959d4cef67ab3f1a06d0b689b471a4ad2e8b4b1d54d0ab2,0x666b33599ccd066933559b0cdc670b3999d8cf267cb405a14d1368eb4a1a6706d671b0c94d6c2a,0x665b32d998cce668b3519b0cdc670b39d9dacf567eb419a1ed1a692b4c5fa6d0c65c3075536cf9,0x664b329996ccd668334d9aecdc67133a19decf76803425a28d1f695bd9da36cee652307d5bcd6a,0x664b329996ccd66833519b0cdd671b3a59e2cf96813431a2ed2378bb479a08cdc64eb0b9654da5,0x6653329998cce668b3519b2cde67233a99e4cfa6823439a32ed868db42d9e8cd264f31116eedbd,0x665b32d99accf66933559b4cdf672b3b19e6cfc682b441d48d1468533f19d0ccd651b175784dbe,0x666333599ecd1669b35d9b6ce067333b59eacfd68339e9a18d0567e33c59c2ccb655b1e1816db1,0x667b33d9a2cd366b33659bace267433b99eccfe72bb40d9fecf9678b3a19b6ccb65ab24d89ed9b,0x668b3499a6cd566c336d9bece467533c19eee3a67e33e19e6cee67433859b0cce66032b991ed7f,0x66ab3559accd866db3799c4ce6675b3c5c46cf5678b3b99d4ce5670336d9accd1665b31d992d60,0x66c33659b4cdc66f33859c8ce9676b8419e0cec67433959c2cde66d335d9aacd466b337d9fed41,0x66e33759bccdf670b3919ceceb700b3b19d0ce4670b3759b4cd766ab3519aacd8670b3d1a5cd22,0x670b3859c4ce3672b3a19d4df567533959c2cdd66d33599a8cd2668b3499aacdc6753421ab2d05,0x672b3999cece8674b3adbdcce967233819b8cd866a334599cccd666b3419aace0679b465afccea,0x67533ad9d6cec67737a59d4ce5670336d9aecd3667b331994cc9665b3399acce367db4a1b3acd1,0x67833c19e0cf16f3b3b59cece266e335d9a6ccf665b32198ecc666433359acce6680b4d5b70cbd,0x67ab3d59ecde767833a99cacdf66cb35199eccb6643315988cc4663b3319aece868334fdb98cac,0x67db3edbd2cf5677b3a59c6cdd66bb34999acc9662b30d984cc2662b3319aecea685351dbb8c9f,0x680b7b59f6cf467733a19c2cdb66b3341998cc76623305980cc1662b32d9aeceb686b531bcec96,0x6f934059f4cf4676b39d9c2cdb66ab341996cc7661b305980cc1662332d9b0cec6873539bd8c92]
  jRaw := [0xe048de7ad9b9d290c978bedcb31ba68999718c177eb7718764b5586d4cd4420b38302f5b27a221181bcb17c7151513bb,0x6b376dac6bf66cae6d566df06e7e6f016f796fe6704b70a670f97144718871c371f87226724c726d7286729972a672ac,0x6bfe6bf670c36c976d416dde6e6d6ef16f6a6fd8703d709a70ed7139717c71b971ed721b72427263727c7290729c72a3,0x6cb56cae6c9773b46d1f6dbe6e506ed66f516fc17027708470d97125716a71a771dc720a72327252726c7280728c7293,0x6d5d6d566d416d1f76816d916e276eb06f2d6f9f7008706770bd710a714f718d71c371f2721a723b725572697276727d,0x6df76df06dde6dbe6d9179266df16e7e6eff6f746fdf7040709870e7712d716c71a371d371fc721d7238724c72597260,0x6e846e7e6e6d6e506e276df17ba56e3f6ec56f3e6fac7010706a70bb71037144717c71ad71d671f9721472287236723c,0x6f066f016ef16ed66eb06e7e6e3f7dfd6e7f6efd6f6f6fd67033708770d17113714d717f71aa71cd71e971fe720b7212,0x6f7e6f796f6a6f516f2d6eff6ec56e7f802c6eb06f276f926ff3704a709770db7117714a7176719a71b771cc71da71e1,0x6feb6fe66fd86fc16f9f6f746f3e6efd6eb082336ed36f446fa970037053709a70d8710d713a715f717d719371a271a9,0x704f704b703d702770086fdf6fac6f6f6f276ed384106eea6f546fb270067050709070c870f7711d713c71537162716a,0x70aa70a6709a70847067704070106fd66f926f446eea85c36ef36f576faf6ffd7040707a70ab70d370f3710b711b7123,0x70fd70f970ed70d970bd7098706a70336ff36fa96f546ef3874c6ef06f4d6f9f6fe670237057708170a270bb70cc70d4,0x7148714471397125710a70e770bb7087704a70036fb26f576ef088a96ee06f376f826fc36ff97026704970637074707d,0x718b7188717c716a714f712d710370d17097705370066faf6f4d6ee089db6ec36f146f586f926fc16fe670027014701d,0x71c771c371b971a7718d716c7144711370db709a70506ffd6f9f6f376ec38ae06e996ee36f206f526f7a6f976fab6fb4,0x71fb71f871ed71dc71c371a3717c714d711770d8709070406fe66f826f146e998bb66e616ea36ed96f046f236f386f42,0x72297226721b720a71f271d371ad717f714a710d70c8707a70236fc36f586ee36e618c5f6e1a6e546e826ea46eba6ec5,0x7250724c72427232721a71fc71d671aa7176713a70f770ab70576ff96f926f206ea36e1a8cd76dc36df56e196e316e3d,0x7270726d72637252723b721d71f971cd719a715f711d70d3708170266fc16f526ed96e546dc38d1d6d5a6d826d9d6daa,0x72897286727c726c72557238721471e971b7717d713c70f370a270496fe66f7a6f046e826df56d5a8d306cdd6cfb6d09,0x729c7299729072807269724c722871fe71cc71937153710b70bb706370026f976f236ea46e196d826cdd8d0c6c4a6c5a,0x72a972a6729c728c727672597236720b71da71a27162711b70cc707470146fab6f386eba6e316d9d6cfb6c4a8cae6b9b,0x72af72ac72a37293727d7260723c721271e171a9716a712370d4707d701d6fb46f426ec56e3d6daa6d096c5a6b9b8c10]
  cShift := 3298
  jShift := 28708
  cSum := hexNat 17 0x9b6d4db5a6dab36d09b67cdb226d8736ba9b584da9e6d31368c9b3ecd9b26cb536499b18cd84e6bfb35de9addcd64a6ad33539
  jSum := hexNat 20 0xaa5f1aa5cdaa583aa515aa483aa3cdaa2f2aa1f3aa0d3a9f8ba9e24a9c97a9ae8a9917a9724a9515a92dea908ca8e1fa8b95a88f2a8637a836cabb71
  center := fun i => (u47 i : ℚ)/10^31
  radius := 1/10^22
def quick47 : Quick 24 := comp47.quick
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem morley47 : ∃ K : ShapeMatrix 46, HasRegularMorley K ∧ NoReflection K := by
  letI : Fact (Nat.Prime 47) := ⟨by decide⟩
  exact check_bool_works (n := 46) (p := 47) rfl (by decide) comp47 (10^31) u47 783785314038757564488898141799156 (fun _ => rfl) rfl (by decide +kernel)

end MorleyPrime

open MorleyCert OMA.S_arxiv_2610_01216

namespace MorleyPrime

private theorem small_prime_cases (p : ℕ) (hlo : 7 ≤ p) (hhi : p ≤ 52) (hp : p.Prime) :
    p = 7 ∨
    p = 11 ∨
    p = 13 ∨
    p = 17 ∨
    p = 19 ∨
    p = 23 ∨
    p = 29 ∨
    p = 31 ∨
    p = 37 ∨
    p = 41 ∨
    p = 43 ∨
    p = 47 := by
  have test : ∀ i : Fin 53, 7 ≤ i.val → i.val.Prime →
    i.val = 7 ∨
    i.val = 11 ∨
    i.val = 13 ∨
    i.val = 17 ∨
    i.val = 19 ∨
    i.val = 23 ∨
    i.val = 29 ∨
    i.val = 31 ∨
    i.val = 37 ∨
    i.val = 41 ∨
    i.val = 43 ∨
    i.val = 47 := by decide +kernel
  exact test ⟨p,by omega⟩ hlo hp

private theorem small_prime_morley (n : ℕ) (hn : 6 ≤ n) (hb : n+1 ≤ 52) (hp : (n+1).Prime) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  have hc := small_prime_cases (n+1) (by omega) hb hp
  rcases hc with h7 | h11 | h13 | h17 | h19 | h23 | h29 | h31 | h37 | h41 | h43 | h47
  · have hdim : n = 6 := by omega
    subst n
    exact morley7
  · have hdim : n = 10 := by omega
    subst n
    exact morley11
  · have hdim : n = 12 := by omega
    subst n
    exact morley13
  · have hdim : n = 16 := by omega
    subst n
    exact morley17
  · have hdim : n = 18 := by omega
    subst n
    exact morley19
  · have hdim : n = 22 := by omega
    subst n
    exact morley23
  · have hdim : n = 28 := by omega
    subst n
    exact morley29
  · have hdim : n = 30 := by omega
    subst n
    exact morley31
  · have hdim : n = 36 := by omega
    subst n
    exact morley37
  · have hdim : n = 40 := by omega
    subst n
    exact morley41
  · have hdim : n = 42 := by omega
    subst n
    exact morley43
  · have hdim : n = 46 := by omega
    subst n
    exact morley47

end MorleyPrime

theorem OMA.solution : OMA.R_arxiv_2610_01216_R1.H1 := by
  intro n hn hp
  by_cases hs : 52 ≤ n
  · exact NeonMorley.large_primes hs hp
  · exact MorleyPrime.small_prime_morley n hn (by omega) hp
