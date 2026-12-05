import OMAStatements.S_mo_196390
import Mathlib

namespace OMA.P_mo_196390

open OMA.S_mo_196390 Complex Matrix

noncomputable def cz (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.map (Int.cast : ℤ → ℂ)

lemma act_eq (γ : Sp4Z) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    act γ Z = (cz γ.A * Z + cz γ.B) * (cz γ.C * Z + cz γ.D)⁻¹ := rfl

lemma jfac_eq (γ : Sp4Z) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    jfac γ Z = (cz γ.C * Z + cz γ.D).det := rfl

lemma cz_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) : cz (M * N) = cz M * cz N := by
  ext i j; simp [cz, Matrix.mul_apply, Fin.sum_univ_two]

lemma cz_sub (M N : Matrix (Fin 2) (Fin 2) ℤ) : cz (M - N) = cz M - cz N := by
  ext i j; simp [cz]

lemma cz_add (M N : Matrix (Fin 2) (Fin 2) ℤ) : cz (M + N) = cz M + cz N := by
  ext i j; simp [cz]

lemma cz_smul (n : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) : cz (n • M) = (n : ℂ) • cz M := by
  ext i j; simp only [cz, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

lemma cz_one : cz 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cz]

lemma cz_transpose (M : Matrix (Fin 2) (Fin 2) ℤ) : cz Mᵀ = (cz M)ᵀ := by
  ext i j; simp [cz]

lemma cz_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℤ) : (cz M)ᴴ = (cz M)ᵀ := by
  ext i j; simp [cz, conjTranspose_apply]

lemma cz_inj {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : cz M = cz N) : M = N := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa [cz] using this

lemma rels (γ : Sp4Z) : γ.Aᵀ * γ.C = γ.Cᵀ * γ.A ∧ γ.Bᵀ * γ.D = γ.Dᵀ * γ.B ∧
    γ.Aᵀ * γ.D - γ.Cᵀ * γ.B = 1 := by
  have h := γ.sympl
  simp only [Jmat, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one,
    Matrix.mul_neg, zero_add, add_zero, Matrix.neg_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := Matrix.fromBlocks_inj.mp h
  refine ⟨?_, ?_, ?_⟩
  · exact (neg_add_eq_zero.mp h1).symm
  · exact (neg_add_eq_zero.mp h4).symm
  · rw [← h2]; abel

lemma sympl_of (A B C D : Matrix (Fin 2) (Fin 2) ℤ) (h1 : Aᵀ * C = Cᵀ * A)
    (h2 : Bᵀ * D = Dᵀ * B) (h3 : Aᵀ * D - Cᵀ * B = 1) :
    (fromBlocks A B C D)ᵀ * Jmat * fromBlocks A B C D = Jmat := by
  have h4 : Dᵀ * A - Bᵀ * C = 1 := by
    have := congrArg Matrix.transpose h3
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using this
  simp only [Jmat, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one,
    Matrix.mul_neg, zero_add, add_zero, Matrix.neg_mul]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; abel
  · rw [← h3]; abel
  · rw [← h4]; abel
  · rw [h2]; abel

lemma relsC (γ : Sp4Z) :
    (cz γ.A)ᵀ * cz γ.C = (cz γ.C)ᵀ * cz γ.A ∧ (cz γ.B)ᵀ * cz γ.D = (cz γ.D)ᵀ * cz γ.B ∧
    (cz γ.A)ᵀ * cz γ.D - (cz γ.C)ᵀ * cz γ.B = 1 ∧
    (cz γ.D)ᵀ * cz γ.A - (cz γ.B)ᵀ * cz γ.C = 1 := by
  obtain ⟨h1, h2, h3⟩ := rels γ
  have h4 : γ.Dᵀ * γ.A - γ.Bᵀ * γ.C = 1 := by
    have := congrArg Matrix.transpose h3
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [cz_mul, cz_transpose] using congrArg cz h1
  · simpa [cz_mul, cz_transpose] using congrArg cz h2
  · simpa [cz_mul, cz_transpose, cz_sub, cz_one] using congrArg cz h3
  · simpa [cz_mul, cz_transpose, cz_sub, cz_one] using congrArg cz h4

lemma quad_im (W : Matrix (Fin 2) (Fin 2) ℂ) (hs : W 0 1 = W 1 0) (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ ((W - Wᴴ) *ᵥ v)).im = 2 * ((W 0 0).im * ((v 0).re ^ 2 + (v 0).im ^ 2) +
      2 * (W 0 1).im * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      (W 1 1).im * ((v 1).re ^ 2 + (v 1).im ^ 2)) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply, conjTranspose_apply,
    Pi.star_apply]
  rw [hs]
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.mul_re]
  ring

lemma posq (y0 y1 y2 a b c d : ℝ) (h0 : 0 < y0) (hd : 0 < y0 * y2 - y1 ^ 2)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    0 < 2 * (y0 * (a ^ 2 + b ^ 2) + 2 * y1 * (a * c + b * d) + y2 * (c ^ 2 + d ^ 2)) := by
  by_cases hcd : c = 0 ∧ d = 0
  · obtain ⟨rfl, rfl⟩ := hcd
    have hab : a ≠ 0 ∨ b ≠ 0 := by simpa using hne
    have : 0 < a ^ 2 + b ^ 2 := by
      rcases hab with h | h
      · have := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 h))
        nlinarith [sq_nonneg b]
      · have := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 h))
        nlinarith [sq_nonneg a]
    nlinarith [mul_pos h0 this]
  · have hcd' : 0 < c ^ 2 + d ^ 2 := by
      rcases not_and_or.mp hcd with h | h
      · have := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 h))
        nlinarith [sq_nonneg d]
      · have := lt_of_le_of_ne (sq_nonneg d) (Ne.symm (pow_ne_zero 2 h))
        nlinarith [sq_nonneg c]
    have key : y0 * (y0 * (a ^ 2 + b ^ 2) + 2 * y1 * (a * c + b * d) + y2 * (c ^ 2 + d ^ 2)) =
        (y0 * a + y1 * c) ^ 2 + (y0 * b + y1 * d) ^ 2 + (y0 * y2 - y1 ^ 2) * (c ^ 2 + d ^ 2) := by
      ring
    have hQ : 0 < y0 * (y0 * (a ^ 2 + b ^ 2) + 2 * y1 * (a * c + b * d) + y2 * (c ^ 2 + d ^ 2)) := by
      rw [key]
      nlinarith [sq_nonneg (y0 * a + y1 * c), sq_nonneg (y0 * b + y1 * d), mul_pos hd hcd']
    nlinarith

lemma quad_pos {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z ∈ SiegelH2) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ ((Z - Zᴴ) *ᵥ v)).im := by
  obtain ⟨hs, h0, hd⟩ := hZ
  rw [quad_im Z hs v]
  apply posq _ _ _ _ _ _ _ h0 hd
  by_contra hcon
  simp only [ne_eq, not_or, not_not] at hcon
  apply hv
  funext i
  fin_cases i
  · exact Complex.ext (by simpa using hcon.1) (by simpa using hcon.2.1)
  · exact Complex.ext (by simpa using hcon.2.2.1) (by simpa using hcon.2.2.2)

lemma mem_of_quad {W : Matrix (Fin 2) (Fin 2) ℂ} (hs : W 0 1 = W 1 0)
    (hq : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ ((W - Wᴴ) *ᵥ v)).im) : W ∈ SiegelH2 := by
  have h1 := hq ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [quad_im W hs] at h1
  norm_num at h1
  have h0 : 0 < (W 0 0).im := by linarith
  refine ⟨hs, h0, ?_⟩
  have h2 := hq ![((-(W 0 1).im : ℝ) : ℂ), (((W 0 0).im : ℝ) : ℂ)]
    (by intro h; have := congrFun h 1; simp at this; linarith)
  rw [quad_im W hs] at h2
  norm_num at h2
  nlinarith

lemma act_mem (γ : Sp4Z) {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z ∈ SiegelH2) :
    IsUnit (cz γ.C * Z + cz γ.D).det ∧ act γ Z ∈ SiegelH2 := by
  obtain ⟨r1, r2, r3, r4⟩ := relsC γ
  have hAh := cz_conjTranspose γ.A
  have hBh := cz_conjTranspose γ.B
  have hCh := cz_conjTranspose γ.C
  have hDh := cz_conjTranspose γ.D
  rw [act_eq]
  set A := cz γ.A
  set B := cz γ.B
  set C := cz γ.C
  set D := cz γ.D
  have hZt : Zᵀ = Z := by
    obtain ⟨hs, -, -⟩ := hZ
    ext i j; fin_cases i <;> fin_cases j <;> simp [hs]
  have s1 : Cᵀ * A - Aᵀ * C = 0 := by rw [r1, sub_self]
  have s2 : Dᵀ * B - Bᵀ * D = 0 := by rw [r2, sub_self]
  have s3 : Cᵀ * B - Aᵀ * D = -1 := by rw [← r3]; abel
  have I1 : (C * Z + D)ᴴ * (A * Z + B) - (A * Z + B)ᴴ * (C * Z + D) = Z - Zᴴ := by
    have e : (C * Z + D)ᴴ * (A * Z + B) - (A * Z + B)ᴴ * (C * Z + D) =
        Zᴴ * (Cᵀ * A - Aᵀ * C) * Z + Zᴴ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * Z +
          (Dᵀ * B - Bᵀ * D) := by
      simp only [conjTranspose_add, conjTranspose_mul, hAh, hBh, hCh, hDh]
      noncomm_ring
    rw [e, s1, s2, s3, r4]
    noncomm_ring
  have I2 : (C * Z + D)ᵀ * (A * Z + B) = (A * Z + B)ᵀ * (C * Z + D) := by
    have e : (C * Z + D)ᵀ * (A * Z + B) - (A * Z + B)ᵀ * (C * Z + D) =
        Zᵀ * (Cᵀ * A - Aᵀ * C) * Z + Zᵀ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * Z +
          (Dᵀ * B - Bᵀ * D) := by
      simp only [transpose_add, transpose_mul]
      noncomm_ring
    rw [← sub_eq_zero, e, s1, s2, s3, r4, hZt]
    noncomm_ring
  set M := C * Z + D with hM
  set Nn := A * Z + B with hN
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have := quad_pos hZ hv
    rw [← I1, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hMv, mulVec_zero,
      dotProduct_zero, dotProduct_mulVec, ← star_mulVec, hMv, star_zero, zero_dotProduct] at this
    simp at this
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨hu, ?_⟩
  have hMt : IsUnit Mᵀ.det := by rwa [det_transpose]
  have hQ : M * M⁻¹ = 1 := mul_nonsing_inv _ hu
  have hP : M⁻¹ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, hQ, conjTranspose_one]
  have hWt : (Nn * M⁻¹)ᵀ = Nn * M⁻¹ := by
    calc (Nn * M⁻¹)ᵀ = (Mᵀ)⁻¹ * Nnᵀ := by rw [transpose_mul, transpose_nonsing_inv]
      _ = (Mᵀ)⁻¹ * (Nnᵀ * M * M⁻¹) := by rw [Matrix.mul_assoc Nnᵀ, hQ, Matrix.mul_one]
      _ = (Mᵀ)⁻¹ * (Mᵀ * Nn * M⁻¹) := by rw [I2]
      _ = Nn * M⁻¹ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hMt, Matrix.one_mul]
  have hs : (Nn * M⁻¹) 0 1 = (Nn * M⁻¹) 1 0 := by
    have := congrFun (congrFun hWt 1) 0
    rwa [transpose_apply] at this
  have hK : Nn * M⁻¹ - (Nn * M⁻¹)ᴴ = M⁻¹ᴴ * (Z - Zᴴ) * M⁻¹ := by
    rw [← I1, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul]
    congr 1
    · rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one]
  refine mem_of_quad hs (fun v hv => ?_)
  have hPv : M⁻¹ *ᵥ v ≠ 0 := by
    intro h
    apply hv
    have : M *ᵥ (M⁻¹ *ᵥ v) = v := by rw [mulVec_mulVec, hQ, one_mulVec]
    rw [← this, h, mulVec_zero]
  rw [hK, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  exact quad_pos hZ hPv

section Fourier

variable {p : ℕ}

abbrev T3 (p : ℕ) := ZMod p × ZMod p × ZMod p

noncomputable def Sint (s : T3 p) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(s.1.val : ℤ), (s.2.1.val : ℤ); (s.2.1.val : ℤ), (s.2.2.val : ℤ)]

noncomputable def Xs (s : T3 p) : Matrix (Fin 2) (Fin 2) ℂ := (p : ℂ)⁻¹ • cz (Sint s)

noncomputable def xs (s : T3 p) : ℂ × ℂ × ℂ :=
  ((s.1.val : ℂ) / p, (s.2.1.val : ℂ) / p, (s.2.2.val : ℂ) / p)

def pair (u s : T3 p) : ZMod p := u.1 * s.1 + u.2.1 * s.2.1 + u.2.2 * s.2.2

noncomputable def phi (u : T3 p) : ℂ := if 4 * u.1 * u.2.2 - u.2.1 ^ 2 = 0 then 0 else 1

noncomputable def coef [NeZero p] (s : T3 p) : ℂ :=
  ((p : ℂ) ^ 3)⁻¹ * ∑ u : T3 p, phi u * ZMod.stdAddChar (-(pair u s))

def red (p : ℕ) (t : ℤ × ℤ × ℤ) : T3 p := ((t.1 : ZMod p), (t.2.1 : ZMod p), (t.2.2 : ZMod p))

lemma Xs_transpose (s : T3 p) : (Xs s)ᵀ = Xs s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xs, Sint, cz]

lemma symm_add (x : ℂ × ℂ × ℂ) (s : T3 p) :
    S_mo_196390.symm (x + xs s) = S_mo_196390.symm x + Xs s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S_mo_196390.symm, xs, Xs, Sint, cz, div_eq_inv_mul]

lemma Xs_im (s : T3 p) (i j : Fin 2) : (Xs s i j).im = 0 := by
  fin_cases i <;> fin_cases j <;> simp [Xs, Sint, cz]

lemma add_Xs_mem {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z ∈ SiegelH2) (s : T3 p) :
    Z + Xs s ∈ SiegelH2 := by
  obtain ⟨hs, h0, hd⟩ := hZ
  have hX : Xs s 0 1 = Xs s 1 0 := by
    have := congrFun (congrFun (Xs_transpose s) 1) 0
    rwa [transpose_apply] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.add_apply, Matrix.add_apply, hs, hX]
  · rw [Matrix.add_apply, Complex.add_im, Xs_im, add_zero]
    exact h0
  · simp only [Matrix.add_apply, Complex.add_im, Xs_im, add_zero]
    exact hd

lemma fourierTerm_add [NeZero p] (t : ℤ × ℤ × ℤ) (W : Matrix (Fin 2) (Fin 2) ℂ) (s : T3 p) :
    fourierTerm t (W + Xs s) = fourierTerm t W * ZMod.stdAddChar (pair (red p t) s) := by
  have htr : (halfIntMat t * (W + Xs s)).trace = (halfIntMat t * W).trace +
      ((t.1 * s.1.val + t.2.1 * s.2.1.val + t.2.2 * s.2.2.val : ℤ) : ℂ) / p := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
    simp [halfIntMat, Xs, Sint, cz]
    ring
  have hψ : ZMod.stdAddChar (pair (red p t) s) = cexp (2 * Real.pi * I *
      ((t.1 * s.1.val + t.2.1 * s.2.1.val + t.2.2 * s.2.2.val : ℤ) : ℂ) / p) := by
    rw [← ZMod.stdAddChar_coe]
    congr 1
    simp [pair, red]
  rw [fourierTerm, fourierTerm, htr, hψ, mul_add, Complex.exp_add, mul_div_assoc]

lemma sum_char [NeZero p] (v : T3 p) :
    ∑ s : T3 p, ZMod.stdAddChar (pair v s) = if v = 0 then (p : ℂ) ^ 3 else 0 := by
  have h1 : ∀ x : ZMod p, ∑ y : ZMod p, ZMod.stdAddChar (x * y) = if x = 0 then (p : ℂ) else 0 := by
    intro x
    have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p)) x (ZMod.isPrimitive_stdAddChar p)
    simp only [ZMod.card] at this
    simpa [mul_comm] using this
  have e : ∀ s : T3 p, ZMod.stdAddChar (pair v s) = ZMod.stdAddChar (v.1 * s.1) *
      (ZMod.stdAddChar (v.2.1 * s.2.1) * ZMod.stdAddChar (v.2.2 * s.2.2)) := by
    intro s; simp only [pair, AddChar.map_add_eq_mul]; ring
  simp only [e, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, h1]
  obtain ⟨a, b, c⟩ := v
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]
  ring

lemma inversion [NeZero p] (w : T3 p) : ∑ s : T3 p, coef s * ZMod.stdAddChar (pair w s) = phi w := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have e : ∀ u s : T3 p, ZMod.stdAddChar (-(pair u s)) * ZMod.stdAddChar (pair w s) =
      ZMod.stdAddChar (pair (w - u) s) := by
    intro u s
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [pair, Prod.fst_sub, Prod.snd_sub]
    ring
  simp only [coef, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e2 : ∀ u : T3 p, ∑ s : T3 p, ((p : ℂ) ^ 3)⁻¹ * (phi u * ZMod.stdAddChar (-(pair u s))) *
      ZMod.stdAddChar (pair w s) = ((p : ℂ) ^ 3)⁻¹ * phi u * (if w - u = 0 then (p : ℂ) ^ 3 else 0) := by
    intro u
    rw [← sum_char, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← e]
    ring
  simp only [e2, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  field_simp

lemma phi_red (t : ℤ × ℤ × ℤ) :
    phi (red p t) = if ¬ ((p : ℤ) ∣ 4 * t.1 * t.2.2 - t.2.1 ^ 2) then 1 else 0 := by
  have h : (4 * (t.1 : ZMod p) * (t.2.2 : ZMod p) - (t.2.1 : ZMod p) ^ 2) =
      ((4 * t.1 * t.2.2 - t.2.1 ^ 2 : ℤ) : ZMod p) := by push_cast; ring
  simp only [phi, red, h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs <;> simp_all

lemma depl_eq [NeZero p] (a : Idx → ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (hF_exp : ∀ Z ∈ SiegelH2, HasSum (fun t : Idx => a t * fourierTerm t.1 Z) (F Z))
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ SiegelH2) :
    depletion p a W = ∑ s : T3 p, coef s * F (W + Xs s) := by
  have hs : HasSum (fun t : Idx => ∑ s : T3 p, coef s * (a t * fourierTerm t.1 (W + Xs s)))
      (∑ s : T3 p, coef s * F (W + Xs s)) :=
    hasSum_sum (fun s _ => (hF_exp _ (add_Xs_mem hW s)).mul_left (coef s))
  have hfun : (fun t : Idx => ∑ s : T3 p, coef s * (a t * fourierTerm t.1 (W + Xs s))) =
      fun t : Idx => if ¬ ((p : ℤ) ∣ 4 * t.1.1 * t.1.2.2 - t.1.2.1 ^ 2) then
        a t * fourierTerm t.1 W else 0 := by
    funext t
    have : ∑ s : T3 p, coef s * (a t * fourierTerm t.1 (W + Xs s)) =
        a t * fourierTerm t.1 W * ∑ s : T3 p, coef s * ZMod.stdAddChar (pair (red p t.1) s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [fourierTerm_add]
      ring
    rw [this, inversion, phi_red]
    split_ifs <;> simp
  rw [hfun] at hs
  exact hs.tsum_eq

end Fourier

lemma decomp1 {m : ℤ} {X : Matrix (Fin 2) (Fin 2) ℤ} (h : ∀ i j, m ∣ (X - 1) i j) :
    ∃ X0 : Matrix (Fin 2) (Fin 2) ℤ, X = 1 + m • X0 := by
  choose c hc using h
  refine ⟨Matrix.of c, ?_⟩
  ext i j
  have := hc i j
  rw [Matrix.sub_apply] at this
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  linarith

lemma decomp0 {m : ℤ} {X : Matrix (Fin 2) (Fin 2) ℤ} (h : ∀ i j, m ∣ X i j) :
    ∃ X0 : Matrix (Fin 2) (Fin 2) ℤ, X = m • X0 := by
  choose c hc using h
  refine ⟨Matrix.of c, ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  exact hc i j

lemma conj_exists {p : ℕ} [NeZero p] (N : ℕ) (γ : Sp4Z) (hγ : InPrincipal (N * p ^ 2) γ)
    (s : T3 p) :
    ∃ γ' : Sp4Z, InPrincipal N γ' ∧ cz γ'.A = cz γ.A + Xs s * cz γ.C ∧
      cz γ'.B = cz γ.B + Xs s * cz γ.D - (cz γ.A + Xs s * cz γ.C) * Xs s ∧
      cz γ'.C = cz γ.C ∧ cz γ'.D = cz γ.D - cz γ.C * Xs s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  set m : ℤ := ((N * p ^ 2 : ℕ) : ℤ) with hm
  obtain ⟨A0, eA⟩ := decomp1 (m := m) (X := γ.A) (fun i j => (hγ i j).1)
  obtain ⟨B0, eB⟩ := decomp0 (m := m) (X := γ.B) (fun i j => (hγ i j).2.1)
  obtain ⟨C0, eC⟩ := decomp0 (m := m) (X := γ.C) (fun i j => (hγ i j).2.2.1)
  obtain ⟨D0, eD⟩ := decomp1 (m := m) (X := γ.D) (fun i j => (hγ i j).2.2.2)
  have hS : cz (Sint s) = (p : ℂ) • Xs s := by
    rw [Xs, smul_smul, mul_inv_cancel₀ hp0, one_smul]
  let A1 : Matrix (Fin 2) (Fin 2) ℤ := (p : ℤ) ^ 2 • A0 + (p : ℤ) • (Sint s * C0)
  let B1 : Matrix (Fin 2) (Fin 2) ℤ :=
    (p : ℤ) ^ 2 • B0 + (p : ℤ) • (Sint s * D0 - A0 * Sint s) - Sint s * C0 * Sint s
  let D1 : Matrix (Fin 2) (Fin 2) ℤ := (p : ℤ) ^ 2 • D0 - (p : ℤ) • (C0 * Sint s)
  let A' : Matrix (Fin 2) (Fin 2) ℤ := 1 + (N : ℤ) • A1
  let B' : Matrix (Fin 2) (Fin 2) ℤ := (N : ℤ) • B1
  let D' : Matrix (Fin 2) (Fin 2) ℤ := 1 + (N : ℤ) • D1
  have cA : cz A' = cz γ.A + Xs s * cz γ.C := by
    rw [eA, eC]
    simp only [A', A1, cz_add, cz_smul, cz_one, cz_mul, hS, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul]
    rw [hm]
    push_cast
    module
  have cB : cz B' = cz γ.B + Xs s * cz γ.D - (cz γ.A + Xs s * cz γ.C) * Xs s := by
    rw [eA, eB, eC, eD]
    simp only [B', B1, cz_add, cz_sub, cz_smul, cz_one, cz_mul, hS, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_sub, smul_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_one]
    rw [hm]
    push_cast
    module
  have cD : cz D' = cz γ.D - cz γ.C * Xs s := by
    rw [eC, eD]
    simp only [D', D1, cz_add, cz_sub, cz_smul, cz_one, cz_mul, hS, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, smul_smul]
    rw [hm]
    push_cast
    module
  obtain ⟨r1, r2, r3, r4⟩ := relsC γ
  have hX := Xs_transpose s
  set X := Xs s
  set Ac := cz γ.A
  set Bc := cz γ.B
  set Cc := cz γ.C
  set Dc := cz γ.D
  have h1 : A'ᵀ * γ.C = γ.Cᵀ * A' := by
    apply cz_inj
    rw [cz_mul, cz_mul, cz_transpose, cz_transpose, cA, ← sub_eq_zero]
    have e : (Ac + X * Cc)ᵀ * Cc - Ccᵀ * (Ac + X * Cc) = Acᵀ * Cc - Ccᵀ * Ac := by
      rw [transpose_add, transpose_mul, hX]
      noncomm_ring
    rw [e, r1, sub_self]
  have h2 : B'ᵀ * D' = D'ᵀ * B' := by
    apply cz_inj
    rw [cz_mul, cz_mul, cz_transpose, cz_transpose, cB, cD, ← sub_eq_zero]
    have e : (Bc + X * Dc - (Ac + X * Cc) * X)ᵀ * (Dc - Cc * X) -
        (Dc - Cc * X)ᵀ * (Bc + X * Dc - (Ac + X * Cc) * X) =
        (Bcᵀ * Dc - Dcᵀ * Bc) + (Dcᵀ * Ac - Bcᵀ * Cc) * X - X * (Acᵀ * Dc - Ccᵀ * Bc) +
          X * (Acᵀ * Cc - Ccᵀ * Ac) * X := by
      simp only [transpose_add, transpose_sub, transpose_mul, hX]
      noncomm_ring
    rw [e, r1, r2, r3, r4]
    noncomm_ring
  have h3 : A'ᵀ * D' - γ.Cᵀ * B' = 1 := by
    apply cz_inj
    rw [cz_sub, cz_mul, cz_mul, cz_transpose, cz_transpose, cA, cB, cD, cz_one]
    have e : (Ac + X * Cc)ᵀ * (Dc - Cc * X) - Ccᵀ * (Bc + X * Dc - (Ac + X * Cc) * X) =
        (Acᵀ * Dc - Ccᵀ * Bc) + (Ccᵀ * Ac - Acᵀ * Cc) * X := by
      simp only [transpose_add, transpose_mul, hX]
      noncomm_ring
    rw [e, r3, r1, sub_self]
    noncomm_ring
  refine ⟨⟨A', B', γ.C, D', sympl_of _ _ _ _ h1 h2 h3⟩, ?_, cA, cB, rfl, cD⟩
  intro i j
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨A1 i j, by simp only [A', add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩
  · exact ⟨B1 i j, by simp only [B', Matrix.smul_apply, smul_eq_mul]⟩
  · refine ⟨(p : ℤ) ^ 2 * C0 i j, ?_⟩
    rw [eC, Matrix.smul_apply, smul_eq_mul, hm]
    push_cast
    ring
  · exact ⟨D1 i j, by simp only [D', add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

end OMA.P_mo_196390

open OMA.S_mo_196390 OMA.P_mo_196390 Complex Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_196390.main := by
  intro N _hN p hp _hp2 _hpN k Γ hΓ F hF_hol hF_mod a hF_exp
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨?_, ?_⟩
  · have hc : ∀ s : T3 p, DifferentiableOn ℂ
        (fun x : ℂ × ℂ × ℂ => F (OMA.S_mo_196390.symm (x + xs s)))
        {x | OMA.S_mo_196390.symm x ∈ SiegelH2} := by
      intro s
      have hd : DifferentiableOn ℂ (fun y : ℂ × ℂ × ℂ => y + xs s)
          {x | OMA.S_mo_196390.symm x ∈ SiegelH2} :=
        DifferentiableOn.add_const (xs s) differentiableOn_id
      exact hF_hol.comp hd (fun x hx => by
        show OMA.S_mo_196390.symm (x + xs s) ∈ SiegelH2
        rw [symm_add]; exact add_Xs_mem hx s)
    have hsum : DifferentiableOn ℂ
        (fun x : ℂ × ℂ × ℂ => ∑ s : T3 p, coef s * F (OMA.S_mo_196390.symm (x + xs s)))
        {x | OMA.S_mo_196390.symm x ∈ SiegelH2} :=
      DifferentiableOn.fun_sum (fun s _ => (hc s).const_mul (coef s))
    refine hsum.congr (fun x hx => ?_)
    rw [depl_eq a F hF_exp hx]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [symm_add]
  · intro γ hγ Z hZ
    obtain ⟨hu, hW⟩ := act_mem γ hZ
    rw [depl_eq a F hF_exp hW, depl_eq a F hF_exp hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    obtain ⟨γ', hγ', eA, eB, eC, eD⟩ := conj_exists N γ hγ s
    have hM : cz γ.C * (Z + Xs s) + (cz γ.D - cz γ.C * Xs s) = cz γ.C * Z + cz γ.D := by
      noncomm_ring
    have hN : (cz γ.A + Xs s * cz γ.C) * (Z + Xs s) +
        (cz γ.B + Xs s * cz γ.D - (cz γ.A + Xs s * cz γ.C) * Xs s) =
        (cz γ.A * Z + cz γ.B) + Xs s * (cz γ.C * Z + cz γ.D) := by
      noncomm_ring
    have h1 : act γ' (Z + Xs s) = act γ Z + Xs s := by
      rw [act_eq, act_eq, eA, eB, eC, eD, hM, hN, Matrix.add_mul, Matrix.mul_assoc,
        mul_nonsing_inv _ hu, Matrix.mul_one]
    have h2 : jfac γ' (Z + Xs s) = jfac γ Z := by
      rw [jfac_eq, jfac_eq, eC, eD, hM]
    rw [← h1, hF_mod γ' (hΓ γ' hγ') _ (add_Xs_mem hZ s), h2]
    ring
