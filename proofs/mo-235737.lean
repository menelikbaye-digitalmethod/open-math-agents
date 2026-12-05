import OMAStatements.S_mo_235737
import Mathlib

open Matrix
open scoped ComplexOrder

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private lemma lemmaS {n : ℕ} {P Q : M n} (hP : P.IsHermitian) (hQ : Q.PosSemidef)
    (h : (Q * Q - P * P).PosSemidef) : (Q - P).PosSemidef := by
  have hD : (Q - P).IsHermitian := hQ.isHermitian.sub hP
  rw [hD.posSemidef_iff_eigenvalues_nonneg]
  intro i; by_contra hneg
  have hmu : hD.eigenvalues i < 0 := by simpa using hneg
  let x : Fin n → ℂ := ⇑(hD.eigenvectorBasis i)
  have hx : x ≠ 0 := fun h0 => hD.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h0 j)
  have hDx : (Q - P) *ᵥ x = (hD.eigenvalues i : ℂ) • x := by
    rw [hD.mulVec_eigenvectorBasis]; ext j; simp [x]
  have hDs : star x ᵥ* (Q - P) = (hD.eigenvalues i : ℂ) • star x := by
    have := congrArg star hDx; rw [star_mulVec, hD.eq] at this; simpa using this
  have h1 := h.dotProduct_mulVec_nonneg x
  have hq := hQ.dotProduct_mulVec_nonneg x
  have hs : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr hx
  have e : Q * Q - P * P = Q * (Q - P) + (Q - P) * Q - (Q - P) * (Q - P) := by noncomm_ring
  have t1 : star x ⬝ᵥ ((Q * (Q - P)) *ᵥ x) = (hD.eigenvalues i : ℂ) * (star x ⬝ᵥ (Q *ᵥ x)) := by
    rw [← mulVec_mulVec, hDx, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have t2 : star x ⬝ᵥ (((Q - P) * Q) *ᵥ x) = (hD.eigenvalues i : ℂ) * (star x ⬝ᵥ (Q *ᵥ x)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, hDs, smul_dotProduct, smul_eq_mul]
  have t3 : star x ⬝ᵥ (((Q - P) * (Q - P)) *ᵥ x) = (hD.eigenvalues i : ℂ) * ((hD.eigenvalues i : ℂ) * (star x ⬝ᵥ x)) := by
    rw [← mulVec_mulVec, hDx, mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, hDs,
      smul_dotProduct, smul_eq_mul]
  rw [e, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, t1, t2, t3] at h1
  rw [Complex.le_def] at h1 hq; rw [Complex.lt_def] at hs
  have h1' := h1.1; have hq' := hq.1; have hs' := hs.1
  simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at h1' hq' hs'
  nlinarith [mul_nonneg (neg_nonneg.mpr hmu.le) hq', mul_pos (mul_pos_of_neg_of_neg hmu hmu) hs']

private lemma psd_of_smul {n : ℕ} {X : M n} {lam : ℝ} (hlam : 0 < lam)
    (h : ((lam : ℂ) • X).PosSemidef) : X.PosSemidef := by
  have h2 := h.smul (by exact_mod_cast (inv_pos.mpr hlam).le : (0 : ℂ) ≤ ((lam⁻¹ : ℝ) : ℂ))
  rwa [smul_smul, show ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 by
    push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hlam.ne'), one_smul] at h2

theorem OMA.solution : type_of% @OMA.S_mo_235737.main := by
  intro n hn A B U hA hB hU1 hU2 hH
  have hSpd : (A + B).PosDef := hA.add hB
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hSpd.1.eigenvalues ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let lam : ℝ := hSpd.1.eigenvalues i
  have hlam : 0 < lam := hSpd.eigenvalues_pos i
  have hlam0 : (0 : ℂ) ≤ (lam : ℂ) := Complex.zero_le_real.mpr hlam.le
  have hS : ((lam : ℂ) • (1 : M n) - (A + B)).PosSemidef := by
    have hHh : ((lam : ℂ) • (1 : M n) - (A + B)).IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hSpd.1.eq]; simp
    rw [hHh.posSemidef_iff_eigenvalues_nonneg]; intro j
    have hm : ((hHh.eigenvalues j : ℝ) : ℂ) ∈ spectrum ℂ ((lam : ℂ) • (1 : M n) - (A + B)) := by
      rw [hHh.spectrum_eq_image_range]; exact ⟨_, ⟨j, rfl⟩, rfl⟩
    generalize hz : ((hHh.eigenvalues j : ℝ) : ℂ) = z at hm
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq] at hm
    obtain ⟨a, ha, b, hb, hab⟩ := hm
    rw [Set.mem_singleton_iff] at ha; subst ha
    rw [hSpd.1.spectrum_eq_image_range] at hb; obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hb
    rw [← hz] at hab
    have hre := congrArg Complex.re hab; simp at hre
    have hk := hi k (Finset.mem_univ _); simp only [Pi.zero_apply]; linarith
  have hlow : ENNReal.ofReal lam ≤ spectralRadius ℂ (A + B) := by
    have hm : (lam : ℂ) ∈ spectrum ℂ (A + B) := by rw [hSpd.1.spectrum_eq_image_range]; exact ⟨_, ⟨i, rfl⟩, rfl⟩
    have hnrm : ‖(lam : ℂ)‖₊ = Real.toNNReal lam := NNReal.eq (by simp [abs_of_nonneg hlam.le, Real.coe_toNNReal _ hlam.le])
    exact (by rw [hnrm]; exact le_rfl : ENNReal.ofReal lam ≤ ((‖(lam : ℂ)‖₊ : NNReal) : ENNReal)).trans
      (le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (A + B)) => ((‖k‖₊ : NNReal) : ENNReal)) _ hm)
  let S : M n := A + B; let Ai : M n := A⁻¹; let Si : M n := S⁻¹
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hBh : Bᴴ = B := hB.isHermitian.eq
  have hSh : Sᴴ = S := hSpd.isHermitian.eq
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hSd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSpd.isUnit
  have hAi1 : A * Ai = 1 := Matrix.mul_nonsing_inv A hAd
  have hAi2 : Ai * A = 1 := Matrix.nonsing_inv_mul A hAd
  have hAih : Aiᴴ = Ai := hA.inv.isHermitian.eq
  have hS1 : S * Si = 1 := Matrix.mul_nonsing_inv S hSd
  have hS2 : Si * S = 1 := Matrix.nonsing_inv_mul S hSd
  have hSih : Siᴴ = Si := hSpd.inv.isHermitian.eq
  have hT : ((lam : ℂ) • S - S * S).PosSemidef := by
    apply psd_of_smul hlam
    have e : (lam : ℂ) • ((lam : ℂ) • S - S * S) =
        S * ((lam : ℂ) • (1 : M n) - S) * S + ((lam : ℂ) • (1 : M n) - S) * S * ((lam : ℂ) • (1 : M n) - S) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc, smul_sub]; module
    rw [e]
    have t1 := hS.conjTranspose_mul_mul_same S; rw [hSh] at t1
    have t2 := hSpd.posSemidef.conjTranspose_mul_mul_same ((lam : ℂ) • (1 : M n) - S)
    rw [hS.isHermitian.eq] at t2
    exact t1.add t2
  have hW : A * Si * B = B * Si * A := by
    have e1 : A * Si * B = B - B * Si * B := by
      calc A * Si * B = (S * Si) * B - B * Si * B := by dsimp [S]; noncomm_ring
        _ = B - B * Si * B := by rw [hS1, Matrix.one_mul]
    have e2 : B * Si * A = B - B * Si * B := by
      calc B * Si * A = B * (Si * S) - B * Si * B := by dsimp [S]; noncomm_ring
        _ = B - B * Si * B := by rw [hS2, Matrix.mul_one]
    rw [e1, e2]
  have hWp : (A * Si * B).PosSemidef := by
    have e : A * Si * B = (A * Si) * B * (A * Si)ᴴ + (B * Si) * A * (B * Si)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, hAh, hBh, hSih]
      calc A * Si * B = A * Si * B * (Si * S) := by rw [hS2, Matrix.mul_one]
        _ = A * Si * B * Si * A + (A * Si * B) * Si * B := by dsimp [S]; noncomm_ring
        _ = A * Si * B * Si * A + (B * Si * A) * Si * B := by rw [hW]
        _ = (A * Si) * B * (Si * A) + (B * Si) * A * (Si * B) := by noncomm_ring
    rw [e]; exact (hB.posSemidef.mul_mul_conjTranspose_same _).add (hA.posSemidef.mul_mul_conjTranspose_same _)
  let F : M n := Ai * B * Si
  have hFp : F.PosSemidef := by
    have hF0 : Ai * (A * Si * B) * Aiᴴ = F := by
      rw [hAih, hW]; calc Ai * (B * Si * A) * Ai = Ai * B * Si * (A * Ai) := by simp only [Matrix.mul_assoc]
        _ = F := by rw [hAi1, Matrix.mul_one]
    rw [← hF0]; exact hWp.mul_mul_conjTranspose_same Ai
  have hFh : Fᴴ = F := hFp.isHermitian.eq
  have hF2 : F = Si * B * Ai := by
    rw [← hFh, conjTranspose_mul, conjTranspose_mul, hAih, hBh, hSih]; simp only [Matrix.mul_assoc]
  let Y : M n := Ai * (A * U * B) * Ai
  have hYh : Y.IsHermitian := by
    rw [IsHermitian]; dsimp only [Y]; rw [conjTranspose_mul, conjTranspose_mul, hAih, hH.eq]
    simp only [Matrix.mul_assoc]
  have hY1 : Y = U * B * Ai := by
    calc Y = (Ai * A) * (U * B * Ai) := by simp only [Y, Matrix.mul_assoc]
      _ = U * B * Ai := by rw [hAi2, Matrix.one_mul]
  have hY2 : Y = Ai * B * Uᴴ := by
    rw [← hYh.eq, hY1, conjTranspose_mul, conjTranspose_mul, hAih, hBh]; simp only [Matrix.mul_assoc]
  have hQQp : (((lam : ℂ) • F) * ((lam : ℂ) • F) - Y * Y).PosSemidef := by
    have hN : (((lam : ℂ) * (lam : ℂ)) • (1 : M n) - S * S).PosSemidef := by
      have e : ((lam : ℂ) * (lam : ℂ)) • (1 : M n) - S * S =
          (lam : ℂ) • ((lam : ℂ) • (1 : M n) - S) + ((lam : ℂ) • S - S * S) := by
        simp only [smul_sub, smul_smul]; abel
      rw [e]; exact (hS.smul hlam0).add hT
    have hYY : Y * Y = Ai * B * B * Ai := by
      calc Y * Y = (Ai * B * Uᴴ) * (U * B * Ai) := by nth_rewrite 1 [hY2]; rw [hY1]
        _ = Ai * B * (Uᴴ * U) * B * Ai := by simp only [Matrix.mul_assoc]
        _ = Ai * B * B * Ai := by rw [hU1, Matrix.mul_one]
    have hFS : F * (S * S) * F = Ai * B * B * Ai := by
      calc F * (S * S) * F = Ai * B * (Si * S) * (S * Si) * B * Ai := by
            nth_rewrite 1 [show F = Ai * B * Si from rfl]; rw [hF2]; simp only [Matrix.mul_assoc]
        _ = Ai * B * B * Ai := by rw [hS2, hS1, Matrix.mul_one, Matrix.mul_one]
    have hQQ : ((lam : ℂ) • F) * ((lam : ℂ) • F) - Y * Y =
        F * (((lam : ℂ) * (lam : ℂ)) • (1 : M n) - S * S) * Fᴴ := by
      rw [hFh, hYY, ← hFS, Matrix.mul_sub, Matrix.sub_mul]
      congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    rw [hQQ]; exact hN.mul_mul_conjTranspose_same F
  have hAFA : A * F * A = A * Si * B := by
    rw [hW]; calc A * (Ai * B * Si) * A = (A * Ai) * (B * Si * A) := by simp only [Matrix.mul_assoc]
      _ = B * Si * A := by rw [hAi1, Matrix.one_mul]
  have hAYA : A * Y * A = A * U * B := by
    calc A * (Ai * (A * U * B) * Ai) * A = (A * Ai) * (A * U * B) * (Ai * A) := by simp only [Matrix.mul_assoc]
      _ = A * U * B := by rw [hAi1, hAi2, Matrix.one_mul, Matrix.mul_one]
  have hm : ((lam : ℂ) • (A * Si * B) - A * U * B).PosSemidef := by
    have c := (lemmaS hYh (hFp.smul hlam0) hQQp).mul_mul_conjTranspose_same A
    rwa [hAh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAFA, hAYA] at c
  have hp : ((lam : ℂ) • (A * Si * B) + A * U * B).PosSemidef := by
    have c := (lemmaS hYh.neg (hFp.smul hlam0) (by rwa [neg_mul_neg])).mul_mul_conjTranspose_same A
    rwa [hAh, sub_neg_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hAFA, hAYA] at c
  have ra (X : M n) : X * Si * ((lam : ℂ) • S - S * S) * (Si * X) =
      (lam : ℂ) • X - X * X - (lam : ℂ) • (X * Si * (S - X)) := by
    have e1 : Si * ((lam : ℂ) • S - S * S) * Si = (lam : ℂ) • Si - 1 := by
      rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hS2, Matrix.one_mul, Matrix.sub_mul,
        Matrix.smul_mul, Matrix.one_mul, hS1]
    have e2 : X * Si * (S - X) = X - X * Si * X := by
      rw [Matrix.mul_sub, Matrix.mul_assoc X Si S, hS2, Matrix.mul_one]
    rw [show X * Si * ((lam : ℂ) • S - S * S) * (Si * X) = X * (Si * ((lam : ℂ) • S - S * S) * Si) * X by
      simp only [Matrix.mul_assoc], e1, e2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_sub]; abel
  have hRa : ((lam : ℂ) • A - A * A - (lam : ℂ) • (A * Si * B)).PosSemidef := by
    have t := hT.conjTranspose_mul_mul_same (Si * A)
    rwa [conjTranspose_mul, hSih, hAh, ra A, show S - A = B by dsimp [S]; abel] at t
  have hRb : ((lam : ℂ) • B - B * B - (lam : ℂ) • (A * Si * B)).PosSemidef := by
    have t := hT.conjTranspose_mul_mul_same (Si * B)
    rwa [conjTranspose_mul, hSih, hBh, ra B, show S - B = A by dsimp [S]; abel, ← hW] at t
  let K : M n := Uᴴ * A * U + B
  have hKp : K.PosSemidef := (hA.posSemidef.conjTranspose_mul_mul_same U).add hB.posSemidef
  have hKbound : ((lam : ℂ) • (1 : M n) - K).PosSemidef := by
    have hH' : B * Uᴴ * A = A * U * B := by
      have := hH.eq; rwa [conjTranspose_mul, conjTranspose_mul, hAh, hBh, ← Matrix.mul_assoc] at this
    have hMM : ((lam : ℂ) • K - K * K).PosSemidef := by
      have hid : (lam : ℂ) • K - K * K =
          Uᴴ * ((lam : ℂ) • A - A * A - (lam : ℂ) • (A * Si * B)) * U +
          ((lam : ℂ) • B - B * B - (lam : ℂ) • (A * Si * B)) +
          (1 / 2 : ℂ) • ((Uᴴ - 1) * ((lam : ℂ) • (A * Si * B) + A * U * B) * (U - 1) +
            (Uᴴ + 1) * ((lam : ℂ) • (A * Si * B) - A * U * B) * (U + 1)) := by
        have hDD : (Uᴴ * A * U) * (Uᴴ * A * U) = Uᴴ * (A * A) * U := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
        have hDB : (Uᴴ * A * U) * B + B * (Uᴴ * A * U) = Uᴴ * (A * U * B) + (A * U * B) * U := by
          rw [show B * (Uᴴ * A * U) = A * U * B * U by rw [← hH']; simp only [Matrix.mul_assoc]]
          simp only [Matrix.mul_assoc]
        have e0 : (lam : ℂ) • K - K * K = (lam : ℂ) • (Uᴴ * A * U) + (lam : ℂ) • B -
            (Uᴴ * A * U) * (Uᴴ * A * U) - ((Uᴴ * A * U) * B + B * (Uᴴ * A * U)) - B * B := by
          dsimp [K]; simp only [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
        rw [e0, hDD, hDB]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]; module
      rw [hid]
      have t2 := hp.conjTranspose_mul_mul_same (U - 1); rw [conjTranspose_sub, conjTranspose_one] at t2
      have t3 := hm.conjTranspose_mul_mul_same (U + 1); rw [conjTranspose_add, conjTranspose_one] at t3
      exact ((hRa.conjTranspose_mul_mul_same U).add hRb).add
        ((t2.add t3).smul (by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]; exact Complex.zero_le_real.mpr (by norm_num)))
    apply psd_of_smul hlam
    have hNh : ((lam : ℂ) • (1 : M n) - K)ᴴ = (lam : ℂ) • (1 : M n) - K := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hKp.isHermitian.eq]; simp
    have hid8 : (lam : ℂ) • ((lam : ℂ) • (1 : M n) - K) =
        ((lam : ℂ) • K - K * K) + ((lam : ℂ) • (1 : M n) - K) * ((lam : ℂ) • (1 : M n) - K) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_sub]; module
    rw [hid8]
    have t := posSemidef_conjTranspose_mul_self ((lam : ℂ) • (1 : M n) - K)
    rw [hNh] at t; exact hMM.add t
  refine (iSup₂_le fun mu hmu => ?_).trans hlow
  have h2 : (lam : ℂ) - mu ∈ spectrum ℂ ((lam : ℂ) • (1 : M n) - K) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq]; exact Set.sub_mem_sub rfl hmu
  rw [hKp.1.spectrum_eq_image_range] at hmu; obtain ⟨_, ⟨i', rfl⟩, rfl⟩ := hmu
  rw [hKbound.1.spectrum_eq_image_range] at h2; obtain ⟨_, ⟨j', rfl⟩, hj⟩ := h2
  have hj' := congrArg Complex.re hj; simp at hj'
  have hi0 := hKp.eigenvalues_nonneg i'; have hj0 := hKbound.eigenvalues_nonneg j'
  have hnrm : ‖(hKp.1.eigenvalues i' : ℂ)‖₊ = Real.toNNReal (hKp.1.eigenvalues i') :=
    NNReal.eq (by simp [abs_of_nonneg hi0, Real.coe_toNNReal _ hi0])
  change ((‖(hKp.1.eigenvalues i' : ℂ)‖₊ : NNReal) : ENNReal) ≤ ENNReal.ofReal lam
  rw [hnrm]; exact ENNReal.ofReal_le_ofReal (by linarith)
