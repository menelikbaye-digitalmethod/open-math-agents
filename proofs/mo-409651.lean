import OMAStatements.S_mo_409651

open Matrix
open scoped MatrixOrder ComplexOrder

open OMA.S_mo_409651

private theorem id_unitary (n : ℕ) : unitaryMatrix (1 : Mat n) := by simp [unitaryMatrix]

private theorem unitary_adjoint {n : ℕ} {U : Mat n} (h : unitaryMatrix U) : unitaryMatrix Uᴴ := by
  simpa [unitaryMatrix] using And.symm h

private theorem unitary_mul {n : ℕ} {U V : Mat n} (hU : unitaryMatrix U) (hV : unitaryMatrix V) :
    unitaryMatrix (U*V) := by
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU.1, one_mul, hV.1]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV.2, one_mul, hU.2]

private theorem unit_of_unitary {n : ℕ} {U : Mat n} (h : unitaryMatrix U) : IsUnit U := by
  apply (Matrix.isUnit_iff_isUnit_det U).2
  apply isUnit_iff_ne_zero.mpr
  intro hu
  have hh := congrArg Matrix.det h.2
  rw [Matrix.det_mul, hu, zero_mul, Matrix.det_one] at hh
  exact zero_ne_one hh

private theorem norm_left {n : ℕ} {p : Seminorm ℝ (Mat n)} (hp : unitarilyInvariant p)
    {U : Mat n} (hU : unitaryMatrix U) (X : Mat n) : p (U*X) = p X := by
  simpa using hp U 1 hU (id_unitary n) X

private theorem norm_right {n : ℕ} {p : Seminorm ℝ (Mat n)} (hp : unitarilyInvariant p)
    {U : Mat n} (hU : unitaryMatrix U) (X : Mat n) : p (X*U) = p X := by
  simpa using hp 1 U (id_unitary n) hU X

private theorem gram_pos {n : ℕ} {A : Mat n} (hA : IsUnit A) : (Aᴴ*A).PosDef := by
  have H := (Matrix.PosDef.one : (1:Mat n).PosDef).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit hA)
  simpa using H

private theorem polar_data {n : ℕ} (A : Mat n) (hA : IsUnit A) :
    unitaryMatrix (polarFactor A) ∧ (positivePart A).PosDef ∧ A = polarFactor A * positivePart A := by
  let H := positivePart A
  have hGram : (Aᴴ*A).PosDef := gram_pos hA
  have hH : H.PosDef := (hGram.isStrictlyPositive.sqrt (Aᴴ*A)).posDef
  have hHsq : H*H = Aᴴ*A := CFC.sqrt_mul_sqrt_self _ hGram.posSemidef.nonneg
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hQi : (A*H⁻¹)ᴴ*(A*H⁻¹) = 1 := by
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, hH.isHermitian,
      Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ← hHsq,
      Matrix.mul_assoc H, Matrix.mul_nonsing_inv _ hHdet, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hHdet]
  refine ⟨⟨hQi, ?_⟩, hH, ?_⟩
  · exact mul_eq_one_comm.mp hQi
  · change A = A*H⁻¹ * H
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHdet, Matrix.mul_one]

private theorem polar_unique {n : ℕ} {A U H : Mat n} (hU : unitaryMatrix U)
    (hH : H.PosDef) (h : A = U*H) : U = polarFactor A ∧ H = positivePart A := by
  have hSq : Aᴴ*A = H*H := by
    rw [h, conjTranspose_mul, hH.isHermitian, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, hU.1, one_mul]
  have hH' : H = positivePart A :=
    (CFC.sqrt_unique hSq.symm hH.posSemidef.nonneg).symm
  refine ⟨?_, hH'⟩
  unfold polarFactor
  rw [← hH', h, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit), Matrix.mul_one]

private theorem svd_polar {n : ℕ} (U V : Mat n) (a : Fin (n+1) → ℝ)
    (hU : unitaryMatrix U) (hV : unitaryMatrix V) (ha : ∀ i, 0 < a i) :
    polarFactor (U*cdiag a*Vᴴ) = U*Vᴴ := by
  have hD : (cdiag a).PosDef := by
    unfold cdiag
    rw [posDef_diagonal_iff]
    simpa using ha
  have h' := unitary_adjoint hV
  have hP : (V*cdiag a*Vᴴ).PosDef := by
    simpa using hD.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (unit_of_unitary h'))
  have hF : U*cdiag a*Vᴴ = (U*Vᴴ)*(V*cdiag a*Vᴴ) := by
    calc
      _ = (U*(Vᴴ*V))*cdiag a*Vᴴ := by rw [hV.1, mul_one]
      _ = _ := by noncomm_ring
  exact (polar_unique (unitary_mul hU h') hP hF).1.symm

private theorem perturb_unit {n : ℕ} (A : Mat n) (ε : ℝ) (he : 0 < ε) :
    ∃ t ∈ Set.Ioo 0 ε, IsUnit ((t:ℝ) • (1 : Mat n) - A) := by
  have hf : {t : ℝ | A.charpoly.eval (t:ℂ) = 0}.Finite :=
    ((Polynomial.finite_setOf_isRoot (Matrix.charpoly_monic A).ne_zero).preimage
      Complex.ofReal_injective.injOn)
  obtain ⟨t,ht,hn⟩ := (Set.Ioo_infinite he).exists_notMem_finite hf
  refine ⟨t,ht,?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hScale : t • (1 : Mat n) = Matrix.scalar _ (t:ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
      Complex.real_smul, h]
  rw [hScale, ← Matrix.eval_charpoly]
  exact hn

private theorem adjoint_norm {n : ℕ} (p : Seminorm ℝ (Mat n)) (hp : unitarilyInvariant p)
    (X : Mat n) : p Xᴴ = p X := by
  have hUnit (A : Mat n) (hA : IsUnit A) : p Aᴴ = p A := by
    obtain ⟨hQ,hH,hD⟩ := polar_data A hA
    have H := hH.isHermitian
    calc
      _ = p (positivePart A * (polarFactor A)ᴴ) := by
        conv_lhs => rw [hD, conjTranspose_mul, H]
      _ = p (positivePart A) := norm_right hp (unitary_adjoint hQ) _
      _ = _ := by
        conv_rhs => rw [hD]
        exact (norm_left hp hQ _).symm
  have hle (A : Mat n) : p A ≤ p Aᴴ := by
    by_contra! h
    let ε := (p A - p Aᴴ) / (2*(p 1+1))
    have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
    obtain ⟨t,ht,hu⟩ := perturb_unit A ε hε
    have hscale : p (t • (1 : Mat n)) = t*p 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht.1]
    have hA : p A ≤ p (t • (1 : Mat n) - A) + t*p 1 := by
      calc
        _ = p (-(t • (1 : Mat n) - A) + t•(1 : Mat n)) :=
          congrArg p (by abel)
        _ ≤ _ := by
          have H := map_add_le_add p (-(t • (1 : Mat n) - A)) (t • (1 : Mat n))
          rwa [map_neg_eq_map, hscale] at H
    have hB : p (t • (1 : Mat n) - A) ≤ p Aᴴ + t*p 1 := by
      rw [← hUnit _ hu, ← hscale, conjTranspose_sub]
      have hTs : (t • (1 : Mat n))ᴴ = t • (1 : Mat n) := by
        ext i j
        by_cases h : i=j <;> simp [Matrix.smul_apply, Matrix.one_apply, conjTranspose_apply,
          Complex.real_smul, h, eq_comm (a := j)]
      rw [hTs, sub_eq_add_neg]
      simpa [map_neg_eq_map, add_comm] using map_add_le_add p (t • (1 : Mat n)) (-Aᴴ)
    have hT : t*(2*(p 1+1)) < p A - p Aᴴ := (lt_div_iff₀ (by positivity)).mp ht.2
    have h0 : 0 ≤ t := ht.1.le
    nlinarith
  exact le_antisymm (by simpa using hle Xᴴ) (hle X)

private theorem cdiag_one {n : ℕ} : cdiag (fun _ : Fin (n+1) ↦ (1:ℝ)) = 1 := by
  simp [cdiag]

private theorem single_contraction {n : ℕ} {p : Seminorm ℝ (Mat n)} (hp : unitarilyInvariant p)
    (j : Fin (n+1)) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (X : Mat n) :
    p (cdiag (fun i ↦ if i = j then a else 1) * X) ≤ p X := by
  let S : Mat n := cdiag (fun i ↦ if i = j then (-1:ℝ) else 1)
  have hS : unitaryMatrix S := by
    have hh : Sᴴ = S := by ext i k; by_cases h : i=k <;> simp [S, cdiag, h, Ne.symm, conjTranspose_apply]
    have hh' : S*S = 1 := by
      unfold S cdiag
      rw [diagonal_mul_diagonal]
      ext i k
      by_cases h : i=k
      · subst k
        by_cases e : i=j <;> simp [e, Matrix.one_apply]
      · simp [h, Matrix.one_apply]
    rw [unitaryMatrix, hh]
    exact ⟨hh',hh'⟩
  let α := (1+a)/2
  let β := (1-a)/2
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr ha1) (by norm_num)
  have hd : cdiag (fun i ↦ if i = j then a else 1) = α • (1:Mat n) + β • S := by
    ext i k
    by_cases h : i=k
    · subst k
      by_cases e : i=j <;> simp [cdiag, S, α, β, e, Matrix.one_apply, Complex.real_smul] <;> ring
    · simp [cdiag, S, h, Matrix.one_apply]
  rw [hd, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  apply (map_add_le_add p _ _).trans
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hα, abs_of_nonneg hβ, norm_left hp hS]
  dsimp [α,β]
  linarith

private theorem diag_contraction {n : ℕ} {p : Seminorm ℝ (Mat n)} (hp : unitarilyInvariant p)
    (a : Fin (n+1) → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (X : Mat n) : p (cdiag a * X) ≤ p X := by
  have hi (s : Finset (Fin (n+1))) :
      p (cdiag (fun i ↦ if i ∈ s then a i else 1) * X) ≤ p X := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [cdiag_one]
    | insert j s hj ih =>
      have hh : cdiag (fun i ↦ if i ∈ insert j s then a i else 1) =
          cdiag (fun i ↦ if i = j then a j else 1) * cdiag (fun i ↦ if i ∈ s then a i else 1) := by
        unfold cdiag
        rw [diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases e : i=j
        · subst i; simp [hj]
        · simp [e]
      rw [hh, Matrix.mul_assoc]
      exact (single_contraction hp j (a j) (ha j) (ha1 j) _).trans ih
  simpa using hi Finset.univ

private theorem diag_scaled_left {n : ℕ} {p : Seminorm ℝ (Mat n)} (hp : unitarilyInvariant p)
    (a : Fin (n+1) → ℝ) (r : ℝ) (hr : 0 < r)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ r) (X : Mat n) :
    p (cdiag a * X) ≤ r*p X := by
  have hh : cdiag a = r • cdiag (fun i ↦ a i / r) := by
    ext i j
    by_cases e : i=j
    · subst j
      simp [cdiag, Matrix.smul_apply, Complex.real_smul]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    · simp [cdiag, e]
  rw [hh, Matrix.smul_mul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (diag_contraction hp _ (fun i ↦ div_nonneg (ha i) hr.le)
    (fun i ↦ (div_le_one hr).mpr (ha1 i)) _) hr.le

private theorem diag_scaled_right {n : ℕ} {p : Seminorm ℝ (Mat n)} (hp : unitarilyInvariant p)
    (hn : ∀ X : Mat n, p Xᴴ = p X)
    (a : Fin (n+1) → ℝ) (r : ℝ) (hr : 0 < r)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ r) (X : Mat n) :
    p (X * cdiag a) ≤ r*p X := by
  have hS : (cdiag a)ᴴ = cdiag a := by
    ext i j
    by_cases e : i=j
    · subst j; simp [cdiag, conjTranspose_apply]
    · simp [cdiag, conjTranspose_apply, e, Ne.symm e]
  have H := diag_scaled_left hp a r hr ha ha1 Xᴴ
  rwa [hn, ← hS, ← conjTranspose_mul, hn] at H

private theorem diag_sylvester {n : ℕ} {p : Seminorm ℝ (Mat n)} (hp : unitarilyInvariant p)
    (hn : ∀ X : Mat n, p Xᴴ = p X)
    (a b : Fin (n+1) → ℝ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ i, α ≤ a i) (hb : ∀ i, β ≤ b i)
    (X E : Mat n) (he : cdiag a*X + X*cdiag b = E) :
    p X ≤ p E / (α+β) := by
  let m := 1 + (∑ i, a i) + (∑ i, b i)
  have htA : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ ↦ hα.le.trans (ha i)
  have htB : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ ↦ hβ.le.trans (hb i)
  have hm : 0 < m := by dsimp [m]; linarith
  have hma (i : Fin (n+1)) : a i < m := by
    have h := Finset.single_le_sum (f := a) (fun j _ ↦ hα.le.trans (ha j)) (Finset.mem_univ i)
    dsimp [m]; linarith
  have hmb (i : Fin (n+1)) : b i < m := by
    have h := Finset.single_le_sum (f := b) (fun j _ ↦ hβ.le.trans (hb j)) (Finset.mem_univ i)
    dsimp [m]; linarith
  let L : Mat n := cdiag fun i ↦ 1 - a i / m
  let R : Mat n := cdiag fun i ↦ 1 - b i / m
  have hL : L = (1 : Mat n) - m⁻¹ • cdiag a := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [L, cdiag, Matrix.one_apply, Complex.real_smul, div_eq_mul_inv]
      push_cast; ring
    · simp [L, cdiag, Matrix.one_apply, h]
  have hR : R = (1 : Mat n) - m⁻¹ • cdiag b := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [R, cdiag, Matrix.one_apply, Complex.real_smul, div_eq_mul_inv]
      push_cast; ring
    · simp [R, cdiag, Matrix.one_apply, h]
  have hαm : 0 < 1-α/m := sub_pos.mpr ((div_lt_one hm).mpr ((ha 0).trans_lt (hma 0)))
  have hβm : 0 < 1-β/m := sub_pos.mpr ((div_lt_one hm).mpr ((hb 0).trans_lt (hmb 0)))
  have hP₁ : p (L*X) ≤ (1-α/m)*p X :=
    diag_scaled_left hp _ _ hαm (fun i ↦ sub_nonneg.mpr ((div_le_one hm).mpr (hma i).le))
      (fun i ↦ sub_le_sub_left (div_le_div_of_nonneg_right (ha i) hm.le) _) _
  have hP₂ : p (X*R) ≤ (1-β/m)*p X :=
    diag_scaled_right hp hn _ _ hβm (fun i ↦ sub_nonneg.mpr ((div_le_one hm).mpr (hmb i).le))
      (fun i ↦ sub_le_sub_left (div_le_div_of_nonneg_right (hb i) hm.le) _) _
  have hZ : (2:ℝ) • X = L*X + X*R + m⁻¹ • E := by
    rw [hL,hR, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, ← he, smul_add, two_smul]
    abel
  have hP : p ((2:ℝ) • X) ≤ p (L*X) + p (X*R) + p (m⁻¹ • E) := by
    rw [hZ]
    exact (map_add_le_add p _ _).trans (add_le_add_left (map_add_le_add p _ _) _)
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num), abs_of_pos (inv_pos.mpr hm)] at hP
  apply (le_div_iff₀ (add_pos hα hβ)).mpr
  have hBnd : (α/m+β/m)*p X ≤ m⁻¹*p E := by nlinarith
  calc
    p X * (α+β) = m*((α/m+β/m)*p X) := by field_simp <;> ring
    _ ≤ m*(m⁻¹*p E) := mul_le_mul_of_nonneg_left hBnd hm.le
    _ = _ := by field_simp

private theorem factor_bound {n : ℕ} (p : Seminorm ℝ (Mat n)) (hp : unitarilyInvariant p)
    (hn : ∀ X : Mat n, p Xᴴ = p X) (A B : Mat n) (hA : IsUnit A) (hB : IsUnit B) :
    0 < smallestSingularValue A ∧ 0 < smallestSingularValue B ∧
      p (polarFactor A - polarFactor B) ≤
        2*p (A-B)/(smallestSingularValue A + smallestSingularValue B) := by
  obtain ⟨hU,hH,hAeq⟩ := polar_data A hA
  obtain ⟨hV,hK,hBeq⟩ := polar_data B hB
  let U := polarFactor A
  let V := polarFactor B
  let H := positivePart A
  let K := positivePart B
  let α := smallestSingularValue A
  let β := smallestSingularValue B
  let a := hH.isHermitian.eigenvalues
  let b := hK.isHermitian.eigenvalues
  let S : Mat n := hH.isHermitian.eigenvectorUnitary
  let T : Mat n := hK.isHermitian.eigenvectorUnitary
  have hS : unitaryMatrix S := ⟨Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩
  have hT : unitaryMatrix T := ⟨Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩
  have hHs : H = S*cdiag a*Sᴴ := by
    change H = S*cdiag a*star S
    simpa [H, S, a, cdiag, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.mul_assoc]
      using hH.isHermitian.spectral_theorem
  have hKs : K = T*cdiag b*Tᴴ := by
    change K = T*cdiag b*star T
    simpa [K, T, b, cdiag, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.mul_assoc]
      using hK.isHermitian.spectral_theorem
  have hlA (i : Fin (n+1)) : α ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
  have hlB (i : Fin (n+1)) : β ≤ b i := Finset.inf'_le b (Finset.mem_univ i)
  have hα : 0 < α := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ ↦ hH.eigenvalues_pos i)
  have hβ : 0 < β := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ ↦ hK.eigenvalues_pos i)
  let W := 1 - Uᴴ*V
  let F := Uᴴ*(A-B) - (A-B)ᴴ*V
  have hu : Uᴴ*U=1 := hU.1
  have huu : U*Uᴴ=1 := hU.2
  have hv : Vᴴ*V=1 := hV.1
  have hh : Hᴴ=H := hH.isHermitian
  have hk : Kᴴ=K := hK.isHermitian
  have hAa : A = U*H := hAeq
  have hBb : B = V*K := hBeq
  have hF : H*W + W*K = F := by
    unfold W F
    rw [hAa,hBb, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hh,hk]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    have hUH : Uᴴ * (U*H) = H := by rw [← Matrix.mul_assoc, hu, one_mul]
    have hKV : (K*Vᴴ)*V = K := by rw [Matrix.mul_assoc, hv, mul_one]
    rw [hUH, hKV]
    noncomm_ring
  have sph : Sᴴ*H = cdiag a*Sᴴ := by
    rw [hHs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS.1, one_mul]
  have kpt : K*T = T*cdiag b := by
    rw [hKs, Matrix.mul_assoc, hT.1, mul_one]
  let X := Sᴴ*W*T
  let E := Sᴴ*F*T
  have hE : cdiag a*X + X*cdiag b = E := by
    unfold X E
    rw [← hF, Matrix.mul_add, Matrix.add_mul]
    rw [← Matrix.mul_assoc Sᴴ H, sph]
    have hWT : Sᴴ * (W*K) * T = (Sᴴ*W)*(K*T) := by noncomm_ring
    rw [hWT, kpt]
    noncomm_ring
  have hMain := diag_sylvester hp hn a b α β hα hβ hlA hlB X E hE
  have hEq : U*W = U-V := by
    unfold W
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, huu, one_mul]
  have hnormW : p (U-V) = p W := by rw [← hEq, norm_left hp hU]
  have hX : p X = p W := hp _ _ (unitary_adjoint hS) hT _
  have hE' : p E = p F := hp _ _ (unitary_adjoint hS) hT _
  have hFn : p F ≤ 2*p (A-B) := by
    unfold F
    apply (map_sub_le_add p _ _).trans
    rw [norm_left hp (unitary_adjoint hU), norm_right hp hV, hn]
    linarith
  refine ⟨hα,hβ,?_⟩
  change p (U-V) ≤ 2*p (A-B)/(α+β)
  rw [hnormW, ← hX]
  exact hMain.trans (div_le_div_of_nonneg_right (by rwa [hE']) (add_nonneg hα.le hβ.le))

theorem OMA.solution : type_of% @OMA.S_mo_409651.main := by
  intro n
  refine ⟨?_, svd_polar, ?_⟩
  · intro A hA
    obtain ⟨hQ,hH,hF⟩ := polar_data A hA
    exact ⟨hQ,hH,hF, fun U H hU hH h ↦ polar_unique hU hH h⟩
  · intro p hp
    exact ⟨adjoint_norm p hp, factor_bound p hp (adjoint_norm p hp)⟩
