import OMAStatements.S_mo_383352

open OMA.S_mo_383352

private def A0 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 2, -2; 0, 0, 0; 0, 1, 0]

private def gMat (u : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; 0, (4 * u + 1) / 5, (2 * u - 2) / 5; 0, (2 * u - 2) / 5, (u + 4) / 5]

private lemma A0_pow_three : A0 ^ 3 = 0 := by
  have h2 : A0 * A0 = !![0, -2, 0; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A0, Matrix.mul_apply, Fin.sum_univ_three]
  rw [pow_succ, pow_two, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A0, Matrix.mul_apply, Fin.sum_univ_three]

private lemma A0_nilp : IsNilpotent A0 := ⟨3, A0_pow_three⟩

private lemma A0_ne_zero : A0 ≠ 0 := by
  intro h
  have h1 : A0 2 1 = 0 := by rw [h]; rfl
  simp [A0] at h1

private lemma A0_e0 : A0.mulVec (Pi.single 0 1) = 0 := by
  ext i
  fin_cases i <;>
    simp [A0, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma gMat_one : gMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat] <;> norm_num

private lemma gMat_mul (u v : ℚ) : gMat u * gMat v = gMat (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def gHom : ℚˣ →* Matrix.GeneralLinearGroup (Fin 3) ℚ where
  toFun u :=
    { val := gMat u.val
      inv := gMat u⁻¹.val
      val_inv := by rw [gMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, gMat_one]
      inv_val := by rw [gMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, gMat_one] }
  map_one' := by
    ext i j
    change gMat 1 i j = (1 : Matrix (Fin 3) (Fin 3) ℚ) i j
    rw [gMat_one]
  map_mul' u v := by
    ext i j
    change gMat (u.val * v.val) i j = (gMat u.val * gMat v.val) i j
    rw [gMat_mul]

private lemma gHom_val (u : ℚˣ) : (gHom u).val = gMat u.val := rfl

private lemma gHom_inv_val (u : ℚˣ) : ((gHom u)⁻¹).val = gMat (u.val)⁻¹ := by
  rw [← map_inv, gHom_val, Units.val_inv_eq_inv_val]

private lemma gHom_inj : Function.Injective gHom := by
  intro u v h
  have h11 : (gHom u).val 1 1 = (gHom v).val 1 1 := by rw [h]
  rw [gHom_val, gHom_val] at h11
  simp [gMat] at h11
  apply Units.ext
  linarith

private def G0 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℚ) := gHom.range

private lemma G0_equiv : Nonempty (G0 ≃* ℚˣ) := by
  refine ⟨(MulEquiv.ofBijective gHom.rangeRestrict ⟨?_, ?_⟩).symm⟩
  · intro u v h
    exact gHom_inj (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    rcases hx with ⟨u, rfl⟩
    exact ⟨u, rfl⟩

private lemma G0_fix_e0 : ∀ g ∈ G0, g.val.mulVec (Pi.single 0 1) = Pi.single 0 1 := by
  rintro g ⟨u, rfl⟩
  rw [gHom_val]
  ext i
  fin_cases i <;>
    simp [gMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]

private lemma G0_alg : IsAlgebraicSubgroup G0 := by
  let X : Fin 3 → Fin 3 → MvPolynomial ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ℚ :=
    fun i j => MvPolynomial.X (Sum.inl (i, j))
  let S : Set (MvPolynomial ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ℚ) :=
    { X 0 0 - 1, X 0 1, X 0 2, X 1 0, X 2 0,
      X 1 2 - X 2 1,
      X 1 1 - 2 * X 1 2 - 1,
      2 * X 2 2 - X 1 2 - 2 }
  refine ⟨S, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨u, rfl⟩ p hp
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [X, gHom_val, gMat] <;> ring
  · intro hp
    have h00 : g.val 0 0 = 1 := by
      have h := hp (X 0 0 - 1) (by simp [S])
      simp [X] at h; linarith
    have h01 : g.val 0 1 = 0 := by
      have h := hp (X 0 1) (by simp [S])
      simpa [X] using h
    have h02 : g.val 0 2 = 0 := by
      have h := hp (X 0 2) (by simp [S])
      simpa [X] using h
    have h10 : g.val 1 0 = 0 := by
      have h := hp (X 1 0) (by simp [S])
      simpa [X] using h
    have h20 : g.val 2 0 = 0 := by
      have h := hp (X 2 0) (by simp [S])
      simpa [X] using h
    have h12 : g.val 1 2 = g.val 2 1 := by
      have h := hp (X 1 2 - X 2 1) (by simp [S])
      simp [X] at h; linarith
    have h11 : g.val 1 1 = 2 * g.val 1 2 + 1 := by
      have h := hp (X 1 1 - 2 * X 1 2 - 1) (by simp [S])
      simp [X] at h; linarith
    have h22 : 2 * g.val 2 2 = g.val 1 2 + 2 := by
      have h := hp (2 * X 2 2 - X 1 2 - 2) (by simp [S])
      simp [X] at h; linarith
    let u0 : ℚ := (5 * g.val 1 2 + 2) / 2
    have hval : g.val = gMat u0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gMat, u0] <;> linarith
    have hu0 : u0 ≠ 0 := by
      intro h0
      have hv : g.val.mulVec ![0, 2, 1] = 0 := by
        rw [hval, h0]
        ext i
        fin_cases i <;>
          simp [gMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
      have hinv : (g⁻¹).val.mulVec (g.val.mulVec ![0, 2, 1]) = ![0, 2, 1] := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      rw [hv, Matrix.mulVec_zero] at hinv
      have h1 : (0 : Fin 3 → ℚ) 1 = (![0, 2, 1] : Fin 3 → ℚ) 1 := congrFun hinv 1
      norm_num at h1
    refine ⟨Units.mk0 u0 hu0, ?_⟩
    apply Units.ext
    change gMat u0 = g.val
    exact hval.symm

private lemma mapsIntToInt_iff_int_entries {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    MapsIntToInt M ↔ ∀ i j : Fin m, ∃ z : ℤ, M i j = (z : ℚ) := by
  constructor
  · intro h i j
    obtain ⟨w, hw⟩ := h (Pi.single j 1)
    refine ⟨w i, ?_⟩
    have hwi := congrFun hw i
    have hsingle : (fun k : Fin m => (((Pi.single j (1 : ℤ) : Fin m → ℤ) k : ℤ) : ℚ)) =
        Pi.single j 1 := by
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [hsingle, Matrix.mulVec_single] at hwi
    simpa [Matrix.col_apply] using hwi
  · intro h v
    choose z hz using h
    refine ⟨fun i => ∑ j : Fin m, z i j * v j, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, hz]

private lemma M_formula (u : ℚˣ) :
    ((gHom u)⁻¹).val * A0 * (gHom u).val =
      !![0, (6 + 4 * u.val) / 5, (-12 + 2 * u.val) / 5;
         0, (2 + 6 * u.val - 8 * u.val ^ 2) / (25 * u.val),
            (-4 + 8 * u.val - 4 * u.val ^ 2) / (25 * u.val);
         0, (1 + 8 * u.val + 16 * u.val ^ 2) / (25 * u.val),
            (-2 - 6 * u.val + 8 * u.val ^ 2) / (25 * u.val)] := by
  have hu : u.val ≠ 0 := u.ne_zero
  rw [gHom_inv_val, gHom_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat, A0, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hu] <;> ring

private lemma two_mem : (2 : ℤ) ∈ TargetSet A0 G0 := by
  have h1 : ((gHom 1)⁻¹).val * A0 * (gHom 1).val = A0 := by
    rw [map_one, inv_one]
    simp
  refine ⟨gHom 1, ⟨1, rfl⟩, 1, ?_, ![0, 0, -1], ?_⟩
  · refine ⟨one_ne_zero, ?_, ?_⟩
    · rw [h1, one_smul, mapsIntToInt_iff_int_entries]
      intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨0, by simp [A0]⟩
      · exact ⟨2, by simp [A0]⟩
      · exact ⟨-2, by simp [A0]⟩
      · exact ⟨0, by simp [A0]⟩
      · exact ⟨0, by simp [A0]⟩
      · exact ⟨0, by simp [A0]⟩
      · exact ⟨0, by simp [A0]⟩
      · exact ⟨1, by simp [A0]⟩
      · exact ⟨0, by simp [A0]⟩
    · intro s hs hmaps
      rw [h1, mapsIntToInt_iff_int_entries] at hmaps
      obtain ⟨z, hz⟩ := hmaps 2 1
      simp [A0] at hz
      have hz_ne : z ≠ 0 := by
        intro h0
        rw [h0] at hz
        simp at hz
        exact hs hz
      rw [hz, abs_one, ← Int.cast_abs]
      have h1z : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
      exact_mod_cast h1z
  · rw [h1, one_smul]
    ext i
    fin_cases i <;>
      simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma three_mem : (3 : ℤ) ∈ TargetSet A0 G0 := by
  let u6 : ℚˣ := Units.mk0 (1 / 6 : ℚ) (by norm_num)
  have hM6 : ((gHom u6)⁻¹).val * A0 * (gHom u6).val =
      !![0, 4 / 3, -7 / 3; 0, 2 / 3, -2 / 3; 0, 2 / 3, -2 / 3] := by
    rw [M_formula u6]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u6] <;> norm_num
  refine ⟨gHom u6, ⟨u6, rfl⟩, 3, ?_, ![0, -1, -1], ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · rw [hM6, mapsIntToInt_iff_int_entries]
      intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨0, by norm_num⟩
      · exact ⟨4, by norm_num⟩
      · exact ⟨-7, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨-2, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨-2, by norm_num⟩
    · intro s hs hmaps
      rw [hM6, mapsIntToInt_iff_int_entries] at hmaps
      obtain ⟨z1, hz1⟩ := hmaps 1 1
      obtain ⟨z2, hz2⟩ := hmaps 0 2
      simp at hz1 hz2
      have hcomb : s / 3 = ((4 * z1 + z2 : ℤ) : ℚ) := by
        push_cast
        linarith
      have hne : (4 * z1 + z2 : ℤ) ≠ 0 := by
        intro h0
        rw [h0] at hcomb
        simp at hcomb
        exact hs hcomb
      have hle : (1 : ℤ) ≤ |4 * z1 + z2| := Int.one_le_abs hne
      have hleQ : (1 : ℚ) ≤ |s / 3| := by
        rw [hcomb, ← Int.cast_abs]
        exact_mod_cast hle
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 3)] at hleQ
      rw [abs_of_pos (by norm_num : (0 : ℚ) < 3)]
      linarith
  · rw [hM6]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

private def Nmat (p q : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 10 * p * (3 * q + 2 * p), 10 * p * (p - 6 * q);
     0, 2 * (q - p) * (q + 4 * p), -4 * (q - p) ^ 2;
     0, (q + 4 * p) ^ 2, -2 * (q - p) * (q + 4 * p)]

private lemma scaled_M_eq_Nmat (u : ℚˣ) (p q : ℤ) (hq : q ≠ 0)
    (hu_eq : u.val = (p : ℚ) / (q : ℚ)) :
    (25 * (p : ℚ) * (q : ℚ)) • (((gHom u)⁻¹).val * A0 * (gHom u).val) =
      (Nmat p q).map (Int.cast : ℤ → ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hp0 : (p : ℚ) ≠ 0 := by
    intro h0
    have := u.ne_zero
    rw [hu_eq, h0, zero_div] at this
    exact this rfl
  rw [M_formula u, hu_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Nmat] <;> field_simp [hp0, hq0] <;> ring

private lemma dvd_of_isMinScale {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {t s : ℚ}
    (ht : IsMinScale M t) (hs : MapsIntToInt (s • M)) :
    ∃ D : ℤ, s = (D : ℚ) * t := by
  let k : ℤ := ⌊s / t⌋
  refine ⟨k, ?_⟩
  let r : ℚ := s - (k : ℚ) * t
  have hr_maps : MapsIntToInt (r • M) := by
    rw [mapsIntToInt_iff_int_entries] at hs ⊢
    have htm := (mapsIntToInt_iff_int_entries (t • M)).mp ht.2.1
    intro i j
    obtain ⟨zs, hzs⟩ := hs i j
    obtain ⟨zt, hzt⟩ := htm i j
    refine ⟨zs - k * zt, ?_⟩
    simp only [r, Matrix.smul_apply, smul_eq_mul] at hzs hzt ⊢
    rw [sub_mul, mul_assoc, hzs, hzt]
    push_cast
    ring
  have hr_abs : |r| < |t| := by
    have hfl1 : (k : ℚ) ≤ s / t := Int.floor_le (s / t)
    have hfl2 : s / t < (k : ℚ) + 1 := Int.lt_floor_add_one (s / t)
    have h1 : r = (s / t - (k : ℚ)) * t := by
      simp only [r]
      field_simp [ht.1]
    rw [h1, abs_mul]
    have hdiff_nonneg : 0 ≤ s / t - (k : ℚ) := sub_nonneg.mpr hfl1
    have hdiff_lt : s / t - (k : ℚ) < 1 := by linarith
    rw [abs_of_nonneg hdiff_nonneg]
    have ht_pos : 0 < |t| := abs_pos.mpr ht.1
    nlinarith
  by_contra hne
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
  have hle := ht.2.2 r hr_ne hr_maps
  linarith

private lemma one_notMem : (1 : ℤ) ∉ TargetSet A0 G0 := by
  rintro ⟨g, ⟨u, rfl⟩, t, ht, v, hv⟩
  set p : ℤ := u.val.num
  set q : ℤ := (u.val.den : ℤ)
  have hq_pos : 0 < q := by
    simp only [q]
    exact_mod_cast u.val.pos
  have hu_eq : u.val = (p : ℚ) / (q : ℚ) := by
    simpa [p, q] using (Rat.num_div_den u.val).symm
  have hp_ne : p ≠ 0 := by
    intro h0
    have h1 : u.val = 0 := by rw [hu_eq, h0]; simp
    exact u.ne_zero h1
  have hcop : IsCoprime p q := by
    have hred : Nat.Coprime p.natAbs u.val.den := u.val.reduced
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, q] using hred
  have hN : (25 * (p : ℚ) * (q : ℚ)) • (((gHom u)⁻¹).val * A0 * (gHom u).val) =
      (Nmat p q).map (Int.cast : ℤ → ℚ) := scaled_M_eq_Nmat u p q (ne_of_gt hq_pos) hu_eq
  have hN_maps : MapsIntToInt ((25 * (p : ℚ) * (q : ℚ)) • (((gHom u)⁻¹).val * A0 * (gHom u).val)) := by
    rw [hN, mapsIntToInt_iff_int_entries]
    intro i j
    exact ⟨Nmat p q i j, by simp⟩
  obtain ⟨D, hD_eq⟩ := dvd_of_isMinScale ht hN_maps
  have hD_ne : D ≠ 0 := by
    intro h0
    rw [h0] at hD_eq
    simp only [Int.cast_zero, zero_mul] at hD_eq
    have hpq : (25 * (p : ℚ) * (q : ℚ)) ≠ 0 := by
      have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp_ne
      have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpQ) hqQ
    exact hpq hD_eq
  have hD_dvd : ∀ i j : Fin 3, D ∣ Nmat p q i j := by
    intro i j
    have htm := (mapsIntToInt_iff_int_entries _).mp ht.2.1 i j
    obtain ⟨z, hz⟩ := htm
    refine ⟨z, ?_⟩
    have hentry := congrFun (congrFun hN i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hentry
    rw [hD_eq, mul_assoc] at hentry
    simp only [Matrix.smul_apply, smul_eq_mul] at hz
    rw [hz] at hentry
    exact_mod_cast hentry.symm
  have hNv : ∀ i : Fin 3, (Nmat p q).mulVec v i = if i = 0 then D else 0 := by
    intro i
    have h1 : ((25 * (p : ℚ) * (q : ℚ)) • (((gHom u)⁻¹).val * A0 * (gHom u).val)).mulVec
        (fun j => (v j : ℚ)) i = (D : ℚ) * (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) i := by
      rw [hD_eq, mul_smul, Matrix.smul_mulVec, Pi.smul_apply, hv, smul_eq_mul]
      simp
    rw [hN] at h1
    have h2 : (((Nmat p q).mulVec v i : ℤ) : ℚ) =
        ((if i = 0 then D else 0 : ℤ) : ℚ) := by
      have hmap : ((Nmat p q).map (Int.cast : ℤ → ℚ)).mulVec (fun j => (v j : ℚ)) i =
          (((Nmat p q).mulVec v i : ℤ) : ℚ) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [← hmap, h1]
      fin_cases i <;> simp
    exact_mod_cast h2
  set y : ℤ := v 1
  set z : ℤ := v 2
  set u₀ : ℤ := q + 4 * p
  set v₀ : ℤ := 2 * (q - p)
  have hrow0 : 10 * p * (3 * q + 2 * p) * y + 10 * p * (p - 6 * q) * z = D := by
    have h := hNv 0
    simp [Nmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
    exact h
  have hrow1 : v₀ * (u₀ * y - v₀ * z) = 0 := by
    have h := hNv 1
    simp [Nmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
    linear_combination h
  have hrow2 : u₀ * (u₀ * y - v₀ * z) = 0 := by
    have h := hNv 2
    simp [Nmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
    linear_combination h
  have huv_rel : u₀ * y = v₀ * z := by
    have hsum : (u₀ + 2 * v₀) * (u₀ * y - v₀ * z) = 0 := by
      linear_combination hrow2 + 2 * hrow1
    have h5q : u₀ + 2 * v₀ = 5 * q := by ring
    rw [h5q] at hsum
    have h5q_ne : 5 * q ≠ 0 := by omega
    have hzero : u₀ * y - v₀ * z = 0 := (mul_eq_zero.mp hsum).resolve_left h5q_ne
    linarith
  have huD : u₀ * D = -250 * p ^ 2 * q * z := by
    linear_combination -u₀ * hrow0 + 10 * p * (3 * q + 2 * p) * huv_rel
  have hvD : v₀ * D = -250 * p ^ 2 * q * y := by
    linear_combination -v₀ * hrow0 - 10 * p * (p - 6 * q) * huv_rel
  have h50p2 : 50 * p ^ 2 ∣ D := by
    refine ⟨-(z + 2 * y), ?_⟩
    have h5q : 5 * q * D = 5 * q * (50 * p ^ 2 * -(z + 2 * y)) := by
      linear_combination huD + 2 * hvD
    exact mul_left_cancel₀ (by omega : 5 * q ≠ 0) h5q
  have h25pq : 25 * p * q ∣ D := by
    refine ⟨-(2 * z - y), ?_⟩
    have h10p : 10 * p * D = 10 * p * (25 * p * q * -(2 * z - y)) := by
      linear_combination 2 * huD - hvD
    exact mul_left_cancel₀ (by omega : 10 * p ≠ 0) h10p
  have hD_u2 : D ∣ u₀ ^ 2 := by simpa [Nmat, u₀] using hD_dvd 2 1
  have hD_v2 : D ∣ v₀ ^ 2 := by
    have h := hD_dvd 1 2
    simp only [Nmat, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons] at h
    have hneg : -4 * (q - p) ^ 2 = -(v₀ ^ 2) := by ring
    rw [hneg] at h
    exact dvd_neg.mp h
  have hD_uv : D ∣ u₀ * v₀ := by
    have h := hD_dvd 1 1
    simp only [Nmat, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have heq : 2 * (q - p) * (q + 4 * p) = u₀ * v₀ := by ring
    rwa [heq] at h
  have hD_100q2 : D ∣ 100 * q ^ 2 := by
    have h1 : D ∣ (u₀ + 2 * v₀) ^ 2 := by
      have hexp : (u₀ + 2 * v₀) ^ 2 = u₀ ^ 2 + 4 * (u₀ * v₀) + 4 * v₀ ^ 2 := by ring
      rw [hexp]
      exact dvd_add (dvd_add hD_u2 (dvd_mul_of_dvd_right hD_uv 4))
        (dvd_mul_of_dvd_right hD_v2 4)
    have h2 : (u₀ + 2 * v₀) ^ 2 = 25 * q ^ 2 := by ring
    rw [h2] at h1
    have h3 : 100 * q ^ 2 = 4 * (25 * q ^ 2) := by ring
    rw [h3]
    exact dvd_mul_of_dvd_right h1 4
  have hD_100p2 : D ∣ 100 * p ^ 2 := by
    have h1 : D ∣ (2 * u₀ - v₀) ^ 2 := by
      have hexp : (2 * u₀ - v₀) ^ 2 = 4 * u₀ ^ 2 - 4 * (u₀ * v₀) + v₀ ^ 2 := by ring
      rw [hexp]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hD_u2 4) (dvd_mul_of_dvd_right hD_uv 4)) hD_v2
    have h2 : (2 * u₀ - v₀) ^ 2 = 100 * p ^ 2 := by ring
    rwa [h2] at h1
  have hD_100 : D ∣ 100 := by
    have hcop2 : IsCoprime (p ^ 2) (q ^ 2) := (hcop.pow_left).pow_right
    obtain ⟨a, b, hab⟩ := hcop2
    have h100 : (100 : ℤ) = a * (100 * p ^ 2) + b * (100 * q ^ 2) := by
      linear_combination -100 * hab
    rw [h100]
    exact dvd_add (dvd_mul_of_dvd_right hD_100p2 a) (dvd_mul_of_dvd_right hD_100q2 b)
  have hp_cases : p = 1 ∨ p = -1 := by
    have hp2_dvd : p ^ 2 ∣ 2 := by
      obtain ⟨k, hk⟩ := dvd_trans h50p2 hD_100
      exact ⟨k, by linarith⟩
    have hle : p ^ 2 ≤ 2 := Int.le_of_dvd (by norm_num) hp2_dvd
    have h1 : -1 ≤ p := by nlinarith
    have h2 : p ≤ 1 := by nlinarith
    omega
  have h50_u2 : 50 ∣ u₀ ^ 2 := by
    have h50D : 50 ∣ D := dvd_trans ⟨p ^ 2, rfl⟩ h50p2
    exact dvd_trans h50D hD_u2
  have hq_cases : q = 1 ∨ q = 2 ∨ q = 4 := by
    have hd : 25 * p * q ∣ 100 := dvd_trans h25pq hD_100
    obtain ⟨k, hk⟩ := hd
    have hq4 : q ∣ 4 := by
      rcases hp_cases with hp | hp
      · rw [hp] at hk; exact ⟨k, by linarith⟩
      · rw [hp] at hk; exact ⟨-k, by linarith⟩
    have hqle : q ≤ 4 := Int.le_of_dvd (by norm_num) hq4
    have hq1234 : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hq1234 with hq | hq | hq | hq
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq)
    · rw [hq] at hq4; norm_num at hq4
    · exact Or.inr (Or.inr hq)
  rcases hp_cases with hp | hp <;> rcases hq_cases with hq | hq | hq
  · simp only [u₀, hp, hq] at h50_u2; norm_num at h50_u2
  · simp only [u₀, hp, hq] at h50_u2; norm_num at h50_u2
  · simp only [u₀, hp, hq] at h50_u2; norm_num at h50_u2
  · simp only [u₀, hp, hq] at h50_u2; norm_num at h50_u2
  · simp only [u₀, hp, hq] at h50_u2; norm_num at h50_u2
  · have h100D : 100 ∣ D := by
      rw [hp, hq] at h25pq
      norm_num at h25pq
      exact h25pq
    have hD250 : D ∣ 250 := by
      have h := hD_dvd 0 2
      simp only [Nmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two, hp, hq] at h
      norm_num at h
      exact h
    have h100_250 : (100 : ℤ) ∣ 250 := dvd_trans h100D hD250
    norm_num at h100_250

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383352.main) := by
  intro ⟨_, hB⟩
  have hsub := hB 2 A0 G0 A0_nilp A0_ne_zero A0_e0 G0_alg G0_fix_e0 G0_equiv
  have hneg2 : (-2 : ℤ) ∈ TargetSet A0 G0 := hsub.2.2 2 two_mem
  have h1 : (1 : ℤ) ∈ TargetSet A0 G0 := by
    have h := hsub.2.1 3 three_mem (-2) hneg2
    norm_num at h
    exact h
  exact one_notMem h1
