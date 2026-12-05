import OMAStatements.S_mo_474936

open scoped BigOperators

namespace MO474936

private lemma rank_lt_of_vecMul_eq_zero {d : ℕ} {E : Matrix (Fin d) (Fin (d + 1)) ℂ}
    {w : Fin d → ℂ} (hw : w ≠ 0) (hE : Matrix.vecMul w E = 0) :
    E.rank < d := by
  let φ : (Fin d → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun y => dotProduct w y
    map_add' := fun y₁ y₂ => dotProduct_add w y₁ y₂
    map_smul' := fun c y => by simp [dotProduct_smul]
  }
  have hle : LinearMap.range E.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change dotProduct w (E.mulVec x) = 0
    rw [Matrix.dotProduct_mulVec, hE, zero_dotProduct]
  have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hex : ∃ i : Fin d, w i ≠ 0 := Function.ne_iff.mp hw
    rcases hex with ⟨i, hi⟩
    have hmem : (Pi.single i (1 : ℂ) : Fin d → ℂ) ∈ LinearMap.ker φ := by
      rw [htop]; trivial
    rw [LinearMap.mem_ker] at hmem
    change dotProduct w (Pi.single i (1 : ℂ)) = 0 at hmem
    rw [dotProduct_single, mul_one] at hmem
    exact hi hmem
  calc E.rank
      = Module.finrank ℂ (LinearMap.range E.mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (LinearMap.ker φ) := Submodule.finrank_mono hle
    _ < Module.finrank ℂ (Fin d → ℂ) := Submodule.finrank_lt hker_ne_top
    _ = d := by simp

private lemma coeff_succ_sum_linear {d m : ℕ} (A B : Matrix (Fin d) (Fin (d + 1)) ℂ)
    (v : Fin d → Polynomial ℂ) (hv_deg : ∀ i, (v i).natDegree ≤ m) (k : Fin (d + 1)) :
    (∑ i : Fin d, v i * (Polynomial.C (A i k) * Polynomial.X + Polynomial.C (B i k))).coeff (m + 1) =
      ∑ i : Fin d, (v i).coeff m * A i k := by
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
  have h0 : (v i).coeff (m + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hv_deg i))
  rw [h0, zero_mul, add_zero]

private lemma eval_sum_linear {d : ℕ} (A B : Matrix (Fin d) (Fin (d + 1)) ℂ)
    (v : Fin d → Polynomial ℂ) (t : ℂ) (k : Fin (d + 1)) :
    (∑ i : Fin d, v i * (Polynomial.C (A i k) * Polynomial.X + Polynomial.C (B i k))).eval t =
      Matrix.vecMul (fun i => (v i).eval t) (t • A + B) k := by
  rw [Polynomial.eval_finsetSum]
  change _ = ∑ i : Fin d, (v i).eval t * (t * A i k + B i k)
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma exists_poly_left_kernel {d : ℕ} (M : Matrix (Fin d) (Fin d) (Polynomial ℂ))
    (hdet : M.det = 0) :
    ∃ v : Fin d → Polynomial ℂ, v ≠ 0 ∧ Matrix.vecMul v M = 0 := by
  classical
  let K := RatFunc ℂ
  let φ : Polynomial ℂ →+* K := algebraMap (Polynomial ℂ) K
  let MK : Matrix (Fin d) (Fin d) K := M.map φ
  have hdetK : MK.transpose.det = 0 := by
    rw [Matrix.det_transpose]
    change (φ.mapMatrix M).det = 0
    rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetK
  have hw_vec : Matrix.vecMul w MK = 0 := by
    funext k
    have hk := congr_fun hw_mul k
    change ∑ i : Fin d, MK i k * w i = 0 at hk
    change ∑ i : Fin d, w i * MK i k = 0
    simpa only [mul_comm] using hk
  obtain ⟨⟨b, hb_mem⟩, hb_int⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial ℂ))
      (Finset.univ.image w) id
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hv_ex : ∀ i : Fin d, ∃ vi : Polynomial ℂ, φ vi = φ b * w i := by
    intro i
    rcases hb_int (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i)) with ⟨vi, hvi⟩
    exact ⟨vi, by simpa [Algebra.smul_def] using hvi⟩
  choose v hv using hv_ex
  have hv_ne : v ≠ 0 := by
    intro h0
    have hex : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw_ne
    rcases hex with ⟨i, hi⟩
    have h1 := hv i
    rw [h0] at h1
    simp only [Pi.zero_apply, map_zero] at h1
    have hbK : φ b ≠ 0 := by
      intro h
      exact hb_ne (IsFractionRing.injective (Polynomial ℂ) K (h.trans (map_zero _).symm))
    exact mul_ne_zero hbK hi h1.symm
  have hv_mul : Matrix.vecMul v M = 0 := by
    funext k
    apply IsFractionRing.injective (Polynomial ℂ) K
    rw [Pi.zero_apply, map_zero]
    change φ (∑ i : Fin d, v i * M i k) = 0
    rw [map_sum]
    have hterm : ∑ i : Fin d, φ (v i * M i k) = φ b * (Matrix.vecMul w MK k) := by
      change ∑ i : Fin d, φ (v i * M i k) = φ b * ∑ i : Fin d, w i * φ (M i k)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, hv i, mul_assoc]
    rw [hterm, hw_vec, Pi.zero_apply, mul_zero]
  exact ⟨v, hv_ne, hv_mul⟩

end MO474936

theorem OMA.solution : type_of% @OMA.S_mo_474936.main := by
  intro d A B hrank j hdet0
  -- Specialize X ↦ Polynomial.X, Y ↦ 1 to get a matrix M over ℂ[T] with det M = 0.
  let evalX1 : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun idx : Fin 2 => if idx = 0 then Polynomial.X else 1)
  let Rj : Matrix (Fin d) (Fin d) (MvPolynomial (Fin 2) ℂ) :=
    (OMA.S_mo_474936.R A B).submatrix id j.succAbove
  let M : Matrix (Fin d) (Fin d) (Polynomial ℂ) := Rj.map evalX1
  have hM_entry : ∀ i k : Fin d,
      M i k = Polynomial.C (A i (j.succAbove k)) * Polynomial.X +
        Polynomial.C (B i (j.succAbove k)) := by
    intro i k
    simp [M, Rj, OMA.S_mo_474936.R, evalX1]
  have hdetM : M.det = 0 := by
    change (evalX1.mapMatrix Rj).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  -- Existence of a nonzero polynomial left-kernel vector of minimal degree bound m.
  have hex : ∃ m : ℕ, ∃ v : Fin d → Polynomial ℂ,
      v ≠ 0 ∧ (∀ i, (v i).natDegree ≤ m) ∧ Matrix.vecMul v M = 0 := by
    obtain ⟨v, hv_ne, hv_mul⟩ := MO474936.exists_poly_left_kernel M hdetM
    exact ⟨Finset.univ.sup (fun i => (v i).natDegree), v, hv_ne,
      fun i => Finset.le_sup (f := fun i => (v i).natDegree) (Finset.mem_univ i), hv_mul⟩
  classical
  let m : ℕ := Nat.find hex
  obtain ⟨v, hv_ne, hv_deg, hv_mul⟩ := Nat.find_spec hex
  have hm_min : ∀ m' < m, ¬ ∃ w : Fin d → Polynomial ℂ,
      w ≠ 0 ∧ (∀ i, (w i).natDegree ≤ m') ∧ Matrix.vecMul w M = 0 :=
    fun m' hm' => Nat.find_min hex hm'
  -- Step 1: For every t ∈ ℂ, the evaluated vector v(t) is nonzero.
  have hv_eval_ne : ∀ t : ℂ, (fun i => (v i).eval t) ≠ 0 := by
    intro t ht
    have hroot : ∀ i : Fin d, (Polynomial.X - Polynomial.C t) ∣ v i := fun i =>
      Polynomial.dvd_iff_isRoot.mpr (congr_fun ht i)
    choose w hw using hroot
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hv_ne
      funext i
      rw [hw i, h0, Pi.zero_apply, mul_zero]
    have hw_mul : Matrix.vecMul w M = 0 := by
      funext k
      have hk := congr_fun hv_mul k
      change ∑ i : Fin d, v i * M i k = 0 at hk
      have hfac : ∑ i : Fin d, v i * M i k =
          (Polynomial.X - Polynomial.C t) * ∑ i : Fin d, w i * M i k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hw i, mul_assoc]
      rw [hfac] at hk
      exact (mul_eq_zero.mp hk).resolve_left (Polynomial.X_sub_C_ne_zero t)
    cases hm : m with
    | zero =>
      apply hv_ne
      funext i
      have hdeg0 : (v i).natDegree = 0 := Nat.eq_zero_of_le_zero (hm ▸ hv_deg i)
      have hvc : v i = Polynomial.C ((v i).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hct : (v i).coeff 0 = 0 := by
        have h1 := congr_fun ht i
        rw [hvc, Polynomial.eval_C] at h1
        exact h1
      rw [hvc, hct, map_zero, Pi.zero_apply]
    | succ m' =>
      have hw_deg : ∀ i, (w i).natDegree ≤ m' := by
        intro i
        by_cases hwi : w i = 0
        · simp [hwi]
        · have hneX : Polynomial.X - Polynomial.C t ≠ 0 := Polynomial.X_sub_C_ne_zero t
          have hdeg_eq : (v i).natDegree =
              (Polynomial.X - Polynomial.C t).natDegree + (w i).natDegree := by
            rw [hw i, Polynomial.natDegree_mul hneX hwi]
          have hdegX : (Polynomial.X - Polynomial.C t).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C t
          have hle : (v i).natDegree ≤ m' + 1 := hm ▸ hv_deg i
          omega
      exact hm_min m' (by omega) ⟨w, hw_ne, hw_deg, hw_mul⟩
  -- Step 2: The degree-m leading coefficient vector u is nonzero.
  let u : Fin d → ℂ := fun i => (v i).coeff m
  have hu_ne : u ≠ 0 := by
    intro hu0
    cases hm : m with
    | zero =>
      apply hv_ne
      funext i
      have hdeg0 : (v i).natDegree = 0 := Nat.eq_zero_of_le_zero (hm ▸ hv_deg i)
      have hvc : v i = Polynomial.C ((v i).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hci : (v i).coeff 0 = 0 := by
        have := congr_fun hu0 i
        simpa [u, hm] using this
      rw [hvc, hci, map_zero, Pi.zero_apply]
    | succ m' =>
      have hv_deg' : ∀ i, (v i).natDegree ≤ m' := by
        intro i
        have hle : (v i).natDegree ≤ m' + 1 := hm ▸ hv_deg i
        by_contra hgt
        have heq : (v i).natDegree = m' + 1 := by omega
        have hlc : (v i).leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, heq]
          have := congr_fun hu0 i
          simpa [u, hm] using this
        have hv0 : v i = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
        rw [hv0, Polynomial.natDegree_zero] at heq
        omega
      exact hm_min m' (by omega) ⟨v, hv_ne, hv_deg', hv_mul⟩
  -- Step 3: Consider the j-th column polynomial P(T) = ∑ i, v_i(T) * (A_{i,j} T + B_{i,j}).
  let P : Polynomial ℂ :=
    ∑ i : Fin d, v i * (Polynomial.C (A i j) * Polynomial.X + Polynomial.C (B i j))
  have hcol_other : ∀ k' : Fin d,
      (∑ i : Fin d, v i *
        (Polynomial.C (A i (j.succAbove k')) * Polynomial.X +
         Polynomial.C (B i (j.succAbove k')))) = 0 := by
    intro k'
    have hk' := congr_fun hv_mul k'
    change ∑ i : Fin d, v i * M i k' = 0 at hk'
    rw [← hk']
    apply Finset.sum_congr rfl
    intro i _
    rw [hM_entry i k']
  by_cases hdegP : 0 < P.degree
  · -- Case 1: P has positive degree, so by IsAlgClosed ℂ it has a root t ∈ ℂ.
    obtain ⟨t, ht_root⟩ := IsAlgClosed.exists_root P (ne_of_gt hdegP)
    have ht_vec : Matrix.vecMul (fun i => (v i).eval t) (t • A + (1 : ℂ) • B) = 0 := by
      funext k
      rw [one_smul, Pi.zero_apply]
      by_cases hkj : k = j
      · subst hkj
        rw [← MO474936.eval_sum_linear A B v t k]
        exact ht_root
      · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
        rw [← MO474936.eval_sum_linear A B v t (j.succAbove k'), hcol_other k',
          Polynomial.eval_zero]
    have hlt := MO474936.rank_lt_of_vecMul_eq_zero (hv_eval_ne t) ht_vec
    have heq := hrank t 1 (by simp)
    omega
  · -- Case 2: P.degree ≤ 0, so coeff (m + 1) P = 0, giving vecMul u A = 0.
    have hP_coeff : P.coeff (m + 1) = 0 := by
      by_cases hP0 : P = 0
      · simp [hP0]
      · have hP_deg0 : P.natDegree = 0 := by
          have hle : P.degree ≤ 0 := le_of_not_gt hdegP
          exact Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hle
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hu_vec : Matrix.vecMul u ((1 : ℂ) • A + (0 : ℂ) • B) = 0 := by
      funext k
      simp only [one_smul, zero_smul, add_zero, Pi.zero_apply]
      change ∑ i : Fin d, (v i).coeff m * A i k = 0
      rw [← MO474936.coeff_succ_sum_linear A B v hv_deg k]
      by_cases hkj : k = j
      · subst hkj
        exact hP_coeff
      · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
        rw [hcol_other k', Polynomial.coeff_zero]
    have hlt := MO474936.rank_lt_of_vecMul_eq_zero hu_ne hu_vec
    have heq := hrank 1 0 (by simp)
    omega
