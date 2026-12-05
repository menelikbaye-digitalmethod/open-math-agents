import OMAStatements.S_mo_326299

open Matrix OMA.S_mo_326299

private def rotationCol {m : ℕ} (a b : Fin m) (c s : ℝ) (j : Fin m) : Fin m → ℝ :=
  if j = a then Pi.single a c + Pi.single b s
  else if j = b then Pi.single a (-s) + Pi.single b c
  else Pi.single j 1

private def planeRotation {m : ℕ} (a b : Fin m) (c s : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => rotationCol a b c s j i

private lemma orthogonal_rotation {m : ℕ} (a b : Fin m) (hab : a ≠ b)
    (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (planeRotation a b c s)ᵀ * planeRotation a b c s = 1 := by
  apply Matrix.ext
  intro i j
  change rotationCol a b c s i ⬝ᵥ rotationCol a b c s j = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  by_cases hi : i = a <;> by_cases hi' : i = b <;> by_cases hj : j = a <;> by_cases hj' : j = b <;>
    by_cases hij : i = j <;> subst_vars <;>
    simp_all [rotationCol, one_apply, dotProduct_add, dotProduct_single, pow_two] <;> nlinarith

private lemma rotation_close {m : ℕ} (a b : Fin m) (hab : a ≠ b) {c s ε : ℝ}
    (hε : 0 < ε) (hc : |c - 1| < ε) (hs : |s| < ε) :
    ∀ i j, |planeRotation a b c s i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j| < ε := by
  intro i j
  by_cases hi : i = a <;> by_cases hi' : i = b <;> by_cases hj : j = a <;> by_cases hj' : j = b <;>
    by_cases hij : i = j <;> subst_vars <;>
    simp_all [planeRotation, rotationCol, one_apply, eq_comm]

private lemma transformed_diag {m : ℕ} (a b i : Fin m) (c s : ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    ((planeRotation a b c s)ᵀ * M * planeRotation a b c s) i i =
      rotationCol a b c s i ⬝ᵥ (M *ᵥ rotationCol a b c s i) := by
  rw [Matrix.mul_assoc]
  simp only [planeRotation, Matrix.mul_apply, transpose_apply, mulVec, dotProduct]

private lemma turn_decreases_pair {A B D ε : ℝ} (hAD : D ≤ A) (hB : B ≠ 0) (hε : 0 < ε) :
    ∃ c s : ℝ, c^2 + s^2 = 1 ∧ |c - 1| < ε ∧ |s| < ε ∧
      A < c^2*A + 2*c*s*B + s^2*D := by
  have hb : 0 < |B| := abs_pos.mpr hB
  have hden : 0 < A - D + 1 := by linarith
  let u := min (ε/2) (min (1/4) (|B| / (A - D + 1)))
  have hu : 0 < u := lt_min (by positivity) (lt_min (by norm_num) (div_pos hb hden))
  have hue : u ≤ ε/2 := min_le_left _ _
  have hu4 : u ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have huv : u ≤ |B| / (A - D + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : u*(A-D) < |B| := by nlinarith [(le_div_iff₀ hden).mp huv]
  let s := if 0 < B then u else -u
  have hs : |s| = u := by by_cases hp : 0 < B <;> simp [s, hp, abs_of_pos hu]
  have hsb : s*B = u*|B| := by
    by_cases hp : 0 < B
    · simp [s, hp, abs_of_pos hp]
    · simp [s, hp, abs_of_nonpos (le_of_not_gt hp), neg_mul, mul_neg]
  have hss : s^2 = u^2 := by rw [← sq_abs s, hs]
  let c := Real.sqrt (1-u^2)
  have hroot : 0 ≤ 1-u^2 := by nlinarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c^2 = 1-u^2 := Real.sq_sqrt hroot
  have hcHalf : 1/2 ≤ c := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have hclose : |c-1| < ε := by
    rw [abs_of_nonpos (sub_nonpos.mpr hc1)]
    have h1 : 1-c ≤ u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hc0]
    have h2 : u^2 < u := by nlinarith
    linarith
  have hcross : s^2*(A-D) < 2*c*s*B := by
    rw [hss, show 2*c*s*B = (2*c)*(s*B) by ring, hsb]
    calc
      u^2*(A-D) = u*(u*(A-D)) := by ring
      _ < u*|B| := mul_lt_mul_of_pos_left hsmall hu
      _ ≤ (2*c)*(u*|B|) := le_mul_of_one_le_left (by positivity) (by linarith)
  refine ⟨c, s, by linarith, hclose, by rw [hs]; linarith, ?_⟩
  have hsum : c^2+s^2 = 1 := by linarith
  nlinarith [congrArg (A * ·) hsum]

private lemma prod_two_apart {m : ℕ} (a b : Fin m) (hab : a ≠ b) (v : Fin m → ℝ) :
    (∏ i, v i) = v a * v b * ∏ i ∈ ((Finset.univ.erase a).erase b), v i := by
  have hb : b ∈ (Finset.univ.erase a : Finset (Fin m)) := by simp [hab.symm]
  rw [← Finset.prod_erase_mul _ v (Finset.mem_univ a), ← Finset.prod_erase_mul _ v hb]
  ring

private lemma gram_improves {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.PosDef)
    (a b : Fin m) (hab : a ≠ b) (hoff : M a b ≠ 0) (hdiag : M b b ≤ M a a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : Matrix (Fin m) (Fin m) ℝ, Rᵀ*R = 1 ∧
      (∀ i j, |R i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j| < ε) ∧
      gap (Rᵀ*M*R) < gap M := by
  have hsym : M b a = M a b := by
    have h := congrFun (congrFun hM.isHermitian.eq a) b
    simpa [conjTranspose_apply, star_trivial] using h
  obtain ⟨c,s,hsum,hc,hs,hinc⟩ := turn_decreases_pair hdiag hoff hε
  let R := planeRotation a b c s
  let N := Rᵀ*M*R
  have horth : Rᵀ*R = 1 := orthogonal_rotation a b hab c s hsum
  have aan : N a a = c^2 * M a a + 2*c*s*M a b + s^2 * M b b := by
    rw [show N a a = _ from transformed_diag a b a c s M]
    simp [rotationCol, mulVec_add, mulVec_single, add_dotProduct,
      single_dotProduct, smul_eq_mul, hsym]
    ring
  have bbn : N b b = s^2 * M a a - 2*c*s*M a b + c^2 * M b b := by
    rw [show N b b = _ from transformed_diag a b b c s M]
    simp [rotationCol, hab.symm, mulVec_add, mulVec_single, add_dotProduct,
      single_dotProduct, smul_eq_mul, hsym]
    ring
  have other (j : Fin m) (hja : j ≠ a) (hjb : j ≠ b) : N j j = M j j := by
    rw [show N j j = _ from transformed_diag a b j c s M]
    simp [rotationCol, hja, hjb, mulVec_single, single_dotProduct]
  have htot : N a a + N b b = M a a + M b b := by
    rw [aan, bbn]
    nlinarith [congrArg ((M a a + M b b) * ·) hsum]
  have posDiag (j : Fin m) : 0 < M j j := by
    let v : Fin m → ℝ := Pi.single j 1
    have hj : v ≠ 0 := by
      intro he
      simpa [v] using congrFun he j
    simpa [v, mulVec_single, single_dotProduct, Pi.smul_apply, smul_eq_mul] using hM.dotProduct_mulVec_pos hj
  have posNext (j : Fin m) : 0 < N j j := by
    rw [show N j j = _ from transformed_diag a b j c s M]
    have hne : rotationCol a b c s j ≠ 0 := by
      intro hz
      have hj := congrFun (congrFun horth j) j
      change rotationCol a b c s j ⬝ᵥ rotationCol a b c s j = _ at hj
      simp [hz] at hj
    exact hM.dotProduct_mulVec_pos hne
  have hstrict : M a a < N a a := aan.symm ▸ hinc
  have hpair : N a a * N b b < M a a * M b b := by
    rw [show N b b = M a a + M b b - N a a by linarith]
    nlinarith [mul_pos (sub_pos.mpr hstrict) (show 0 < N a a - M b b by linarith)]
  have heq : (∏ j ∈ ((Finset.univ.erase a).erase b), N j j) =
      ∏ j ∈ ((Finset.univ.erase a).erase b), M j j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact other j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  have hp : (∏ j, N j j) < ∏ j, M j j := by
    rw [prod_two_apart a b hab (fun i => N i i), prod_two_apart a b hab (fun i => M i i), heq]
    exact mul_lt_mul_of_pos_right hpair (Finset.prod_pos fun i _ => posDiag i)
  have hdet : N.det = M.det := by
    have h1 := congrArg Matrix.det horth
    rw [det_mul, det_transpose, det_one] at h1
    simp only [N, det_mul, det_transpose]
    linear_combination M.det * h1
  refine ⟨R,horth,rotation_close a b hab hε hc hs,?_⟩
  rw [gap, gap, hdet]
  exact sub_lt_sub_right (Real.log_lt_log (Finset.prod_pos fun i _ => posNext i) hp) _

theorem OMA.solution : type_of% @OMA.S_mo_326299.main := by
  intro n m W hM hnd ε hε
  let M := Wᵀ*W
  obtain ⟨a,b,hab,hnz⟩ := hnd
  have ht : ∃ a b : Fin m, a ≠ b ∧ M a b ≠ 0 ∧ M b b ≤ M a a := by
    by_cases h : M b b ≤ M a a
    · exact ⟨a,b,hab,hnz,h⟩
    · have he := congrFun (congrFun hM.isHermitian.eq a) b
      have hs : M b a = M a b := by simpa [M, conjTranspose_apply, star_trivial] using he
      exact ⟨b,a,hab.symm,hs.symm ▸ hnz,le_of_not_ge h⟩
  obtain ⟨a,b,hab,hnz,hle⟩ := ht
  obtain ⟨R,hR,hclose,hgap⟩ := gram_improves M hM a b hab hnz hle ε hε
  refine ⟨R,hR,hclose,?_⟩
  simpa [M, transpose_mul, Matrix.mul_assoc] using hgap
