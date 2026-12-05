import OMAStatements.S_mo_420886

open Matrix OMA.S_mo_420886
open scoped BigOperators

private theorem matVec_earlier {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (u : Fin m → ℝ) (hdiag : u i = 1) (hzero : ∀ j, i < j → u j = 0)
    (j : Earlier i) :
    (G *ᵥ u) j = ((leading G i) *ᵥ fun k => u k) j + G j i := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, leading, Matrix.submatrix_apply]
  let f : Fin m → ℝ := fun k => G j k * u k
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k : Fin m => k < i) f
  have hRest : (∑ k : {k : Fin m // ¬ k < i}, f k) = G j i := by
    rw [Finset.sum_eq_single (⟨i, lt_irrefl i⟩ : {k : Fin m // ¬ k < i})]
    · simp [f, hdiag]
    · intro k _ hne
      have hk : i < k.val := lt_of_le_of_ne (le_of_not_gt k.property) (fun h => hne (Subtype.ext h.symm))
      simp [f, hzero _ hk]
    · simp
  rw [hRest] at hsplit
  exact hsplit.symm

private theorem row_orthog_iff {m : ℕ} (G C : Matrix (Fin m) (Fin m) ℝ)
    (hdiag : ∀ i, C i i = 1) (hzero : ∀ i j, i < j → C i j = 0) :
    (∀ i j, j < i → dotProduct (C j) (G *ᵥ C i) = 0) ↔
    (∀ i j, j < i → (G *ᵥ C i) j = 0) := by
  constructor
  · intro hOrth i
    let f := G *ᵥ C i
    have this (n : ℕ) : ∀ j : Fin m, j.val = n → j < i → f j = 0 := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro j hj hji
        have hSum : dotProduct (C j) f = f j := by
          unfold dotProduct
          rw [Finset.sum_eq_single j]
          · simp [hdiag]
          · intro k _ hne
            rcases lt_or_gt_of_ne hne with hk | hk
            · have hlt : k.val < n := by exact hj ▸ hk
              simp [ih k.val hlt k rfl (hk.trans hji)]
            · simp [hzero _ _ hk]
          · simp
        exact hSum ▸ hOrth i j hji
    exact fun j hj => this j.val j rfl hj
  · intro h i j hj
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkj : j < k
    · simp [hzero j k hkj]
    · simp [h i k ((le_of_not_gt hkj).trans_lt hj)]

private theorem leading_pos {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (i : Fin m) :
    (leading G i).PosDef := hG.submatrix Subtype.val_injective

private theorem cramerEquation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (b : ι → ℝ) (hB : IsUnit B) :
    B *ᵥ (B.det⁻¹ • B.cramer b) = b := by
  have hdet := ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private theorem dominant_iff_minors {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (hG : G.PosDef) (dom : Fin m → Fin m → Prop) :
    (∃! C, admissibleBasis G dom C) ↔ minorsVanish G dom := by
  classical
  let r (i : Fin m) : Earlier i → ℝ := (leading G i).det⁻¹ • (leading G i).cramer (leadingTarget G i)
  have hUnit (i : Fin m) := (leading_pos hG i).isUnit
  have hDet (i : Fin m) := ((Matrix.isUnit_iff_isUnit_det (leading G i)).mp (hUnit i)).ne_zero
  have hSolve (i : Fin m) : (leading G i) *ᵥ r i = leadingTarget G i :=
    cramerEquation _ _ (hUnit i)
  have hCoord (i : Fin m) (j : Earlier i) :
      r i j = 0 ↔ ((leading G i).updateCol j (leadingTarget G i)).det = 0 := by
    change (leading G i).det⁻¹ * (leading G i).cramer (leadingTarget G i) j = 0 ↔ _
    rw [Matrix.cramer_apply, mul_eq_zero, or_iff_right (inv_ne_zero (hDet i))]
  have hForced {C : Matrix (Fin m) (Fin m) ℝ} (hc : admissibleBasis G dom C) (i : Fin m) :
      (fun j : Earlier i => C i j) = r i := by
    obtain ⟨_, hdiag, hzero, _, hOrth⟩ := hc
    have hvec := (row_orthog_iff G C hdiag hzero).mp hOrth
    apply Matrix.mulVec_injective_of_isUnit (hUnit i)
    rw [hSolve]
    funext j
    have h := matVec_earlier G i (C i) (hdiag i) (hzero i) j
    rw [hvec i j j.property] at h
    change _ = -G j i
    linarith
  constructor
  · rintro ⟨C, hC, _⟩ i j hj
    have h := congrFun (hForced hC i) j
    rw [hC.2.2.2.1 i j j.property hj] at h
    exact (hCoord i j).mp h.symm
  · intro hm
    let C : Matrix (Fin m) (Fin m) ℝ := fun i j =>
      if h : j < i then r i ⟨j, h⟩ else if j = i then 1 else 0
    have hdiag (i : Fin m) : C i i = 1 := by simp [C]
    have hzero (i j : Fin m) (h : i < j) : C i j = 0 := by simp [C, h.not_gt, h.ne']
    have hCunit : IsUnit C := by
      rw [Matrix.isUnit_iff_isUnit_det, C.det_of_lowerTriangular (fun i j h => hzero i j h)]
      simp [hdiag]
    have hRow (i : Fin m) : (fun j : Earlier i => C i j) = r i := by
      funext j
      simp [C, j.property]
    have hDominance (i j : Fin m) (hj : j < i) (hd : ¬dom j i) : C i j = 0 := by
      simpa [C, hj] using (hCoord i ⟨j,hj⟩).mpr (hm i ⟨j,hj⟩ hd)
    have hVec (i j : Fin m) (hj : j < i) : (G *ᵥ C i) j = 0 := by
      have hh := matVec_earlier G i (C i) (hdiag i) (hzero i) ⟨j, hj⟩
      rw [hRow i, hSolve i] at hh
      simpa [leadingTarget] using hh
    refine ⟨C, ⟨hCunit, hdiag, hzero, hDominance, (row_orthog_iff G C hdiag hzero).mpr hVec⟩, ?_⟩
    intro D hD
    ext i j
    rcases lt_trichotomy j i with h | h | h
    · exact (congrFun (hForced hD i) ⟨j,h⟩).trans ((congrFun (hRow i) ⟨j,h⟩).symm)
    · subst j
      rw [hD.2.1, hdiag]
    · rw [hD.2.2.1 i j h, hzero i j h]

private theorem gram_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {w : Fin m → ℝ}
    (hA : IsUnit A) (hw : ∀ i, 0 < w i) : (gram A w).PosDef :=
  (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hA)

private theorem perturb_degree_two (m : ℕ → ℕ) (A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (dom : ∀ n, Fin (m n) → Fin (m n) → Prop) (w : ∀ n, Fin (m n) → ℝ)
    (one : Fin (m 1)) (twoOnes : Fin (m 2))
    (hA : ∀ n, IsUnit (A n)) (hw : ∀ n i, 0 < w n i) (hFam : admissibleFamily m A dom w)
    (hDom : ∀ i j, j < i → dom 2 j i) :
    ∃ v : ∀ n, Fin (m n) → ℝ,
      (∀ n i, 0 < v n i) ∧ admissibleFamily m A dom v ∧
      (∀ n, n ≠ 2 → v n = w n) ∧ v 2 twoOnes ≠ 2 * (v 1 one) ^ 2 := by
  let newDegree (j : Fin (m 2)) := if j = twoOnes then 4 * (w 1 one) ^ 2 else w 2 j
  let v := Function.update w 2 newDegree
  have hEq (n : ℕ) (hn : n ≠ 2) : v n = w n := Function.update_of_ne hn _ _
  have hTwo : v 2 = newDegree := Function.update_self _ _ _
  have hPos (n : ℕ) (j : Fin (m n)) : 0 < v n j := by
    by_cases hn : n = 2
    · subst n
      rw [hTwo]
      dsimp [newDegree]
      split_ifs
      · positivity [hw 1 one]
      · exact hw _ _
    · rw [hEq n hn]
      exact hw _ _
  refine ⟨v, hPos, ?_, hEq, ?_⟩
  · intro n
    by_cases hn : n = 2
    · subst n
      have h := (dominant_iff_minors _ (gram_pos (hA 2) (hPos 2)) (dom 2)).mpr
        (fun i j hj => False.elim (hj (hDom i j j.property)))
      exact h.exists
    · rw [hEq n hn]
      exact hFam n
  · rw [hTwo, hEq 1 (by decide)]
    simp only [newDegree, if_pos rfl]
    intro he
    nlinarith [sq_pos_of_pos (hw 1 one)]

theorem OMA.solution : type_of% @OMA.S_mo_420886.main := by
  refine ⟨?_, perturb_degree_two, ?_⟩
  · intro m A w dom hA hw
    exact dominant_iff_minors _ (gram_pos hA hw) dom
  · exact isClosed_eq continuous_snd (continuous_const.mul (continuous_fst.pow 2))
