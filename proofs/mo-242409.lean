import OMAStatements.S_mo_242409

namespace MO242409Proof

open OMA.S_mo_242409 Matrix Finset

lemma masked_apply {m n : ℕ} (C : Rect m n) (a : Fin m → Bool) (b : Fin n → Bool)
    (i : Fin m) (j : Fin n) :
    masked C a b i j = (sign (a i) + sign (b j)) * C i j := by
  simp only [masked, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
  ring

lemma sign_add_sign (u v : Bool) :
    sign u + sign v = if u = v then (if u then 2 else -2) else 0 := by
  cases u <;> cases v <;> simp [sign] <;> norm_num

lemma masked_eq_zero_of_ne {m n : ℕ} (C : Rect m n) (a : Fin m → Bool) (b : Fin n → Bool)
    {i : Fin m} {j : Fin n} (h : a i ≠ b j) :
    masked C a b i j = 0 := by
  rw [masked_apply, sign_add_sign, if_neg h, zero_mul]

lemma masked_abs_eq {m n : ℕ} (C : Rect m n) (a : Fin m → Bool) (b : Fin n → Bool)
    (i : Fin m) (j : Fin n) :
    |masked C a b i j| = if a i = b j then 2 * |C i j| else 0 := by
  rw [masked_apply, sign_add_sign]
  split_ifs with h1 h2
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · simp

lemma masked_ne_zero_iff {m n : ℕ} (C : Rect m n) (a : Fin m → Bool) (b : Fin n → Bool)
    (i : Fin m) (j : Fin n) :
    masked C a b i j ≠ 0 ↔ C i j ≠ 0 ∧ a i = b j := by
  rw [masked_apply, sign_add_sign]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

lemma op_nonneg {m n : ℕ} (D : Rect m n) : 0 ≤ op D :=
  norm_nonneg _

lemma op_eq_zero_iff {m n : ℕ} (D : Rect m n) : op D = 0 ↔ D = 0 := by
  simp only [op, norm_eq_zero]
  constructor
  · intro h
    ext i j
    have hx := congrArg (fun f => (f (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).ofLp i) h
    have hsum : (∑ k : Fin n, D i k * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) = D i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, _root_.zero_apply,
      PiLp.zero_apply] at hx
    simpa [hsum] using hx
  · intro h
    subst h
    simp

lemma op_pos_iff {m n : ℕ} (D : Rect m n) : 0 < op D ↔ D ≠ 0 :=
  (op_nonneg D).lt_iff_ne'.trans (not_congr (op_eq_zero_iff D))

lemma norm_toEuclideanLin_sq {m n : ℕ} (D : Rect m n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖D.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 =
      ∑ i : Fin m, (∑ j : Fin n, D i j * x.ofLp j) ^ 2 := by
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]

lemma op_le_of_row_dom {m n : ℕ} (D' D : Rect m n)
    (hdom : ∀ i : Fin m, (∀ j, D' i j = D i j) ∨ (∀ j, D' i j = -D i j) ∨ (∀ j, D' i j = 0)) :
    op D' ≤ op D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (op_nonneg D)
  intro x
  have hsq : ‖D'.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤
      ‖D.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 := by
    rw [norm_toEuclideanLin_sq, norm_toEuclideanLin_sq]
    apply Finset.sum_le_sum
    intro i _
    rcases hdom i with h | h | h
    · simp [h]
    · have : (∑ j : Fin n, D' i j * x.ofLp j) = -(∑ j : Fin n, D i j * x.ofLp j) := by
        simp [h, Finset.sum_neg_distrib]
      rw [this, neg_sq]
    · simp [h, sq_nonneg]
  have hle : ‖D'.toEuclideanLin.toContinuousLinearMap x‖ ≤
      ‖D.toEuclideanLin.toContinuousLinearMap x‖ := by
    nlinarith [norm_nonneg (D'.toEuclideanLin.toContinuousLinearMap x),
      norm_nonneg (D.toEuclideanLin.toContinuousLinearMap x)]
  exact hle.trans (ContinuousLinearMap.le_opNorm _ x)

lemma rowSigns_mixed {m n : ℕ} (C : Rect m n) (b : Fin n → Bool) (f : mixedRows C b → Bool)
    {i : Fin m} (hi : i ∈ mixedRows C b) :
    rowSigns C b f i = f ⟨i, hi⟩ := by
  classical
  simp [rowSigns, hi]

lemma masked_rowSigns_eq_zero_of_not_mixed {m n : ℕ} (C : Rect m n) (b : Fin n → Bool)
    (f : mixedRows C b → Bool) {i : Fin m} (hi : i ∉ mixedRows C b) (j : Fin n) :
    masked C (rowSigns C b f) b i j = 0 := by
  by_cases hC : C i j = 0
  · simp [masked_apply, hC]
  · apply masked_eq_zero_of_ne
    classical
    simp only [rowSigns, hi, ↓reduceDIte]
    by_cases htr : ∃ j', C i j' ≠ 0 ∧ b j' = true
    · rcases htr with ⟨j', hCj', hbj'⟩
      have hbj : b j = true := by
        by_contra hne
        apply hi
        simp only [mixedRows, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j', j, hCj', hC, by rw [hbj']; exact Ne.symm hne⟩
      rw [decide_eq_false (not_not.mpr ⟨j', hCj', hbj'⟩), hbj]
      decide
    · have hbj : b j = false := by
        cases h : b j
        · rfl
        · exact absurd ⟨j, hC, h⟩ htr
      rw [decide_eq_true htr, hbj]
      decide

lemma exists_plan_le {m n : ℕ} (C : Rect m n) (a : Fin m → Bool) (b : Fin n → Bool)
    (hpos : 0 < op (masked C a b)) :
    ∃ p : Plan C, 0 < cost C p ∧ cost C p ≤ op (masked C a b) := by
  let f : mixedRows C b → Bool := fun i => a i.1
  let D := masked C a b
  let D' := masked C (rowSigns C b f) b
  have hle' : op D' ≤ op D := by
    apply op_le_of_row_dom
    intro i
    by_cases hi : i ∈ mixedRows C b
    · left
      intro j
      simp [D', D, masked_apply, rowSigns_mixed C b f hi, f]
    · right; right
      intro j
      exact masked_rowSigns_eq_zero_of_not_mixed C b f hi j
  by_cases hD' : D' ≠ 0
  · refine ⟨.inr ⟨b, f⟩, ?_, hle'⟩
    exact (op_pos_iff D').mpr hD'
  · push Not at hD'
    have hDne : D ≠ 0 := (op_pos_iff D).mp hpos
    have hex : ∃ i j, D i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hDne (Matrix.ext fun i j => hall i j)
    rcases hex with ⟨i₀, j₀, hDij⟩
    have hCi₀j₀ : C i₀ j₀ ≠ 0 := ((masked_ne_zero_iff C a b i₀ j₀).mp hDij).1
    have hai₀ : a i₀ = b j₀ := ((masked_ne_zero_iff C a b i₀ j₀).mp hDij).2
    have hnotmix : i₀ ∉ mixedRows C b := by
      intro hmix
      have h0 : D' i₀ j₀ = 0 := congrFun (congrFun hD' i₀) j₀
      have heq : D' i₀ j₀ = D i₀ j₀ := by
        simp [D', D, masked_apply, rowSigns_mixed C b f hmix, f]
      exact hDij (heq.symm.trans h0)
    let D'' := masked C (fun t => decide (t = i₀)) (fun _ => true)
    refine ⟨.inl i₀, ?_, ?_⟩
    · rw [cost, op_pos_iff]
      intro h0
      have h0ij : D'' i₀ j₀ = 0 := congrFun (congrFun h0 i₀) j₀
      have hne : D'' i₀ j₀ ≠ 0 := by
        rw [masked_ne_zero_iff]
        exact ⟨hCi₀j₀, by simp⟩
      exact hne h0ij
    · change op D'' ≤ op D
      apply op_le_of_row_dom
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hsame : ∀ j, C i j ≠ 0 → b j = a i := by
          intro j hCij
          rw [hai₀]
          by_contra hne
          apply hnotmix
          simp only [mixedRows, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, j₀, hCij, hCi₀j₀, hne⟩
        cases ha : a i
        · right; left
          intro j
          by_cases hCij : C i j = 0
          · simp [D'', D, masked_apply, hCij]
          · have hbj : b j = false := (hsame j hCij).trans ha
            simp [D'', D, masked_apply, ha, hbj, sign]
            ring
        · left
          intro j
          by_cases hCij : C i j = 0
          · simp [D'', D, masked_apply, hCij]
          · have hbj : b j = true := (hsame j hCij).trans ha
            simp [D'', D, masked_apply, ha, hbj, sign]
      · right; right
        intro j
        exact masked_eq_zero_of_ne C _ _ (by simp [hi])

lemma prices_subset_values {m n : ℕ} (C : Rect m n) : prices C ⊆ values C := by
  rintro r ⟨hr, p, rfl⟩
  refine ⟨hr, ?_⟩
  cases p with
  | inl i => exact ⟨fun t => decide (t = i), fun _ => true, rfl⟩
  | inr bf => exact ⟨rowSigns C bf.1 bf.2, bf.1, rfl⟩

lemma isLeast_values_iff_prices {m n : ℕ} (C : Rect m n) (r : ℝ) :
    IsLeast (values C) r ↔ IsLeast (prices C) r := by
  constructor
  · rintro ⟨⟨hr, a, b, hab⟩, hmin⟩
    rcases exists_plan_le C a b (hab.symm ▸ hr) with ⟨p, hppos, hple⟩
    have hmem : cost C p ∈ values C := prices_subset_values C ⟨hppos, p, rfl⟩
    have hge : r ≤ cost C p := hmin hmem
    have heq : cost C p = r := le_antisymm (hab ▸ hple) hge
    exact ⟨⟨hr, p, heq⟩, fun x hx => hmin (prices_subset_values C hx)⟩
  · rintro ⟨hrp, hmin⟩
    refine ⟨prices_subset_values C hrp, ?_⟩
    rintro v ⟨hv, a, b, rfl⟩
    rcases exists_plan_le C a b hv with ⟨p, hppos, hple⟩
    exact (hmin ⟨hppos, p, rfl⟩).trans hple

lemma exists_isLeast_of_ne_zero {m n : ℕ} (C : Rect m n) (hC : C ≠ 0) :
    ∃ r, IsLeast (values C) r ∧ IsLeast (prices C) r := by
  have hfin : (values C).Finite := by
    refine (Set.finite_range (fun p : (Fin m → Bool) × (Fin n → Bool) =>
      op (masked C p.1 p.2))).subset ?_
    rintro r ⟨_, a, b, rfl⟩
    exact ⟨(a, b), rfl⟩
  have hne : (values C).Nonempty := by
    refine ⟨op (masked C (fun _ => true) (fun _ => true)), ?_, fun _ => true, fun _ => true, rfl⟩
    rw [op_pos_iff]
    intro h0
    apply hC
    ext i j
    have hij : masked C (fun _ => true) (fun _ => true) i j = 0 := congrFun (congrFun h0 i) j
    rw [masked_apply] at hij
    simp only [sign, ↓reduceIte] at hij
    simp only [Matrix.zero_apply]
    linarith
  let S := hfin.toFinset
  have hSne : S.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  refine ⟨S.min' hSne, ?_, ?_⟩
  · refine ⟨hfin.mem_toFinset.mp (Finset.min'_mem S hSne), ?_⟩
    intro x hx
    exact Finset.min'_le S x (hfin.mem_toFinset.mpr hx)
  · rw [← isLeast_values_iff_prices]
    refine ⟨hfin.mem_toFinset.mp (Finset.min'_mem S hSne), ?_⟩
    intro x hx
    exact Finset.min'_le S x (hfin.mem_toFinset.mpr hx)

lemma card_plan {m n : ℕ} (C : Rect m n) :
    Fintype.card (Plan C) = m + ∑ b : Fin n → Bool, 2 ^ (mixedRows C b).card := by
  simp [Plan, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_bool]

lemma two_le_op_of_ne_zero {m n : ℕ} (D : Rect m n)
    (hD2 : ∀ i j, D i j ≠ 0 → |D i j| = 2) {i₀ : Fin m} {j₀ : Fin n} (hij : D i₀ j₀ ≠ 0) :
    2 ≤ op D := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j₀ (1 : ℝ))
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have : (∑ j : Fin n, ‖(Pi.single j₀ (1 : ℝ) : Fin n → ℝ) j‖ ^ 2) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      simpa [v] using this
    nlinarith [norm_nonneg v]
  have hDv_sq : 4 ≤ ‖D.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 := by
    rw [norm_toEuclideanLin_sq]
    have hterm : (∑ j : Fin n, D i₀ j * v.ofLp j) ^ 2 = 4 := by
      have hsum : (∑ j : Fin n, D i₀ j * v.ofLp j) = D i₀ j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [v]
        · intro j _ hj; simp [v, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hsum, ← sq_abs, hD2 i₀ j₀ hij]
      norm_num
    rw [← hterm]
    exact Finset.single_le_sum (f := fun i : Fin m => (∑ j : Fin n, D i j * v.ofLp j) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
  have hDv : 2 ≤ ‖D.toEuclideanLin.toContinuousLinearMap v‖ := by
    nlinarith [norm_nonneg (D.toEuclideanLin.toContinuousLinearMap v)]
  have hle : ‖D.toEuclideanLin.toContinuousLinearMap v‖ ≤ op D * ‖v‖ :=
    ContinuousLinearMap.le_opNorm D.toEuclideanLin.toContinuousLinearMap v
  rw [hv_norm, mul_one] at hle
  exact hDv.trans hle

lemma two_sqrt_two_le_op_of_col {m n : ℕ} (D : Rect m n)
    (hD2 : ∀ i j, D i j ≠ 0 → |D i j| = 2)
    {i₁ i₂ : Fin m} {j₀ : Fin n} (hne : i₁ ≠ i₂) (h1 : D i₁ j₀ ≠ 0) (h2 : D i₂ j₀ ≠ 0) :
    2 * Real.sqrt 2 ≤ op D := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j₀ (1 : ℝ))
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have : (∑ j : Fin n, ‖(Pi.single j₀ (1 : ℝ) : Fin n → ℝ) j‖ ^ 2) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      simpa [v] using this
    nlinarith [norm_nonneg v]
  have hDv_sq : 8 ≤ ‖D.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 := by
    rw [norm_toEuclideanLin_sq]
    have hsum_apply : ∀ i : Fin m, (∑ j : Fin n, D i j * v.ofLp j) = D i j₀ := by
      intro i
      rw [Finset.sum_eq_single j₀]
      · simp [v]
      · intro j _ hj; simp [v, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    simp_rw [hsum_apply]
    have hsub : ({i₁, i₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (D i j₀))
    rw [Finset.sum_pair hne] at hle
    have sq1 : (D i₁ j₀) ^ 2 = 4 := by rw [← sq_abs, hD2 i₁ j₀ h1]; norm_num
    have sq2 : (D i₂ j₀) ^ 2 = 4 := by rw [← sq_abs, hD2 i₂ j₀ h2]; norm_num
    linarith
  have hle : ‖D.toEuclideanLin.toContinuousLinearMap v‖ ≤ op D * ‖v‖ :=
    ContinuousLinearMap.le_opNorm D.toEuclideanLin.toContinuousLinearMap v
  rw [hv_norm, mul_one] at hle
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hDv : 2 * Real.sqrt 2 ≤ ‖D.toEuclideanLin.toContinuousLinearMap v‖ := by
    nlinarith [norm_nonneg (D.toEuclideanLin.toContinuousLinearMap v), Real.sqrt_nonneg 2]
  exact hDv.trans hle

lemma two_sqrt_two_le_op_of_row {m n : ℕ} (D : Rect m n)
    (hD2 : ∀ i j, D i j ≠ 0 → |D i j| = 2)
    {i₀ : Fin m} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (h1 : D i₀ j₁ ≠ 0) (h2 : D i₀ j₂ ≠ 0) :
    2 * Real.sqrt 2 ≤ op D := by
  let w : Fin n → ℝ := fun j => if j = j₁ then D i₀ j₁ else if j = j₂ then D i₀ j₂ else 0
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have sq1 : (D i₀ j₁) ^ 2 = 4 := by rw [← sq_abs, hD2 i₀ j₁ h1]; norm_num
  have sq2 : (D i₀ j₂) ^ 2 = 4 := by rw [← sq_abs, hD2 i₀ j₂ h2]; norm_num
  have hv_sq : ‖v‖ ^ 2 = 8 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ j : Fin n, ‖w j‖ ^ 2) = (∑ j ∈ ({j₁, j₂} : Finset (Fin n)), ‖w j‖ ^ 2) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [w, hj.1, hj.2]
    change (∑ j : Fin n, ‖w j‖ ^ 2) = 8
    rw [hsum, Finset.sum_pair hne]
    simp only [w, ↓reduceIte, hne.symm, Real.norm_eq_abs, sq_abs]
    linarith
  have hv_norm : ‖v‖ = 2 * Real.sqrt 2 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
      ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [norm_nonneg v, Real.sqrt_nonneg 2]
  have hDv_sq : 64 ≤ ‖D.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 := by
    rw [norm_toEuclideanLin_sq]
    have hterm : (∑ j : Fin n, D i₀ j * v.ofLp j) = 8 := by
      change (∑ j : Fin n, D i₀ j * w j) = 8
      have hsum : (∑ j : Fin n, D i₀ j * w j) = ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), D i₀ j * w j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [w, hj.1, hj.2]
      rw [hsum, Finset.sum_pair hne]
      simp only [w, ↓reduceIte, hne.symm]
      nlinarith
    have hge := Finset.single_le_sum
      (f := fun i : Fin m => (∑ j : Fin n, D i j * v.ofLp j) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    rw [hterm] at hge
    linarith
  have hDv : 8 ≤ ‖D.toEuclideanLin.toContinuousLinearMap v‖ := by
    nlinarith [norm_nonneg (D.toEuclideanLin.toContinuousLinearMap v)]
  have hle : ‖D.toEuclideanLin.toContinuousLinearMap v‖ ≤ op D * (2 * Real.sqrt 2) := by
    rw [← hv_norm]
    exact ContinuousLinearMap.le_opNorm D.toEuclideanLin.toContinuousLinearMap v
  have hpos : 0 < 2 * Real.sqrt 2 := by positivity
  have h8 : 8 = (2 * Real.sqrt 2) * (2 * Real.sqrt 2) := by
    ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  nlinarith

lemma op_le_two_of_matching {m n : ℕ} (D : Rect m n)
    (hD2 : ∀ i j, D i j ≠ 0 → |D i j| = 2)
    (hrow : ∀ i j l, D i j ≠ 0 → D i l ≠ 0 → j = l)
    (hcol : ∀ i t j, D i j ≠ 0 → D t j ≠ 0 → i = t) :
    op D ≤ 2 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hsq : ‖D.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [norm_toEuclideanLin_sq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    norm_num
    let S : Finset (Fin m) := Finset.univ.filter fun i => ∃ j : Fin n, D i j ≠ 0
    have hsumS : (∑ i : Fin m, (∑ j : Fin n, D i j * x.ofLp j) ^ 2) =
        ∑ i ∈ S, (∑ j : Fin n, D i j * x.ofLp j) ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hi
      simp [hi]
    rw [hsumS, ← Finset.sum_attach S]
    let colOf : {i : Fin m // i ∈ S} → Fin n := fun i =>
      (Finset.mem_filter.mp i.2).2.choose
    have hcolOf_ne : ∀ i : {i : Fin m // i ∈ S}, D i.1 (colOf i) ≠ 0 := fun i =>
      (Finset.mem_filter.mp i.2).2.choose_spec
    have hterm : ∀ i ∈ S.attach, (∑ j : Fin n, D i.1 j * x.ofLp j) ^ 2 =
        4 * (x.ofLp (colOf i)) ^ 2 := by
      intro i _
      have hne := hcolOf_ne i
      have hsum : (∑ j : Fin n, D i.1 j * x.ofLp j) = D i.1 (colOf i) * x.ofLp (colOf i) := by
        rw [Finset.sum_eq_single (colOf i)]
        · intro j _ hj
          have h0 : D i.1 j = 0 := by
            by_contra hDj
            exact hj (hrow i.1 j (colOf i) hDj hne)
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, mul_pow, ← sq_abs (D i.1 (colOf i)), hD2 i.1 (colOf i) hne]
      norm_num
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hinj : ∀ a ∈ S.attach, ∀ b ∈ S.attach, colOf a = colOf b → a = b := by
      intro a _ b _ heq
      have h1 := hcolOf_ne a
      have h2 := hcolOf_ne b
      rw [heq] at h1
      exact Subtype.ext (hcol a.1 b.1 (colOf b) h1 h2)
    have hle_sum : (∑ i ∈ S.attach, (x.ofLp (colOf i)) ^ 2) ≤
        ∑ j : Fin n, (x.ofLp j) ^ 2 := by
      have himg : (∑ j ∈ S.attach.image colOf, (x.ofLp j) ^ 2) =
          ∑ i ∈ S.attach, (x.ofLp (colOf i)) ^ 2 :=
        Finset.sum_image (f := fun j => (x.ofLp j) ^ 2) hinj
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)
    linarith
  nlinarith [norm_nonneg (D.toEuclideanLin.toContinuousLinearMap x), norm_nonneg x]

lemma unit_dichotomy {m n : ℕ} (C : Rect m n)
    (hunit : ∀ i j, C i j ≠ 0 → |C i j| = 1) :
    (IsLeast (values C) 2 ↔ matchingCut C) ∧
      ∀ r ∈ values C, r = 2 ∨ 2 * Real.sqrt 2 ≤ r := by
  have hmasked2 : ∀ a b i j, masked C a b i j ≠ 0 → |masked C a b i j| = 2 := by
    intro a b i j hne
    rcases (masked_ne_zero_iff C a b i j).mp hne with ⟨hC, hab⟩
    rw [masked_abs_eq, if_pos hab, hunit i j hC, mul_one]
  have hdich : ∀ r ∈ values C, r = 2 ∨ 2 * Real.sqrt 2 ≤ r := by
    rintro r ⟨hrpos, a, b, rfl⟩
    let D := masked C a b
    have hDne : D ≠ 0 := (op_pos_iff D).mp hrpos
    have hex : ∃ i j, D i j ≠ 0 := by
      by_contra h; push Not at h; exact hDne (Matrix.ext fun i j => h i j)
    rcases hex with ⟨i₀, j₀, hDij⟩
    by_cases hrow : ∀ i j l, D i j ≠ 0 → D i l ≠ 0 → j = l
    · by_cases hcol : ∀ i t j, D i j ≠ 0 → D t j ≠ 0 → i = t
      · left
        exact le_antisymm (op_le_two_of_matching D (hmasked2 a b) hrow hcol)
          (two_le_op_of_ne_zero D (hmasked2 a b) hDij)
      · right
        push Not at hcol
        rcases hcol with ⟨i₁, i₂, j, h1, h2, hne⟩
        exact two_sqrt_two_le_op_of_col D (hmasked2 a b) hne h1 h2
    · right
      push Not at hrow
      rcases hrow with ⟨i, j₁, j₂, h1, h2, hne⟩
      exact two_sqrt_two_le_op_of_row D (hmasked2 a b) hne h1 h2
  have hge2 : ∀ r ∈ values C, 2 ≤ r := by
    intro r hr
    rcases hdich r hr with rfl | h
    · exact le_rfl
    · have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
  refine ⟨?_, hdich⟩
  constructor
  · rintro ⟨⟨_, a, b, hab⟩, _⟩
    let D := masked C a b
    have hDne : D ≠ 0 := (op_pos_iff D).mp (hab.symm ▸ (by norm_num : (0 : ℝ) < 2))
    have hlt : op D < 2 * Real.sqrt 2 := by
      rw [hab]
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hrow : ∀ i j l, D i j ≠ 0 → D i l ≠ 0 → j = l := by
      intro i j l h1 h2
      by_contra hne
      exact not_le_of_gt hlt (two_sqrt_two_le_op_of_row D (hmasked2 a b) hne h1 h2)
    have hcol : ∀ i t j, D i j ≠ 0 → D t j ≠ 0 → i = t := by
      intro i t j h1 h2
      by_contra hne
      exact not_le_of_gt hlt (two_sqrt_two_le_op_of_col D (hmasked2 a b) hne h1 h2)
    have hex : ∃ i j, D i j ≠ 0 := by
      by_contra h; push Not at h; exact hDne (Matrix.ext fun i j => h i j)
    refine ⟨fun i => !(a i), b, ?_, ?_, ?_⟩
    · rcases hex with ⟨i, j, hij⟩
      rcases (masked_ne_zero_iff C a b i j).mp hij with ⟨hC, heq⟩
      exact ⟨i, j, hC, by simp [heq]⟩
    · intro i j l h1 h2
      apply hrow i j l
      · rw [masked_ne_zero_iff]; exact ⟨h1.1, by cases ha : a i <;> cases hb : b j <;> simp_all [crosses]⟩
      · rw [masked_ne_zero_iff]; exact ⟨h2.1, by cases ha : a i <;> cases hb : b l <;> simp_all [crosses]⟩
    · intro i t j h1 h2
      apply hcol i t j
      · rw [masked_ne_zero_iff]; exact ⟨h1.1, by cases ha : a i <;> cases hb : b j <;> simp_all [crosses]⟩
      · rw [masked_ne_zero_iff]; exact ⟨h2.1, by cases ha : a t <;> cases hb : b j <;> simp_all [crosses]⟩
  · rintro ⟨a', b, ⟨i₀, j₀, hcross₀⟩, hrow', hcol'⟩
    let a : Fin m → Bool := fun i => !(a' i)
    let D := masked C a b
    have hiff : ∀ i j, D i j ≠ 0 ↔ crosses C a' b i j := by
      intro i j
      rw [masked_ne_zero_iff]
      simp only [crosses, a]
      cases a' i <;> cases b j <;> simp
    have hD0 : D i₀ j₀ ≠ 0 := (hiff i₀ j₀).mpr hcross₀
    have hrow : ∀ i j l, D i j ≠ 0 → D i l ≠ 0 → j = l := fun i j l h1 h2 =>
      hrow' i j l ((hiff i j).mp h1) ((hiff i l).mp h2)
    have hcol : ∀ i t j, D i j ≠ 0 → D t j ≠ 0 → i = t := fun i t j h1 h2 =>
      hcol' i t j ((hiff i j).mp h1) ((hiff t j).mp h2)
    have hop2 : op D = 2 :=
      le_antisymm (op_le_two_of_matching D (hmasked2 a b) hrow hcol)
        (two_le_op_of_ne_zero D (hmasked2 a b) hD0)
    exact ⟨⟨by norm_num, a, b, hop2⟩, hge2⟩

lemma exampleMatrix_unit (i : Fin 8) (j : Fin 4) (h : exampleMatrix i j ≠ 0) :
    |exampleMatrix i j| = 1 := by
  simp only [exampleMatrix, Matrix.map_apply, eq_intCast] at h ⊢
  fin_cases i <;> fin_cases j <;> simp [exampleInt] at h ⊢

lemma exampleMatrix_matchingCut : matchingCut exampleMatrix := by
  let a : Fin 8 → Bool := ![true, true, false, false, true, true, false, false]
  let b : Fin 4 → Bool := ![true, true, false, false]
  refine ⟨a, b, ?_, ?_, ?_⟩
  · refine ⟨4, 2, ?_, by decide⟩
    simp [exampleMatrix, exampleInt]
  · intro i j l h1 h2
    simp only [crosses, exampleMatrix, Matrix.map_apply, eq_intCast, Int.cast_ne_zero] at h1 h2
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [exampleInt, a, b] at h1 h2 ⊢
  · intro i t j h1 h2
    simp only [crosses, exampleMatrix, Matrix.map_apply, eq_intCast, Int.cast_ne_zero] at h1 h2
    fin_cases i <;> fin_cases t <;> fin_cases j <;> simp [exampleInt, a, b] at h1 h2 ⊢

def mixedCount (x y z w : Bool) : ℕ :=
  (if x ≠ y then 2 else 0) + (if z ≠ w then 2 else 0) +
    (if x ≠ z then 2 else 0) + (if y ≠ w then 2 else 0)

lemma mixedRow_iff_exampleMatrix (b : Fin 4 → Bool) (i : Fin 8) :
    i ∈ mixedRows exampleMatrix b ↔
      match i with
      | ⟨0, _⟩ => b 0 ≠ b 1
      | ⟨1, _⟩ => b 0 ≠ b 1
      | ⟨2, _⟩ => b 2 ≠ b 3
      | ⟨3, _⟩ => b 2 ≠ b 3
      | ⟨4, _⟩ => b 0 ≠ b 2
      | ⟨5, _⟩ => b 1 ≠ b 3
      | ⟨6, _⟩ => b 0 ≠ b 2
      | ⟨7, _⟩ => b 1 ≠ b 3 := by
  have hmem : i ∈ mixedRows exampleMatrix b ↔
      ∃ j l : Fin 4, exampleInt i j ≠ 0 ∧ exampleInt i l ≠ 0 ∧ b j ≠ b l := by
    classical
    unfold mixedRows
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, exampleMatrix, Matrix.map_apply, eq_intCast,
      Int.cast_ne_zero]
  rw [hmem]
  fin_cases i
  · constructor
    · rintro ⟨j, l, hj, hl, hne⟩
      fin_cases j <;> fin_cases l <;> simp [exampleInt] at hj hl hne ⊢
      · exact hne
      · exact Ne.symm hne
    · intro h; exact ⟨0, 1, by simp [exampleInt], by simp [exampleInt], h⟩
  · constructor
    · rintro ⟨j, l, hj, hl, hne⟩
      fin_cases j <;> fin_cases l <;> simp [exampleInt] at hj hl hne ⊢
      · exact hne
      · exact Ne.symm hne
    · intro h; exact ⟨0, 1, by simp [exampleInt], by simp [exampleInt], h⟩
  · constructor
    · rintro ⟨j, l, hj, hl, hne⟩
      fin_cases j <;> fin_cases l <;> simp [exampleInt] at hj hl hne ⊢
      · exact hne
      · exact Ne.symm hne
    · intro h; exact ⟨2, 3, by simp [exampleInt], by simp [exampleInt], h⟩
  · constructor
    · rintro ⟨j, l, hj, hl, hne⟩
      fin_cases j <;> fin_cases l <;> simp [exampleInt] at hj hl hne ⊢
      · exact hne
      · exact Ne.symm hne
    · intro h; exact ⟨2, 3, by simp [exampleInt], by simp [exampleInt], h⟩
  · constructor
    · rintro ⟨j, l, hj, hl, hne⟩
      fin_cases j <;> fin_cases l <;> simp [exampleInt] at hj hl hne ⊢
      · exact hne
      · exact Ne.symm hne
    · intro h; exact ⟨0, 2, by simp [exampleInt], by simp [exampleInt], h⟩
  · constructor
    · rintro ⟨j, l, hj, hl, hne⟩
      fin_cases j <;> fin_cases l <;> simp [exampleInt] at hj hl hne ⊢
      · exact hne
      · exact Ne.symm hne
    · intro h; exact ⟨1, 3, by simp [exampleInt], by simp [exampleInt], h⟩
  · constructor
    · rintro ⟨j, l, hj, hl, hne⟩
      fin_cases j <;> fin_cases l <;> simp [exampleInt] at hj hl hne ⊢
      · exact hne
      · exact Ne.symm hne
    · intro h; exact ⟨0, 2, by simp [exampleInt], by simp [exampleInt], h⟩
  · constructor
    · rintro ⟨j, l, hj, hl, hne⟩
      fin_cases j <;> fin_cases l <;> simp [exampleInt] at hj hl hne ⊢
      · exact hne
      · exact Ne.symm hne
    · intro h; exact ⟨1, 3, by simp [exampleInt], by simp [exampleInt], h⟩

lemma card_mixedRows_exampleMatrix (b : Fin 4 → Bool) :
    (mixedRows exampleMatrix b).card = mixedCount (b 0) (b 1) (b 2) (b 3) := by
  classical
  have hcard : (mixedRows exampleMatrix b).card =
      ∑ i : Fin 8, if i ∈ mixedRows exampleMatrix b then 1 else 0 := by
    simp
  rw [hcard, Fin.sum_univ_eight]
  simp only [mixedRow_iff_exampleMatrix, mixedCount]
  cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> decide

lemma card_plan_exampleMatrix : Fintype.card (Plan exampleMatrix) = 714 := by
  rw [card_plan]
  simp_rw [card_mixedRows_exampleMatrix]
  let e : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun b => (b 0, b 1, b 2, b 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun b => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨x, y, z, w⟩ => rfl }
  have hsum : (∑ b : Fin 4 → Bool, 2 ^ mixedCount (b 0) (b 1) (b 2) (b 3)) =
      ∑ t : Bool × Bool × Bool × Bool, 2 ^ mixedCount t.1 t.2.1 t.2.2.1 t.2.2.2 :=
    Fintype.sum_equiv e _ _ (fun b => rfl)
  rw [hsum]
  simp [Fintype.sum_prod_type, mixedCount]

end MO242409Proof

theorem OMA.solution : type_of% @OMA.S_mo_242409.main := by
  refine ⟨fun m n C => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact MO242409Proof.isLeast_values_iff_prices C
  · exact MO242409Proof.exists_isLeast_of_ne_zero C
  · exact MO242409Proof.card_plan C
  · exact MO242409Proof.unit_dichotomy C
  · exact ((MO242409Proof.unit_dichotomy _ MO242409Proof.exampleMatrix_unit).1).mpr
      MO242409Proof.exampleMatrix_matchingCut
  · exact MO242409Proof.card_plan_exampleMatrix
