import OMAStatements.S_mo_207983

open scoped Matrix

private lemma det_one_sub_vecMulVec {n : ℕ} (a b : Fin n → ℝ) :
    (1 - Matrix.vecMulVec a b).det = 1 - dotProduct b a := by
  let M₁ : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => -(a i)
  let M₂ : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => b j
  have hM : (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.vecMulVec a b = 1 + M₁ * M₂ := by
    ext i j
    simp [M₁, M₂, Matrix.mul_apply, Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [hM, Matrix.det_one_add_mul_comm M₁ M₂, Matrix.det_fin_one]
  simp [M₁, M₂, Matrix.mul_apply, dotProduct, sub_eq_add_neg]

private lemma det_diag_add_vecMulVec {n : ℕ} (d c : Fin n → ℝ) (t : ℝ)
    (ht : ∀ i, t ≠ d i) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ) - (Matrix.diagonal d + Matrix.vecMulVec c c)).det =
      (∏ i, (t - d i)) * (1 - ∑ i, c i ^ 2 / (t - d i)) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => t - d i
  have hfact :
      t • (1 : Matrix (Fin n) (Fin n) ℝ) - (Matrix.diagonal d + Matrix.vecMulVec c c) =
        D * (1 - Matrix.vecMulVec (fun i => c i / (t - d i)) c) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec]
    ext i j
    have hne : t - d i ≠ 0 := sub_ne_zero.mpr (ht i)
    by_cases hij : i = j
    · subst hij
      simp [D, Matrix.mulVec_diagonal, Matrix.vecMulVec_apply, mul_div_cancel₀ _ hne]
      ring
    · simp [D, hij, Matrix.mulVec_diagonal, Matrix.vecMulVec_apply, mul_div_cancel₀ _ hne]
  rw [hfact, Matrix.det_mul, Matrix.det_diagonal, det_one_sub_vecMulVec]
  congr 1
  simp only [dotProduct, sq, mul_div_assoc']

private lemma charpoly_diag_add_vecMulVec {n : ℕ} (d c : Fin n → ℝ) :
    (Matrix.diagonal d + Matrix.vecMulVec c c).charpoly =
      (∏ i, (Polynomial.X - Polynomial.C (d i))) -
        ∑ i, Polynomial.C (c i ^ 2) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j)) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hfin : (Set.range d).Finite := Set.finite_range d
  refine hfin.infinite_compl.mono fun t ht => ?_
  have ht' : ∀ i, t ≠ d i := fun i h => ht ⟨i, h.symm⟩
  show Polynomial.eval t (Matrix.diagonal d + Matrix.vecMulVec c c).charpoly =
    Polynomial.eval t ((∏ i, (Polynomial.X - Polynomial.C (d i))) -
      ∑ i, Polynomial.C (c i ^ 2) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j)))
  rw [Matrix.eval_charpoly, show Matrix.scalar (Fin n) t = t • (1 : Matrix (Fin n) (Fin n) ℝ) by
    ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]]
  rw [det_diag_add_vecMulVec d c t ht']
  simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : t - d i ≠ 0 := sub_ne_zero.mpr (ht' i)
  have hprod : (∏ j, (t - d j)) = (t - d i) * ∏ j ∈ Finset.univ.erase i, (t - d j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => t - d j) (Finset.mem_univ i)).symm
  rw [hprod]
  field_simp

private lemma conj_by_orth {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℝ) (v d : Fin n → ℝ)
    (hU : Uᵀ * U = 1) (hUAU : Uᵀ * A * U = Matrix.diagonal d) :
    let B := A + Matrix.vecMulVec v v
    let c := Uᵀ.mulVec v
    (∀ t : ℝ, (t • (1 : Matrix (Fin n) (Fin n) ℝ) - B).det =
      (t • (1 : Matrix (Fin n) (Fin n) ℝ) - (Matrix.diagonal d + Matrix.vecMulVec c c)).det) ∧
    B.charpoly = (Matrix.diagonal d + Matrix.vecMulVec c c).charpoly := by
  intro B c
  have hUBU : Uᵀ * B * U = Matrix.diagonal d + Matrix.vecMulVec c c := by
    have hV : Uᵀ * Matrix.vecMulVec v v * U = Matrix.vecMulVec c c := by
      rw [Matrix.mul_assoc, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec]
      congr 1
      ext j
      simp [c, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    calc
      Uᵀ * B * U = Uᵀ * A * U + Uᵀ * Matrix.vecMulVec v v * U := by
        simp [B, mul_add, add_mul]
      _ = Matrix.diagonal d + Matrix.vecMulVec c c := by rw [hUAU, hV]
  have hdet : ∀ t : ℝ,
      (t • (1 : Matrix (Fin n) (Fin n) ℝ) - B).det =
        (t • (1 : Matrix (Fin n) (Fin n) ℝ) - (Matrix.diagonal d + Matrix.vecMulVec c c)).det := by
    intro t
    have hconj :
        Uᵀ * (t • (1 : Matrix (Fin n) (Fin n) ℝ) - B) * U =
          t • (1 : Matrix (Fin n) (Fin n) ℝ) - (Matrix.diagonal d + Matrix.vecMulVec c c) := by
      rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, hUBU]
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hmul : U.det * (t • (1 : Matrix (Fin n) (Fin n) ℝ) - B).det * U.det =
        (U.det * U.det) * (t • (1 : Matrix (Fin n) (Fin n) ℝ) - B).det := by ring
    rw [hmul]
    have h1 : U.det * U.det = 1 := by
      have := congr_arg Matrix.det hU
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    rw [h1, one_mul]
  refine ⟨hdet, Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ => ?_)⟩
  show Polynomial.eval t B.charpoly =
    Polynomial.eval t (Matrix.diagonal d + Matrix.vecMulVec c c).charpoly
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, show Matrix.scalar (Fin n) t =
    t • (1 : Matrix (Fin n) (Fin n) ℝ) by
      ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]]
  exact hdet t

private lemma strictMono_eq_monotone_of_roots {n : ℕ} (r μ : Fin n → ℝ)
    (hr : StrictMono r) (hμ : Monotone μ)
    (hroots : ∀ k, (∏ i, (Polynomial.X - Polynomial.C (μ i))).eval (r k) = 0) :
    r = μ := by
  have himg_sub : Finset.image r Finset.univ ⊆ Finset.image μ Finset.univ := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    rcases hx with ⟨k, _, rfl⟩
    have hk := hroots k
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, (sub_eq_zero.mp hi).symm⟩
  have hcard : (Finset.image μ Finset.univ).card ≤ (Finset.image r Finset.univ).card := by
    rw [Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_image_le).trans (by simp)
  have himg_eq : Finset.image r Finset.univ = Finset.image μ Finset.univ :=
    Finset.eq_of_subset_of_card_le himg_sub hcard
  have hμ_inj : Function.Injective μ := by
    have hcard_μ : (Finset.image μ Finset.univ).card = (Finset.univ : Finset (Fin n)).card := by
      rw [← himg_eq, Finset.card_image_of_injective _ hr.injective]
    intro x y hxy
    exact Finset.card_image_iff.mp hcard_μ (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hμ_strict : StrictMono μ := hμ.strictMono_of_injective hμ_inj
  have hnat : ∀ m (hm : m < n), r ⟨m, hm⟩ = μ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hmem1 : r ⟨m, hm⟩ ∈ Finset.image μ Finset.univ := by
        rw [← himg_eq]
        exact Finset.mem_image_of_mem r (Finset.mem_univ _)
      rcases Finset.mem_image.mp hmem1 with ⟨j, _, hj⟩
      have hmj : m ≤ j.1 := by
        by_contra hlt
        have hlt' : j.1 < m := Nat.lt_of_not_ge hlt
        have heq := ih j.1 hlt' j.2
        have h1 : r ⟨j.1, j.2⟩ < r ⟨m, hm⟩ := hr (Fin.mk_lt_mk.mpr hlt')
        rw [heq, hj] at h1
        exact lt_irrefl _ h1
      have hmem2 : μ ⟨m, hm⟩ ∈ Finset.image r Finset.univ := by
        rw [himg_eq]
        exact Finset.mem_image_of_mem μ (Finset.mem_univ _)
      rcases Finset.mem_image.mp hmem2 with ⟨i, _, hi⟩
      have hmi : m ≤ i.1 := by
        by_contra hlt
        have hlt' : i.1 < m := Nat.lt_of_not_ge hlt
        have heq := ih i.1 hlt' i.2
        have h1 : μ ⟨i.1, i.2⟩ < μ ⟨m, hm⟩ := hμ_strict (Fin.mk_lt_mk.mpr hlt')
        rw [← heq, hi] at h1
        exact lt_irrefl _ h1
      have hrle : r ⟨m, hm⟩ ≤ μ ⟨m, hm⟩ := by
        rw [← hi]
        exact hr.monotone (Fin.mk_le_mk.mpr hmi)
      have hμle : μ ⟨m, hm⟩ ≤ r ⟨m, hm⟩ := by
        rw [← hj]
        exact hμ_strict.monotone (Fin.mk_le_mk.mpr hmj)
      exact le_antisymm hrle hμle
  ext k
  exact hnat k.1 k.2

private lemma exists_root_Ioo_of_mul_neg (p : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (hs : p.eval a * p.eval b < 0) : ∃ r ∈ Set.Ioo a b, p.eval r = 0 := by
  have ha0 : p.eval a ≠ 0 := left_ne_zero_of_mul (ne_of_lt hs)
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · have hb : 0 < p.eval b := by nlinarith
    exact intermediate_value_Ioo hab.le p.continuous.continuousOn ⟨ha, hb⟩
  · have hb : p.eval b < 0 := by nlinarith
    have hmem : (0 : ℝ) ∈ Set.Ioo ((-p).eval a) ((-p).eval b) := by
      simp only [Polynomial.eval_neg, Set.mem_Ioo]
      exact ⟨by linarith, by linarith⟩
    rcases intermediate_value_Ioo hab.le (-p).continuous.continuousOn hmem with ⟨r, hr, hpr⟩
    refine ⟨r, hr, ?_⟩
    simpa [Polynomial.eval_neg] using hpr

private lemma interlacing_and_bounds {n : ℕ} (lam μ c : Fin n → ℝ)
    (hlam : StrictMono lam) (hc : ∀ i, c i ≠ 0) (hμ : Monotone μ)
    (hchar : (∏ i, (Polynomial.X - Polynomial.C (μ i))) =
      (∏ i, (Polynomial.X - Polynomial.C (lam i))) -
        ∑ i, Polynomial.C (c i ^ 2) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam j))) :
    (∀ k : Fin n, lam k < μ k) ∧
    (∀ (k : Fin n) (hk : k.1 + 1 < n), μ k < lam ⟨k.1 + 1, hk⟩) ∧
    (∀ k : Fin n, ∑ j, c j ^ 2 / (μ k - lam j) = 1) ∧
    (∀ (k : Fin n) (hk : k.1 + 1 < n),
      min ((lam ⟨k.1 + 1, hk⟩ - lam k) / 2)
        (c k ^ 2 / (1 + 2 * (∑ j ∈ Finset.Ioi k, c j ^ 2) /
          (lam ⟨k.1 + 1, hk⟩ - lam k))) ≤ μ k - lam k) ∧
    (∀ k : Fin n, k.1 + 1 = n → c k ^ 2 ≤ μ k - lam k) := by
  set pB : Polynomial ℝ := ∏ i, (Polynomial.X - Polynomial.C (μ i))
  have hpB_eval : ∀ k : Fin n,
      pB.eval (lam k) = -(c k ^ 2) * ∏ j ∈ Finset.univ.erase k, (lam k - lam j) := by
    intro k
    rw [hchar]
    simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hprod0 : (∏ i, (lam k - lam i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    have hsum :
        ∑ i, c i ^ 2 * ∏ j ∈ Finset.univ.erase i, (lam k - lam j) =
          c k ^ 2 * ∏ j ∈ Finset.univ.erase k, (lam k - lam j) := by
      refine Finset.sum_eq_single k (fun i _ hik => ?_) (fun hk => (hk (Finset.mem_univ k)).elim)
      have h0 : ∏ j ∈ Finset.univ.erase i, (lam k - lam j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) (sub_self _)
      rw [h0, mul_zero]
    rw [hprod0, hsum, zero_sub, neg_mul]
  have herase_split : ∀ k : Fin n,
      Finset.univ.erase k = Finset.Iio k ∪ Finset.Ioi k := by
    intro k
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
  have hdisj : ∀ k : Fin n, Disjoint (Finset.Iio k) (Finset.Ioi k) := by
    intro k
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Iio] at hj1
    rw [Finset.mem_Ioi] at hj2
    exact lt_asymm hj1 hj2
  have hsign : ∀ k : Fin n,
      ∃ pos : ℝ, 0 < pos ∧ pB.eval (lam k) = (-1 : ℝ) ^ ((Finset.Ioi k).card + 1) * pos := by
    intro k
    rw [hpB_eval k, herase_split k, Finset.prod_union (hdisj k)]
    have hIio : 0 < ∏ j ∈ Finset.Iio k, (lam k - lam j) := by
      refine Finset.prod_pos fun j hj => ?_
      exact sub_pos.mpr (hlam (Finset.mem_Iio.mp hj))
    have hIoi_eq :
        ∏ j ∈ Finset.Ioi k, (lam k - lam j) =
          (-1 : ℝ) ^ (Finset.Ioi k).card * ∏ j ∈ Finset.Ioi k, (lam j - lam k) := by
      calc
        ∏ j ∈ Finset.Ioi k, (lam k - lam j)
            = ∏ j ∈ Finset.Ioi k, -(lam j - lam k) := by
              refine Finset.prod_congr rfl fun j _ => by ring
        _ = (-1 : ℝ) ^ (Finset.Ioi k).card * ∏ j ∈ Finset.Ioi k, (lam j - lam k) := by
              rw [Finset.prod_neg]
    have hIoi : 0 < ∏ j ∈ Finset.Ioi k, (lam j - lam k) := by
      refine Finset.prod_pos fun j hj => ?_
      exact sub_pos.mpr (hlam (Finset.mem_Ioi.mp hj))
    have hc2 : 0 < c k ^ 2 := sq_pos_of_ne_zero (hc k)
    refine ⟨c k ^ 2 * ((∏ j ∈ Finset.Iio k, (lam k - lam j)) *
        (∏ j ∈ Finset.Ioi k, (lam j - lam k))), by positivity, ?_⟩
    rw [hIoi_eq, pow_succ]
    ring
  have hroot_step : ∀ (k : Fin n) (hk : k.1 + 1 < n),
      ∃ r ∈ Set.Ioo (lam k) (lam ⟨k.1 + 1, hk⟩), pB.eval r = 0 := by
    intro k hk
    let k1 : Fin n := ⟨k.1 + 1, hk⟩
    have hlt : lam k < lam k1 := hlam (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
    rcases hsign k with ⟨p1, hp1, heq1⟩
    rcases hsign k1 with ⟨p2, hp2, heq2⟩
    have hcard_Ioi : (Finset.Ioi k).card = (Finset.Ioi k1).card + 1 := by
      have hins : Finset.Ioi k = insert k1 (Finset.Ioi k1) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, k1]
        omega
      rw [hins, Finset.card_insert_of_notMem]
      simp [k1]
    have hmul_neg : pB.eval (lam k) * pB.eval (lam k1) < 0 := by
      rw [heq1, heq2, hcard_Ioi]
      have hpow :
          ((-1 : ℝ) ^ ((Finset.Ioi k1).card + 1 + 1) * p1) *
            ((-1 : ℝ) ^ ((Finset.Ioi k1).card + 1) * p2) =
              -(((-1 : ℝ) ^ ((Finset.Ioi k1).card + 1)) ^ 2 * (p1 * p2)) := by
        rw [pow_succ]
        ring
      rw [hpow]
      have hsq1 : ((-1 : ℝ) ^ ((Finset.Ioi k1).card + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hsq1, one_mul]
      nlinarith
    exact exists_root_Ioo_of_mul_neg pB hlt hmul_neg
  have hroot_last : ∀ (k : Fin n), k.1 + 1 = n →
      ∃ r ∈ Set.Ioo (lam k) (max (lam k) (μ k) + 1), pB.eval r = 0 := by
    intro k hk
    let M := max (lam k) (μ k) + 1
    have hlt : lam k < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hIoi_empty : Finset.Ioi k = ∅ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
      omega
    rcases hsign k with ⟨p1, hp1, heq1⟩
    rw [hIoi_empty, Finset.card_empty, zero_add, pow_one] at heq1
    have hpa : pB.eval (lam k) < 0 := by linarith
    have hpM : 0 < pB.eval M := by
      simp only [pB, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_pos fun i _ => ?_
      have hi : μ i ≤ μ k := hμ (Fin.le_def.mpr (by omega))
      have hkM : μ k < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
      linarith
    exact exists_root_Ioo_of_mul_neg pB hlt (mul_neg_of_neg_of_pos hpa hpM)
  have hall : ∀ k : Fin n, ∃ r, lam k < r ∧
      (∀ hk : k.1 + 1 < n, r < lam ⟨k.1 + 1, hk⟩) ∧ pB.eval r = 0 := by
    intro k
    by_cases hk : k.1 + 1 < n
    · rcases hroot_step k hk with ⟨r, ⟨h1, h2⟩, hr0⟩
      exact ⟨r, h1, fun _ => h2, hr0⟩
    · have hk_eq : k.1 + 1 = n := by omega
      rcases hroot_last k hk_eq with ⟨r, ⟨h1, _⟩, hr0⟩
      exact ⟨r, h1, fun hk' => absurd hk' hk, hr0⟩
  choose r hr_gt hr_lt hr0 using hall
  have hr_strict : StrictMono r := by
    intro i j hij
    have hi_lt : i.1 + 1 < n := by omega
    have h1 := hr_lt i hi_lt
    have h2 : lam ⟨i.1 + 1, hi_lt⟩ ≤ lam j := hlam.monotone (Fin.mk_le_mk.mpr (by omega))
    exact lt_of_lt_of_le h1 (le_trans h2 (hr_gt j).le)
  have hr_eq_μ : r = μ := strictMono_eq_monotone_of_roots r μ hr_strict hμ hr0
  have hlt1 : ∀ k : Fin n, lam k < μ k := fun k => by rw [← hr_eq_μ]; exact hr_gt k
  have hlt2 : ∀ (k : Fin n) (hk : k.1 + 1 < n), μ k < lam ⟨k.1 + 1, hk⟩ := fun k hk => by
    rw [← hr_eq_μ]; exact hr_lt k hk
  have hsec : ∀ k : Fin n, ∑ j, c j ^ 2 / (μ k - lam j) = 1 := by
    intro k
    have hne : ∀ j, μ k ≠ lam j := by
      intro j
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · have hk1 : k.1 + 1 < n := by omega
        have hlt_lam : lam ⟨k.1 + 1, hk1⟩ ≤ lam j := hlam.monotone (Fin.mk_le_mk.mpr (by omega))
        exact ne_of_lt (lt_of_lt_of_le (hlt2 k hk1) hlt_lam)
      · exact ne_of_gt (hlt1 k)
      · exact ne_of_gt (lt_trans (hlam hjk) (hlt1 k))
    have hev0 : pB.eval (μ k) = 0 := by rw [← hr_eq_μ]; exact hr0 k
    have hev_prod : pB.eval (μ k) =
        (∏ j, (μ k - lam j)) * (1 - ∑ j, c j ^ 2 / (μ k - lam j)) := by
      rw [hchar]
      simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_sub, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi0 : μ k - lam i ≠ 0 := sub_ne_zero.mpr (hne i)
      have hprod : (∏ j, (μ k - lam j)) = (μ k - lam i) * ∏ j ∈ Finset.univ.erase i, (μ k - lam j) :=
        (Finset.mul_prod_erase Finset.univ (fun j => μ k - lam j) (Finset.mem_univ i)).symm
      rw [hprod]
      field_simp
    rw [hev0] at hev_prod
    have hprod_ne : ∏ j, (μ k - lam j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hne j)
    rcases mul_eq_zero.mp hev_prod.symm with h0 | h0
    · exact absurd h0 hprod_ne
    · linarith
  refine ⟨hlt1, hlt2, hsec, fun k hk => ?_, fun k hk => ?_⟩
  · let k1 : Fin n := ⟨k.1 + 1, hk⟩
    have hgap : 0 < lam k1 - lam k := sub_pos.mpr (hlam (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)))
    by_cases hmid : (lam k1 - lam k) / 2 ≤ μ k - lam k
    · exact le_trans (min_le_left _ _) hmid
    · refine le_trans (min_le_right _ _) ?_
      have hμ_le : μ k ≤ (lam k + lam k1) / 2 := by linarith
      have hsplit :
          ∑ j, c j ^ 2 / (μ k - lam j) =
            (∑ j ∈ Finset.Iio k, c j ^ 2 / (μ k - lam j)) +
              c k ^ 2 / (μ k - lam k) +
              ∑ j ∈ Finset.Ioi k, c j ^ 2 / (μ k - lam j) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun j => c j ^ 2 / (μ k - lam j)) (Finset.mem_univ k)
        rw [← h1, herase_split k, Finset.sum_union (hdisj k)]
        ring
      have hIio_nonneg : 0 ≤ ∑ j ∈ Finset.Iio k, c j ^ 2 / (μ k - lam j) := by
        refine Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) ?_
        have hjlt : lam j < lam k := hlam (Finset.mem_Iio.mp hj)
        linarith [hlt1 k]
      have hIoi_bound :
          ∑ j ∈ Finset.Ioi k, -(c j ^ 2 / (μ k - lam j)) ≤
            2 * (∑ j ∈ Finset.Ioi k, c j ^ 2) / (lam k1 - lam k) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun j hj => ?_
        have hk1j : lam k1 ≤ lam j :=
          hlam.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))))
        have hden : (lam k1 - lam k) / 2 ≤ lam j - μ k := by linarith
        have hneg : -(c j ^ 2 / (μ k - lam j)) = c j ^ 2 / (lam j - μ k) := by
          rw [← div_neg, neg_sub]
        rw [hneg]
        calc
          c j ^ 2 / (lam j - μ k)
              ≤ c j ^ 2 / ((lam k1 - lam k) / 2) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hden
          _ = 2 * c j ^ 2 / (lam k1 - lam k) := by field_simp
      have hkey : c k ^ 2 / (μ k - lam k) ≤
          1 + 2 * (∑ j ∈ Finset.Ioi k, c j ^ 2) / (lam k1 - lam k) := by
        have hsum1 := hsec k
        rw [hsplit] at hsum1
        have hsum_neg :
            c k ^ 2 / (μ k - lam k) =
              1 - (∑ j ∈ Finset.Iio k, c j ^ 2 / (μ k - lam j)) +
                ∑ j ∈ Finset.Ioi k, -(c j ^ 2 / (μ k - lam j)) := by
          rw [Finset.sum_neg_distrib]; linarith
        linarith
      have hden_pos : 0 < 1 + 2 * (∑ j ∈ Finset.Ioi k, c j ^ 2) / (lam k1 - lam k) := by
        have hs_nonneg : 0 ≤ ∑ j ∈ Finset.Ioi k, c j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
      have hμ_pos : 0 < μ k - lam k := sub_pos.mpr (hlt1 k)
      rw [div_le_iff₀ hden_pos]
      rwa [div_le_iff₀ hμ_pos, mul_comm] at hkey
  · have hIoi_empty : Finset.Ioi k = ∅ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
      omega
    have hsplit :
        ∑ j, c j ^ 2 / (μ k - lam j) =
          (∑ j ∈ Finset.Iio k, c j ^ 2 / (μ k - lam j)) + c k ^ 2 / (μ k - lam k) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j => c j ^ 2 / (μ k - lam j)) (Finset.mem_univ k)
      rw [← h1, herase_split k, hIoi_empty, Finset.union_empty]
      ring
    have hIio_nonneg : 0 ≤ ∑ j ∈ Finset.Iio k, c j ^ 2 / (μ k - lam j) := by
      refine Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) ?_
      have hjlt : lam j < lam k := hlam (Finset.mem_Iio.mp hj)
      linarith [hlt1 k]
    have hle1 : c k ^ 2 / (μ k - lam k) ≤ 1 := by linarith [hsec k]
    have hμ_pos : 0 < μ k - lam k := sub_pos.mpr (hlt1 k)
    rwa [div_le_one hμ_pos] at hle1

theorem OMA.solution : type_of% @OMA.S_mo_207983.main := by
  intro n A hA v B lam c
  have hV_herm : (Matrix.vecMulVec v v).IsHermitian := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  have hB : B.IsHermitian := hA.add hV_herm
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_orth : Uᵀ * U = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hUAU : Uᵀ * A * U = Matrix.diagonal lam := by
    have hsp := hA.spectral_theorem
    have hmem := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
    have hUU' : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
    have hsp' : A = U * Matrix.diagonal lam * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id]
        using hsp
    calc
      Uᵀ * A * U = Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U := by rw [hsp']
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hU_orth, Matrix.one_mul, Matrix.mul_one]
  have hc_eq : Uᵀ.mulVec v = c := by
    ext i
    simp [U, c, Matrix.mulVec, dotProduct]
  obtain ⟨hdet_conj, hchar_conj⟩ := conj_by_orth U A v lam hU_orth hUAU
  rw [hc_eq] at hdet_conj hchar_conj
  have hcharB :
      B.charpoly = (∏ i, (Polynomial.X - Polynomial.C (lam i))) -
        ∑ i, Polynomial.C (c i ^ 2) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam j)) := by
    rw [hchar_conj, charpoly_diag_add_vecMulVec]
  refine ⟨⟨hB, ?_⟩, hcharB, fun t ht => ?_, fun hB' i => ?_, fun lam' μ' u hlam hu hv hμ hchar_μ => ?_⟩
  · have htrB : B.trace = ∑ i, hB.eigenvalues i := by simpa using hB.trace_eq_sum_eigenvalues
    have htrA : A.trace = ∑ i, lam i := by simpa using hA.trace_eq_sum_eigenvalues
    rw [← htrB, ← htrA]
    simp [B, Matrix.trace_add, Matrix.trace_vecMulVec]
  · rw [hdet_conj t, det_diag_add_vecMulVec lam c t ht]
  · have hev1 : B.charpoly.eval (lam i) = ∏ j, (lam i - hB'.eigenvalues j) := by
      rw [hB'.charpoly_eq]
      simp [Polynomial.eval_prod]
    have hev2 : B.charpoly.eval (lam i) =
        -(c i ^ 2) * ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
      rw [hcharB]
      simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h0 : (∏ j, (lam i - lam j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      have hs :
          ∑ k, c k ^ 2 * ∏ j ∈ Finset.univ.erase k, (lam i - lam j) =
            c i ^ 2 * ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
        refine Finset.sum_eq_single i (fun k _ hki => ?_) (fun hi => (hi (Finset.mem_univ i)).elim)
        have hk0 : ∏ j ∈ Finset.univ.erase k, (lam i - lam j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (sub_self _)
        rw [hk0, mul_zero]
      rw [h0, hs, zero_sub, neg_mul]
    have hneg1 : ∏ j, (lam i - hB'.eigenvalues j) =
        (-1 : ℝ) ^ n * ∏ j, (hB'.eigenvalues j - lam i) := by
      calc
        ∏ j, (lam i - hB'.eigenvalues j) = ∏ j, -(hB'.eigenvalues j - lam i) := by
          refine Finset.prod_congr rfl fun j _ => by ring
        _ = (-1 : ℝ) ^ n * ∏ j, (hB'.eigenvalues j - lam i) := by
          rw [Finset.prod_neg]; simp
    have hneg2 : ∏ j ∈ Finset.univ.erase i, (lam i - lam j) =
        (-1 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, (lam j - lam i) := by
      calc
        ∏ j ∈ Finset.univ.erase i, (lam i - lam j)
            = ∏ j ∈ Finset.univ.erase i, -(lam j - lam i) := by
              refine Finset.prod_congr rfl fun j _ => by ring
        _ = (-1 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, (lam j - lam i) := by
              rw [Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]
    have hn_pos : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hpow_n : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
      have hns : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hns, pow_succ]
      ring
    have heq := hev1.symm.trans hev2
    rw [hneg1, hneg2, hpow_n] at heq
    have hneg_pow_ne : (-1 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcancel :
        (-1 : ℝ) ^ (n - 1) * (∏ j, (hB'.eigenvalues j - lam i)) =
          (-1 : ℝ) ^ (n - 1) * (c i ^ 2 * ∏ j ∈ Finset.univ.erase i, (lam j - lam i)) := by
      linarith
    exact mul_left_cancel₀ hneg_pow_ne hcancel
  · let U' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (u j).ofLp i
    have hU'_orth : U'ᵀ * U' = 1 := by
      ext i j
      have horth := u.orthonormal
      have hinner : inner ℝ (u j) (u i) = if j = i then (1 : ℝ) else 0 := by
        by_cases hji : j = i
        · subst hji; simp [horth.1 j]
        · simp [hji, horth.2 hji]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [U', Matrix.mul_apply, dotProduct, Matrix.one_apply, eq_comm] using hinner.symm
    have hU'AU' : U'ᵀ * A * U' = Matrix.diagonal lam' := by
      ext i j
      have hAU' : ∀ k, (A * U') k j = lam' j * U' k j := by
        intro k
        have hk := congr_fun (hu j) k
        simpa [U', Matrix.mul_apply, Matrix.mulVec, dotProduct, smul_eq_mul] using hk
      calc
        (U'ᵀ * A * U') i j = ∑ k, U' k i * (A * U') k j := by
          rw [Matrix.mul_assoc]
          simp [Matrix.mul_apply]
        _ = ∑ k, U' k i * (lam' j * U' k j) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hAU' k]
        _ = lam' j * ∑ k, U' k i * U' k j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        _ = lam' j * (U'ᵀ * U') i j := by
          simp [Matrix.mul_apply]
        _ = Matrix.diagonal lam' i j := by
          rw [hU'_orth, Matrix.one_apply]
          by_cases hij : i = j <;> simp [hij]
    have hc'_eq : U'ᵀ.mulVec v = fun i => dotProduct (u i).ofLp v := by
      ext i
      simp [U', Matrix.mulVec, dotProduct]
    obtain ⟨_, hchar_conj'⟩ := conj_by_orth U' A v lam' hU'_orth hU'AU'
    rw [hc'_eq, charpoly_diag_add_vecMulVec] at hchar_conj'
    rw [hchar_μ] at hchar_conj'
    exact interlacing_and_bounds lam' μ' (fun i => dotProduct (u i).ofLp v)
      hlam hv hμ hchar_conj'
