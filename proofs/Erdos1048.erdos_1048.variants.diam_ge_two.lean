import FormalConjectures.ErdosProblems.«1048»

/-! Pommerenke's diameter bound for roots in the disk of radius one half.
The level set is star-convex about 0 (a radial-segment estimate), so it lies in the
component of 0. If that component had diameter at most D < 2, the polynomial
b(v) = sum over pairs of (x + y)^m, with x roots of prod (X - w_i v) - 1 at v and y roots
of the same family at -v, would be bounded by N^2 D^m on the unit circle, while at v = 0
its real part is at least 2^m; the maximum modulus principle gives a contradiction.
Reused from the incumbent proof (which credits the chord and component lemmas to the
amp2600 proof in open-math-agents #1421): the root enumeration, the power-sum polynomial
via the fundamental theorem of symmetric polynomials and signed coefficients, the scaled
family prod (X - C (C w_i * X)) - a, the pair power-sum polynomial with the maximum
modulus argument, the nonnegativity of (x + y)^(2 n k) for unit roots via
(x + y)^2 conj(x y) = normSq (x + y), the radial norm inequality, and the final ediam step.
New here: one family evaluated at v and -v instead of two, star-convexity for the
component, sums over pairs, and a linear_combination proof of the conjugate identity. -/

open Polynomial Finset Set Metric

lemma enumR (p : ℂ[X]) {n : ℕ} (h : p.natDegree = n) :
    ∃ a : Fin n → ℂ, univ.val.map a = p.roots ∧ ∀ i, a i ∈ p.roots := by
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = p.roots := Quot.exists_rep _
  have := (splits_iff_card_roots.1 (IsAlgClosed.splits p)).trans h
  rw [← hl, Multiset.coe_card] at this
  subst this
  have e : univ.val.map l.get = p.roots := by simp [hl]
  exact ⟨_, e, fun i => e ▸ Multiset.mem_map_of_mem _ (mem_univ i)⟩

lemma psumP (H : ℂ[X][X]) (hH : H.Monic) (k : ℕ) :
    ∃ q : ℂ[X], ∀ v (x : Fin H.natDegree → ℂ),
      univ.val.map x = (H.map (evalRingHom v)).roots → q.eval v = ∑ i, x i ^ k := by
  obtain ⟨p, hp⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin H.natDegree) (R := ℂ) (Fintype.card_fin _).le
    ⟨_, MvPolynomial.psum_isSymmetric _ ℂ k⟩
  refine ⟨MvPolynomial.aeval (fun i : Fin _ => (-1) ^ (i.1 + 1) *
    H.coeff (H.natDegree - (i.1 + 1))) p, fun v x hx => ?_⟩
  have h := congrArg (fun q => MvPolynomial.aeval x q.1) hp
  simp only [MvPolynomial.esymmAlgHom_apply, MvPolynomial.comp_aeval_apply,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hx, MvPolynomial.psum, map_sum, map_pow,
    MvPolynomial.aeval_X] at h
  rw [← h, ← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  refine congrArg (MvPolynomial.aeval · p) (funext fun i => ?_)
  simp only [coe_aeval_eq_eval, eval_mul, eval_pow, eval_neg, eval_one]
  rw [← coe_evalRingHom, ← coeff_map, coeff_eq_esymm_roots_of_card
    (splits_iff_card_roots.1 (IsAlgClosed.splits _)) (by rw [hH.natDegree_map]; omega),
    (hH.map _).leadingCoeff, hH.natDegree_map, Nat.sub_sub_self (by omega)]
  simp [← mul_assoc, ← mul_pow]

lemma radial' {z a : ℂ} {t : ℝ} (ht : t ≤ 1) (ha : ‖a‖ ≤ t * ‖z‖) : ‖t • z - a‖ ≤ ‖z - a‖ := by
  have h := Complex.re_le_norm (z * starRingEnd ℂ a)
  have hz := Complex.sq_norm z
  rw [norm_mul, Complex.norm_conj] at h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h hz ⊢
  nlinarith [congrArg ((1 - t ^ 2) * ·) hz, mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 h), mul_nonneg (mul_nonneg
    (sub_nonneg.2 ht) (norm_nonneg z)) (sub_nonneg.2 ha), mul_nonneg (sub_nonneg.2 ht)
    (mul_nonneg (sub_nonneg.2 ht) (sq_nonneg ‖z‖))]

lemma rePos {n k : ℕ} {x y : ℂ} (hn : 0 < n) (hx : x ^ n = 1) (hy : y ^ n = 1) :
    0 ≤ ((x + y) ^ (2 * n * k)).re := by
  have h (z : ℂ) (hz : z ^ n = 1) : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj', (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').1
      (by rw [← norm_pow, hz, norm_one])]
    simp
  have e : (x + y) ^ 2 * (starRingEnd ℂ x * starRingEnd ℂ y) = (x + y) * starRingEnd ℂ (x + y) := by
    rw [map_add]
    linear_combination (x * starRingEnd ℂ y + 2 * y * starRingEnd ℂ y - 1) * h x hx +
      (y * starRingEnd ℂ x + 1) * h y hy
  have : (starRingEnd ℂ x * starRingEnd ℂ y) ^ (n * k) = 1 := by
    rw [← map_mul, ← map_pow, mul_pow, pow_mul, pow_mul, hx, hy]; simp
  rw [mul_assoc, pow_mul, ← mul_one (((x + y) ^ 2) ^ (n * k)), ← this, ← mul_pow, e, Complex.mul_conj,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_nonneg (Complex.normSq_nonneg _) _

theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.diam_ge_two := by
  classical
  intro r hr₀ hr₁ f hmonic hdeg hroots
  have hn : 0 < f.natDegree := natDegree_pos_iff_degree_pos.2 (zero_lt_one.trans_le hdeg)
  obtain ⟨w, hw, hwr⟩ := enumR f rfl
  replace hwr i := hroots _ (hwr i)
  have hf (z : ℂ) : ‖f.eval z‖ = ∏ i, ‖z - w i‖ := by
    rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hmonic, ← hw, Multiset.map_map,
      ← norm_prod]
    rfl
  have h0 : ‖f.eval 0‖ ≤ 1 := by
    rw [hf]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ => by simpa using (hwr i).trans (by linarith)
  have hE := (StarConvex.isPathConnected (s := Erdos1043.levelSet f) (fun z (hz : ‖_‖ ≤ 1) a b _ hb hab => by
    show ‖f.eval _‖ ≤ 1
    rw [smul_zero, zero_add, hf]
    rw [hf] at hz
    by_cases h : ‖b • z‖ ≤ r
    · exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ =>
        (norm_sub_le _ _).trans (by linarith [hwr i])
    rw [norm_smul, Real.norm_of_nonneg hb] at h
    exact (prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
      radial' (by linarith) ((hwr i).trans (not_le.1 h).le)).trans hz) h0
    ).isConnected.isPreconnected.subset_connectedComponentIn h0 subset_rfl
  refine le_of_forall_lt fun c hc => ?_
  by_contra! hcon
  have hdist (z z' : ℂ) (hz : ‖f.eval z‖ ≤ 1) (hz' : ‖f.eval z'‖ ≤ 1) : dist z z' ≤ c.toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal (ne_top_of_lt hc), ← edist_dist]
    exact (edist_le_ediam_of_mem (hE hz) (hE hz')).trans hcon
  let P : ℂ[X][X] := ∏ i, (X - C (C (w i) * X)) - 1
  have hP : P.Monic := (monic_prod_X_sub_C _ _).sub_of_left (by
    simp only [degree_one, degree_prod, degree_X_sub_C, sum_const, card_univ, Fintype.card_fin,
      nsmul_one]; exact_mod_cast hn)
  have hPv (v : ℂ) : P.map (evalRingHom v) = ∏ i, (X - C (w i * v)) - 1 := by
    simp [P, Polynomial.map_sub, Polynomial.map_prod]
  have hR (v x : ℂ) (hx : x ∈ (P.map (evalRingHom v)).roots) : ∏ i, (x - w i * v) = 1 := by
    have := (mem_roots (hP.map _).ne_zero).1 hx
    rw [hPv] at this
    simpa [sub_eq_zero, eval_prod] using this
  have hen (v : ℂ) := enumR (P.map (evalRingHom v)) (hP.natDegree_map _)
  choose q hq using psumP P hP
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (P.natDegree * P.natDegree + 1) by positivity)
    (pow_lt_one₀ (by positivity) (by linarith [ENNReal.toReal_lt_of_lt_ofReal (b := 2) (by simpa using hc)] : c.toReal / 2 < 1) (by omega : 2 * f.natDegree ≠ 0))
  let m := 2 * f.natDegree * j
  let b := ∑ k ∈ range (m + 1), (q (m - k)).comp (-X) * (C (m.choose k : ℂ) * q k)
  have hb (v : ℂ) (x y : Fin P.natDegree → ℂ) (hx : univ.val.map x = (P.map (evalRingHom v)).roots)
      (hy : univ.val.map y = (P.map (evalRingHom (-v))).roots) :
      b.eval v = ∑ p : _ × _, (x p.1 + y p.2) ^ m := by
    simp only [Fintype.sum_prod_type, b, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_neg, eval_X, hq _ _ _ hx,
      hq _ _ _ hy, add_pow, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have key (u x : ℂ) (hu : ‖u‖ = 1) (hx : x ∈ (P.map (evalRingHom u)).roots) :
      ‖f.eval (x / u)‖ ≤ 1 := by
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    rw [hf, ← norm_one (α := ℂ), ← hR u x hx, norm_prod]
    refine (prod_congr rfl fun i _ => ?_).le
    rw [show x / u - w i = (x - w i * u) / u by field_simp, norm_div, hu, div_one]
  have h0' : ‖b.eval 0‖ ≤ P.natDegree * P.natDegree * c.toReal ^ m := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      b.differentiable.diffContOnCl (fun v hv => ?_) (subset_closure (mem_ball_self one_pos))
    replace hv : ‖v‖ = 1 := by simpa using frontier_ball_subset_sphere hv
    obtain ⟨x, hx, hxm⟩ := hen v
    obtain ⟨y, hy, hym⟩ := hen (-v)
    rw [hb v x y hx hy]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => (?_ : _ ≤ c.toReal ^ m)).trans_eq ?_)
    have := hdist _ _ (key v _ hv (hxm p.1))
      (key (-v) _ (by rwa [norm_neg]) (hym p.2))
    rw [dist_eq_norm, div_neg, sub_neg_eq_add, ← add_div, norm_div, hv, div_one] at this
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) this _
    simp [mul_assoc]
  obtain ⟨x, hx, hxm⟩ := hen 0
  obtain ⟨y, hy, hym⟩ := hen (-0)
  have e := hb 0 x y hx hy
  rw [neg_zero] at hy hym
  have one_mem : (1 : ℂ) ∈ (P.map (evalRingHom 0)).roots := by
    rw [mem_roots (hP.map _).ne_zero, hPv]
    simp
  have hu (z : ℂ) (hz : z ∈ (P.map (evalRingHom 0)).roots) : z ^ f.natDegree = 1 := by
    simpa using hR 0 z hz
  obtain ⟨i0, -, hi0⟩ := Multiset.mem_map.1 (hx ▸ one_mem)
  obtain ⟨j0, -, hj0⟩ := Multiset.mem_map.1 (hy ▸ one_mem)
  have hlow : (2 : ℝ) ^ m ≤ (b.eval 0).re := by
    rw [e, Complex.re_sum]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun p _ => rePos hn
      (hu _ (hxm p.1)) (hu _ (hym p.2))) (mem_univ (i0, j0)))
    dsimp only
    rw [hi0, hj0, show (1 : ℂ) + 1 = (2 : ℝ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← pow_mul, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hj
  nlinarith [hlow.trans ((Complex.re_le_norm _).trans h0'), pow_nonneg (ENNReal.toReal_nonneg (a := c)) m]
