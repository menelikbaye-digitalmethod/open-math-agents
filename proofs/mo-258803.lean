import OMAStatements.S_mo_258803

namespace Sonnet258803

open OMA.S_mo_258803

open Matrix

lemma nuc_diag {n : ℕ} (d : Fin n → ℝ) : nuclear (diagonal d) = ∑ i, |d i| := by
  have h : (diagonal d).conjTranspose * diagonal d = diagonal (fun i => d i * d i) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]; simp
  unfold nuclear
  have hne : ∏ i, (Polynomial.X - Polynomial.C (d i * d i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => Polynomial.X_sub_C_ne_zero _)
  rw [h, charpoly_diagonal, Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C]
  rw [Multiset.bind_singleton, Multiset.map_map]
  exact Finset.sum_congr rfl (fun i _ => Real.sqrt_mul_self_eq_abs (d i))

lemma frob_diag {n : ℕ} (d : Fin n → ℝ) : frobeniusSq (diagonal d) = ∑ i, d i ^ 2 := by
  have h : (diagonal d).conjTranspose * diagonal d = diagonal (fun i => d i * d i) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]; simp
  unfold frobeniusSq
  rw [h, trace_diagonal]
  simp [sq]

lemma nuc_eq {n : ℕ} (T : Mat n) :
    nuclear T = ∑ i, Real.sqrt ((posSemidef_conjTranspose_mul_self T).isHermitian.eigenvalues i) := by
  unfold nuclear
  rw [(posSemidef_conjTranspose_mul_self T).isHermitian.roots_charpoly_eq_eigenvalues]
  simp [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]

lemma frob_eq {n : ℕ} (T : Mat n) :
    frobeniusSq T = ∑ i, ((posSemidef_conjTranspose_mul_self T).isHermitian.eigenvalues i) := by
  unfold frobeniusSq
  rw [(posSemidef_conjTranspose_mul_self T).isHermitian.trace_eq_sum_eigenvalues]
  simp

lemma ray_gen {n : ℕ} (A : Mat n) (hH : A.IsHermitian) (y : E n) :
    inner ℝ (A.toEuclideanLin y) y = ∑ i, hH.eigenvalues i * (inner ℝ (hH.eigenvectorBasis i) y)^2 := by
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  rw [← (hH.eigenvectorBasis).sum_inner_mul_inner (A.toEuclideanLin y) y]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : A.toEuclideanLin (hH.eigenvectorBasis i) = (hH.eigenvalues i) • hH.eigenvectorBasis i := by
    ext j
    have := congrFun (hH.mulVec_eigenvectorBasis i) j
    simpa [Matrix.toLpLin_apply] using this
  rw [hS y, hb]
  simp [inner_smul_right, real_inner_comm]
  ring

lemma normsq {n : ℕ} (T : Mat n) (y : E n) :
    ‖T.toEuclideanLin y‖^2 = inner ℝ ((T.conjTranspose*T).toEuclideanLin y) y := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 : (T.conjTranspose*T).toEuclideanLin y = T.conjTranspose.toEuclideanLin (T.toEuclideanLin y) := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

lemma alg {a b σ κ mm : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hσ : 0 < σ) (hs : σ^2 + κ^2 = 1)
    (hmm : 0 ≤ mm) (hq : 1 ≤ b^2*κ^2 + a^2*σ^2) :
    min (mm+1) (1/σ) ≤ a + mm*b := by
  by_contra hcon
  push_neg at hcon
  have hL1 : a + mm*b < mm+1 := lt_of_lt_of_le hcon (min_le_left _ _)
  have hL2 : a + mm*b < 1/σ := lt_of_lt_of_le hcon (min_le_right _ _)
  have hu : (a + mm*b)*σ < 1 := by rwa [lt_div_iff₀ hσ] at hL2
  set L := a + mm*b with hL
  set d := a - b with hd
  have hd0 : 0 ≤ d := by linarith
  have hLd : L = (mm+1)*b + d := by rw [hL, hd]; ring
  have hLpos : 0 < L := by
    by_contra h0
    push_neg at h0
    have : a = 0 := by nlinarith [mul_nonneg hmm hb]
    have hb0 : b = 0 := by linarith
    subst this; subst hb0; simp at hq; linarith
  have hN : 0 < mm + 1 := by linarith
  have hκ2 : κ^2 = 1 - σ^2 := by linarith
  have hσ1 : σ^2 ≤ 1 := by nlinarith [sq_nonneg κ]
  -- q ≤ d L σ² + b L / (mm+1)
  have hmain : (mm+1) * (b^2*κ^2 + a^2*σ^2) ≤ (mm+1) * (d*L*σ^2) + b*L := by
    have ha : a = b + d := by rw [hd]; ring
    rw [ha, hLd, hκ2]
    have : 0 ≤ b*d*(σ^2*(mm^2 - 1) + 1) := by
      apply mul_nonneg (mul_nonneg hb hd0)
      nlinarith [sq_nonneg σ, mul_nonneg hmm (sub_nonneg.2 hσ1), sq_nonneg mm]
    nlinarith [this]
  have hw : L / (mm+1) < 1 := by rw [div_lt_one hN]; exact hL1
  have hu2 : (L*σ)^2 < 1 := by nlinarith [mul_pos hLpos hσ]
  have hw2 : (L/(mm+1))^2 < 1 := by
    have : 0 ≤ L/(mm+1) := by positivity
    nlinarith
  set ρ := max ((L*σ)^2) ((L/(mm+1))^2) with hρ
  have hρ1 : ρ < 1 := max_lt hu2 hw2
  have hρa : (L*σ)^2 ≤ ρ := le_max_left _ _
  have hρb : (L/(mm+1))^2 ≤ ρ := le_max_right _ _
  have hfin : (mm+1) * (b^2*κ^2 + a^2*σ^2) * L ≤ (mm+1) * L * ρ := by
    have e1 : (mm+1) * (d*L*σ^2) * L + b*L*L = d * (L*σ)^2 * (mm+1) + (mm+1)*b*(L/(mm+1))^2*(mm+1) := by
      field_simp
    have h2 : (mm+1) * (b^2*κ^2 + a^2*σ^2) * L ≤ ((mm+1) * (d*L*σ^2) + b*L) * L :=
      mul_le_mul_of_nonneg_right hmain hLpos.le
    have h3 : d * (L*σ)^2 * (mm+1) ≤ d * ρ * (mm+1) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρa hd0) hN.le
    have h4 : (mm+1)*b*(L/(mm+1))^2*(mm+1) ≤ (mm+1)*b*ρ*(mm+1) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρb (by positivity)) hN.le
    have h5 : (mm+1)*L = ((mm+1)*(d + (mm+1)*b)) := by rw [hLd]; ring
    nlinarith [h2, h3, h4, e1, h5]
  have : (mm+1) * L * ρ < (mm+1) * L * 1 := by
    apply mul_lt_mul_of_pos_left hρ1 (by positivity)
  nlinarith [mul_pos hN hLpos]

lemma lower {n : ℕ} (hn : 0 < n) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (T : Mat n)
    (hT : matrixPass ε T) : min (n:ℝ) (1/sineRadius ε) ≤ nuclear T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hA := posSemidef_conjTranspose_mul_self T
  set hH := hA.isHermitian with hHdef
  set lam := hH.eigenvalues with hlam
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hA.eigenvalues_nonneg i
  set b := hH.eigenvectorBasis with hbdef
  obtain ⟨k, hk⟩ := Finite.exists_min lam
  obtain ⟨mx, hmx⟩ := Finite.exists_max lam
  obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ := hT
  obtain ⟨y, hyN, hd⟩ := hN2 (b k) (b.orthonormal.1 k)
  have hy1 : ‖y‖ = 1 := hN1 y hyN
  have hTy := hN3 y hyN
  set t := inner ℝ (b k) y with ht
  set κ : ℝ := 1 - ε^2/2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; nlinarith
  have hκ1 : κ < 1 := by rw [hκ]; nlinarith
  have htκ : κ ≤ t := by
    rw [dist_eq_norm] at hd
    have h2 : ‖b k - y‖^2 = ‖b k‖^2 - 2 * t + ‖y‖^2 := norm_sub_sq_real _ _
    have h3 : ‖b k - y‖^2 ≤ ε^2 := by
      have := norm_nonneg (b k - y)
      nlinarith
    rw [b.orthonormal.1 k, hy1] at h2
    rw [hκ]; nlinarith
  have hray : ‖T.toEuclideanLin y‖^2 = ∑ i, lam i * (inner ℝ (b i) y)^2 := by
    rw [normsq]; exact ray_gen _ hH y
  have hpars : ∑ i, (inner ℝ (b i) y)^2 = 1 := by
    have := b.sum_sq_norm_inner_right y
    simpa [hy1, Real.norm_eq_abs, sq_abs] using this
  set M := lam mx with hM
  have hsplit : ∑ i, lam i * (inner ℝ (b i) y)^2 ≤ lam k * t^2 + M * (1 - t^2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have e1 : ∑ i ∈ Finset.univ.erase k, (inner ℝ (b i) y)^2 = 1 - t^2 := by
      have := Finset.add_sum_erase Finset.univ (fun i => (inner ℝ (b i) y)^2) (Finset.mem_univ k)
      linarith
    have e2 : ∑ i ∈ Finset.univ.erase k, lam i * (inner ℝ (b i) y)^2 ≤
        ∑ i ∈ Finset.univ.erase k, M * (inner ℝ (b i) y)^2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmx i) (sq_nonneg _)
    rw [← Finset.mul_sum, e1] at e2
    linarith [e2]
  have hkM : lam k ≤ M := hk mx
  have hq : 1 ≤ lam k * κ^2 + M * (1 - κ^2) := by
    have h1' : 1 ≤ lam k * t^2 + M * (1 - t^2) := by
      have := hTy
      nlinarith [hray, hsplit, norm_nonneg (T.toEuclideanLin y)]
    have : t^2 ≥ κ^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hkM) (sub_nonneg.2 this)]
  have hσdef : sineRadius ε = Real.sqrt (1 - κ^2) := rfl
  have hσ2 : (sineRadius ε)^2 = 1 - κ^2 := by
    rw [hσdef, Real.sq_sqrt]; nlinarith
  have hσpos : 0 < sineRadius ε := by
    rw [hσdef]; apply Real.sqrt_pos.2; nlinarith
  have hsum : Real.sqrt (lam mx) + (m:ℝ) * Real.sqrt (lam k) ≤ ∑ i, Real.sqrt (lam i) := by
    have := Finset.card_nsmul_le_sum (Finset.univ.erase mx) (fun i => Real.sqrt (lam i))
      (Real.sqrt (lam k)) (fun i _ => Real.sqrt_le_sqrt (hk i))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    simp at this
    linarith
  rw [nuc_eq]
  have key := alg (a := Real.sqrt M) (b := Real.sqrt (lam k)) (σ := sineRadius ε) (κ := κ)
    (mm := (m:ℝ)) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hkM) hσpos (by linarith) (by positivity)
    (by rw [Real.sq_sqrt (hlam0 mx), Real.sq_sqrt (hlam0 k), hσ2]; linarith)
  have hc : ((m+1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
  rw [hc]
  exact le_trans key hsum

lemma lower_frob {n : ℕ} (T : Mat n) : Real.sqrt (frobeniusSq T) ≤ nuclear T := by
  rw [nuc_eq, frob_eq]
  set lam := (posSemidef_conjTranspose_mul_self T).isHermitian.eigenvalues
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => (posSemidef_conjTranspose_mul_self T).eigenvalues_nonneg i
  apply Real.sqrt_le_iff.2
  refine ⟨Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h1 : Real.sqrt (lam i) * Real.sqrt (lam i) ≤ ∑ j, Real.sqrt (lam i) * Real.sqrt (lam j) :=
    Finset.single_le_sum (f := fun j => Real.sqrt (lam i) * Real.sqrt (lam j))
      (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ i)
  rwa [Real.mul_self_sqrt (hlam0 i)] at h1

lemma arith {w q P δ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hq : 0 < q) (hq2 : q^2 = 1 - P^2)
    (hP0 : 0 ≤ P) (hPδ : P ≤ δ) : w ≤ δ * P + w * q := by
  have hqle : q ≤ 1 := by nlinarith [sq_nonneg P]
  have h3 : w * (1 - q) ≤ 1 - q := by nlinarith
  have h4 : 1 - q ≤ P^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hPδ hP0]

lemma step {n : ℕ} (i0 : Fin n) (x : E n) (hx : ‖x‖ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hp : |x i0| < δ) :
    ∃ y : E n, ‖y‖ = 1 ∧ |y i0| = δ ∧ Real.sqrt (1 - δ^2) ≤ inner ℝ x y := by
  obtain ⟨s, hs1, hsp⟩ : ∃ s : ℝ, s^2 = 1 ∧ s * x i0 = |x i0| := by
    by_cases hp0 : 0 ≤ x i0
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg hp0]; ring⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_neg (not_le.1 hp0)]; ring⟩
  have hP0 : 0 ≤ |x i0| := abs_nonneg _
  generalize |x i0| = P at hp hsp hP0
  have hs : s * s = 1 := by nlinarith
  have hxi : x i0 = s * P := by
    calc x i0 = (s*s) * x i0 := by rw [hs]; ring
      _ = s * P := by rw [mul_assoc, hsp]
  obtain ⟨e', he'⟩ : ∃ e' : E n, e' = s • EuclideanSpace.single i0 (1:ℝ) := ⟨_, rfl⟩
  have he'i : e' i0 = s := by simp [he']
  have he'e' : inner ℝ e' e' = 1 := by
    rw [he', real_inner_smul_left, real_inner_smul_right]; simp; nlinarith
  have hxe' : inner ℝ x e' = P := by
    rw [he']; simp [inner_smul_right, EuclideanSpace.inner_single_right, hxi]; nlinarith
  have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hP1 : P < 1 := lt_trans hp hδ1
  have hq0 : 0 < 1 - P^2 := by nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (1 - P^2) := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; exact Real.sqrt_pos.2 hq0
  have hq2 : q^2 = 1 - P^2 := by rw [hq]; exact Real.sq_sqrt hq0.le
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (1 - δ^2) := ⟨_, rfl⟩
  have hw2 : w^2 = 1 - δ^2 := by rw [hw]; exact Real.sq_sqrt (by nlinarith)
  have hw0 : 0 ≤ w := by rw [hw]; exact Real.sqrt_nonneg _
  have hw1 : w ≤ 1 := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u : E n, u = x - P • e' := ⟨_, rfl⟩
  have heu : inner ℝ e' u = 0 := by
    rw [hu, inner_sub_right, real_inner_smul_right, he'e', real_inner_comm, hxe']; ring
  have hxu : inner ℝ x u = 1 - P^2 := by
    rw [hu, inner_sub_right, real_inner_smul_right, hxx, hxe']; ring
  have huu : inner ℝ u u = 1 - P^2 := by
    have h1 : inner ℝ u u = inner ℝ (x - P • e') u := by rw [← hu]
    rw [h1, inner_sub_left, real_inner_smul_left, hxu, heu]; ring
  obtain ⟨y, hy⟩ : ∃ y : E n, y = δ • e' + (w / q) • u := ⟨_, rfl⟩
  have hyy : inner ℝ y y = 1 := by
    have hue : inner ℝ u e' = 0 := by rw [real_inner_comm]; exact heu
    rw [hy]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he'e', huu, heu, hue]
    have : (w/q)*((w/q)*(1-P^2)) = w^2 := by
      rw [← hq2]; field_simp
    nlinarith
  have hy1 : ‖y‖ = 1 := by
    have : ‖y‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hyy
    nlinarith [norm_nonneg y]
  have hyi : y i0 = δ * s := by
    have hui : u i0 = 0 := by
      rw [hu, PiLp.sub_apply, PiLp.smul_apply, he'i, hxi, smul_eq_mul]; ring
    rw [hy, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, he'i, hui]
    simp
  have hxy : inner ℝ x y = δ * P + (w/q) * (1 - P^2) := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right, hxe', hxu]
  refine ⟨y, hy1, ?_, ?_⟩
  · rw [hyi, abs_mul]
    have : |s| = 1 := by
      have h2 : |s|^2 = 1 := by rw [sq_abs]; exact hs1
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg s) two_ne_zero).1 h2
    rw [this, abs_of_nonneg hδ0]; ring
  · rw [← hw, hxy]
    have hwq : w / q * (1 - P^2) = w * q := by rw [← hq2]; field_simp
    rw [hwq]
    exact arith hw0 hw1 hqpos hq2 hP0 hp.le

lemma net_exists {n : ℕ} (i0 : Fin n) {ε δ : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hδ0 : 0 ≤ δ)
    (hδ : δ < sineRadius ε) :
    ∃ N : Finset (E n), net N ε ∧ ∀ y ∈ N, δ ≤ |y i0| := by
  set κ : ℝ := 1 - ε^2/2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; nlinarith
  have hκ1 : κ < 1 := by rw [hκ]; nlinarith
  have hσdef : sineRadius ε = Real.sqrt (1 - κ^2) := rfl
  have hσ2 : (sineRadius ε)^2 = 1 - κ^2 := by
    rw [hσdef, Real.sq_sqrt]; nlinarith
  have hδ2 : δ^2 < 1 - κ^2 := by
    rw [← hσ2]; exact pow_lt_pow_left₀ hδ hδ0 (by norm_num)
  have hδ1 : δ < 1 := by nlinarith
  set w := Real.sqrt (1 - δ^2) with hw
  have hw2 : w^2 = 1 - δ^2 := Real.sq_sqrt (by nlinarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : w ≤ 1 := by nlinarith
  have hκw : κ < w := by
    rw [hw]; apply Real.lt_sqrt hκ0.le |>.2; nlinarith
  set ε₁ := Real.sqrt (2 - 2*w) with hε₁
  have hε₁lt : ε₁ < ε := by
    rw [hε₁]; apply (Real.sqrt_lt' h0).2; rw [hκ] at hκw; nlinarith
  set K : Set (E n) := {y | ‖y‖ = 1 ∧ δ ≤ |y i0|} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have hc1 : Continuous fun y : E n => ‖y‖ := continuous_norm
      have hc2 : Continuous fun y : E n => |y i0| := by fun_prop
      exact (isClosed_eq hc1 continuous_const).inter (isClosed_le continuous_const hc2)
    · apply (Metric.isBounded_closedBall (x := (0 : E n)) (r := 1)).subset
      intro y hy
      simp [Metric.mem_closedBall, hy.1]
  have hcover : ∀ x : E n, ‖x‖ = 1 → ∃ y ∈ K, dist x y ≤ ε₁ := by
    intro x hx
    by_cases hp : δ ≤ |x i0|
    · exact ⟨x, ⟨hx, hp⟩, by simp [hε₁]⟩
    · push_neg at hp
      obtain ⟨y, hy1, hyi, hxy⟩ := step i0 x hx hδ0 hδ1 hp
      have hxy' : w ≤ inner ℝ x y := hxy
      refine ⟨y, ⟨hy1, hyi.ge⟩, ?_⟩
      rw [dist_eq_norm, hε₁]
      apply le_trans (le_abs_self _) (Real.abs_le_sqrt _)
      rw [norm_sub_sq_real, hx, hy1]
      nlinarith
  obtain ⟨t, htK, htfin, htcov⟩ := finite_cover_balls_of_compact hKc (sub_pos.2 hε₁lt)
  refine ⟨htfin.toFinset, ⟨fun y hy => (htK (htfin.mem_toFinset.1 hy)).1, ?_⟩,
    fun y hy => (htK (htfin.mem_toFinset.1 hy)).2⟩
  intro x hx
  obtain ⟨y, hyK, hyd⟩ := hcover x hx
  have := htcov hyK
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at this
  obtain ⟨z, hz, hzd⟩ := this
  refine ⟨z, htfin.mem_toFinset.2 hz, ?_⟩
  calc dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
    _ ≤ ε := by linarith

lemma sigma_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < sineRadius ε := by
  unfold sineRadius; apply Real.sqrt_pos.2
  have ha : 0 < ε^2/2 := by positivity
  have ha2 : ε^2/2 < 1 := by nlinarith
  nlinarith [mul_pos ha (by linarith : 0 < 2 - ε^2/2)]

lemma rank_one {n : ℕ} (i0 : Fin n) {ε c : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hc : 0 < c)
    (hcσ : 1 / sineRadius ε < c) :
    matrixPass ε (diagonal (Pi.single i0 c)) ∧ nuclear (diagonal (Pi.single i0 c : Fin n → ℝ)) = c ∧
      frobeniusSq (diagonal (Pi.single i0 c : Fin n → ℝ)) = c^2 := by
  have hσ := sigma_pos h0 h1
  have hδ : 1 / c < sineRadius ε := by
    rw [div_lt_iff₀ hc]; rw [div_lt_iff₀ hσ] at hcσ; linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, hN, hN2⟩ := net_exists i0 h0 h1 (by positivity) hδ
    refine ⟨N, hN, fun y hy => ?_⟩
    have h3 := hN2 y hy
    have h4 : ‖(((diagonal (Pi.single i0 c : Fin n → ℝ)).toEuclideanLin y) i0)‖ ≤
        ‖(diagonal (Pi.single i0 c : Fin n → ℝ)).toEuclideanLin y‖ := PiLp.norm_apply_le _ _
    have h5 : ((diagonal (Pi.single i0 c : Fin n → ℝ)).toEuclideanLin y) i0 = c * y i0 := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [h5, Real.norm_eq_abs, abs_mul, abs_of_pos hc] at h4
    have : 1 ≤ c * |y i0| := by
      rw [div_le_iff₀ hc] at h3; linarith
    linarith
  · rw [nuc_diag, Finset.sum_eq_single i0]
    · simp [abs_of_pos hc]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  · rw [frob_diag]; simp [Pi.single_apply]

lemma ident_pass {n : ℕ} (hn : 0 < n) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    matrixPass ε (diagonal (fun _ : Fin n => (1:ℝ))) ∧ nuclear (diagonal (fun _ : Fin n => (1:ℝ))) = n := by
  have hσ := sigma_pos h0 h1
  constructor
  · obtain ⟨N, hN, _⟩ := net_exists ⟨0, hn⟩ h0 h1 le_rfl hσ
    refine ⟨N, hN, fun y hy => ?_⟩
    have : (diagonal fun _ : Fin n => (1:ℝ)).toEuclideanLin y = y := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [this, hN.1 y hy]
  · rw [nuc_diag]; simp

theorem sonnet_258803 : ∀ {n : ℕ}, 0<n → ∀ {ε : ℝ}, 0<ε → ε<1 →
    IsGLB (matrixValues n ε) (min (n:ℝ) (1/sineRadius ε)) ∧
    (1/sineRadius ε < Real.sqrt n →
      IsLeast {S : ℝ | ∃ T : Mat n, matrixPass ε T ∧ (n:ℝ) ≤ frobeniusSq T ∧ nuclear T=S} (Real.sqrt n)) := by
  intro n hn ε h0 h1
  have hσ := sigma_pos h0 h1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro S ⟨T, hT, rfl⟩
    exact lower hn h0 h1 T hT
  · intro lb hlb
    by_contra hcon
    push_neg at hcon
    by_cases hcase : (n:ℝ) ≤ 1 / sineRadius ε
    · rw [min_eq_left hcase] at hcon
      obtain ⟨hp, hnu⟩ := ident_pass hn h0 h1
      have := hlb ⟨_, hp, hnu⟩
      linarith
    · push_neg at hcase
      rw [min_eq_right hcase.le] at hcon
      set c := (1 / sineRadius ε + lb) / 2 with hc
      have hcpos : 0 < c := by
        have : 0 < 1 / sineRadius ε := by positivity
        rw [hc]; linarith
      obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨hp, hnu, _⟩ := rank_one ⟨0, hn⟩ h0 h1 hcpos (by rw [hc]; linarith)
      have := hlb ⟨_, hp, hnu⟩
      linarith
  · intro hlt
    constructor
    · have hs : 0 < Real.sqrt n := by
        have : 0 < 1 / sineRadius ε := by positivity
        linarith
      obtain ⟨hp, hnu, hfr⟩ := rank_one ⟨0, hn⟩ h0 h1 hs hlt
      refine ⟨_, hp, ?_, hnu⟩
      rw [hfr, Real.sq_sqrt (Nat.cast_nonneg n)]
    · rintro S ⟨T, hT, hfr, rfl⟩
      exact le_trans (Real.sqrt_le_sqrt hfr) (lower_frob T)


end Sonnet258803

theorem OMA.solution : type_of% @OMA.S_mo_258803.main := Sonnet258803.sonnet_258803
