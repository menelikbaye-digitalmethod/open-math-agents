import OMAReductions.R_opg_smooth_4_dimensional_schoenflies_problem_R1

open Set Metric Function Filter
open scoped ContDiff Topology

namespace OMA.SchoenfliesApprox

abbrev E := EuclideanSpace ℝ (Fin 4)

/-- Coordinate basis vector. -/
noncomputable def bv (k : Fin 4) : E := EuclideanSpace.single k (1 : ℝ)

/-- Directional derivative along a coordinate. -/
noncomputable def pd (k : Fin 4) (u : E → ℝ) : E → ℝ := fun x => fderiv ℝ u x (bv k)

theorem pd_smooth {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (k : Fin 4) : ContDiff ℝ ∞ (pd k u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

theorem pd_comm {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (a b : Fin 4) :
    pd a (pd b u) = pd b (pd a u) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h1 : ∀ c d, pd c (pd d u) x = fderiv ℝ (fderiv ℝ u) x (bv c) (bv d) := by
    intro c d
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h1]
  exact ((hu.contDiffAt).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq _ _

theorem pd_vanish {u : E → ℝ} (hu : Differentiable ℝ u) {j k : Fin 4} (hjk : k ≠ j)
    (h : ∀ x : E, x j = 0 → u x = 0) : ∀ x : E, x j = 0 → pd k u x = 0 := by
  intro x hx
  have h1 : HasDerivAt (fun t : ℝ => u (x + t • bv k)) (pd k u x) 0 :=
    (hu x).hasFDerivAt.hasLineDerivAt (bv k)
  have h2 : (fun t : ℝ => u (x + t • bv k)) = fun _ => 0 := by
    funext t
    apply h
    simp [bv, hx, hjk.symm]
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const 0 0)

def box (L : ℝ) : Set E := {x | ∀ i, 0 ≤ x i ∧ x i ≤ L}

theorem mvt_box {u : E → ℝ} (hu : Differentiable ℝ u) {k : Fin 4} {L M : ℝ}
    (h0 : ∀ x : E, x k = 0 → u x = 0) (hM : ∀ x ∈ box L, |pd k u x| ≤ M) :
    ∀ x ∈ box L, |u x| ≤ M * L := by
  intro x hx
  let x0 : E := x - x k • bv k
  let φ : ℝ → ℝ := fun t => u (x0 + t • bv k)
  have hφ : ∀ t, HasDerivAt φ (pd k u (x0 + t • bv k)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x0 + t • bv k) (bv k) t := by
      simpa using ((hasDerivAt_id t).smul_const (bv k)).const_add x0
    exact (hu _).hasFDerivAt.comp_hasDerivAt t h1
  have hmem : ∀ t ∈ Icc 0 (x k), x0 + t • bv k ∈ box L := by
    intro t ht i
    by_cases hi : i = k
    · subst hi
      simpa [x0, bv] using And.intro ht.1 (ht.2.trans (hx i).2)
    · simpa [x0, bv, hi] using hx i
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ)
    (f' := fun t => pd k u (x0 + t • bv k)) (C := M) (a := 0) (b := x k)
    (fun t _ => (hφ t).hasDerivWithinAt)
    (fun t ht => hM _ (hmem t (Ico_subset_Icc_self ht))) (x k) (right_mem_Icc.2 (hx k).1)
  have e1 : φ (x k) = u x := by simp [φ, x0]
  have e0 : φ 0 = 0 := by
    simp only [φ]
    apply h0
    simp [x0, bv]
  rw [e1, e0, sub_zero, sub_zero, Real.norm_eq_abs] at key
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  exact key.trans (mul_le_mul_of_nonneg_left (hx k).2 hMnn)

noncomputable def Dl : List (Fin 4) → (E → ℝ) → (E → ℝ)
  | [], u => u
  | j :: l, u => Dl l (pd j u)

theorem chain {L M : ℝ} : ∀ (l : List (Fin 4)), l.Nodup → ∀ u : E → ℝ, ContDiff ℝ ∞ u →
    (∀ j ∈ l, ∀ x : E, x j = 0 → u x = 0) → (∀ x ∈ box L, |Dl l u x| ≤ M) →
    ∀ x ∈ box L, |u x| ≤ M * L ^ l.length
  | [], _, u, _, _, hM => by simpa [Dl] using hM
  | j :: l, hnd, u, hu, h0, hM => by
    have hnd' := List.nodup_cons.1 hnd
    have ih := chain l hnd'.2 (pd j u) (pd_smooth hu j)
      (fun i hi => pd_vanish (hu.differentiable (by simp))
        (by rintro rfl; exact hnd'.1 hi) (h0 i (List.mem_cons_of_mem _ hi))) hM
    have := mvt_box (hu.differentiable (by simp)) (h0 j List.mem_cons_self) ih
    intro x hx
    rw [List.length_cons, pow_succ, ← mul_assoc]
    exact this x hx

open MvPolynomial

/-- Polynomial function on Euclidean space. -/
noncomputable def pf (p : MvPolynomial (Fin 4) ℚ) : E → ℝ := fun x => aeval x.ofLp p

theorem pf_smooth (p : MvPolynomial (Fin 4) ℚ) : ContDiff ℝ ∞ (pf p) := by
  unfold pf
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const (c := (algebraMap ℚ ℝ a)) :
                ContDiff ℝ ∞ (fun _ : E => algebraMap ℚ ℝ a))
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ j hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (contDiff_piLp_apply (i := j) (p := 2))

theorem pd_pf (k : Fin 4) (p : MvPolynomial (Fin 4) ℚ) : pd k (pf p) = pf (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    funext x
    have : pf (C a) = fun _ => (algebraMap ℚ ℝ a) := by funext y; simp [pf]
    simp [pd, this, pf]
  | add p q hp hq =>
    funext x
    have h : pf (p + q) = fun y => pf p y + pf q y := by funext y; simp [pf]
    have h1 := congrFun hp x
    have h2 := congrFun hq x
    simp only [pd] at h1 h2 ⊢
    rw [h, fderiv_fun_add ((pf_smooth p).differentiable (by simp) x)
      ((pf_smooth q).differentiable (by simp) x), add_apply, h1, h2]
    simp [pf]
  | mul_X p j hp =>
    funext x
    have h : pf (p * X j) = fun y => pf p y * y j := by funext y; simp [pf]
    have h1 := congrFun hp x
    have hj : HasFDerivAt (fun y : E => y j) (EuclideanSpace.proj j : E →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt
    simp only [pd] at h1 ⊢
    rw [h, fderiv_fun_mul ((pf_smooth p).differentiable (by simp) x) hj.differentiableAt,
      hj.fderiv]
    simp only [add_apply, smul_apply, h1, smul_eq_mul]
    simp [pf, bv, Derivation.leibniz, pderiv_X, Pi.single_apply]
    split_ifs <;> simp

theorem sw (f : E → ℝ) (hf : Continuous f) (R ε : ℝ) (hε : 0 < ε) :
    ∃ r : MvPolynomial (Fin 4) ℝ, ∀ x ∈ closedBall (0 : E) R, |aeval x.ofLp r - f x| < ε := by
  let coord : Fin 4 → C(E, ℝ) := fun i => ⟨fun x => x i, by fun_prop⟩
  let A : Subalgebra ℝ C(E, ℝ) := (aeval coord : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] C(E, ℝ)).range
  have hA : A.SeparatesPoints := by
    intro x y hxy
    by_contra hcon
    apply hxy
    ext i
    by_contra hi
    exact hcon ⟨_, ⟨coord i, ⟨X i, by simp⟩, rfl⟩, hi⟩
  obtain ⟨g, ⟨r, rfl⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA
      ⟨f, hf⟩ (isCompact_closedBall (0 : E) R) hε
  refine ⟨r, fun x hx => ?_⟩
  have key : (aeval coord r) x = aeval x.ofLp r := by
    have := MvPolynomial.comp_aeval (R := ℝ) (f := coord) (ContinuousMap.evalAlgHom ℝ ℝ x)
    exact DFunLike.congr_fun this r
  have := hg x hx
  rw [Real.norm_eq_abs] at this
  rw [← key]
  exact this

theorem rationalize (R : ℝ) (hR : 0 ≤ R) (r : MvPolynomial (Fin 4) ℝ) :
    ∀ ε > 0, ∃ q : MvPolynomial (Fin 4) ℚ,
      ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ R) → |aeval y q - aeval y r| ≤ ε := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    intro ε hε
    obtain ⟨c, hc⟩ := exists_rat_near a hε
    refine ⟨C c, fun y _ => ?_⟩
    simp only [aeval_C]
    rw [abs_sub_comm]
    simpa using hc.le
  | add p q hp hq =>
    intro ε hε
    obtain ⟨p', hp'⟩ := hp (ε / 2) (half_pos hε)
    obtain ⟨q', hq'⟩ := hq (ε / 2) (half_pos hε)
    refine ⟨p' + q', fun y hy => ?_⟩
    have h1 := abs_le.1 (hp' y hy)
    have h2 := abs_le.1 (hq' y hy)
    simp only [map_add]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  | mul_X p j hp =>
    intro ε hε
    obtain ⟨p', hp'⟩ := hp (ε / (R + 1)) (div_pos hε (by linarith))
    refine ⟨p' * X j, fun y hy => ?_⟩
    simp only [map_mul, aeval_X]
    rw [← sub_mul, abs_mul]
    calc _ ≤ ε / (R + 1) * R := mul_le_mul (hp' y hy) (hy j) (abs_nonneg _) (by positivity)
      _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

theorem pderiv_step (k : Fin 4) (s : Fin 4 →₀ ℕ) (a : ℚ) :
    pderiv k (monomial (s + Finsupp.single k 1) a) = monomial s (a * (s k + 1)) := by
  rw [pderiv_monomial]
  simp

theorem antideriv (q : MvPolynomial (Fin 4) ℚ) : ∃ P : MvPolynomial (Fin 4) ℚ,
    pderiv 3 (pderiv 2 (pderiv 1 (pderiv 0 P))) = q ∧
      ∀ (y : Fin 4 → ℝ) (j : Fin 4), y j = 0 → aeval y P = 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨monomial (s + Finsupp.single 3 1 + Finsupp.single 2 1 + Finsupp.single 1 1
      + Finsupp.single 0 1)
      (a / (((s 0 : ℚ) + 1) * ((s 1 : ℚ) + 1) * ((s 2 : ℚ) + 1) * ((s 3 : ℚ) + 1))), ?_, ?_⟩
    · rw [pderiv_step, pderiv_step, pderiv_step, pderiv_step]
      congr 1
      simp
      field_simp
    · intro y j hj
      simp only [monomial_add_single, map_mul, aeval_X, pow_one]
      fin_cases j <;> simp_all
  | add p q hp hq =>
    obtain ⟨P, hP, hP0⟩ := hp
    obtain ⟨Q, hQ, hQ0⟩ := hq
    exact ⟨P + Q, by simp [hP, hQ], fun y j hj => by simp [hP0 y j hj, hQ0 y j hj]⟩

theorem coord_norm_le (v : E) (c : ℝ) (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ i, ‖v.ofLp i‖ ^ 2 ≤ (2 * c) ^ 2 := by
    rw [Fin.sum_univ_four]
    have h' := fun i => sq_le_sq' (neg_le_of_abs_le (h i)) (le_of_abs_le (h i))
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [h' 0, h' 1, h' 2, h' 3]
  calc √(∑ i, ‖v.ofLp i‖ ^ 2) ≤ √((2 * c) ^ 2) := Real.sqrt_le_sqrt hs
    _ = 2 * c := Real.sqrt_sq (by positivity)

theorem fderiv_le {e : E → ℝ} {y : E} {η : ℝ} (h : ∀ k, |pd k e y| ≤ η) (v : E) :
    |fderiv ℝ e y v| ≤ 4 * η * ‖v‖ := by
  have hv : v = v 0 • bv 0 + v 1 • bv 1 + v 2 • bv 2 + v 3 • bv 3 := by
    ext i
    fin_cases i <;> simp [bv]
  have hη : 0 ≤ η := (abs_nonneg _).trans (h 0)
  have hvi : ∀ i, |v i| ≤ ‖v‖ := fun i => by simpa using PiLp.norm_apply_le v i
  have key : fderiv ℝ e y v
      = v 0 * pd 0 e y + v 1 * pd 1 e y + v 2 * pd 2 e y + v 3 * pd 3 e y := by
    conv_lhs => rw [hv]
    simp [pd]
  have ht : ∀ i, |v i * pd i e y| ≤ η * ‖v‖ := by
    intro i
    rw [abs_mul, mul_comm]
    exact mul_le_mul (h i) (hvi i) (abs_nonneg _) hη
  rw [key, abs_le]
  have t0 := abs_le.1 (ht 0)
  have t1 := abs_le.1 (ht 1)
  have t2 := abs_le.1 (ht 2)
  have t3 := abs_le.1 (ht 3)
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

theorem pd_sub {f1 f2 : E → ℝ} (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) (k : Fin 4) :
    pd k (fun y => f1 y - f2 y) = fun y => pd k f1 y - pd k f2 y := by
  funext x
  simp only [pd]
  rw [fderiv_fun_sub (h1.differentiable (by simp) x) (h2.differentiable (by simp) x)]
  rfl

theorem chain3 {L M : ℝ} {e : E → ℝ} (he : ContDiff ℝ ∞ e)
    (he0 : ∀ j, ∀ y : E, y j = 0 → e y = 0) (k : Fin 4) (l : List (Fin 4))
    (hnd : (k :: l).Nodup) (hlen : l.length = 3)
    (hb : ∀ y ∈ box L, |Dl (k :: l) e y| ≤ M) : ∀ y ∈ box L, |pd k e y| ≤ M * L ^ 3 := by
  have hnd' := List.nodup_cons.1 hnd
  have := chain (L := L) (M := M) l hnd'.2 (pd k e) (pd_smooth he k)
    (fun j hj => pd_vanish (he.differentiable (by simp)) (by rintro rfl; exact hnd'.1 hj) (he0 j))
    hb
  rwa [hlen] at this

/-- One scalar component in shifted coordinates. -/
theorem component (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (hu0 : ∀ j, ∀ y : E, y j = 0 → u y = 0)
    (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 4) ℚ, ∀ y ∈ box L,
      |pf P y - u y| ≤ ε * L ^ 4 ∧ ∀ k, |pd k (fun y => pf P y - u y) y| ≤ ε * L ^ 3 := by
  let D := pd 3 (pd 2 (pd 1 (pd 0 u)))
  have hD : Continuous D := (pd_smooth (pd_smooth (pd_smooth (pd_smooth hu 0) 1) 2) 3).continuous
  obtain ⟨r, hr⟩ := sw D hD (2 * L) (ε / 2) (half_pos hε)
  obtain ⟨q, hq⟩ := rationalize L hL r (ε / 2) (half_pos hε)
  obtain ⟨P, hP, hP0⟩ := antideriv q
  refine ⟨P, ?_⟩
  let e : E → ℝ := fun y => pf P y - u y
  have he : ContDiff ℝ ∞ e := (pf_smooth P).sub hu
  have he0 : ∀ j, ∀ y : E, y j = 0 → e y = 0 := by
    intro j y hy
    simp [e, pf, hP0 y.ofLp j hy, hu0 j y hy]
  have htop : pd 3 (pd 2 (pd 1 (pd 0 e))) = fun y => pf q y - D y := by
    simp only [e, D]
    rw [pd_sub (pf_smooth P) hu, pd_sub (pd_smooth (pf_smooth P) 0) (pd_smooth hu 0),
      pd_sub (pd_smooth (pd_smooth (pf_smooth P) 0) 1) (pd_smooth (pd_smooth hu 0) 1),
      pd_sub (pd_smooth (pd_smooth (pd_smooth (pf_smooth P) 0) 1) 2)
        (pd_smooth (pd_smooth (pd_smooth hu 0) 1) 2),
      pd_pf, pd_pf, pd_pf, pd_pf, hP]
  have hbound : ∀ y ∈ box L, |pd 3 (pd 2 (pd 1 (pd 0 e))) y| ≤ ε := by
    intro y hy
    rw [htop]
    have habs : ∀ i, |y i| ≤ L := fun i => by
      rw [abs_of_nonneg (hy i).1]
      exact (hy i).2
    have hyR : y ∈ closedBall (0 : E) (2 * L) := by
      rw [mem_closedBall_zero_iff]
      exact coord_norm_le y L habs
    have h1 := abs_lt.1 (hr y hyR)
    have h2 := abs_le.1 (hq y.ofLp habs)
    change |aeval y.ofLp q - D y| ≤ ε
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hdiff := he.differentiable (n := ∞) (by simp)
  intro y hy
  refine ⟨?_, ?_⟩
  · have := chain (L := L) (M := ε) [0, 1, 2, 3] (by decide) e he (fun j _ => he0 j)
      (by simpa only [Dl] using hbound) y hy
    simpa using this
  · intro k
    fin_cases k
    · exact chain3 he he0 0 [1, 2, 3] (by decide) rfl (by simpa only [Dl] using hbound) y hy
    · refine chain3 he he0 1 [0, 2, 3] (by decide) rfl ?_ y hy
      simp only [Dl]
      rw [pd_comm he 0 1]
      exact hbound
    · refine chain3 he he0 2 [0, 1, 3] (by decide) rfl ?_ y hy
      simp only [Dl]
      rw [pd_comm he 0 2, pd_comm (pd_smooth he 0) 1 2]
      exact hbound
    · refine chain3 he he0 3 [0, 1, 2] (by decide) rfl ?_ y hy
      simp only [Dl]
      rw [pd_comm he 0 3, pd_comm (pd_smooth he 0) 1 3,
        pd_comm (pd_smooth (pd_smooth he 0) 1) 2 3]
      exact hbound

theorem main_approx (g : E → E) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ P : Fin 4 → MvPolynomial (Fin 4) ℚ, ∀ x ∈ closedBall (0 : E) 2,
      ‖WithLp.toLp 2 (fun i => MvPolynomial.aeval x.ofLp (P i)) - g x‖ ≤ δ ∧
      ‖fderiv ℝ (fun x : E => WithLp.toLp 2 (fun i => MvPolynomial.aeval x.ofLp (P i)) - g x)
        x‖ ≤ δ := by
  obtain ⟨M, hM⟩ := hc.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 2)
  have hN2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNM : M < N := lt_of_le_of_lt (le_max_left _ _) hN
  let a : E := WithLp.toLp 2 (fun _ => (N : ℝ))
  let L : ℝ := 2 * N
  have hL : 0 < L := by positivity
  have gzero : ∀ z : E, M < ‖z‖ → g z = 0 := by
    intro z hz
    by_contra h
    have := hM (subset_tsupport g h)
    rw [mem_closedBall_zero_iff] at this
    linarith
  let ε : ℝ := δ / (8 * (L ^ 4 + L ^ 3 + 1))
  have hden : 0 < 8 * (L ^ 4 + L ^ 3 + 1) := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hε4 : 2 * (ε * L ^ 4) ≤ δ := by
    have : 2 * (ε * L ^ 4) = δ * (2 * L ^ 4) / (8 * (L ^ 4 + L ^ 3 + 1)) := by
      simp only [ε]; ring
    rw [this, div_le_iff₀ hden]
    have h3 : 0 ≤ L ^ 3 := by positivity
    have h4 : 0 ≤ L ^ 4 := by positivity
    nlinarith
  have hε3 : 2 * (4 * (ε * L ^ 3)) ≤ δ := by
    have : 2 * (4 * (ε * L ^ 3)) = δ * (8 * L ^ 3) / (8 * (L ^ 4 + L ^ 3 + 1)) := by
      simp only [ε]; ring
    rw [this, div_le_iff₀ hden]
    have h3 : 0 ≤ L ^ 3 := by positivity
    have h4 : 0 ≤ L ^ 4 := by positivity
    nlinarith
  have comp : ∀ i : Fin 4, ∃ P : MvPolynomial (Fin 4) ℚ, ∀ y ∈ box L,
      |pf P y - g (y - a) i| ≤ ε * L ^ 4 ∧
        ∀ k, |pd k (fun y => pf P y - g (y - a) i) y| ≤ ε * L ^ 3 := by
    intro i
    have h1 : ContDiff ℝ ∞ (fun y : E => g (y - a)) := hg.comp (contDiff_id.sub contDiff_const)
    refine component (fun y => g (y - a) i) ((contDiff_euclidean.1 h1) i) ?_ L ε hL.le hε
    intro j y hy
    have hz : g (y - a) = 0 := by
      apply gzero
      have h1 := PiLp.norm_apply_le (y - a) j
      have h2 : (y - a).ofLp j = -(N : ℝ) := by
        have : y.ofLp j = 0 := hy
        simp [a, this]
      rw [h2, norm_neg, Real.norm_natCast] at h1
      linarith
    simp [hz]
  choose Q hQ using comp
  let P : Fin 4 → MvPolynomial (Fin 4) ℚ :=
    fun i => bind₁ (fun j => X j + C (N : ℚ)) (Q i)
  have hPQ : ∀ i (x : E), MvPolynomial.aeval x.ofLp (P i) = pf (Q i) (x + a) := by
    intro i x
    have hfun : (fun j => MvPolynomial.aeval x.ofLp (X j + C (N : ℚ)) : Fin 4 → ℝ)
        = (x + a).ofLp := by
      funext j
      simp [a]
    simp only [P, pf, aeval_bind₁, hfun]
  refine ⟨P, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  have hy : x + a ∈ box L := by
    intro j
    have h1 := abs_le.1 ((PiLp.norm_apply_le x j).trans hx)
    have h2 : (x + a) j = x.ofLp j + N := by simp [a]
    rw [h2]
    constructor <;> simp only [L] <;> linarith [h1.1, h1.2]
  let err : E → E := fun x => WithLp.toLp 2 (fun i => MvPolynomial.aeval x.ofLp (P i)) - g x
  have herr : ContDiff ℝ ∞ err :=
    (OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1.polynomial_smooth P).sub hg
  let F : Fin 4 → E → ℝ := fun i y => pf (Q i) y - g (y - a) i
  have hcomp : ∀ i, (fun z : E => err z i) = fun z : E => F i (z + a) := by
    intro i
    funext z
    simp [err, hPQ, F]
  change ‖err x‖ ≤ δ ∧ ‖fderiv ℝ err x‖ ≤ δ
  constructor
  · refine (coord_norm_le (err x) (ε * L ^ 4) (fun i => ?_)).trans hε4
    have := (hQ i (x + a) hy).1
    rw [congrFun (hcomp i) x]
    exact this
  · refine ContinuousLinearMap.opNorm_le_bound _ hδ.le (fun v => ?_)
    have hb : ‖fderiv ℝ err x v‖ ≤ 2 * (4 * (ε * L ^ 3) * ‖v‖) := by
      refine coord_norm_le _ _ (fun i => ?_)
      have hd : HasFDerivAt (fun z : E => err z i)
          ((EuclideanSpace.proj i : E →L[ℝ] ℝ).comp (fderiv ℝ err x)) x :=
        (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp x
          (herr.differentiable (by simp) x).hasFDerivAt
      have h1 : fderiv ℝ err x v i = fderiv ℝ (fun z : E => err z i) x v := by
        rw [hd.fderiv]
        rfl
      rw [h1, hcomp i, fderiv_comp_add_right]
      exact fderiv_le (hQ i (x + a) hy).2 v
    calc ‖fderiv ℝ err x v‖ ≤ 2 * (4 * (ε * L ^ 3) * ‖v‖) := hb
      _ = 2 * (4 * (ε * L ^ 3)) * ‖v‖ := by ring
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right hε3 (norm_nonneg v)

end OMA.SchoenfliesApprox

theorem OMA.solution : OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1.H1 := by
  intro g hg hc δ hδ
  exact OMA.SchoenfliesApprox.main_approx g hg hc δ hδ
