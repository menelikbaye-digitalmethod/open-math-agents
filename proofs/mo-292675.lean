import OMAStatements.S_mo_292675

open Set Filter Topology Metric
open scoped NNReal

namespace CubicBasin

theorem rightDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {v : E} {t T : ℝ} (hT : t < T)
    (hu : HasDerivWithinAt u v (Icc 0 T) t) :
    HasDerivWithinAt u v (Ici 0) t := by
  apply hu.congr_set
  filter_upwards [gt_mem_nhds hT] with x hx
  exact propext ⟨fun h => h.1, fun h => ⟨h, hx.le⟩⟩

-- Solve on compact time intervals and use uniqueness to make the solutions agree.
theorem bounded_flow {v : ℝ → (ℝ × ℝ) → ℝ × ℝ} {K L : ℝ≥0}
    (hK : ∀ t ≥ 0, LipschitzWith K (v t))
    (hL : ∀ t ≥ 0, ∀ p, ‖v t p‖ ≤ L)
    (hc : ∀ p, ContinuousOn (fun t => v t p) (Ici 0))
    (p : ℝ × ℝ) :
    ∃ u : ℝ → ℝ × ℝ, u 0 = p ∧
      ∀ t ≥ 0, HasDerivWithinAt u (v t (u t)) (Ici 0) t := by
  classical
  have localFlow (T : ℝ) (hT : 0 ≤ T) :
      ∃ u : ℝ → ℝ × ℝ, u 0 = p ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t (u t)) (Icc 0 T) t := by
    let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
    have h : IsPicardLindelof v t₀ p (L * ⟨T, hT⟩) 0 L K := by
      refine ⟨fun t ht => (hK t ht.1).lipschitzOnWith,
        fun x _ => (hc x).mono (fun _ ht => ht.1),
        fun t ht x _ => hL t ht.1 x, ?_⟩
      change (L : ℝ) * max (T - 0) (0 - 0) ≤ (L : ℝ) * T - 0
      simp [max_eq_left hT]
    exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose U hU₀ hU' using localFlow
  let H (t : ℝ) := max t 0 + 1
  have hH (t : ℝ) : 0 ≤ H t := by dsimp [H]; positivity
  let u (t : ℝ) := U (H t) (hH t) t
  have agree (T : ℝ) (hT : 0 ≤ T) : EqOn u (U T hT) (Icc 0 T) := by
    intro t ht
    have htH : t < H t := by dsimp [H]; linarith [le_max_left t 0]
    let S := min T (H t)
    have htS : t ∈ Icc 0 S := ⟨ht.1, le_min ht.2 htH.le⟩
    have hST : S ≤ T := min_le_left _ _
    have hSH : S ≤ H t := min_le_right _ _
    have hd (A : ℝ) (hA : 0 ≤ A) (hSA : S ≤ A) :
        ContinuousOn (U A hA) (Icc 0 S) ∧
        ∀ x ∈ Ico 0 S, HasDerivWithinAt (U A hA) (v x (U A hA x)) (Ici x) x := by
      refine ⟨(fun x hx => ((hU' A hA x ⟨hx.1, hx.2.trans hSA⟩).mono
        (fun _ hy => ⟨hy.1, hy.2.trans hSA⟩)).continuousWithinAt), ?_⟩
      intro x hx
      have hxA := hx.2.trans_le hSA
      exact (rightDeriv hxA (hU' A hA x ⟨hx.1, hxA.le⟩)).mono (Ici_subset_Ici.mpr hx.1)
    obtain ⟨hc₁, hd₁⟩ := hd (H t) (hH t) hSH
    obtain ⟨hc₂, hd₂⟩ := hd T hT hST
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun x hx => (hK x hx.1).lipschitzOnWith)
      hc₁ hd₁ (fun _ _ => mem_univ _) hc₂ hd₂ (fun _ _ => mem_univ _)
      ((hU₀ _ _).trans (hU₀ _ _).symm) htS
  refine ⟨u, hU₀ _ _, fun t ht => ?_⟩
  have htT : t < t + 1 := by linarith
  have hT : 0 ≤ t + 1 := by linarith
  have he := agree (t + 1) hT
  have het := he (show t ∈ Icc 0 (t + 1) from ⟨ht, htT.le⟩)
  rw [het]
  apply (rightDeriv htT (hU' (t + 1) hT t ⟨ht, htT.le⟩)).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds htT)] with x hx hxT
    exact he ⟨hx, hxT.le⟩
  · exact het

-- At a contact, the exponential barrier has strictly greater derivative.
theorem nonpos_of_growth {f d : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (h₀ : f 0 ≤ 0)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (d t) (Ici t) t)
    (h : ∀ t ∈ Ico 0 T, 0 < f t → d t ≤ C * f t) : f T ≤ 0 := by
  by_contra! hp
  let ε := f T / (2 * Real.exp ((C + 1) * T))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let B (t : ℝ) := ε * Real.exp ((C + 1) * t)
  have hB (t : ℝ) : 0 < B t := mul_pos hε (Real.exp_pos _)
  have hB' (t : ℝ) : HasDerivAt B ((C + 1) * B t) t := by
    have hlin : HasDerivAt (fun x : ℝ => (C + 1) * x) (C + 1) t := by
      simpa using (hasDerivAt_id t).const_mul (C + 1)
    rw [show (C + 1) * B t = ε * (Real.exp ((C + 1) * t) * (C + 1)) by
      dsimp [B]; ring]
    exact hlin.exp.const_mul ε
  have hb := image_le_of_deriv_right_lt_deriv_boundary hf hd
    (h₀.trans (hB 0).le) hB' (fun t ht he => by
      have hpos := hB t
      have hD := h t ht (he.symm ▸ hpos)
      rw [he] at hD
      linarith) (right_mem_Icc.mpr hT)
  have hBT : B T = f T / 2 := by
    dsimp [B, ε]
    field_simp
  linarith

noncomputable def clip (R x : ℝ) : ℝ := min R (max (-R) x)

theorem abs_clip {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R := by
  apply abs_le.mpr
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

theorem clip_eq {R x : ℝ} (hx : |x| ≤ R) : clip R x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  simp [clip, max_eq_right h₁, min_eq_right h₂]

theorem clip_mul_bounds {R x P : ℝ} (hR : 0 ≤ R) (hP : P ≤ R ^ 2)
    (hx : P ≤ x ^ 2) : P ≤ x * clip R x ∧ x * clip R x ≤ x ^ 2 := by
  rcases le_or_gt |x| R with h | h
  · rw [clip_eq h, ← pow_two]
    exact ⟨hx, le_rfl⟩
  · have he : x * clip R x = |x| * R := by
      rcases le_or_gt 0 x with hx₀ | hx₀
      · rw [abs_of_nonneg hx₀] at h ⊢
        have hn : -R ≤ x := by linarith
        simp [clip, max_eq_right hn, min_eq_left h.le]
      · rw [abs_of_neg hx₀] at h ⊢
        have hn : x ≤ -R := by linarith
        simp [clip, max_eq_left hn, min_eq_right (show -R ≤ R by linarith)]
    rw [he]
    constructor
    · exact hP.trans (by simpa [pow_two] using mul_le_mul_of_nonneg_right h.le hR)
    · rw [← sq_abs x, pow_two]
      exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)

theorem lipschitz_mul_bounded {A : Type*} [PseudoMetricSpace A] {f g : A → ℝ}
    {K J M N : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith J g)
    (hM : ∀ x, |f x| ≤ M) (hN : ∀ x, |g x| ≤ N) :
    LipschitzWith (M * J + N * K) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul]
  calc
    |f x * g x - f y * g y| = |f x * (g x - g y) + (f x - f y) * g y| := by
      congr 1
      ring
    _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
      simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
    _ ≤ (M : ℝ) * (J * dist x y) + (K * dist x y) * N := by
      have hf' := hf.dist_le_mul x y
      have hg' := hg.dist_le_mul x y
      rw [Real.dist_eq] at hf' hg'
      exact add_le_add
        (mul_le_mul (hM x) hg' (abs_nonneg _) M.coe_nonneg)
        (mul_le_mul hf' (hN y) (abs_nonneg _) (mul_nonneg K.coe_nonneg dist_nonneg))
    _ = _ := by ring

noncomputable def truncated (R c P Q x y : ℝ) : ℝ :=
  clip R x * (min ((clip R x) ^ 2) P + 3 * min ((clip R y) ^ 2) Q - c)

theorem truncated_coeff {R P Q : ℝ} (hR : 0 ≤ R) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (c x y : ℝ) :
    |min ((clip R x) ^ 2) P + 3 * min ((clip R y) ^ 2) Q - c| ≤ 4 * R ^ 2 + |c| := by
  have h (a B : ℝ) (hB : 0 ≤ B) : 0 ≤ min ((clip R a) ^ 2) B ∧
      min ((clip R a) ^ 2) B ≤ R ^ 2 := by
    refine ⟨le_min (sq_nonneg _) hB, (min_le_left _ _).trans ?_⟩
    exact (sq_le_sq).mpr (by simpa [abs_of_nonneg hR] using abs_clip hR a)
  obtain ⟨h₁, h₂⟩ := h x P hP
  obtain ⟨h₃, h₄⟩ := h y Q hQ
  have hc := le_abs_self c
  have hn := neg_le_abs c
  apply abs_le.mpr
  constructor <;> linarith

theorem truncated_lipschitz (R : ℝ≥0) (c : ℝ) :
    ∃ K : ℝ≥0, ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q →
      LipschitzWith K (fun z : ℝ × ℝ => truncated R c P Q z.1 z.2) := by
  have hl : LipschitzWith 1 (clip R) := by
    change LipschitzWith 1 (fun x : ℝ => min (R : ℝ) (max (-(R : ℝ)) x))
    exact (LipschitzWith.id.const_max (-(R : ℝ))).const_min (R : ℝ)
  have hs : LipschitzWith (R * 1 + R * 1) (fun x => (clip R x)^2) := by
    simpa only [pow_two] using
      lipschitz_mul_bounded hl hl (abs_clip R.coe_nonneg) (abs_clip R.coe_nonneg)
  let S := R * 1 + R * 1
  let M : ℝ≥0 := ⟨4 * (R : ℝ) ^ 2 + |c|, by positivity⟩
  refine ⟨R * (S + (3 * S + (R ^ 2) * 0) + 0) + M * (1 * 1), ?_⟩
  intro P Q hP hQ
  have hp : LipschitzWith S (fun z : ℝ × ℝ => min ((clip R z.1)^2) P) := by
    simpa only [S, mul_one, Function.comp_def] using (hs.min_const P).comp LipschitzWith.prod_fst
  have hq : LipschitzWith S (fun z : ℝ × ℝ => min ((clip R z.2)^2) Q) := by
    simpa only [S, mul_one, Function.comp_def] using (hs.min_const Q).comp LipschitzWith.prod_snd
  have h3 : LipschitzWith 0 (fun _ : ℝ × ℝ => (3 : ℝ)) := LipschitzWith.const' _
  have hq3 := lipschitz_mul_bounded (M := 3) (N := R ^ 2) h3 hq
    (fun _ => by norm_num) (fun z => by
      rw [abs_of_nonneg (le_min (sq_nonneg _) hQ), NNReal.coe_pow]
      exact (min_le_left _ _).trans ((sq_le_sq).mpr
        (by simpa [abs_of_nonneg R.coe_nonneg] using abs_clip R.coe_nonneg z.2)))
  have hcoeff := (hp.add hq3).sub (LipschitzWith.const' c : LipschitzWith 0
    (fun _ : ℝ × ℝ => c))
  exact lipschitz_mul_bounded (M := R) (N := M) (hl.comp LipschitzWith.prod_fst) hcoeff
    (fun z => abs_clip R.coe_nonneg z.1) (fun z => by
      exact truncated_coeff R.coe_nonneg hP hQ c z.1 z.2)

theorem truncated_le {R c P Q x y P' : ℝ}
    (hR : 0 ≤ R) (hp : 0 ≤ P) (hpR : P ≤ R ^ 2) (hqR : Q ≤ R ^ 2)
    (hd : 2 * P * (P + 3 * Q - c) ≤ P')
    (hx : P < x ^ 2) :
    2 * x * truncated R c P Q x y - P' ≤
      (2 * (4 * R ^ 2 + |c|)) * (x ^ 2 - P) := by
  obtain ⟨hlo, hhi⟩ := clip_mul_bounds hR hpR hx.le
  let A := P + 3 * Q - c
  have hnonneg : 0 ≤ x * clip R x := hp.trans hlo
  have hcoef : min ((clip R x)^2) P + 3 * min ((clip R y)^2) Q - c ≤ A := by
    dsimp [A]
    linarith [min_le_right ((clip R x)^2) P, min_le_right ((clip R y)^2) Q]
  have h₁ := mul_le_mul_of_nonneg_left hcoef hnonneg
  have h₂ : (x * clip R x - P) * A ≤ (x ^ 2 - P) * (4 * R ^ 2 + |c|) := by
    have hA : A ≤ 4 * R ^ 2 + |c| := by dsimp [A]; linarith [neg_le_abs c]
    exact (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hlo)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hhi P) (by positivity))
  unfold truncated
  dsimp [A] at h₁ h₂
  linarith only [h₁, h₂, hd]

theorem fst_deriv {u : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u v s t) : HasDerivWithinAt (fun x => (u x).1) v.1 s t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

theorem snd_deriv {u : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u v s t) : HasDerivWithinAt (fun x => (u x).2) v.2 s t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

theorem square_deriv {u : ℝ → ℝ} {v t : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt u v s t) :
    HasDerivWithinAt (fun x => u x ^ 2) (2 * u t * v) s t := by
  have hd := h.pow 2
  norm_num at hd
  exact hd

noncomputable def rotated (c d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (z.1^2 + 3*z.2^2 - c), z.2 * (z.2^2 + 3*z.1^2 - d))

def Attracts (c d : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ u : ℝ → ℝ × ℝ, u 0 = p ∧
    (∀ t ≥ 0, HasDerivWithinAt u (rotated c d (u t)) (Ici 0) t) ∧ Tendsto u atTop (𝓝 0)

theorem sq_bounded_tendsto_zero {u P : ℝ → ℝ}
    (hP : Tendsto P atTop (𝓝 0)) (hu : ∀ t ≥ 0, u t ^ 2 ≤ P t) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h := Filter.Tendsto.eventually_lt_const (show 0 < ε^2 by positivity) hP
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (0 : ℝ)))
  refine ⟨T, fun t ht => ?_⟩
  have ht' := hT t ht
  rw [Real.dist_eq, sub_zero]
  exact (sq_lt_sq.mp ((hu t ht'.2).trans_lt ht'.1)).trans_le (abs_of_pos hε).le

theorem bound_of_limit {P : ℝ → ℝ} (hc : ContinuousOn P (Ici 0))
    (hP : Tendsto P atTop (𝓝 0)) : ∃ M : ℝ, ∀ t ≥ 0, P t ≤ M := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Filter.Tendsto.eventually_lt_const zero_lt_one hP)
  obtain ⟨M, hM⟩ := bddAbove_def.mp
    (isCompact_Icc.bddAbove_image (hc.mono (fun t (ht : t ∈ Icc 0 T) => ht.1)))
  exact ⟨max M 1, fun t ht => (le_total t T).elim
    (fun h => (hM (P t) ⟨t, ⟨ht, h⟩, rfl⟩).trans (le_max_left _ _))
    (fun h => (hT t h).le.trans (le_max_right _ _))⟩

-- Squared amplitudes are bounded by a pair of decaying supersolutions.
theorem attracts_of_upper {c d : ℝ} {p : ℝ × ℝ} {P Q P' Q' : ℝ → ℝ}
    (hP : ∀ t ≥ 0, 0 ≤ P t) (hQ : ∀ t ≥ 0, 0 ≤ Q t)
    (hP' : ∀ t ≥ 0, HasDerivWithinAt P (P' t) (Ici 0) t)
    (hQ' : ∀ t ≥ 0, HasDerivWithinAt Q (Q' t) (Ici 0) t)
    (hP₀ : p.1^2 ≤ P 0) (hQ₀ : p.2^2 ≤ Q 0)
    (hPd : ∀ t ≥ 0, 2 * P t * (P t + 3 * Q t - c) ≤ P' t)
    (hQd : ∀ t ≥ 0, 2 * Q t * (Q t + 3 * P t - d) ≤ Q' t)
    (hPlim : Tendsto P atTop (𝓝 0)) (hQlim : Tendsto Q atTop (𝓝 0)) :
    Attracts c d p := by
  have hPc : ContinuousOn P (Ici 0) := fun t ht => (hP' t ht).continuousWithinAt
  have hQc : ContinuousOn Q (Ici 0) := fun t ht => (hQ' t ht).continuousWithinAt
  obtain ⟨A, hA⟩ := bound_of_limit hPc hPlim
  obtain ⟨B, hB⟩ := bound_of_limit hQc hQlim
  let R : ℝ≥0 := ⟨max 1 (max A B), (zero_le_one.trans (le_max_left _ _))⟩
  have hR : (1 : ℝ) ≤ R := le_max_left _ _
  have hRs : (R : ℝ) ≤ (R : ℝ)^2 := by nlinarith [sq_nonneg ((R : ℝ) - 1)]
  have hPR (t : ℝ) (ht : 0 ≤ t) : P t ≤ (R : ℝ)^2 :=
    (hA t ht).trans ((le_max_left A B).trans ((le_max_right (1 : ℝ) (max A B)).trans hRs))
  have hQR (t : ℝ) (ht : 0 ≤ t) : Q t ≤ (R : ℝ)^2 :=
    (hB t ht).trans ((le_max_right A B).trans ((le_max_right (1 : ℝ) (max A B)).trans hRs))
  -- Clamp the state and its squared amplitudes before applying global existence.
  let v (t : ℝ) (z : ℝ × ℝ) :=
    (truncated R c (P t) (Q t) z.1 z.2, truncated R d (Q t) (P t) z.2 z.1)
  obtain ⟨K₁, hK₁⟩ := truncated_lipschitz R c
  obtain ⟨K₂, hK₂⟩ := truncated_lipschitz R d
  have hvK (t : ℝ) (ht : 0 ≤ t) : LipschitzWith (max K₁ (K₂ * 1)) (v t) := by
    have hsw : LipschitzWith 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
      change LipschitzWith 1 (fun z : ℝ × ℝ => (z.2, z.1))
      simpa using (LipschitzWith.prod_snd.prodMk LipschitzWith.prod_fst :
        LipschitzWith (max 1 1) (fun z : ℝ × ℝ => (z.2, z.1)))
    exact (hK₁ _ _ (hP t ht) (hQ t ht)).prodMk
      ((hK₂ _ _ (hQ t ht) (hP t ht)).comp hsw)
  let L : ℝ≥0 := ⟨(R : ℝ) * (4 * (R : ℝ)^2 + |c| + |d|), by positivity⟩
  have hvL (t : ℝ) (ht : 0 ≤ t) (z : ℝ × ℝ) : ‖v t z‖ ≤ L := by
    have hb (C U V x y : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
        (hCD : |C| ≤ |c| + |d|) : |truncated R C U V x y| ≤ L := by
      rw [truncated, abs_mul]
      have hh := mul_le_mul (abs_clip R.coe_nonneg x)
        (truncated_coeff R.coe_nonneg hU hV C x y) (abs_nonneg _) R.coe_nonneg
      refine hh.trans ?_
      change (R : ℝ) * (4 * (R : ℝ)^2 + |C|) ≤ (R : ℝ) * (4 * (R : ℝ)^2 + |c| + |d|)
      exact mul_le_mul_of_nonneg_left (by linarith) R.coe_nonneg
    change max ‖truncated R c (P t) (Q t) z.1 z.2‖
      ‖truncated R d (Q t) (P t) z.2 z.1‖ ≤ L
    simp only [Real.norm_eq_abs, max_le_iff]
    exact ⟨hb c _ _ _ _ (hP t ht) (hQ t ht) (by linarith [abs_nonneg d]),
      hb d _ _ _ _ (hQ t ht) (hP t ht) (by linarith [abs_nonneg c])⟩
  have hvc (z : ℝ × ℝ) : ContinuousOn (fun t => v t z) (Ici 0) := by
    unfold v truncated
    fun_prop
  obtain ⟨u, hu₀, hu⟩ := bounded_flow hvK hvL hvc p
  have first_bound {U V U' x x' : ℝ → ℝ} {y : ℝ → ℝ} {C : ℝ}
      (hU : ∀ t ≥ 0, 0 ≤ U t)
      (hUR : ∀ t ≥ 0, U t ≤ (R : ℝ)^2) (hVR : ∀ t ≥ 0, V t ≤ (R : ℝ)^2)
      (hU' : ∀ t ≥ 0, HasDerivWithinAt U (U' t) (Ici 0) t)
      (hx' : ∀ t ≥ 0, HasDerivWithinAt x (x' t) (Ici 0) t)
      (hxe : ∀ t ≥ 0, x' t = truncated R C (U t) (V t) (x t) (y t))
      (h₀ : x 0 ^ 2 ≤ U 0) (hD : ∀ t ≥ 0, 2 * U t * (U t + 3 * V t - C) ≤ U' t)
      (t : ℝ) (ht : 0 ≤ t) : x t ^ 2 ≤ U t := by
    have hdiff (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun r => x r^2 - U r)
        (2 * x s * x' s - U' s) (Ici 0) s := by
      exact (square_deriv (hx' s hs)).sub (hU' s hs)
    apply sub_nonpos.mp
    refine nonpos_of_growth (f := fun r => x r ^ 2 - U r) (C := 2 * (4 * (R : ℝ)^2 + |C|)) ht
      (fun s hs => ((hdiff s hs.1).mono Icc_subset_Ici_self).continuousWithinAt)
      (sub_nonpos.mpr h₀)
      (fun s hs => (hdiff s hs.1).mono (Ici_subset_Ici.mpr hs.1)) ?_
    intro s hs hp
    rw [hxe s hs.1]
    exact truncated_le R.coe_nonneg (hU s hs.1)
      (hUR s hs.1) (hVR s hs.1) (hD s hs.1) (sub_pos.mp hp)
  have h₁ : ∀ t ≥ 0, (u t).1 ^ 2 ≤ P t :=
    first_bound hP hPR hQR hP' (fun t ht => fst_deriv (hu t ht)) (fun _ _ => rfl)
      (by simpa [hu₀] using hP₀) hPd
  have h₂ : ∀ t ≥ 0, (u t).2 ^ 2 ≤ Q t :=
    first_bound hQ hQR hPR hQ' (fun t ht => snd_deriv (hu t ht)) (fun _ _ => rfl)
      (by simpa [hu₀] using hQ₀) hQd
  have huP := sq_bounded_tendsto_zero hPlim h₁
  have huQ := sq_bounded_tendsto_zero hQlim h₂
  refine ⟨u, hu₀, fun t ht => ?_, huP.prodMk_nhds huQ⟩
  -- Both clamps are identities along this solution.
  have hclip₁ : clip R (u t).1 = (u t).1 := clip_eq
    (by simpa [abs_of_nonneg R.coe_nonneg] using sq_le_sq.mp ((h₁ t ht).trans (hPR t ht)))
  have hclip₂ : clip R (u t).2 = (u t).2 := clip_eq
    (by simpa [abs_of_nonneg R.coe_nonneg] using sq_le_sq.mp ((h₂ t ht).trans (hQR t ht)))
  simpa [rotated, v, truncated, hclip₁, hclip₂, min_eq_left (h₁ t ht), min_eq_left (h₂ t ht)]
    using hu t ht

open OMA.S_mo_292675

theorem coords_limit {u : ℝ → ℝ × ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun t => (u t).1) atTop (𝓝 0) ∧ Tendsto (fun t => (u t).2) atTop (𝓝 0) := by
  exact ⟨(continuous_fst.continuousAt (x := (0 : ℝ × ℝ))).tendsto.comp hu,
    (continuous_snd.continuousAt (x := (0 : ℝ × ℝ))).tendsto.comp hu⟩

theorem basin_rotated (k : ℝ) (p : ℝ × ℝ) :
    p ∈ basin k ↔ Attracts 1 (1 + 2*k) ((p.1 + p.2)/2, (p.1 - p.2)/2) := by
  constructor
  · rintro ⟨u, h₀, hd, ht⟩
    let w (t : ℝ) := (((u t).1 + (u t).2)/2, ((u t).1 - (u t).2)/2)
    obtain ⟨h₁, h₂⟩ := coords_limit ht
    refine ⟨w, by simp [w, h₀], ?_, ?_⟩
    · intro t h
      have dx := fst_deriv (hd t h)
      have dy := snd_deriv (hd t h)
      have hw := ((dx.add dy).div_const 2).prodMk ((dx.sub dy).div_const 2)
      convert hw using 1
      · rfl
      · unfold rotated w field
        congr 1 <;> ring
    · change Tendsto w atTop (𝓝 ((0 : ℝ), (0 : ℝ)))
      simpa [w] using ((h₁.add h₂).div_const 2).prodMk_nhds ((h₁.sub h₂).div_const 2)
  · rintro ⟨u, h₀, hd, ht⟩
    let w (t : ℝ) := ((u t).1 + (u t).2, (u t).1 - (u t).2)
    obtain ⟨h₁, h₂⟩ := coords_limit ht
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [w, h₀]
      apply Prod.ext <;> dsimp <;> ring
    · intro t h
      have dx := fst_deriv (hd t h)
      have dy := snd_deriv (hd t h)
      have hw := (dx.add dy).prodMk (dx.sub dy)
      convert hw using 1
      · rfl
      · unfold rotated w field
        congr 1 <;> ring
    · change Tendsto w atTop (𝓝 ((0 : ℝ), (0 : ℝ)))
      simpa [w] using (h₁.add h₂).prodMk_nhds (h₁.sub h₂)

theorem attracts_mono {c a b : ℝ} {p : ℝ × ℝ} (hab : a ≤ b) :
    Attracts c a p → Attracts c b p := by
  rintro ⟨u, h₀, hd, hlim⟩
  obtain ⟨h₁, h₂⟩ := coords_limit hlim
  apply attracts_of_upper (P := fun t => (u t).1 ^ 2) (Q := fun t => (u t).2 ^ 2)
    (P' := fun t => 2 * (u t).1 * (rotated c a (u t)).1)
    (Q' := fun t => 2 * (u t).2 * (rotated c a (u t)).2)
  · exact fun _ _ => sq_nonneg _
  · exact fun _ _ => sq_nonneg _
  · exact fun t ht => square_deriv (fst_deriv (hd t ht))
  · exact fun t ht => square_deriv (snd_deriv (hd t ht))
  · rw [h₀]
  · rw [h₀]
  · intro t _
    unfold rotated
    dsimp only
    ring_nf
    exact le_rfl
  · intro t _
    have h := mul_le_mul_of_nonneg_left
      (sub_le_sub_left hab ((u t).2 ^ 2 + 3 * (u t).1 ^ 2))
      (show 0 ≤ 2 * (u t).2 ^ 2 by positivity)
    exact h.trans_eq (by unfold rotated; dsimp; ring)
  · simpa using h₁.pow 2
  · simpa using h₂.pow 2

theorem coordinate_lt {x y : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ t ≥ 0, HasDerivWithinAt x (x t * (x t^2 + 3 * y t^2 - c)) (Ici 0) t)
    (hlim : Tendsto x atTop (𝓝 0)) : x 0 ^ 2 < c := by
  by_contra! h
  have hdiff (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun s => c - x s ^ 2)
      (-(2 * x t * (x t * (x t^2 + 3 * y t^2 - c)))) (Ici 0) t :=
    (square_deriv (hd t ht)).const_sub c
  have hh (T : ℝ) (hT : 0 ≤ T) : c ≤ x T ^ 2 := by
    have hp := nonpos_of_growth (f := fun s => c - x s ^ 2) (C := 2*c) hT
      (fun t ht => ((hdiff t ht.1).mono Icc_subset_Ici_self).continuousWithinAt) (sub_nonpos.mpr h)
      (fun t ht => (hdiff t ht.1).mono (Ici_subset_Ici.mpr ht.1)) (fun t _ hp => by
        have ha : -(2 * x t * (x t * (x t^2 + 3 * y t^2 - c))) ≤
            2 * x t^2 * (c - x t^2) := by
          nlinarith [mul_nonneg (sq_nonneg (x t)) (sq_nonneg (y t))]
        exact ha.trans (by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_pos.mp hp).le
              (show (0 : ℝ) ≤ 2 by norm_num)) hp.le))
    exact sub_nonpos.mp hp
  have hsq : Tendsto (fun t => x t ^ 2) atTop (𝓝 0) := by simpa using hlim.pow 2
  have hbad := (Filter.Tendsto.eventually_lt_const hc hsq).and (eventually_ge_atTop (0 : ℝ))
  obtain ⟨t, ht, ht₀⟩ := hbad.exists
  exact (not_lt_of_ge (hh t ht₀)) ht

theorem scalar_upper {r c : ℝ} (h : r ^ 2 < c) :
    ∃ (P P' : ℝ → ℝ), P 0 = r^2 ∧ (∀ t ≥ 0, 0 ≤ P t) ∧
      (∀ t ≥ 0, HasDerivWithinAt P (P' t) (Ici 0) t) ∧
      (∀ t ≥ 0, 2 * P t * (P t - c) ≤ P' t) ∧ Tendsto P atTop (𝓝 0) := by
  let m := 2 * (r^2 - c)
  have hm : m < 0 := by dsimp [m]; linarith
  let P (t : ℝ) := r^2 * Real.exp (m*t)
  refine ⟨P, fun t => m * P t, by simp [P], fun _ _ => by dsimp [P]; positivity, ?_, ?_, ?_⟩
  · intro t _
    have hl : HasDerivAt (fun s : ℝ => m * s) m t := by
      simpa using (hasDerivAt_id t).const_mul m
    change HasDerivWithinAt P (m * P t) (Ici 0) t
    rw [show m * P t = r^2 * (Real.exp (m*t) * m) by dsimp [P]; ring]
    exact (hl.exp.const_mul _).hasDerivWithinAt
  · intro t ht
    have hp : P t ≤ r ^ 2 := by
      exact mul_le_of_le_one_right (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hm.le ht))
    have hP : 0 ≤ P t := by dsimp [P]; positivity
    dsimp [m]
    nlinarith [mul_nonneg hP (sub_nonneg.mpr hp)]
  · simpa [P] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hm)).const_mul (r^2)

theorem attracts_axes {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (r : ℝ) :
    (Attracts c d (r, 0) ↔ r^2 < c) ∧ (Attracts c d (0, r) ↔ r^2 < d) := by
  constructor
  · constructor
    · rintro ⟨u, h₀, hu, hl⟩
      have h := coordinate_lt hc (y := fun t => (u t).2)
        (fun t ht => fst_deriv (hu t ht)) (coords_limit hl).1
      simpa [h₀] using h
    · intro hr
      obtain ⟨P, P', h₀, hp, hp', hpd, hlim⟩ := scalar_upper hr
      exact attracts_of_upper (Q := fun _ => 0) (Q' := fun _ => 0)
        hp (fun _ _ => le_rfl) hp' (fun _ _ => hasDerivWithinAt_const _ _ _)
        (by simp [h₀]) (by simp) (fun t ht => by simpa using hpd t ht)
        (by simp) hlim tendsto_const_nhds
  · constructor
    · rintro ⟨u, h₀, hu, hl⟩
      have h := coordinate_lt hd (y := fun t => (u t).1)
        (fun t ht => snd_deriv (hu t ht)) (coords_limit hl).2
      simpa [h₀] using h
    · intro hr
      obtain ⟨P, P', h₀, hp, hp', hpd, hlim⟩ := scalar_upper hr
      exact attracts_of_upper (P := fun _ => 0) (P' := fun _ => 0)
        (fun _ _ => le_rfl) hp (fun _ _ => hasDerivWithinAt_const _ _ _) hp'
        (by simp) (by simp [h₀]) (by simp)
        (fun t ht => by simpa using hpd t ht) tendsto_const_nhds hlim

theorem basin_axes (k : ℝ) (hk : -(1 / 2 : ℝ) < k) (r : ℝ) :
    ((r, r) ∈ basin k ↔ r ^ 2 < 1) ∧ ((r, -r) ∈ basin k ↔ r ^ 2 < 1 + 2 * k) := by
  rw [basin_rotated, basin_rotated]
  have h₁ : ((r + r)/2, (r - r)/2) = (r, 0) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₂ : ((r + -r)/2, (r - -r)/2) = (0, r) := by
    apply Prod.ext <;> dsimp <;> ring
  rw [h₁, h₂]
  exact attracts_axes zero_lt_one (by linarith) r

end CubicBasin

open OMA.S_mo_292675

theorem OMA.solution : type_of% @OMA.S_mo_292675.main := by
  refine ⟨?_, CubicBasin.basin_axes⟩
  intro a b ha hab
  have hsub : basin a ⊆ basin b := by
    intro p hp
    rw [CubicBasin.basin_rotated] at hp ⊢
    exact CubicBasin.attracts_mono (by linarith) hp
  apply (Set.ssubset_iff_of_subset hsub).mpr
  let r := Real.sqrt (1 + a + b)
  have hr : r^2 = 1 + a + b := Real.sq_sqrt (by linarith)
  refine ⟨(r, -r), (CubicBasin.basin_axes b (ha.trans hab) r).2.mpr (by linarith), ?_⟩
  intro h
  have := (CubicBasin.basin_axes a ha r).2.mp h
  linarith
