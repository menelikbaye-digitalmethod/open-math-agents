import OMAStatements.S_mo_237748
import Mathlib

open Filter Topology Set

namespace OMA.P_mo_237748

open OMA.S_mo_237748

private lemma leftLim_zero {M : Type*} [MetricSpace M] (α : Cadlag M) :
    Function.leftLim α.toFun 0 = α.toFun 0 := by
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (α.const_nonpos s (le_of_lt hs)).symm

private lemma tendsto_leftLim {M : Type*} [MetricSpace M] (α : Cadlag M) {t : ℝ} (ht : 0 < t) :
    Tendsto α.toFun (𝓝[<] t) (𝓝 (Function.leftLim α.toFun t)) := by
  obtain ⟨y, hy⟩ := α.left_lim t ht
  rwa [leftLim_eq_of_tendsto hy]

private lemma tc_bounds {lam : ℝ → ℝ} {δ : ℝ} (hl : TimeChangeWithin lam δ) {t : ℝ}
    (ht : 0 ≤ t) : Real.exp (-δ) * t ≤ lam t ∧ lam t ≤ Real.exp δ * t := by
  have h := hl.2 t 0 le_rfl ht
  rw [hl.1, sub_zero, sub_zero] at h
  exact h

private lemma tc_strict {lam : ℝ → ℝ} {δ : ℝ} (hl : TimeChangeWithin lam δ) {s t : ℝ}
    (ht : 0 ≤ t) (hts : t < s) : lam t < lam s := by
  have h := (hl.2 s t ht hts.le).1
  have : 0 < Real.exp (-δ) * (s - t) := mul_pos (Real.exp_pos _) (by linarith)
  linarith

private lemma tc_cont {lam : ℝ → ℝ} {δ : ℝ} (hl : TimeChangeWithin lam δ) :
    ContinuousOn lam (Ici 0) := by
  apply LipschitzOnWith.continuousOn (K := Real.toNNReal (Real.exp δ))
  apply LipschitzOnWith.of_dist_le'
  intro a ha b hb
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total a b with hab | hab
  · have h := hl.2 b a ha hab
    rw [abs_of_nonpos (by linarith [h.1, mul_nonneg (Real.exp_pos (-δ)).le (sub_nonneg.2 hab)]),
      abs_of_nonpos (by linarith)]
    linarith [h.2]
  · have h := hl.2 a b hb hab
    rw [abs_of_nonneg (by linarith [h.1, mul_nonneg (Real.exp_pos (-δ)).le (sub_nonneg.2 hab)]),
      abs_of_nonneg (by linarith)]
    linarith [h.2]

private lemma jump_nonneg {M : Type*} [MetricSpace M] (α : Cadlag M) (t : ℝ) : 0 ≤ jump α t :=
  dist_nonneg

private lemma jump_le {M : Type*} [MetricSpace M] {C : ℝ} (hC : ∀ a b : M, dist a b ≤ C)
    (α : Cadlag M) (t : ℝ) : jump α t ≤ C :=
  hC _ _

private lemma bdd {M : Type*} [MetricSpace M] {C : ℝ} (hC : ∀ a b : M, dist a b ≤ C)
    (α : Cadlag M) :
    BddAbove (range fun t : Ici (0 : ℝ) => Real.exp (-(t : ℝ)) * jump α t) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [t.2.out])
  have h2 := jump_nonneg α t
  have h3 := jump_le hC α t
  dsimp only
  nlinarith [Real.exp_pos (-(t : ℝ))]

private lemma le_G {M : Type*} [MetricSpace M] {C : ℝ} (hC : ∀ a b : M, dist a b ≤ C)
    (α : Cadlag M) {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) * jump α t ≤ G α :=
  le_ciSup (f := fun t : Ici (0 : ℝ) => Real.exp (-(t : ℝ)) * jump α t) (bdd hC α) ⟨t, ht⟩

private lemma G_le {M : Type*} [MetricSpace M] (α : Cadlag M) {c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) * jump α t ≤ c) : G α ≤ c := by
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.2 (le_refl (0 : ℝ))⟩⟩
  exact ciSup_le fun t => h t t.2

private lemma G_nonneg {M : Type*} [MetricSpace M] {C : ℝ} (hC : ∀ a b : M, dist a b ≤ C)
    (α : Cadlag M) : 0 ≤ G α :=
  (mul_nonneg (Real.exp_pos _).le (jump_nonneg α 0)).trans (le_G hC α le_rfl)

private lemma exp_neg_le {a b : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a) ≤ Real.exp (-b) + |a - b| := by
  rcases le_total a b with hab | hab
  · have e1 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by
      rw [← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (a - b)
    have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [e1, abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), Real.exp_pos (-a)]
  · have : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.2 (by linarith)
    linarith [abs_nonneg (a - b)]

private lemma tc_close {lam : ℝ → ℝ} {δ : ℝ} (hl : TimeChangeWithin lam δ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {t : ℝ} (ht : 0 ≤ t) : |lam t - t| ≤ 2 * δ * t := by
  obtain ⟨b1, b2⟩ := tc_bounds hl ht
  have e1 := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_nonneg hδ0]; exact hδ1)
  rw [abs_of_nonneg hδ0] at e1
  have e2 := (abs_le.1 e1).2
  have e3 := Real.add_one_le_exp (-δ)
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

private lemma jump_close {M : Type*} [MetricSpace M] (α β : Cadlag M) {lam : ℝ → ℝ} {δ η T : ℝ}
    (hl : TimeChangeWithin lam δ)
    (hclose : ∀ t ∈ Icc (0 : ℝ) T, dist (β.toFun t) (α.toFun (lam t)) < η)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : |jump β t - jump α (lam t)| ≤ 2 * η := by
  have hη : 0 < η := lt_of_le_of_lt dist_nonneg (hclose t ht)
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    simp only [jump, hl.1, leftLim_zero, dist_self, sub_zero, abs_zero]
    linarith
  · have hlt : 0 < lam t :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (tc_bounds hl ht.1).1
    have hβ := tendsto_leftLim β hpos
    have hα := tendsto_leftLim α hlt
    have hlam : Tendsto lam (𝓝[<] t) (𝓝[<] (lam t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((tc_cont hl).continuousAt (Ici_mem_nhds hpos)).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
        exact tc_strict hl hs.1.le hs.2
    have h1 : dist (Function.leftLim β.toFun t) (Function.leftLim α.toFun (lam t)) ≤ η := by
      apply le_of_tendsto (hβ.dist (hα.comp hlam))
      filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
      exact (hclose s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le
    have h2 := dist_dist_dist_le (β.toFun t) (Function.leftLim β.toFun t) (α.toFun (lam t))
      (Function.leftLim α.toFun (lam t))
    rw [Real.dist_eq] at h2
    unfold jump
    linarith [hclose t ht]

private lemma key {M : Type*} [MetricSpace M] {C : ℝ} (hC : ∀ a b : M, dist a b ≤ C)
    (α β : Cadlag M) (lam : ℝ → ℝ) (δ η T : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hT : 0 < T)
    (hl : TimeChangeWithin lam δ)
    (hclose : ∀ t ∈ Icc (0 : ℝ) T, dist (β.toFun t) (α.toFun (lam t)) < η) :
    G β ≤ G α + (2 * δ * T * C + 2 * η + Real.exp (-(T / 2)) * C) ∧
      G α ≤ G β + (2 * δ * T * C + 2 * η + Real.exp (-(T / 2)) * C) := by
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC (α.toFun 0) (α.toFun 0))
  have hGα := G_nonneg hC α
  have hGβ := G_nonneg hC β
  have hE : 0 ≤ Real.exp (-(T / 2)) * C := mul_nonneg (Real.exp_pos _).le hC0
  have hδT : 0 ≤ 2 * δ * T := by positivity
  -- comparison of the exponential weights on [0, T]
  have wt : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (-t) ≤ Real.exp (-lam t) + 2 * δ * T ∧
      Real.exp (-lam t) ≤ Real.exp (-t) + 2 * δ * T := by
    intro t ht
    have hc := tc_close hl hδ0.le (by linarith) ht.1
    have hlt0 : 0 ≤ lam t := le_trans (mul_nonneg (Real.exp_pos _).le ht.1) (tc_bounds hl ht.1).1
    have hδt : 2 * δ * t ≤ 2 * δ * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    constructor
    · have := exp_neg_le (a := t) (b := lam t) ht.1
      rw [abs_sub_comm] at this
      linarith
    · have := exp_neg_le (a := lam t) (b := t) hlt0
      linarith
  constructor
  · apply G_le
    intro t ht
    by_cases htT : t ≤ T
    · have htI : t ∈ Icc (0 : ℝ) T := ⟨ht, htT⟩
      have jc := abs_le.1 (jump_close α β hl hclose htI)
      have hlt0 : 0 ≤ lam t :=
        le_trans (mul_nonneg (Real.exp_pos _).le ht) (tc_bounds hl ht).1
      have hG := le_G hC α hlt0
      have e1 := (wt t htI).1
      have jnn := jump_nonneg α (lam t)
      have jle := jump_le hC α (lam t)
      have hex1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hexp := Real.exp_pos (-t)
      have hη : 0 < η := lt_of_le_of_lt dist_nonneg (hclose t htI)
      have ha : Real.exp (-t) * jump β t ≤ Real.exp (-t) * (jump α (lam t) + 2 * η) :=
        mul_le_mul_of_nonneg_left (by linarith) hexp.le
      have hb : Real.exp (-t) * jump α (lam t) ≤ (Real.exp (-lam t) + 2 * δ * T) * jump α (lam t) :=
        mul_le_mul_of_nonneg_right e1 jnn
      have hc : 2 * δ * T * jump α (lam t) ≤ 2 * δ * T * C := mul_le_mul_of_nonneg_left jle hδT
      have hd : Real.exp (-t) * (2 * η) ≤ 2 * η := by nlinarith
      nlinarith
    · rw [not_le] at htT
      have h1 : Real.exp (-t) ≤ Real.exp (-(T / 2)) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-t) * jump β t ≤ Real.exp (-(T / 2)) * C :=
        mul_le_mul h1 (jump_le hC β t) (jump_nonneg β t) (Real.exp_pos _).le
      have hη : 0 < η := lt_of_le_of_lt dist_nonneg (hclose 0 ⟨le_rfl, hT.le⟩)
      nlinarith
  · apply G_le
    intro u hu
    by_cases huT : u ≤ lam T
    · have hcont : ContinuousOn lam (Icc 0 T) := (tc_cont hl).mono Icc_subset_Ici_self
      obtain ⟨t, htI, rfl⟩ := intermediate_value_Icc hT.le hcont ⟨by rw [hl.1]; exact hu, huT⟩
      have jc := abs_le.1 (jump_close α β hl hclose htI)
      have hG := le_G hC β htI.1
      have e2 := (wt t htI).2
      have jnn := jump_nonneg α (lam t)
      have jle := jump_le hC α (lam t)
      have hex1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [htI.1])
      have hexp := Real.exp_pos (-t)
      have hη : 0 < η := lt_of_le_of_lt dist_nonneg (hclose t htI)
      have ha : Real.exp (-lam t) * jump α (lam t) ≤
          (Real.exp (-t) + 2 * δ * T) * jump α (lam t) :=
        mul_le_mul_of_nonneg_right e2 jnn
      have hb : Real.exp (-t) * jump α (lam t) ≤ Real.exp (-t) * (jump β t + 2 * η) :=
        mul_le_mul_of_nonneg_left (by linarith) hexp.le
      have hc : 2 * δ * T * jump α (lam t) ≤ 2 * δ * T * C := mul_le_mul_of_nonneg_left jle hδT
      have hd : Real.exp (-t) * (2 * η) ≤ 2 * η := by nlinarith
      nlinarith
    · rw [not_le] at huT
      have hlT := (tc_bounds hl hT.le).1
      have e3 := Real.add_one_le_exp (-δ)
      have hhalf : T / 2 ≤ lam T := by nlinarith
      have h1 : Real.exp (-u) ≤ Real.exp (-(T / 2)) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-u) * jump α u ≤ Real.exp (-(T / 2)) * C :=
        mul_le_mul h1 (jump_le hC α u) (jump_nonneg α u) (Real.exp_pos _).le
      have hη : 0 < η := lt_of_le_of_lt dist_nonneg (hclose 0 ⟨le_rfl, hT.le⟩)
      nlinarith

end OMA.P_mo_237748

open OMA.P_mo_237748 in
theorem OMA.solution : type_of% @OMA.S_mo_237748.main := by
  intro M _ C hC x y h
  obtain ⟨lam, -, hγ, hsup⟩ := h
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC (y.toFun 0) (y.toFun 0))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ s in atTop, C * Real.exp (-s) < ε / 4 := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 h1
  set T₁ := max T₀ 1 with hT₁
  have hT₁pos : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT₁exp : Real.exp (-(2 * T₁ / 2)) * C < ε / 4 := by
    rw [show 2 * T₁ / 2 = T₁ by ring, mul_comm]
    exact hT₀ T₁ (le_max_left _ _)
  set T := 2 * T₁ with hT
  have hTpos : 0 < T := by positivity
  set δ := min (1 / 2 : ℝ) (ε / (16 * T * (C + 1))) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ * (16 * T * (C + 1)) ≤ ε := by
    have := min_le_right (1 / 2 : ℝ) (ε / (16 * T * (C + 1)))
    rwa [← hδ, le_div_iff₀ (by positivity)] at this
  have hδTC : 2 * δ * T * C ≤ ε / 8 := by
    have : 0 ≤ δ * T := mul_nonneg hδpos.le hTpos.le
    nlinarith
  filter_upwards [hγ δ hδpos, hsup T hTpos (ε / 16) (by positivity)] with n hn1 hn2
  obtain ⟨k1, k2⟩ := key hC y (x n) (lam n) δ (ε / 16) T hδpos hδ1 hTpos hn1 hn2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
