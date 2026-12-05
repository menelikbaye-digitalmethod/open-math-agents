import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1
import Mathlib

/-!
A compact covering gives a sequence of targets for Brown's radial engulfing
argument. Start with a relatively compact open cell and enlarge its
coordinate balls by ambient homeomorphisms, keeping the previous coordinates
on each ball. The resulting charts stabilize on every bounded subset.
-/

namespace CompactEngulfing

open Set Topology Metric

-- Brown's radial engulfing argument follows @nijv's proof of
-- PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R1.H4.R1.H4.

section RadialHomeo

/-- Piecewise-linear radial profile fixing [0, c] and [S, infty) and mapping [c, a] onto [c, b]. -/
private noncomputable def plFunc (c a b S t : ℝ) : ℝ :=
  if t ≤ c then t
  else if t ≤ a then c + (b - c) / (a - c) * (t - c)
  else if t ≤ S then b + (S - b) / (S - a) * (t - a)
  else t

/-- Continuous radial scale factor equal to plFunc t / t for t > c and 1 for t <= c. -/
private noncomputable def plScale (c a b S t : ℝ) : ℝ :=
  if t ≤ c then 1
  else plFunc c a b S t / max t c

private lemma plFunc_continuous {c a b S : ℝ} (hca : c < a) (haS : a < S) :
    Continuous (plFunc c a b S) := by
  unfold plFunc
  have h1 : Continuous (fun t : ℝ =>
      if t ≤ S then b + (S - b) / (S - a) * (t - a) else t) := by
    apply Continuous.if_le
    · fun_prop
    · exact continuous_id
    · exact continuous_id
    · exact continuous_const
    · intro x hx
      rw [hx]
      have hSa : S - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt haS)
      field_simp [hSa]
      ring
  have h2 : Continuous (fun t : ℝ =>
      if t ≤ a then c + (b - c) / (a - c) * (t - c)
      else if t ≤ S then b + (S - b) / (S - a) * (t - a) else t) := by
    apply Continuous.if_le
    · fun_prop
    · exact h1
    · exact continuous_id
    · exact continuous_const
    · intro x hx
      rw [hx, if_pos (le_of_lt haS)]
      have hac : a - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hca)
      field_simp [hac]
      ring
  apply Continuous.if_le
  · exact continuous_id
  · exact h2
  · exact continuous_id
  · exact continuous_const
  · intro x hx
    rw [hx, if_pos (le_of_lt hca)]
    ring

private lemma plScale_continuous {c a b S : ℝ} (hc : 0 < c) (hca : c < a) (haS : a < S) :
    Continuous (plScale c a b S) := by
  unfold plScale
  apply Continuous.if_le
  · exact continuous_const
  · refine (plFunc_continuous hca haS).div (continuous_id.max continuous_const) ?_
    intro t
    exact ne_of_gt (lt_of_lt_of_le hc (le_max_right t c))
  · exact continuous_id
  · exact continuous_const
  · intro x hx
    rw [hx]
    simp [plFunc, ne_of_gt hc]

private lemma plScale_pos {c a b S : ℝ} (hc : 0 < c) (hca : c < a) (hcb : c < b)
    (haS : a < S) (hbS : b < S) (t : ℝ) :
    0 < plScale c a b S t := by
  unfold plScale
  split_ifs with htc
  · exact one_pos
  · push Not at htc
    have hmax : max t c = t := max_eq_left (le_of_lt htc)
    rw [hmax]
    apply div_pos _ (lt_trans hc htc)
    unfold plFunc
    rw [if_neg (not_le.mpr htc)]
    split_ifs with hta htS
    · have h1 : 0 < (b - c) / (a - c) * (t - c) :=
        mul_pos (div_pos (sub_pos.mpr hcb) (sub_pos.mpr hca)) (sub_pos.mpr htc)
      linarith
    · push Not at hta
      have h1 : 0 < (S - b) / (S - a) * (t - a) :=
        mul_pos (div_pos (sub_pos.mpr hbS) (sub_pos.mpr haS)) (sub_pos.mpr hta)
      linarith
    · linarith

private lemma plScale_mul {c a b S : ℝ} (hc : 0 < c) (t : ℝ) :
    plScale c a b S t * t = plFunc c a b S t := by
  unfold plScale
  split_ifs with htc
  · simp [plFunc, htc]
  · push Not at htc
    have hmax : max t c = t := max_eq_left (le_of_lt htc)
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans hc htc)
    rw [hmax, div_mul_cancel₀ _ ht0]

private lemma plFunc_invol {c a b S : ℝ} (hca : c < a) (hcb : c < b)
    (haS : a < S) (hbS : b < S) (t : ℝ) :
    plFunc c b a S (plFunc c a b S t) = t := by
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hca)
  have hbc : b - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hcb)
  have hSa : S - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt haS)
  have hSb : S - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbS)
  by_cases htc : t ≤ c
  · simp [plFunc, htc]
  · push Not at htc
    by_cases hta : t ≤ a
    · have hu_eq : plFunc c a b S t = c + (b - c) / (a - c) * (t - c) := by
        simp [plFunc, not_le.mpr htc, hta]
      rw [hu_eq]
      have h1 : c < c + (b - c) / (a - c) * (t - c) := by
        have := mul_pos (div_pos (sub_pos.mpr hcb) (sub_pos.mpr hca)) (sub_pos.mpr htc)
        linarith
      have h2 : c + (b - c) / (a - c) * (t - c) ≤ b := by
        have hfrac : (t - c) / (a - c) ≤ 1 :=
          (div_le_one (sub_pos.mpr hca)).mpr (by linarith)
        have hmul : (b - c) / (a - c) * (t - c) ≤ b - c := by
          have : (b - c) / (a - c) * (t - c) = (b - c) * ((t - c) / (a - c)) := by ring
          rw [this]
          nlinarith [sub_pos.mpr hcb]
        linarith
      unfold plFunc
      rw [if_neg (not_le.mpr h1), if_pos h2]
      field_simp [hac, hbc]
      ring
    · push Not at hta
      by_cases htS : t ≤ S
      · have hu_eq : plFunc c a b S t = b + (S - b) / (S - a) * (t - a) := by
          simp [plFunc, not_le.mpr htc, not_le.mpr hta, htS]
        rw [hu_eq]
        have h1 : b < b + (S - b) / (S - a) * (t - a) := by
          have := mul_pos (div_pos (sub_pos.mpr hbS) (sub_pos.mpr haS)) (sub_pos.mpr hta)
          linarith
        have h1' : c < b + (S - b) / (S - a) * (t - a) := lt_trans hcb h1
        have h2 : b + (S - b) / (S - a) * (t - a) ≤ S := by
          have hfrac : (t - a) / (S - a) ≤ 1 :=
            (div_le_one (sub_pos.mpr haS)).mpr (by linarith)
          have hmul : (S - b) / (S - a) * (t - a) ≤ S - b := by
            have : (S - b) / (S - a) * (t - a) = (S - b) * ((t - a) / (S - a)) := by ring
            rw [this]
            nlinarith [sub_pos.mpr hbS]
          linarith
        unfold plFunc
        rw [if_neg (not_le.mpr h1'), if_neg (not_le.mpr h1), if_pos h2]
        field_simp [hSa, hSb]
        ring
      · push Not at htS
        have hu_eq : plFunc c a b S t = t := by
          simp [plFunc, not_le.mpr htc, not_le.mpr hta, not_le.mpr htS]
        rw [hu_eq]
        have htc' : ¬ t ≤ c := not_le.mpr htc
        have htb' : ¬ t ≤ b := not_le.mpr (lt_trans hbS htS)
        have htS' : ¬ t ≤ S := not_le.mpr htS
        simp [plFunc, htc', htb', htS']

private lemma plFunc_le_b {c a b S : ℝ} (hca : c < a) (hcb : c < b) {t : ℝ} (hta : t ≤ a) :
    plFunc c a b S t ≤ b := by
  unfold plFunc
  split_ifs with htc
  · linarith
  · push Not at htc
    have hfrac : (t - c) / (a - c) ≤ 1 := (div_le_one (sub_pos.mpr hca)).mpr (by linarith)
    have hmul : (b - c) / (a - c) * (t - c) ≤ b - c := by
      have : (b - c) / (a - c) * (t - c) = (b - c) * ((t - c) / (a - c)) := by ring
      rw [this]
      nlinarith [sub_pos.mpr hcb]
    linarith

private lemma plFunc_le_S {c a b S : ℝ} (hca : c < a) (hcb : c < b) (haS : a < S) (hbS : b < S)
    {t : ℝ} (htS : t ≤ S) :
    plFunc c a b S t ≤ S := by
  by_cases hta : t ≤ a
  · exact le_trans (plFunc_le_b hca hcb hta) (le_of_lt hbS)
  · push Not at hta
    have htc : ¬ t ≤ c := not_le.mpr (lt_trans hca hta)
    unfold plFunc
    rw [if_neg htc, if_neg (not_le.mpr hta), if_pos htS]
    have hfrac : (t - a) / (S - a) ≤ 1 := (div_le_one (sub_pos.mpr haS)).mpr (by linarith)
    have hmul : (S - b) / (S - a) * (t - a) ≤ S - b := by
      have : (S - b) / (S - a) * (t - a) = (S - b) * ((t - a) / (S - a)) := by ring
      rw [this]
      nlinarith [sub_pos.mpr hbS]
    linarith

private lemma plScale_eq_one_of_le {c a b S t : ℝ} (htc : t ≤ c) :
    plScale c a b S t = 1 := by
  simp [plScale, htc]

private lemma plScale_eq_one_of_ge {c a b S t : ℝ} (hc : 0 < c) (hca : c < a) (haS : a < S)
    (hSt : S ≤ t) :
    plScale c a b S t = 1 := by
  have htc : c < t := lt_of_lt_of_le (lt_trans hca haS) hSt
  have hta : a < t := lt_of_lt_of_le haS hSt
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans hc htc)
  unfold plScale
  rw [if_neg (not_le.mpr htc), max_eq_left (le_of_lt htc)]
  unfold plFunc
  rw [if_neg (not_le.mpr htc), if_neg (not_le.mpr hta)]
  split_ifs with htS
  · have hEq : t = S := le_antisymm htS hSt
    rw [hEq]
    have hSa : S - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt haS)
    have hnum : b + (S - b) / (S - a) * (S - a) = S := by
      field_simp [hSa]
      ring
    rw [hnum, div_self (hEq ▸ ht0)]
  · exact div_self ht0

/-- Radial homeomorphism of EuclideanSpace ℝ (Fin n) fixing closedBall 0 c and the complement of
ball 0 S, while mapping closedBall 0 a onto closedBall 0 b. -/
private noncomputable def radialAnnulusHomeo (n : ℕ) (c a b S : ℝ)
    (hc : 0 < c) (hca : c < a) (hcb : c < b) (haS : a < S) (hbS : b < S) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun v := plScale c a b S ‖v‖ • v
  invFun v := plScale c b a S ‖v‖ • v
  left_inv v := by
    dsimp only
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hs1 : 0 < plScale c a b S ‖v‖ := plScale_pos hc hca hcb haS hbS ‖v‖
      have hnw : ‖plScale c a b S ‖v‖ • v‖ = plFunc c a b S ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs1, plScale_mul hc]
      rw [hnw, smul_smul]
      have hprod : plScale c b a S (plFunc c a b S ‖v‖) * plScale c a b S ‖v‖ = 1 := by
        have h1 : plScale c b a S (plFunc c a b S ‖v‖) * plFunc c a b S ‖v‖ = ‖v‖ := by
          rw [plScale_mul hc, plFunc_invol hca hcb haS hbS]
        have h2 : (plScale c b a S (plFunc c a b S ‖v‖) * plScale c a b S ‖v‖) * ‖v‖ = 1 * ‖v‖ := by
          rw [mul_assoc, plScale_mul hc, h1, one_mul]
        exact mul_right_cancel₀ (ne_of_gt hnv) h2
      rw [hprod, one_smul]
  right_inv v := by
    dsimp only
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hs1 : 0 < plScale c b a S ‖v‖ := plScale_pos hc hcb hca hbS haS ‖v‖
      have hnw : ‖plScale c b a S ‖v‖ • v‖ = plFunc c b a S ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs1, plScale_mul hc]
      rw [hnw, smul_smul]
      have hprod : plScale c a b S (plFunc c b a S ‖v‖) * plScale c b a S ‖v‖ = 1 := by
        have h1 : plScale c a b S (plFunc c b a S ‖v‖) * plFunc c b a S ‖v‖ = ‖v‖ := by
          rw [plScale_mul hc, plFunc_invol hcb hca hbS haS]
        have h2 : (plScale c a b S (plFunc c b a S ‖v‖) * plScale c b a S ‖v‖) * ‖v‖ = 1 * ‖v‖ := by
          rw [mul_assoc, plScale_mul hc, h1, one_mul]
        exact mul_right_cancel₀ (ne_of_gt hnv) h2
      rw [hprod, one_smul]
  continuous_toFun :=
    ((plScale_continuous hc hca haS).comp continuous_norm).smul continuous_id
  continuous_invFun :=
    ((plScale_continuous hc hcb hbS).comp continuous_norm).smul continuous_id

private lemma norm_radialAnnulusHomeo {n : ℕ} {c a b S : ℝ}
    (hc : 0 < c) (hca : c < a) (hcb : c < b) (haS : a < S) (hbS : b < S)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖radialAnnulusHomeo n c a b S hc hca hcb haS hbS v‖ = plFunc c a b S ‖v‖ := by
  change ‖plScale c a b S ‖v‖ • v‖ = plFunc c a b S ‖v‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (plScale_pos hc hca hcb haS hbS ‖v‖), plScale_mul hc]

private lemma norm_radialAnnulusHomeo_symm {n : ℕ} {c a b S : ℝ}
    (hc : 0 < c) (hca : c < a) (hcb : c < b) (haS : a < S) (hbS : b < S)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(radialAnnulusHomeo n c a b S hc hca hcb haS hbS).symm v‖ = plFunc c b a S ‖v‖ := by
  change ‖plScale c b a S ‖v‖ • v‖ = plFunc c b a S ‖v‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (plScale_pos hc hcb hca hbS haS ‖v‖), plScale_mul hc]

private lemma radialAnnulusHomeo_eq_self_of_le {n : ℕ} {c a b S : ℝ}
    (hc : 0 < c) (hca : c < a) (hcb : c < b) (haS : a < S) (hbS : b < S)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ c) :
    radialAnnulusHomeo n c a b S hc hca hcb haS hbS v = v := by
  change plScale c a b S ‖v‖ • v = v
  rw [plScale_eq_one_of_le hv, one_smul]

private lemma radialAnnulusHomeo_eq_self_of_ge {n : ℕ} {c a b S : ℝ}
    (hc : 0 < c) (hca : c < a) (hcb : c < b) (haS : a < S) (hbS : b < S)
    {v : EuclideanSpace ℝ (Fin n)} (hv : S ≤ ‖v‖) :
    radialAnnulusHomeo n c a b S hc hca hcb haS hbS v = v := by
  change plScale c a b S ‖v‖ • v = v
  rw [plScale_eq_one_of_ge hc hca haS hv, one_smul]

end RadialHomeo

section ExtendHomeo

open scoped Classical

/-- Function underlying the extension of a compactly supported chart homeomorphism by identity. -/
private noncomputable def extendFun {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    (φ : X → N) (hφ : IsOpenEmbedding φ) (ψ : X ≃ₜ X) (y : N) : N :=
  if hy : y ∈ range φ then φ (ψ (hφ.isEmbedding.toHomeomorph.symm ⟨y, hy⟩)) else y

private lemma extendFun_apply_mem {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    {φ : X → N} (hφ : IsOpenEmbedding φ) (ψ : X ≃ₜ X) (x : X) :
    extendFun φ hφ ψ (φ x) = φ (ψ x) := by
  unfold extendFun
  rw [dif_pos ⟨x, rfl⟩, hφ.isEmbedding.toHomeomorph_symm_apply]

private lemma extendFun_apply_not_mem {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    {φ : X → N} (hφ : IsOpenEmbedding φ) (ψ : X ≃ₜ X) {y : N} (hy : y ∉ range φ) :
    extendFun φ hφ ψ y = y := by
  unfold extendFun
  rw [dif_neg hy]

private lemma extendFun_continuous {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] [T2Space N]
    (φ : X → N) (hφ : IsOpenEmbedding φ) (ψ : X ≃ₜ X)
    (K : Set X) (hK : IsCompact K) (hψ : ∀ x, x ∉ K → ψ x = x) :
    Continuous (extendFun φ hφ ψ) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ range φ
  · have hcontOn : ContinuousOn (extendFun φ hφ ψ) (range φ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (range φ).domRestrict (extendFun φ hφ ψ) =
          fun z : range φ => φ (ψ (hφ.isEmbedding.toHomeomorph.symm z)) := by
        funext ⟨z, hz⟩
        change extendFun φ hφ ψ z = _
        unfold extendFun
        rw [dif_pos hz]
      rw [hEq]
      exact hφ.continuous.comp (ψ.continuous.comp hφ.isEmbedding.toHomeomorph.symm.continuous)
    exact hcontOn.continuousAt (hφ.isOpen_range.mem_nhds hy)
  · have hclosed : IsClosed (φ '' K) := (hK.image hφ.continuous).isClosed
    have hy_compl : y ∈ (φ '' K)ᶜ := by
      intro hmem
      exact hy (image_subset_range φ K hmem)
    have hnbhd : (φ '' K)ᶜ ∈ 𝓝 y := hclosed.isOpen_compl.mem_nhds hy_compl
    have hev : extendFun φ hφ ψ =ᶠ[𝓝 y] id := by
      filter_upwards [hnbhd] with z hz
      by_cases hzr : z ∈ range φ
      · rcases hzr with ⟨x, rfl⟩
        rw [extendFun_apply_mem]
        have hxK : x ∉ K := fun hx => hz ⟨x, hx, rfl⟩
        rw [hψ x hxK]
        rfl
      · rw [extendFun_apply_not_mem hφ ψ hzr]
        rfl
    exact continuousAt_id.congr hev.symm

/-- Extend a compactly supported homeomorphism along an open embedding into a T2 space. -/
private noncomputable def extendHomeo {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] [T2Space N]
    (φ : X → N) (hφ : IsOpenEmbedding φ) (ψ : X ≃ₜ X)
    (K : Set X) (hK : IsCompact K) (hψ : ∀ x, x ∉ K → ψ x = x) :
    N ≃ₜ N where
  toFun := extendFun φ hφ ψ
  invFun := extendFun φ hφ ψ.symm
  left_inv y := by
    by_cases hy : y ∈ range φ
    · rcases hy with ⟨x, rfl⟩
      rw [extendFun_apply_mem, extendFun_apply_mem, ψ.symm_apply_apply]
    · rw [extendFun_apply_not_mem hφ ψ hy, extendFun_apply_not_mem hφ ψ.symm hy]
  right_inv y := by
    by_cases hy : y ∈ range φ
    · rcases hy with ⟨x, rfl⟩
      rw [extendFun_apply_mem, extendFun_apply_mem, ψ.apply_symm_apply]
    · rw [extendFun_apply_not_mem hφ ψ.symm hy, extendFun_apply_not_mem hφ ψ hy]
  continuous_toFun := extendFun_continuous φ hφ ψ K hK hψ
  continuous_invFun := by
    refine extendFun_continuous φ hφ ψ.symm K hK ?_
    intro x hx
    have h1 : ψ x = x := hψ x hx
    calc ψ.symm x = ψ.symm (ψ x) := by rw [h1]
      _ = x := ψ.symm_apply_apply x

private lemma extendHomeo_apply_mem {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] [T2Space N]
    {φ : X → N} (hφ : IsOpenEmbedding φ) (ψ : X ≃ₜ X)
    (K : Set X) (hK : IsCompact K) (hψ : ∀ x, x ∉ K → ψ x = x) (x : X) :
    extendHomeo φ hφ ψ K hK hψ (φ x) = φ (ψ x) :=
  extendFun_apply_mem hφ ψ x

private lemma extendHomeo_symm_apply_mem {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] [T2Space N]
    {φ : X → N} (hφ : IsOpenEmbedding φ) (ψ : X ≃ₜ X)
    (K : Set X) (hK : IsCompact K) (hψ : ∀ x, x ∉ K → ψ x = x) (x : X) :
    (extendHomeo φ hφ ψ K hK hψ).symm (φ x) = φ (ψ.symm x) :=
  extendFun_apply_mem hφ ψ.symm x

private lemma extendHomeo_mapsTo_of_range_subset {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [T2Space N] {φ : X → N} (hφ : IsOpenEmbedding φ) (ψ : X ≃ₜ X)
    (K : Set X) (hK : IsCompact K) (hψ : ∀ x, x ∉ K → ψ x = x)
    {U : Set N} (hU : range φ ⊆ U) {y : N} (hy : y ∈ U) :
    extendHomeo φ hφ ψ K hK hψ y ∈ U := by
  by_cases hyr : y ∈ range φ
  · rcases hyr with ⟨x, rfl⟩
    rw [extendHomeo_apply_mem]
    exact hU ⟨ψ x, rfl⟩
  · change extendFun φ hφ ψ y ∈ U
    rw [extendFun_apply_not_mem hφ ψ hyr]
    exact hy

end ExtendHomeo

section Engulfing

/-- Translation homeomorphism v ↦ v + x₀ on EuclideanSpace ℝ (Fin n). -/
private def translateHomeo (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun v := v + x₀
  invFun v := v - x₀
  left_inv v := add_sub_cancel_right v x₀
  right_inv v := sub_add_cancel v x₀
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

private lemma compact_subset_image_closedBall {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : EuclideanSpace ℝ (Fin n) → X} (hf : IsOpenEmbedding f)
    {K : Set X} (hK : IsCompact K) (hKf : K ⊆ range f) (c : EuclideanSpace ℝ (Fin n)) :
    ∃ R : ℝ, K ⊆ f '' closedBall c R := by
  have hpre : IsCompact (f ⁻¹' K) := (hf.isInducing.isCompact_preimage_iff hKf).2 hK
  obtain ⟨R, hR⟩ := hpre.isBounded.subset_closedBall c
  rw [← image_preimage_eq_of_subset hKf]
  exact ⟨R, image_mono hR⟩

/-- Morton Brown's elementary radial-engulfing lemma (1961): given open Euclidean charts
f, g with range f ⊆ range g, a ball closedBall 0 r, and a compact set C ⊆ range g, there is
a homeomorphism Φ : N ≃ₜ N and S ≥ r + 1 such that Φ fixes f '' closedBall 0 r pointwise,
and C ⊆ (Φ.symm ∘ f) '' closedBall 0 S. -/
private lemma brown_engulfing {n : ℕ} {N : Type*} [TopologicalSpace N] [T2Space N]
    {f g : EuclideanSpace ℝ (Fin n) → N} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hfg : range f ⊆ range g) {r : ℝ} (hr : 0 < r)
    {C : Set N} (hC : IsCompact C) (hCg : C ⊆ range g) :
    ∃ (Φ : N ≃ₜ N) (S : ℝ),
      r + 1 ≤ S ∧
      (∀ x ∈ f '' Metric.closedBall 0 r, Φ x = x) ∧
      C ⊆ (Φ.symm ∘ f) '' Metric.closedBall 0 S := by
  obtain ⟨x₀, hgx₀⟩ := hfg (show f 0 ∈ range f from ⟨0, rfl⟩)
  -- Step 1: Choose ε > 0 with g '' closedBall x₀ (2 * ε) ⊆ range f.
  have hW_open : IsOpen (g ⁻¹' range f) := hf.isOpen_range.preimage hg.continuous
  have hx₀W : x₀ ∈ g ⁻¹' range f := by
    change g x₀ ∈ range f
    rw [hgx₀]
    exact ⟨0, rfl⟩
  obtain ⟨ε₁, hε₁, hball_ε₁⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀W
  set ε : ℝ := ε₁ / 3 with hε_def
  have hε : 0 < ε := by positivity
  have hg_2ε_sub : g '' Metric.closedBall x₀ (2 * ε) ⊆ range f := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ Metric.ball x₀ ε₁ := by
      rw [Metric.mem_closedBall] at hw
      rw [Metric.mem_ball]
      linarith
    exact hball_ε₁ hw'
  -- Step 2: Choose δ ∈ (0, r) with f '' closedBall 0 δ ⊆ g '' closedBall x₀ ε.
  have hV_open : IsOpen (f ⁻¹' (g '' Metric.ball x₀ ε)) :=
    (hg.isOpenMap _ Metric.isOpen_ball).preimage hf.continuous
  have h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ f ⁻¹' (g '' Metric.ball x₀ ε) := by
    change f 0 ∈ g '' Metric.ball x₀ ε
    rw [← hgx₀]
    exact ⟨x₀, Metric.mem_ball_self hε, rfl⟩
  obtain ⟨δ₁, hδ₁, hball_δ₁⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  let δ : ℝ := min (δ₁ / 2) (r / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hf_δ_sub : f '' Metric.closedBall 0 δ ⊆ g '' Metric.closedBall x₀ ε := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ Metric.ball 0 δ₁ := by
      rw [Metric.mem_closedBall] at hv
      rw [Metric.mem_ball]
      have : δ ≤ δ₁ / 2 := min_le_left _ _
      linarith
    rcases hball_δ₁ hv' with ⟨w, hw, hgw⟩
    exact ⟨w, Metric.ball_subset_closedBall hw, hgw⟩
  -- Step 3: Choose S ≥ r + 1 with g '' closedBall x₀ (2 * ε) ⊆ f '' closedBall 0 S.
  obtain ⟨M₁, hM₁⟩ := compact_subset_image_closedBall hf
    ((isCompact_closedBall x₀ (2 * ε)).image hg.continuous) hg_2ε_sub 0
  let S : ℝ := max (r + 1) M₁
  have hrS_le : r + 1 ≤ S := le_max_left _ _
  have hrS : r < S := by linarith
  have hδS : δ < S := lt_trans hδr hrS
  have hg_2ε_sub_fS : g '' Metric.closedBall x₀ (2 * ε) ⊆ f '' Metric.closedBall 0 S := by
    exact hM₁.trans (image_mono (closedBall_subset_closedBall (le_max_right _ _)))
  -- Step 4: Construct H₁ supported in f '' closedBall 0 S shrinking closedBall 0 r into closedBall 0 δ.
  set c₁ : ℝ := δ / 2 with hc₁_def
  have hc₁ : 0 < c₁ := by positivity
  have hc₁δ : c₁ < δ := by linarith
  have hc₁r : c₁ < r := lt_trans hc₁δ hδr
  let ψ₁ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    radialAnnulusHomeo n c₁ r δ S hc₁ hc₁r hc₁δ hrS hδS
  have hψ₁_out : ∀ v, v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) S → ψ₁ v = v := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
    exact radialAnnulusHomeo_eq_self_of_ge hc₁ hc₁r hc₁δ hrS hδS (le_of_lt hv)
  let H₁ : N ≃ₜ N :=
    extendHomeo f hf ψ₁ (Metric.closedBall 0 S) (isCompact_closedBall 0 S) hψ₁_out
  have hH₁_r : H₁ '' (f '' Metric.closedBall 0 r) ⊆ g '' Metric.closedBall x₀ ε := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [extendHomeo_apply_mem]
    apply hf_δ_sub
    refine ⟨ψ₁ v, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    rw [norm_radialAnnulusHomeo]
    exact plFunc_le_b hc₁r hc₁δ hv
  have hH₁_symm_S : H₁.symm '' (f '' Metric.closedBall 0 S) ⊆ f '' Metric.closedBall 0 S := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [extendHomeo_symm_apply_mem]
    refine ⟨ψ₁.symm v, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    rw [norm_radialAnnulusHomeo_symm]
    exact plFunc_le_S hc₁δ hc₁r hδS hrS hv
  have hH₁_g : ∀ y ∈ range g, H₁ y ∈ range g :=
    fun _ hy => extendHomeo_mapsTo_of_range_subset hf ψ₁ _ _ hψ₁_out hfg hy
  -- Step 5: Choose R > 2 * ε with H₁ '' C ⊆ g '' closedBall x₀ R.
  have hH₁C_sub_g : H₁ '' C ⊆ range g := by
    rintro _ ⟨y, hy, rfl⟩
    exact hH₁_g y (hCg hy)
  obtain ⟨M₂, hM₂⟩ := compact_subset_image_closedBall hg (hC.image H₁.continuous) hH₁C_sub_g x₀
  let R : ℝ := max (2 * ε + 1) M₂
  have h2εR : 2 * ε < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hεR : ε < R := lt_trans (by linarith) h2εR
  have hε2ε : ε < 2 * ε := by linarith
  have hH₁C_sub_gR : H₁ '' C ⊆ g '' Metric.closedBall x₀ R := by
    exact hM₂.trans (image_mono (closedBall_subset_closedBall (le_max_right _ _)))
  -- Step 6: Construct H₂ fixing g '' closedBall x₀ ε and shrinking g '' closedBall x₀ R into g '' closedBall x₀ (2 * ε).
  let S₂ : ℝ := R + 1
  have hRS₂ : R < S₂ := by linarith
  have h2εS₂ : 2 * ε < S₂ := lt_trans h2εR hRS₂
  let ψ₂_0 : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    radialAnnulusHomeo n ε R (2 * ε) S₂ hε hεR hε2ε hRS₂ h2εS₂
  let T := translateHomeo n x₀
  let ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (T.symm.trans ψ₂_0).trans T
  have hψ₂_out : ∀ w, w ∉ Metric.closedBall x₀ S₂ → ψ₂ w = w := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw
    change ψ₂_0 (w - x₀) + x₀ = w
    rw [radialAnnulusHomeo_eq_self_of_ge hε hεR hε2ε hRS₂ h2εS₂ (le_of_lt hw), sub_add_cancel]
  let H₂ : N ≃ₜ N :=
    extendHomeo g hg ψ₂ (Metric.closedBall x₀ S₂) (isCompact_closedBall x₀ S₂) hψ₂_out
  have hH₂_fix : ∀ y ∈ g '' Metric.closedBall x₀ ε, H₂ y = y := by
    rintro _ ⟨w, hw, rfl⟩
    rw [extendHomeo_apply_mem]
    congr 1
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    change ψ₂_0 (w - x₀) + x₀ = w
    rw [radialAnnulusHomeo_eq_self_of_le hε hεR hε2ε hRS₂ h2εS₂ hw, sub_add_cancel]
  have hH₂_shrink : H₂ '' (g '' Metric.closedBall x₀ R) ⊆ g '' Metric.closedBall x₀ (2 * ε) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [extendHomeo_apply_mem]
    refine ⟨ψ₂ w, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    change ‖ψ₂_0 (w - x₀) + x₀ - x₀‖ ≤ 2 * ε
    rw [add_sub_cancel_right, norm_radialAnnulusHomeo]
    exact plFunc_le_b hεR hε2ε hw
  -- Conjugate the second compression by the first.
  let Φ : N ≃ₜ N := (H₁.trans H₂).trans H₁.symm
  refine ⟨Φ, S, hrS_le, ?_, ?_⟩
  · intro x hx
    have h1 : H₁ x ∈ g '' Metric.closedBall x₀ ε := hH₁_r ⟨x, hx, rfl⟩
    change H₁.symm (H₂ (H₁ x)) = x
    rw [hH₂_fix (H₁ x) h1, H₁.symm_apply_apply]
  · intro y hy
    have h1 : H₁ y ∈ g '' Metric.closedBall x₀ R := hH₁C_sub_gR ⟨y, hy, rfl⟩
    have h2 : H₂ (H₁ y) ∈ g '' Metric.closedBall x₀ (2 * ε) := hH₂_shrink ⟨H₁ y, h1, rfl⟩
    have h3 : H₂ (H₁ y) ∈ f '' Metric.closedBall 0 S := hg_2ε_sub_fS h2
    have h4 : Φ y ∈ f '' Metric.closedBall 0 S := hH₁_symm_S ⟨H₂ (H₁ y), h3, rfl⟩
    rcases h4 with ⟨v, hv, hfv⟩
    refine ⟨v, hv, ?_⟩
    change Φ.symm (f v) = y
    rw [hfv, Φ.symm_apply_apply]

end Engulfing

/-- A chart with a compact set containing its range and a radius for stabilization. -/
private structure Stage (n : ℕ) (X : Type*) [TopologicalSpace X] where
  f : EuclideanSpace ℝ (Fin n) → X
  hf : IsOpenEmbedding f
  carrier : Set X
  compact_carrier : IsCompact carrier
  range_subset : range f ⊆ carrier
  r : ℝ
  hr : 0 < r

private noncomputable def initialStage {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : EuclideanSpace ℝ (Fin n) → X} (hf : IsOpenEmbedding f) : Stage n X := by
  let b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) 1
  refine ⟨f ∘ b, hf.comp (b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)),
    f '' closedBall 0 1, (isCompact_closedBall _ _).image hf.continuous, ?_, 1, one_pos⟩
  rintro _ ⟨v, rfl⟩
  have hv : v ∈ b.source := by simp [b]
  have hb : b v ∈ b.target := b.map_source hv
  rw [OpenPartialHomeomorph.univBall_target _ one_pos] at hb
  exact ⟨b v, ball_subset_closedBall hb, rfl⟩

/-- Engulf the previous chart's compact carrier and the next compact set in a common chart. -/
private noncomputable def nextStage {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    (engulf : ∀ K : Set X, IsCompact K →
      ∃ g : EuclideanSpace ℝ (Fin n) → X, IsOpenEmbedding g ∧ K ⊆ range g)
    (st : Stage n X) {K : Set X} (hK : IsCompact K) :
    { st' : Stage n X //
      st.r + 1 ≤ st'.r ∧
      (∀ v ∈ closedBall 0 st.r, st'.f v = st.f v) ∧
      K ⊆ st'.f '' closedBall 0 st'.r } := by
  let hex := engulf (st.carrier ∪ K) (st.compact_carrier.union hK)
  let g := Classical.choose hex
  have hg := Classical.choose_spec hex
  have hfg : range st.f ⊆ range g :=
    st.range_subset.trans (subset_union_left.trans hg.2)
  have hKg : K ⊆ range g := subset_union_right.trans hg.2
  have h := brown_engulfing st.hf hg.1 hfg st.hr hK hKg
  let Φ := Classical.choose h
  let S := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  refine ⟨⟨Φ.symm ∘ st.f, Φ.symm.isOpenEmbedding.comp st.hf, Φ.symm '' st.carrier,
    st.compact_carrier.image Φ.symm.continuous, ?_, S, by linarith [st.hr, hspec.1]⟩,
    hspec.1, ?_, hspec.2.2⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨st.f v, st.range_subset ⟨v, rfl⟩, rfl⟩
  · intro v hv
    have hfix : Φ (st.f v) = st.f v := hspec.2.1 _ ⟨v, hv, rfl⟩
    change Φ.symm (st.f v) = st.f v
    exact (congrArg Φ.symm hfix).symm.trans (Φ.symm_apply_apply _)

private theorem recognize {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [SigmaCompactSpace X]
    (engulf : ∀ K : Set X, IsCompact K →
      ∃ f : EuclideanSpace ℝ (Fin n) → X, IsOpenEmbedding f ∧ K ⊆ range f) :
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨f₀, hf₀, _⟩ := engulf ∅ isCompact_empty
  let st : ℕ → Stage n X := Nat.rec (initialStage hf₀)
    (fun k s => (nextStage engulf s (isCompact_compactCovering X k)).1)
  let f : ℕ → EuclideanSpace ℝ (Fin n) → X := fun k => (st k).f
  let r : ℕ → ℝ := fun k => (st k).r
  have hr_step (k : ℕ) : r k + 1 ≤ r (k + 1) :=
    (nextStage engulf (st k) (isCompact_compactCovering X k)).2.1
  have hf_step (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ closedBall 0 (r k)) :
      f (k + 1) v = f k v :=
    (nextStage engulf (st k) (isCompact_compactCovering X k)).2.2.1 v hv
  have hK_engulf (k : ℕ) : compactCovering X k ⊆ f (k + 1) '' closedBall 0 (r (k + 1)) :=
    (nextStage engulf (st k) (isCompact_compactCovering X k)).2.2.2
  have hr_ge (k : ℕ) : (k : ℝ) + 1 ≤ r k := by
    induction k with
    | zero => simp [r, st, initialStage]
    | succ k ih =>
      push_cast
      linarith [hr_step k]
  have hr_mono : Monotone r :=
    monotone_nat_of_le_succ (fun k => by linarith [hr_step k])
  have hf_stab {k j : ℕ} (hkj : k ≤ j) (v : EuclideanSpace ℝ (Fin n))
      (hv : v ∈ closedBall 0 (r k)) : f j v = f k v := by
    induction hkj with
    | refl => rfl
    | @step m hkm ih =>
      rw [hf_step m v (closedBall_subset_closedBall (hr_mono hkm) hv), ih]
  let F : EuclideanSpace ℝ (Fin n) → X := fun v => f ⌊‖v‖⌋₊ v
  have hball {v : EuclideanSpace ℝ (Fin n)} {k : ℕ} (h : ⌊‖v‖⌋₊ ≤ k) :
      v ∈ ball 0 (r k) := by
    rw [mem_ball, dist_zero_right]
    exact (Nat.lt_floor_add_one ‖v‖).trans_le ((hr_ge _).trans (hr_mono h))
  have hF_eq (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ closedBall 0 (r k)) :
      F v = f k v := by
    rcases le_total ⌊‖v‖⌋₊ k with hjk | hkj
    · exact (hf_stab hjk v (ball_subset_closedBall (hball le_rfl))).symm
    · exact hf_stab hkj v hv
  have hF_inj : Function.Injective F := by
    intro v w hvw
    let k := max ⌊‖v‖⌋₊ ⌊‖w‖⌋₊
    have hv := ball_subset_closedBall (hball (v := v) (k := k) (le_max_left _ _))
    have hw := ball_subset_closedBall (hball (v := w) (k := k) (le_max_right _ _))
    rw [hF_eq k v hv, hF_eq k w hw] at hvw
    exact (st k).hf.injective hvw
  have hF_surj : Function.Surjective F := by
    intro x
    obtain ⟨k, hk⟩ := exists_mem_compactCovering x
    obtain ⟨v, hv, hfx⟩ := hK_engulf k hk
    exact ⟨v, (hF_eq (k + 1) v hv).trans hfx⟩
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro v
    let k := ⌊‖v‖⌋₊
    have hvk : v ∈ ball 0 (r k) := hball le_rfl
    have hev : F =ᶠ[𝓝 v] f k := by
      filter_upwards [isOpen_ball.mem_nhds hvk] with w hw
      exact hF_eq k w (ball_subset_closedBall hw)
    exact (st k).hf.continuous.continuousAt.congr hev.symm
  have hF_open : IsOpenMap F := by
    intro W hW
    have hW_eq : W = ⋃ k : ℕ, W ∩ ball 0 (r k) := by
      ext v
      simp only [mem_iUnion, mem_inter_iff]
      constructor
      · intro hv
        exact ⟨⌊‖v‖⌋₊, hv, hball (v := v) (k := ⌊‖v‖⌋₊) le_rfl⟩
      · rintro ⟨_, hv, _⟩
        exact hv
    rw [hW_eq, image_iUnion]
    apply isOpen_iUnion
    intro k
    have himage : F '' (W ∩ ball 0 (r k)) = f k '' (W ∩ ball 0 (r k)) :=
      image_congr (fun v hv => hF_eq k v (ball_subset_closedBall hv.2))
    rw [himage]
    exact (st k).hf.isOpenMap _ (hW.inter isOpen_ball)
  exact ⟨((Equiv.ofBijective F ⟨hF_inj, hF_surj⟩).toHomeomorphOfContinuousOpen
    hF_cont hF_open).symm⟩

end CompactEngulfing

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1.H3 := by
  intro n X _ _ _ _ engulf
  exact CompactEngulfing.recognize engulf
