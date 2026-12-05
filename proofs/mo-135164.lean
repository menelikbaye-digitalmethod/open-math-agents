import OMAStatements.S_mo_135164
import Mathlib
open OMA.S_mo_135164 Set
private lemma compareArc {x y f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h0 : x 0 = y 0) (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (f t) t) (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (g t) t) (h : ∀ t ∈ Icc 0 T, y t ≤ x t → f t - g t ≤ x t - y t) : x T ≤ y T := by
  let z := fun t => (x t - y t) * Real.exp (-t)
  have hz (t) (ht : t ∈ Icc 0 T) : HasDerivAt z ((f t - g t) * Real.exp (-t) + (x t - y t) * (Real.exp (-t) * (-1))) t := by
    exact ((hx t ht).sub (hy t ht)).mul ((hasDerivAt_id t).neg.exp)
  by_contra! bad
  have pos : 0 < z T := mul_pos (sub_pos.mpr bad) (Real.exp_pos _)
  let S := Icc 0 T ∩ z ⁻¹' {0}
  have cont : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have closed : IsClosed S := cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset closed inter_subset_left
  have mem : 0 ∈ S := ⟨⟨le_rfl,hT⟩, by simp [z,h0]⟩
  obtain ⟨s, hs, hmax⟩ := compact.exists_isMaxOn ⟨0,mem⟩ continuous_id.continuousOn
  have hs' : s ∈ Icc 0 T := hs.1
  have zs : z s = 0 := hs.2
  have positive (t) (ht : t ∈ Ioc s T) : 0 < z t := by
    by_contra! hn
    have subI : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left (hs'.1.trans ht.1.le)
    obtain ⟨v,hv,hzv⟩ := intermediate_value_Icc ht.2 (cont.mono subI) (show (0:ℝ) ∈ Icc (z t) (z T) from ⟨hn,pos.le⟩)
    have hvS : v ∈ S := ⟨subI hv,hzv⟩
    have := hmax hvS
    change v ≤ s at this
    linarith [hv.1,ht.1]
  have anti : AntitoneOn z (Icc s T) := by
    have subI : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs'.1
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (cont.mono subI)
    · exact fun t ht => (hz t (subI (interior_subset ht))).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc 0 T := ⟨hs'.1.trans ht.1.le,ht.2.le⟩
    rw [(hz t ht').deriv]
    have po := positive t ⟨ht.1,ht.2.le⟩
    have diff : 0 < x t - y t := pos_of_mul_pos_left po (Real.exp_pos _).le
    have bound := mul_le_mul_of_nonneg_right (h t ht' (by linarith)) (Real.exp_pos (-t)).le
    linarith
  have := anti (left_mem_Icc.mpr hs'.2) (right_mem_Icc.mpr hs'.2) hs'.2
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_135164.main := by
  intro a b e L P U hl hp hu
  have sinB (r s : ℝ) (h : s ≤ r) : Real.sin r - Real.sin s ≤ r - s := by
    have := Real.lipschitzWith_sin.dist_le_mul r s
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr h)] at this
    exact (le_abs_self _).trans this
  have pert (v : ℝ) : |e * Real.sin v| ≤ |e| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
  constructor <;> apply CircleDeg1Lift.translationNumber_mono <;> intro u
  · obtain ⟨x,hx,ex,dx⟩ := hl u
    obtain ⟨y,hy,ey,dy⟩ := hp u
    have H := compareArc (by positivity) (hx.trans hy.symm) dx dy (by intro t ht h; specialize sinB _ _ h; have := (abs_le.mp (pert (2*y t))).1; linarith)
    rw [ex,ey] at H
    exact le_of_mul_le_mul_left H (by positivity)
  · obtain ⟨x,hx,ex,dx⟩ := hp u
    obtain ⟨y,hy,ey,dy⟩ := hu u
    have H := compareArc (by positivity) (hx.trans hy.symm) dx dy (by intro t ht h; specialize sinB _ _ h; have := (abs_le.mp (pert (2*x t))).2; linarith)
    rw [ex,ey] at H
    exact le_of_mul_le_mul_left H (by positivity)
