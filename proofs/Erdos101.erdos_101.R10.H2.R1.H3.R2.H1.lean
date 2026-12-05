import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R2
import Mathlib
namespace OMAProof78022H1
open EuclideanGeometry
open scoped Classical
lemma normalize2 (c0 c1 : ℝ) (h : c0 ≠ 0 ∨ c1 ≠ 0) : ∃ l : ℝ, l ≠ 0 ∧
    (l * c0) ^ 2 + (l * c1) ^ 2 = 1 ∧ (0 < l * c0 ∨ (l * c0 = 0 ∧ 0 < l * c1)) := by
  have hpos : 0 < c0 ^ 2 + c1 ^ 2 := by
    rcases h with h | h
    · have := lt_of_le_of_ne (sq_nonneg c0) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg c1]
    · have := lt_of_le_of_ne (sq_nonneg c1) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg c0]
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = Real.sqrt (c0 ^ 2 + c1 ^ 2) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = c0 ^ 2 + c1 ^ 2 := by rw [hrdef]; exact Real.sq_sqrt hpos.le
  have hunit : ∀ l : ℝ, l ^ 2 = 1 / r ^ 2 → (l * c0) ^ 2 + (l * c1) ^ 2 = 1 := by
    intro l hl
    have e : (l * c0) ^ 2 + (l * c1) ^ 2 = l ^ 2 * (c0 ^ 2 + c1 ^ 2) := by ring
    rw [e, hl, ← hr2]
    field_simp
  have hp : (1 / r) ^ 2 = 1 / r ^ 2 := by ring
  have hm : (-1 / r) ^ 2 = 1 / r ^ 2 := by ring
  have hrinv : 0 < 1 / r := one_div_pos.mpr hr
  have hne1 : 1 / r ≠ 0 := hrinv.ne'
  have hne2 : -1 / r ≠ 0 := by
    have : -1 / r = -(1 / r) := by ring
    rw [this]; exact neg_ne_zero.mpr hne1
  by_cases h0 : 0 < c0
  · exact ⟨1 / r, hne1, hunit _ hp, Or.inl (mul_pos hrinv h0)⟩
  · by_cases h0' : c0 < 0
    · refine ⟨-1 / r, hne2, hunit _ hm, Or.inl ?_⟩
      have : -1 / r * c0 = (1 / r) * (-c0) := by ring
      rw [this]; exact mul_pos hrinv (by linarith)
    · have hc0 : c0 = 0 := le_antisymm (not_lt.mp h0) (not_lt.mp h0')
      have hc1 : c1 ≠ 0 := by
        rcases h with h | h
        · exact absurd hc0 h
        · exact h
      by_cases h1 : 0 < c1
      · exact ⟨1 / r, hne1, hunit _ hp, Or.inr ⟨by rw [hc0]; ring, mul_pos hrinv h1⟩⟩
      · have h1' : c1 < 0 := lt_of_le_of_ne (not_lt.mp h1) hc1
        refine ⟨-1 / r, hne2, hunit _ hm, Or.inr ⟨by rw [hc0]; ring, ?_⟩⟩
        have : -1 / r * c1 = (1 / r) * (-c1) := by ring
        rw [this]; exact mul_pos hrinv (by linarith)

theorem main : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2.H1 := by
  intro U C hU hcap hC
  obtain ⟨X, hX⟩ : ∃ X : (Fin 3 → ℝ) → ℝ, ∀ u, X u = u 0 / (1 - u 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin 3 → ℝ) → ℝ, ∀ u, Y u = u 1 / (1 - u 2) := ⟨_, fun _ => rfl⟩
  have ha : ∀ u ∈ U, 0 < 1 - u 2 := fun u hu => by linarith [(hU u hu).2]
  have hu0 : ∀ u ∈ U, u 0 = X u * (1 - u 2) := by
    intro u hu; rw [hX]; field_simp [(ha u hu).ne']
  have hu1 : ∀ u ∈ U, u 1 = Y u * (1 - u 2) := by
    intro u hu; rw [hY]; field_simp [(ha u hu).ne']
  have hrad : ∀ u ∈ U, (1 - u 2) * (X u ^ 2 + Y u ^ 2 + 1) = 2 := by
    intro u hu
    have hs := (hU u hu).1
    rw [hu0 u hu, hu1 u hu] at hs
    have e : (1 - u 2) * ((1 - u 2) * (X u ^ 2 + Y u ^ 2 + 1) - 2) = 0 := by linear_combination hs
    have := (mul_eq_zero.mp e).resolve_left (ha u hu).ne'
    linarith
  have hpi : ∀ u ∈ U, ∀ v ∈ U, X u = X v → Y u = Y v → u = v := by
    intro u hu v hv hx hy
    have h1 := hrad u hu
    have h2 := hrad v hv
    rw [hx, hy] at h1
    have hq : 0 < X v ^ 2 + Y v ^ 2 + 1 := by positivity
    have h3 : (1 - u 2) = (1 - v 2) := by
      have : ((1 - u 2) - (1 - v 2)) * (X v ^ 2 + Y v ^ 2 + 1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hq.ne'
      linarith
    have h22 : u 2 = v 2 := by linarith
    funext i
    fin_cases i
    · show u 0 = v 0
      rw [hu0 u hu, hu0 v hv, hx, h3]
    · show u 1 = v 1
      rw [hu1 u hu, hu1 v hv, hy, h3]
    · exact h22
  -- a generic shear
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ ((U ×ˢ U).filter (fun uv => Y uv.1 ≠ Y uv.2)).image
      (fun uv => (X uv.2 - X uv.1) / (Y uv.1 - Y uv.2)) ∪
      (C.filter (fun n => n 0 ≠ 0)).image (fun n => n 1 / n 0) := Infinite.exists_notMem_finset _
  have hfst : ∀ u ∈ U, ∀ v ∈ U, X u + t * Y u = X v + t * Y v → u = v := by
    intro u hu v hv h
    by_cases hy : Y u = Y v
    · exact hpi u hu v hv (by rw [hy] at h; linarith) hy
    · exfalso
      apply ht
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hy⟩, ?_⟩
      simp only
      rw [div_eq_iff (sub_ne_zero.mpr hy)]
      linarith
  obtain ⟨d, hd⟩ : ∃ d : (Fin 3 → ℝ) → ℝ, ∀ n, d n = n 1 - t * n 0 := ⟨_, fun _ => rfl⟩
  have hdne : ∀ n ∈ C, d n ≠ 0 := by
    intro n hn
    rw [hd]
    obtain ⟨⟨-, hsg⟩, -⟩ := hC n hn
    by_cases h0 : n 0 = 0
    · rw [h0, mul_zero, sub_zero]
      rcases hsg with h | h
      · linarith
      · exact h.2.ne'
    · intro h
      apply ht
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, h0⟩, ?_⟩
      rw [div_eq_iff h0]
      linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin 3 → ℝ) → ℝ × ℝ, ∀ u, φ u = (X u + t * Y u, Y u) := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin 3 → ℝ) → ℝ × ℝ, ∀ n, ψ n = (-(n 0) / d n, -(n 2) / d n) :=
    ⟨_, fun _ => rfl⟩
  have hφinj : Set.InjOn φ (U : Set (Fin 3 → ℝ)) := by
    intro u hu v hv h
    rw [hφ, hφ] at h
    exact hfst u hu v hv (Prod.mk.inj h).1
  have htrans : ∀ (Q : ℝ × ℝ → Prop) (R : (Fin 3 → ℝ) → Prop), (∀ u ∈ U, Q (φ u) ↔ R u) →
      ((U.image φ).filter Q).card = (U.filter R).card := by
    intro Q R hQR
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    · congr 1
      exact Finset.filter_congr (fun u hu => hQR u hu)
    · intro u hu v hv h
      exact hφinj (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1) h
  have hline : ∀ u ∈ U, ∀ a b : ℝ, ((φ u).2 = a * (φ u).1 + b ↔
      a * u 0 + (a * t - 1) * u 1 + b * (1 - u 2) = 0) := by
    intro u hu a b
    have key : a * u 0 + (a * t - 1) * u 1 + b * (1 - u 2) =
        (1 - u 2) * (a * X u + (a * t - 1) * Y u + b) := by
      rw [hu0 u hu, hu1 u hu]; ring
    rw [key, hφ]
    simp only
    constructor
    · intro h
      exact mul_eq_zero.mpr (Or.inr (by linarith))
    · intro h
      have := (mul_eq_zero.mp h).resolve_left (ha u hu).ne'
      linarith
  refine ⟨U.image φ, C.image ψ, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injOn hφinj
  · apply Finset.card_image_of_injOn
    intro n hn m hm h
    have hn' := Finset.mem_coe.mp hn
    have hm' := Finset.mem_coe.mp hm
    obtain ⟨⟨hnu, hns⟩, -⟩ := hC n hn'
    obtain ⟨⟨hmu, hms⟩, -⟩ := hC m hm'
    have hdn := hdne n hn'
    have hdm := hdne m hm'
    rw [hψ, hψ] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [div_eq_div_iff hdn hdm] at h1 h2
    have E1 := h1
    rw [hd, hd] at E1
    have E3 : n 0 * m 1 = m 0 * n 1 := by linear_combination -E1
    have hs : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) = 0 := by
      linear_combination (m 0 ^ 2 + m 1 ^ 2) * hnu + hmu - (n 0 * m 1 - n 1 * m 0) * E3
    have h01 : n 0 = m 0 ∧ n 1 = m 1 := by
      rcases mul_eq_zero.mp hs with hs1 | hs1
      · have hsq : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by
          linear_combination hnu + hmu - 2 * hs1
        have a1 := sq_nonneg (n 0 - m 0)
        have a2 := sq_nonneg (n 1 - m 1)
        have b1 : (n 0 - m 0) ^ 2 = 0 := by linarith
        have b2 : (n 1 - m 1) ^ 2 = 0 := by linarith
        exact ⟨by linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp b1],
          by linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp b2]⟩
      · exfalso
        have hsq : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by
          linear_combination hnu + hmu + 2 * hs1
        have a1 := sq_nonneg (n 0 + m 0)
        have a2 := sq_nonneg (n 1 + m 1)
        have b1 : (n 0 + m 0) ^ 2 = 0 := by linarith
        have b2 : (n 1 + m 1) ^ 2 = 0 := by linarith
        have c1 : n 0 + m 0 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp b1
        have c2 : n 1 + m 1 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp b2
        rcases hns with g | ⟨g1, g2⟩ <;> rcases hms with k | ⟨k1, k2⟩ <;> linarith
    have hdd : d n = d m := by rw [hd, hd, h01.1, h01.2]
    rw [hdd] at h2
    have h22 : -(n 2) = -(m 2) := mul_right_cancel₀ hdm h2
    funext i
    fin_cases i
    · exact h01.1
    · exact h01.2
    · show n 2 = m 2
      linarith
  · intro p hp q hq h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    rw [hφ, hφ] at h
    rw [hfst u hu v hv h]
  · intro a b
    rw [htrans _ (fun u => a * u 0 + (a * t - 1) * u 1 + b * (1 - u 2) = 0)
      (fun u hu => hline u hu a b)]
    have hc : a ≠ 0 ∨ a * t - 1 ≠ 0 := by
      by_cases h : a = 0
      · right; rw [h]; norm_num
      · left; exact h
    obtain ⟨l, hl0, hlu, hls⟩ := normalize2 a (a * t - 1) hc
    have := hcap ![l * a, l * (a * t - 1), l * b] ⟨hlu, hls⟩
    refine le_trans (le_of_eq ?_) this
    congr 1
    apply Finset.filter_congr
    intro u _
    show _ ↔ l * a * u 0 + l * (a * t - 1) * u 1 + l * b * (1 - u 2) = 0
    have e : l * a * u 0 + l * (a * t - 1) * u 1 + l * b * (1 - u 2) =
        l * (a * u 0 + (a * t - 1) * u 1 + b * (1 - u 2)) := by ring
    rw [e]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.mp h).resolve_left hl0
  · intro l hl
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hl
    have hdn := hdne n hn
    rw [htrans _ (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)]
    · exact (hC n hn).2
    · intro u hu
      rw [hψ]
      simp only
      rw [hline u hu]
      have e : -(n 0) / d n * u 0 + (-(n 0) / d n * t - 1) * u 1 + -(n 2) / d n * (1 - u 2) =
          -(n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2)) / d n := by
        field_simp
        rw [hd]
        ring
      rw [e, div_eq_zero_iff, neg_eq_zero]
      constructor
      · intro h
        rcases h with h | h
        · exact h
        · exact absurd h hdn
      · intro h; exact Or.inl h

end OMAProof78022H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2.H1 := OMAProof78022H1.main
