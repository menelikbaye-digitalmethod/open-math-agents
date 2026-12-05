import OMAStatements.S_mo_187446

open Set

namespace OMA.S_mo_187446_proof

private lemma exists_strict_lt_of_unique_support
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {x₀ : E} {y₀ : StrongDual ℝ E}
    (hy₀_ne : y₀ ≠ 0)
    (hy₀_uniq : ∀ y : StrongDual ℝ E, y ≠ 0 → (∀ x ∈ C, y x ≤ y x₀) →
      ∃ c : ℝ, 0 < c ∧ y = c • y₀) :
    ∃ c₀ ∈ C, y₀ c₀ < y₀ x₀ := by
  by_contra hno
  push Not at hno
  have hneg_ne : -y₀ ≠ 0 := neg_ne_zero.mpr hy₀_ne
  have hneg_supp : ∀ x ∈ C, (-y₀) x ≤ (-y₀) x₀ := by
    intro x hx
    change -(y₀ x) ≤ -(y₀ x₀)
    linarith [hno x hx]
  obtain ⟨c, hc_pos, hceq⟩ := hy₀_uniq (-y₀) hneg_ne hneg_supp
  have hsum : (c + 1) • y₀ = 0 := by
    rw [add_smul, one_smul, ← hceq, neg_add_cancel]
  have hc1 : c + 1 ≠ 0 := by linarith
  exact hy₀_ne ((smul_eq_zero.mp hsum).resolve_left hc1)

private lemma exists_small_comb_lt (a b m : ℝ) (ha : a < m) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (1 - s) * a + s * b < m := by
  let δ : ℝ := m - a
  let M : ℝ := |b - a| + 1
  let s : ℝ := min (1 / 2) (δ / (2 * M))
  have hδ : 0 < δ := sub_pos.mpr ha
  have hM : 0 < M := by positivity
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
  have hs_le_frac : s ≤ δ / (2 * M) := min_le_right _ _
  refine ⟨s, hs_pos, by linarith, ?_⟩
  have hba : b - a ≤ M := by
    have h1 : b - a ≤ |b - a| := le_abs_self (b - a)
    dsimp only [M]
    linarith
  have hmul : s * (b - a) ≤ δ / 2 := by
    calc s * (b - a) ≤ s * M := mul_le_mul_of_nonneg_left hba hs_pos.le
      _ ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right hs_le_frac hM.le
      _ = δ / 2 := by field_simp [hM.ne']
  have heq : (1 - s) * a + s * b = a + s * (b - a) := by ring
  rw [heq]
  dsimp only [δ] at hmul
  linarith

private lemma relaxed_optimality
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X C : Set E) (x₀ : E) (f : E → ℝ) (y₀ : StrongDual ℝ E)
    (hX : Convex ℝ X)
    (hX_int : (interior X).Nonempty)
    (hC : Convex ℝ C)
    (hCX : C ⊆ X)
    (hx₀ : x₀ ∈ C)
    (hf_conv : ConvexOn ℝ X f)
    (hf_cont : ContinuousOn f X)
    (hmin : ∀ x ∈ C, f x₀ ≤ f x)
    (hy₀_ne : y₀ ≠ 0)
    (_hy₀_supp : ∀ x ∈ C, y₀ x ≤ y₀ x₀)
    (hy₀_uniq : ∀ y : StrongDual ℝ E, y ≠ 0 → (∀ x ∈ C, y x ≤ y x₀) →
      ∃ c : ℝ, 0 < c ∧ y = c • y₀) :
    ∀ x ∈ X, y₀ x ≤ y₀ x₀ → f x₀ ≤ f x := by
  intro u hu huy₀
  by_contra hlt
  push Not at hlt
  obtain ⟨c₀, hc₀C, hc₀_lt⟩ := exists_strict_lt_of_unique_support hy₀_ne hy₀_uniq
  obtain ⟨v₀, hv₀⟩ := hX_int
  obtain ⟨s, hs_pos, hs_lt, hs_val⟩ := exists_small_comb_lt (y₀ c₀) (y₀ v₀) (y₀ x₀) hc₀_lt
  let v : E := (1 - s) • c₀ + s • v₀
  have hv_int : v ∈ interior X :=
    hX.combo_self_interior_mem_interior (hCX hc₀C) hv₀ (by linarith) hs_pos (by ring)
  have hvy₀ : y₀ v < y₀ x₀ := by
    simpa only [v, map_add, map_smul, smul_eq_mul] using hs_val
  obtain ⟨t, ht_pos, ht_lt, ht_val⟩ := exists_small_comb_lt (f u) (f v) (f x₀) hlt
  let w : E := (1 - t) • u + t • v
  have hw_int : w ∈ interior X :=
    hX.combo_self_interior_mem_interior hu hv_int (by linarith) ht_pos (by ring)
  have hwy₀ : y₀ w < y₀ x₀ := by
    have hlin : y₀ w = (1 - t) * y₀ u + t * y₀ v := by
      simp only [w, map_add, map_smul, smul_eq_mul]
    rw [hlin]
    nlinarith
  have hwf : f w < f x₀ := by
    have hconv : f w ≤ (1 - t) * f u + t * f v := by
      simpa only [smul_eq_mul] using
        hf_conv.2 hu (interior_subset hv_int) (by linarith) ht_pos.le (by ring)
    linarith
  let U : Set E := interior X ∩ f ⁻¹' Iio (f x₀)
  have hU_open : IsOpen U :=
    (hf_cont.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Iio
  have hU_conv : Convex ℝ U := by
    intro a ha b hb α β hα hβ hαβ
    refine ⟨hX.interior ha.1 hb.1 hα hβ hαβ, ?_⟩
    have hfa : f a < f x₀ := ha.2
    have hfb : f b < f x₀ := hb.2
    have hconv : f (α • a + β • b) ≤ α * f a + β * f b := by
      simpa only [smul_eq_mul] using
        hf_conv.2 (interior_subset ha.1) (interior_subset hb.1) hα hβ hαβ
    show f (α • a + β • b) < f x₀
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1
      linarith
    · have h1 : α * f a < α * f x₀ := mul_lt_mul_of_pos_left hfa hα_pos
      have h2 : β * f b ≤ β * f x₀ := mul_le_mul_of_nonneg_left hfb.le hβ
      have h3 : α * f x₀ + β * f x₀ = f x₀ := by rw [← add_mul, hαβ, one_mul]
      linarith
  have hdisj : Disjoint U C := by
    rw [disjoint_left]
    intro x hxU hxC
    exact not_le_of_gt hxU.2 (hmin x hxC)
  obtain ⟨g, a, hgU, hgC⟩ := geometric_hahn_banach_open hU_conv hU_open hC hdisj
  let z : StrongDual ℝ E := -g
  let b : ℝ := -a
  have hzU : ∀ x ∈ U, b < z x := by
    intro x hx
    show -a < -(g x)
    linarith [hgU x hx]
  have hzC : ∀ x ∈ C, z x ≤ b := by
    intro x hx
    show -(g x) ≤ -a
    linarith [hgC x hx]
  have hwU : w ∈ U := ⟨hw_int, hwf⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h1 : b < z w := hzU w hwU
    have h2 : z x₀ ≤ b := hzC x₀ hx₀
    rw [hz0] at h1 h2
    change b < (0 : ℝ) at h1
    change (0 : ℝ) ≤ b at h2
    linarith
  have hzx₀ : z x₀ = b := by
    apply le_antisymm (hzC x₀ hx₀)
    by_contra hlt_b
    push Not at hlt_b
    obtain ⟨r, hr_pos, hr_lt, hr_val⟩ := exists_small_comb_lt (z x₀) (z w) b hlt_b
    let p : E := (1 - r) • x₀ + r • w
    have hp_int : p ∈ interior X :=
      hX.combo_self_interior_mem_interior (hCX hx₀) hw_int (by linarith) hr_pos (by ring)
    have hpf : f p < f x₀ := by
      have hconv : f p ≤ (1 - r) * f x₀ + r * f w := by
        simpa only [smul_eq_mul] using
          hf_conv.2 (hCX hx₀) (interior_subset hw_int) (by linarith) hr_pos.le (by ring)
      nlinarith
    have hzp : b < z p := hzU p ⟨hp_int, hpf⟩
    have hzp_eq : z p = (1 - r) * z x₀ + r * z w := by
      simp only [p, map_add, map_smul, smul_eq_mul]
    linarith
  have hz_supp : ∀ x ∈ C, z x ≤ z x₀ := fun x hx => hzx₀.symm ▸ hzC x hx
  obtain ⟨c, hc_pos, hzc⟩ := hy₀_uniq z hz_ne hz_supp
  have hzw : z x₀ < z w := hzx₀.symm ▸ hzU w hwU
  have hzw' : c * y₀ x₀ < c * y₀ w := by
    rw [hzc] at hzw
    exact hzw
  have hyw_gt : y₀ x₀ < y₀ w := (mul_lt_mul_iff_right₀ hc_pos).mp hzw'
  linarith

private lemma nonneg_cone_continuousMap_convex_and_interior
    (K : Type) [TopologicalSpace K] [CompactSpace K] :
    Convex ℝ {g : C(K, ℝ) | ∀ t : K, 0 ≤ g t} ∧
      (interior {g : C(K, ℝ) | ∀ t : K, 0 ≤ g t}).Nonempty := by
  refine ⟨?_, ?_⟩
  · intro g₁ hg₁ g₂ hg₂ a b ha hb _ t
    change 0 ≤ a * g₁ t + b * g₂ t
    nlinarith [hg₁ t, hg₂ t]
  · let g₁ : C(K, ℝ) := ContinuousMap.const K (1 : ℝ)
    refine ⟨g₁, mem_interior.mpr ⟨Metric.ball g₁ 1, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩⟩
    intro g hg t
    have hdist : dist (g t) (g₁ t) ≤ dist g g₁ := ContinuousMap.dist_apply_le_dist t
    have hball : dist g g₁ < 1 := Metric.mem_ball.mp hg
    have habs : |g t - 1| < 1 := by
      have h1 : g₁ t = 1 := rfl
      rw [← h1, ← Real.dist_eq]
      exact lt_of_le_of_lt hdist hball
    linarith [(abs_lt.mp habs).1]

end OMA.S_mo_187446_proof

theorem OMA.solution : type_of% @OMA.S_mo_187446.main :=
  ⟨OMA.S_mo_187446_proof.relaxed_optimality,
   OMA.S_mo_187446_proof.nonneg_cone_continuousMap_convex_and_interior⟩
