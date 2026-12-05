import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1

-- Reduction wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.H2.R1 of step wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.H2
-- Credit: @Alewawa

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H2_R1

open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24
open scoped InnerProductSpace

/-- Exclude the five-dimensional packing associated with a pair whose midpoint
has norm less than one half. -/
def H1 : Prop :=
  ¬ ∃ (s : ℝ) (m : EuclideanSpace ℝ (Fin 5))
      (u : Fin 71 → ℝ) (z : Fin 71 → EuclideanSpace ℝ (Fin 5)),
    15 / 4 < s ∧ s ≤ 4 ∧ ⟪m, m⟫_ℝ = 4 - s ∧
    (∀ i, ⟪z i, z i⟫_ℝ + s * (u i) ^ 2 = 4) ∧
    (∀ i, ⟪m, z i⟫_ℝ + s * |u i| ≤ 2) ∧
    (∀ i j, i ≠ j → ⟪z i, z j⟫_ℝ + s * u i * u j ≤ 2)

/-- Exclude the four-dimensional packing obtained from a diameter with midpoint
of norm at least one half. The diameter supplies the lower Gram bounds. -/
def H2 : Prop :=
  ¬ ∃ (s : ℝ) (u v : Fin 71 → ℝ) (z : Fin 71 → EuclideanSpace ℝ (Fin 4)),
    1 ≤ s ∧ s ≤ 15 / 4 ∧
    (∀ i, ⟪z i, z i⟫_ℝ + s * (u i) ^ 2 + (4 - s) * (v i) ^ 2 = 4) ∧
    (∀ i, 4 - 2 * s + s * |u i| ≤ (4 - s) * v i ∧
      (4 - s) * v i + s * |u i| ≤ 2) ∧
    (∀ i j, i ≠ j →
      4 - 2 * s ≤ ⟪z i, z j⟫_ℝ + s * u i * u j + (4 - s) * v i * v j ∧
      ⟪z i, z j⟫_ℝ + s * u i * u j + (4 - s) * v i * v j ≤ 2)

private theorem orthogonal_coordinates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {w : E} (hw : w ≠ 0) :
    ∃ (p : E → EuclideanSpace ℝ (Fin n)) (h : E → ℝ),
      (∀ x, ⟪w, x⟫_ℝ = ⟪w, w⟫_ℝ * h x) ∧
      (∀ x y, ⟪x, y⟫_ℝ = ⟪p x, p y⟫_ℝ + ⟪w, w⟫_ℝ * h x * h y) := by
  let h (x : E) := ⟪w, x⟫_ℝ / ⟪w, w⟫_ℝ
  have hww : ⟪w, w⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
  have hs (x : E) : ⟪w, x⟫_ℝ = ⟪w, w⟫_ℝ * h x := by
    dsimp [h]
    field_simp
  let q (x : E) := x - h x • w
  have hq (x : E) : ⟪w, q x⟫_ℝ = 0 := by
    rw [show q x = x - h x • w from rfl, inner_sub_right, real_inner_smul_right]
    linarith only [hs x]
  let r (x : E) : (ℝ ∙ w)ᗮ :=
    ⟨q x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hq x)⟩
  let B := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hw).repr
  have hp (x y : E) : ⟪B (r x), B (r y)⟫_ℝ = ⟪q x, q y⟫_ℝ := by
    rw [B.inner_map_map, Submodule.coe_inner]
  have hx (x : E) : q x + h x • w = x := sub_add_cancel _ _
  refine ⟨fun x => B (r x), h, hs, fun x y => ?_⟩
  calc
    ⟪x, y⟫_ℝ = ⟪q x + h x • w, q y + h y • w⟫_ℝ := by rw [hx, hx]
    _ = ⟪B (r x), B (r y)⟫_ℝ + ⟪w, w⟫_ℝ * h x * h y := by
      rw [hp]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hq, real_inner_comm w (q x), mul_zero, zero_add, add_zero]
      ring

set_option maxRecDepth 2048 in
theorem main : H1 → H2 → OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1.H2 := by
  classical
  intro h₁ h₂
  change ¬ ∃ c : Fin 73 → EuclideanSpace ℝ (Fin 6), IsKissingConfig 6 73 c
  rintro ⟨c, hn, hdist⟩
  let g (i j : Fin 73) := ⟪c i, c j⟫_ℝ
  have hg (i : Fin 73) : g i i = 4 := by
    norm_num [g, real_inner_self_eq_norm_sq, hn i]
  have hupper (i j : Fin 73) (hij : i ≠ j) : g i j ≤ 2 := by
    have h := hdist i j hij
    rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _),
      norm_sub_sq_real, hn i, hn j] at h
    dsimp [g]
    linarith only [h]
  -- On the common sphere, minimizing the Gram entry picks a diameter.
  obtain ⟨⟨a, b⟩, -, habmin⟩ :=
    Finset.exists_min_image Finset.univ (fun ij : Fin 73 × Fin 73 => g ij.1 ij.2)
      Finset.univ_nonempty
  have hmin (i j : Fin 73) : g a b ≤ g i j :=
    habmin (i, j) (Finset.mem_univ _)
  have hab : a ≠ b := by
    intro he
    have hl := hmin 0 1
    have hu := hupper 0 1 (by decide)
    rw [he, hg] at hl
    linarith only [hl, hu]
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hab.symm
  let k : Fin 71 ↪ Fin 73 := (Fin.succAboveEmb b').trans (Fin.succAboveEmb a)
  have hka (i : Fin 71) : a ≠ k i := Fin.ne_succAbove _ _
  have hkb (i : Fin 71) : b ≠ k i := by
    intro he
    exact Fin.ne_succAbove b' i (Fin.succAbove_right_injective (hb'.trans he))
  -- The half-difference and the midpoint are orthogonal.
  let d := (1 / 2 : ℝ) • (c a - c b)
  let m := (1 / 2 : ℝ) • (c a + c b)
  let s : ℝ := ⟪d, d⟫_ℝ
  have ha : m + d = c a := by unfold m d; module
  have hb : m - d = c b := by unfold m d; module
  have hdm : ⟪d, m⟫_ℝ = 0 := by
    simp only [d, m, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_add_right, real_inner_comm (c a) (c b)]
    rw [show ⟪c a, c a⟫_ℝ = 4 from hg a, show ⟪c b, c b⟫_ℝ = 4 from hg b]
    ring
  have hdiam : g a b = 4 - 2 * s := by
    simp only [s, d, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, real_inner_comm (c a) (c b)]
    rw [show ⟪c a, c a⟫_ℝ = 4 from hg a, show ⟪c b, c b⟫_ℝ = 4 from hg b]
    dsimp [g]
    ring
  have hmm : ⟪m, m⟫_ℝ = 4 - s := by
    simp only [m, s, d, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm (c a) (c b)]
    rw [show ⟪c a, c a⟫_ℝ = 4 from hg a, show ⟪c b, c b⟫_ℝ = 4 from hg b]
    ring
  have hs₀ : 1 ≤ s := by linarith only [hdiam, hupper a b hab]
  have hs₁ : s ≤ 4 := by linarith only [hmm, real_inner_self_nonneg (x := m)]
  have hd : d ≠ 0 := by
    intro he
    have hzero : s = 0 := by simp [s, he]
    linarith only [hzero, hs₀]
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 5 + 1) := ⟨by simp⟩
  obtain ⟨p, h, hcoord, hsplit⟩ := orthogonal_coordinates (n := 5) hd
  let u (i : Fin 71) := h (c (k i))
  let y (i : Fin 71) := p (c (k i))
  have hmzero : h m = 0 := by
    have hh := hcoord m
    rw [hdm] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by linarith only [hs₀])
  have hpm : ⟪p m, p m⟫_ℝ = 4 - s := by
    simpa only [hsplit m m, hmzero, mul_zero, add_zero] using hmm
  have hpa (i : Fin 71) : g a (k i) = ⟪p m, y i⟫_ℝ + s * u i := by
    change ⟪c a, c (k i)⟫_ℝ = _
    rw [← ha, inner_add_left, hsplit m (c (k i)), hcoord (c (k i)), hmzero]
    simp [s, u, y]
  have hpb (i : Fin 71) : g b (k i) = ⟪p m, y i⟫_ℝ - s * u i := by
    change ⟪c b, c (k i)⟫_ℝ = _
    rw [← hb, inner_sub_left, hsplit m (c (k i)), hcoord (c (k i)), hmzero]
    simp [s, u, y]
  have hgram (i j : Fin 71) : g (k i) (k j) = ⟪y i, y j⟫_ℝ + s * u i * u j :=
    hsplit _ _
  have hcap (i : Fin 71) : ⟪p m, y i⟫_ℝ + s * |u i| ≤ 2 := by
    have hpos := hupper a (k i) (hka i)
    have hneg := hupper b (k i) (hkb i)
    rw [hpa] at hpos
    rw [hpb] at hneg
    rcases le_total 0 (u i) with hu | hu
    · simpa only [abs_of_nonneg hu] using hpos
    · rw [abs_of_nonpos hu]
      linarith only [hneg]
  by_cases hs : 15 / 4 < s
  · apply h₁
    refine ⟨s, p m, u, y, hs, hs₁, hpm, ?_, hcap, ?_⟩
    · intro i
      simpa only [pow_two, mul_assoc] using (hgram i i).symm.trans (hg (k i))
    · intro i j hij
      rw [← hgram]
      exact hupper _ _ (fun he => hij (k.injective he))
  · have hs' : s ≤ 15 / 4 := le_of_not_gt hs
    have hmid : p m ≠ 0 := by
      intro he
      rw [he, inner_zero_left] at hpm
      linarith only [hpm, hs']
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
    obtain ⟨q, l, hl, hq⟩ := orthogonal_coordinates (n := 4) hmid
    let v (i : Fin 71) := l (y i)
    let z (i : Fin 71) := q (y i)
    have hmidpoint (i : Fin 71) : ⟪p m, y i⟫_ℝ = (4 - s) * v i := by
      simpa only [hpm, v] using hl (y i)
    have hfull (i j : Fin 71) :
        g (k i) (k j) = ⟪z i, z j⟫_ℝ + s * u i * u j + (4 - s) * v i * v j := by
      rw [hgram i j, hq (y i) (y j), hpm]
      dsimp only [z, v]
      ring
    apply h₂
    refine ⟨s, u, v, z, hs₀, hs', ?_, ?_, ?_⟩
    · intro i
      simpa only [pow_two, mul_assoc] using (hfull i i).symm.trans (hg (k i))
    · intro i
      have hlo₁ := hmin a (k i)
      have hlo₂ := hmin b (k i)
      rw [hdiam, hpa, hmidpoint] at hlo₁
      rw [hdiam, hpb, hmidpoint] at hlo₂
      refine ⟨?_, hmidpoint i ▸ hcap i⟩
      rcases le_total 0 (u i) with hu | hu
      · rw [abs_of_nonneg hu]
        linarith only [hlo₂]
      · rw [abs_of_nonpos hu]
        linarith only [hlo₁]
    · intro i j hij
      rw [← hfull, ← hdiam]
      exact ⟨hmin _ _, hupper _ _ (fun he => hij (k.injective he))⟩

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H2_R1
