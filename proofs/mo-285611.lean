import OMAStatements.S_mo_285611
import Mathlib

namespace OMA.P_mo_285611

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A norming functional shows that the midpoint of a flat piece of the sphere, moved along the
direction of that piece by a unit vector, has norm less than two. -/
lemma aux (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (c : ℝ) (hc : ‖c • (u - v)‖ = 1) :
    ‖(1 / 2 : ℝ) • (u + v) + c • (u - v)‖ < 2 := by
  by_contra hcon
  have hcon := not_lt.mp hcon
  obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' ℝ ((1 / 2 : ℝ) • (u + v) + c • (u - v))
  have hle : ∀ z : E, g z ≤ ‖z‖ := by
    intro z
    have h1 : ‖g z‖ ≤ ‖g‖ * ‖z‖ := g.le_opNorm z
    have h2 : g z ≤ ‖g z‖ := le_abs_self _
    have h3 : ‖g‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hg1 (norm_nonneg z)
    linarith
  have hgu := hle u
  have hgv := hle v
  have hgc := hle (c • (u - v))
  rw [hu] at hgu
  rw [hv] at hgv
  rw [hc] at hgc
  have hval : g ((1 / 2 : ℝ) • (u + v) + c • (u - v)) = (1 / 2) * (g u + g v) + c * (g u - g v) := by
    simp [map_add, map_sub, map_smul]
    ring
  have hval2 : g (c • (u - v)) = c * (g u - g v) := by
    simp [map_sub, map_smul]
  rw [hval2] at hgc
  have hge : (2 : ℝ) ≤ (1 / 2) * (g u + g v) + c * (g u - g v) := by
    rw [← hval, hg2]; exact_mod_cast hcon
  have e1 : g u = 1 := by linarith
  have e2 : g v = 1 := by linarith
  rw [e1, e2] at hge
  norm_num at hge

lemma key (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) (h2 : 2 ≤ ‖u + v‖) :
    ∃ a q : E, ‖a‖ = 1 ∧ ‖q‖ = 1 ∧ ‖a + q‖ < 2 ∧ ‖a - q‖ < 2 := by
  have hd : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hq : ‖(1 / ‖u - v‖) • (u - v)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hq' : ‖(-(1 / ‖u - v‖)) • (u - v)‖ = 1 := by
    rw [neg_smul, norm_neg]; exact hq
  refine ⟨(1 / 2 : ℝ) • (u + v), (1 / ‖u - v‖) • (u - v), ?_, hq, ?_, ?_⟩
  · have h3 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  · exact aux u v hu hv _ hq
  · have := aux u v hu hv _ hq'
    rw [neg_smul, ← sub_eq_add_neg] at this
    exact this

lemma notball (a q : E) (ha : ‖a‖ = 1) (hq : ‖q‖ = 1) (h1 : ‖a + q‖ < 2) (h2 : ‖a - q‖ < 2) :
    ¬ (Metric.ball (0 : E) 1 ∩ Metric.ball a 1 = ∅ ∨
        ∃ (z : E) (t : ℝ), 0 < t ∧ Metric.ball (0 : E) 1 ∩ Metric.ball a 1 = Metric.ball z t) := by
  have hhalf : ∀ w : E, ‖(1 / 2 : ℝ) • w‖ = (1 / 2) * ‖w‖ := by
    intro w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hp : (1 / 2 : ℝ) • (a + q) ∈ Metric.ball (0 : E) 1 ∩ Metric.ball a 1 := by
    constructor
    · rw [mem_ball_zero_iff, hhalf]; linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have e : (1 / 2 : ℝ) • (a + q) - a = -((1 / 2 : ℝ) • (a - q)) := by module
      rw [e, norm_neg, hhalf]; linarith
  have hm : (1 / 2 : ℝ) • (a - q) ∈ Metric.ball (0 : E) 1 ∩ Metric.ball a 1 := by
    constructor
    · rw [mem_ball_zero_iff, hhalf]; linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have e : (1 / 2 : ℝ) • (a - q) - a = -((1 / 2 : ℝ) • (a + q)) := by module
      rw [e, norm_neg, hhalf]; linarith
  rintro (h | ⟨z, t, ht, h⟩)
  · rw [h] at hp
    exact hp
  · rw [h] at hp hm
    rw [Metric.mem_ball] at hp hm
    have htri : dist ((1 / 2 : ℝ) • (a + q)) ((1 / 2 : ℝ) • (a - q)) ≤
        dist ((1 / 2 : ℝ) • (a + q)) z + dist ((1 / 2 : ℝ) • (a - q)) z :=
      dist_triangle_right _ _ _
    have hdq : dist ((1 / 2 : ℝ) • (a + q)) ((1 / 2 : ℝ) • (a - q)) = 1 := by
      rw [dist_eq_norm]
      have e : (1 / 2 : ℝ) • (a + q) - (1 / 2 : ℝ) • (a - q) = q := by module
      rw [e, hq]
    have ht2 : 1 / 2 < t := by linarith
    have m1 : z + (1 / 2 : ℝ) • a ∈ Metric.ball z t := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hhalf, ha]; linarith
    have m2 : z - (1 / 2 : ℝ) • a ∈ Metric.ball z t := by
      rw [Metric.mem_ball, dist_eq_norm]
      have e : z - (1 / 2 : ℝ) • a - z = -((1 / 2 : ℝ) • a) := by module
      rw [e, norm_neg, hhalf, ha]; linarith
    rw [← h] at m1 m2
    have n1 : ‖z + (1 / 2 : ℝ) • a‖ < 1 := by
      have := m1.1
      rwa [mem_ball_zero_iff] at this
    have n2 : ‖z - (1 / 2 : ℝ) • a - a‖ < 1 := by
      have := m2.2
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have e : (z + (1 / 2 : ℝ) • a) - (z - (1 / 2 : ℝ) • a - a) = (2 : ℝ) • a := by module
    have n3 : ‖(z + (1 / 2 : ℝ) • a) - (z - (1 / 2 : ℝ) • a - a)‖ ≤
        ‖z + (1 / 2 : ℝ) • a‖ + ‖z - (1 / 2 : ℝ) • a - a‖ := norm_sub_le _ _
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), ha] at n3
    linarith

lemma forward
    (P : ∀ (x y : E) (r s : ℝ), 0 < r → 0 < s →
      (Metric.ball x r ∩ Metric.ball y s = ∅ ∨
        ∃ (z : E) (t : ℝ), 0 < t ∧ Metric.ball x r ∩ Metric.ball y s = Metric.ball z t)) :
    Module.rank ℝ E ≤ 1 := by
  rw [rank_le_one_iff]
  by_contra hcon
  simp only [not_exists, not_forall] at hcon
  obtain ⟨u', hu'⟩ := hcon 0
  have hu0 : u' ≠ 0 := by
    intro h
    exact hu' 0 (by rw [h, smul_zero])
  obtain ⟨v', hv'⟩ := hcon u'
  have hv0 : v' ≠ 0 := by
    intro h
    exact hv' 0 (by rw [h, zero_smul])
  have hnu : 0 < ‖u'‖ := norm_pos_iff.mpr hu0
  have hnv : 0 < ‖v'‖ := norm_pos_iff.mpr hv0
  have hunit : ∀ w : E, 0 < ‖w‖ → ‖(1 / ‖w‖) • w‖ = 1 := by
    intro w hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hu := hunit u' hnu
  have hv := hunit v' hnv
  have hne1 : (1 / ‖u'‖) • u' ≠ (1 / ‖v'‖) • v' := by
    intro h
    apply hv' (‖v'‖ * (1 / ‖u'‖))
    rw [mul_smul, h, smul_smul]
    field_simp
    exact one_smul ℝ v'
  have hne2 : (1 / ‖u'‖) • u' ≠ -((1 / ‖v'‖) • v') := by
    intro h
    apply hv' (-(‖v'‖ * (1 / ‖u'‖)))
    rw [neg_smul, mul_smul, h, smul_neg, neg_neg, smul_smul]
    field_simp
    exact one_smul ℝ v'
  have hex : ∃ a q : E, ‖a‖ = 1 ∧ ‖q‖ = 1 ∧ ‖a + q‖ < 2 ∧ ‖a - q‖ < 2 := by
    by_cases c1 : 2 ≤ ‖(1 / ‖u'‖) • u' + (1 / ‖v'‖) • v'‖
    · exact key _ _ hu hv hne1 c1
    · by_cases c2 : 2 ≤ ‖(1 / ‖u'‖) • u' - (1 / ‖v'‖) • v'‖
      · refine key _ (-((1 / ‖v'‖) • v')) hu (by rw [norm_neg]; exact hv) hne2 ?_
        rw [← sub_eq_add_neg]; exact c2
      · exact ⟨_, _, hu, hv, not_le.mp c1, not_le.mp c2⟩
  obtain ⟨a, q, ha, hq, h1, h2⟩ := hex
  exact notball a q ha hq h1 h2 (P 0 a 1 1 one_pos one_pos)

lemma backward (h : Module.rank ℝ E ≤ 1) (x y : E) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Metric.ball x r ∩ Metric.ball y s = ∅ ∨
      ∃ (z : E) (t : ℝ), 0 < t ∧ Metric.ball x r ∩ Metric.ball y s = Metric.ball z t := by
  rw [rank_le_one_iff] at h
  obtain ⟨v₀, hv₀⟩ := h
  by_cases h0 : v₀ = 0
  · have hall : ∀ w : E, w = 0 := by
      intro w
      obtain ⟨c, hc⟩ := hv₀ w
      rw [← hc, h0, smul_zero]
    right
    refine ⟨x, r, hr, ?_⟩
    ext w
    rw [hall w, hall x, hall y]
    simp [hr, hs]
  · have hN : 0 < ‖v₀‖ := norm_pos_iff.mpr h0
    have he : ‖(1 / ‖v₀‖) • v₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    have hspan : ∀ w : E, ∃ c : ℝ, c • ((1 / ‖v₀‖) • v₀) = w := by
      intro w
      obtain ⟨c, hc⟩ := hv₀ w
      refine ⟨c * ‖v₀‖, ?_⟩
      rw [smul_smul, ← hc]
      congr 1
      field_simp
    generalize (1 / ‖v₀‖) • v₀ = e at he hspan
    have keyb : ∀ c a ρ : ℝ, c • e ∈ Metric.ball (a • e) ρ ↔ |c - a| < ρ := by
      intro c a ρ
      rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    obtain ⟨a, rfl⟩ := hspan x
    obtain ⟨b, rfl⟩ := hspan y
    by_cases hlt : max (a - r) (b - s) < min (a + r) (b + s)
    · right
      refine ⟨((max (a - r) (b - s) + min (a + r) (b + s)) / 2) • e,
        (min (a + r) (b + s) - max (a - r) (b - s)) / 2, by linarith, ?_⟩
      ext w
      obtain ⟨c, rfl⟩ := hspan w
      simp only [Set.mem_inter_iff, keyb, abs_lt]
      have hlo : max (a - r) (b - s) < c ↔ a - r < c ∧ b - s < c := max_lt_iff
      have hhi : c < min (a + r) (b + s) ↔ c < a + r ∧ c < b + s := lt_min_iff
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have l1 := hlo.2 ⟨by linarith, by linarith⟩
        have l2 := hhi.2 ⟨by linarith, by linarith⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have l1 := hlo.1 (by linarith)
        have l2 := hhi.1 (by linarith)
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · left
      ext w
      obtain ⟨c, rfl⟩ := hspan w
      simp only [Set.mem_inter_iff, keyb, abs_lt, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      apply hlt
      have l1 : max (a - r) (b - s) < c := max_lt_iff.2 ⟨by linarith, by linarith⟩
      have l2 : c < min (a + r) (b + s) := lt_min_iff.2 ⟨by linarith, by linarith⟩
      exact lt_trans l1 l2

end OMA.P_mo_285611

theorem OMA.solution : type_of% @OMA.S_mo_285611.main := by
  intro E _ _
  constructor
  · intro P
    exact OMA.P_mo_285611.forward P
  · intro h x y r s hr hs
    exact OMA.P_mo_285611.backward h x y r s hr hs
