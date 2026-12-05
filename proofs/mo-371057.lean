import OMAStatements.S_mo_371057
import Mathlib

open scoped ENNReal Topology

namespace OMA.P_mo_371057

/-- The convex set A = { (x, y) : y ^ 2 ≤ x ≤ 1 }. -/
def A : Set (ℝ × ℝ) := {p | p.2 ^ 2 ≤ p.1 ∧ p.1 ≤ 1}

/-- The convex set B = [-1, 1] × [-1, 1]. -/
def B : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

/-- The convex function y ^ 2 / x (with the value 0 at the origin). -/
noncomputable def q (p : ℝ × ℝ) : ℝ := p.2 ^ 2 / p.1

/-- A weight that is 1 on the half plane x ≥ 0. -/
noncomputable def w (b : ℝ × ℝ) : ℝ := 1 - (min b.1 0) ^ 2 / 2

/-- The real function behind the counterexample. -/
noncomputable def h (a b : ℝ × ℝ) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 + q a * w b

/-- The counterexample. -/
noncomputable def f (a b : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (h a b)

lemma A_x_nonneg {a : ℝ × ℝ} (ha : a ∈ A) : 0 ≤ a.1 := le_trans (sq_nonneg _) ha.1

lemma q_nonneg {a : ℝ × ℝ} (ha : a ∈ A) : 0 ≤ q a :=
  div_nonneg (sq_nonneg _) (A_x_nonneg ha)

lemma q_le_one {a : ℝ × ℝ} (ha : a ∈ A) : q a ≤ 1 :=
  div_le_one_of_le₀ ha.1 (A_x_nonneg ha)

lemma A_snd_zero {a : ℝ × ℝ} (ha : a ∈ A) (h0 : a.1 = 0) : a.2 = 0 := by
  have := ha.1
  rw [h0] at this
  nlinarith [sq_nonneg a.2]

lemma q_zero {a : ℝ × ℝ} (h0 : a.1 = 0) : q a = 0 := by
  simp [q, h0]

lemma w_A {a : ℝ × ℝ} (ha : a ∈ A) : w a = 1 := by
  simp [w, min_eq_right (A_x_nonneg ha)]

lemma w_nonneg {b : ℝ × ℝ} (hb : b ∈ B) : 0 ≤ w b := by
  have h1 : -1 ≤ b.1 := hb.1.1
  have h2 : -1 ≤ min b.1 0 := le_min h1 (by norm_num)
  have h3 : min b.1 0 ≤ 0 := min_le_right _ _
  unfold w
  nlinarith

lemma A_convex : Convex ℝ A := by
  intro x hx y hy s t hs ht hst
  have hx1 := hx.1
  have hx2 := hx.2
  have hy1 := hy.1
  have hy2 := hy.2
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have ht' : t = 1 - s := by linarith
    subst ht'
    nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x.2 - y.2))]
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith

lemma A_compact : IsCompact A := by
  have hcl : IsClosed A := by
    apply IsClosed.inter
    · exact isClosed_le (continuous_snd.pow 2) continuous_fst
    · exact isClosed_le continuous_fst continuous_const
  refine ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset hcl ?_
  intro p hp
  have h0 := A_x_nonneg hp
  have h1 := hp.1
  have h2 := hp.2
  refine ⟨⟨h0, h2⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (p.2 + 1), sq_nonneg (p.2 - 1)]

lemma A_sub_B : A ⊆ B := by
  intro p hp
  have h0 := A_x_nonneg hp
  have h1 := hp.1
  have h2 := hp.2
  refine ⟨⟨by linarith, h2⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (p.2 + 1), sq_nonneg (p.2 - 1)]

/-- Convexity of y ^ 2 / x on A. -/
lemma q_convex {x y : ℝ × ℝ} (hx : x ∈ A) (hy : y ∈ A) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    q (t • x + (1 - t) • y) ≤ t * q x + (1 - t) * q y := by
  have hx0 := A_x_nonneg hx
  have hy0 := A_x_nonneg hy
  unfold q
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases eq_or_lt_of_le hx0 with hx' | hx'
  · have hx2 : x.2 = 0 := A_snd_zero hx hx'.symm
    rw [← hx', hx2]
    rcases eq_or_ne (1 - t) 0 with h1 | h1
    · simp [h1]
    · have : (t * 0 + (1 - t) * y.2) ^ 2 / (t * 0 + (1 - t) * y.1)
          = (1 - t) * (y.2 ^ 2 / y.1) := by
        rw [mul_zero, zero_add, zero_add, mul_pow, sq (1 - t), mul_assoc, mul_div_mul_left _ _ h1,
          mul_div_assoc]
      rw [this]
      simp
  rcases eq_or_lt_of_le hy0 with hy' | hy'
  · have hy2 : y.2 = 0 := A_snd_zero hy hy'.symm
    rw [← hy', hy2]
    rcases eq_or_ne t 0 with h1 | h1
    · simp [h1]
    · have : (t * x.2 + (1 - t) * 0) ^ 2 / (t * x.1 + (1 - t) * 0)
          = t * (x.2 ^ 2 / x.1) := by
        rw [mul_zero, add_zero, add_zero, mul_pow, sq t, mul_assoc, mul_div_mul_left _ _ h1,
          mul_div_assoc]
      rw [this]
      simp
  · have hden : 0 < t * x.1 + (1 - t) * y.1 := by
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h]; linarith
      · nlinarith
    rw [div_le_iff₀ hden]
    have e1 : t * (x.2 ^ 2 / x.1) = t * x.2 ^ 2 / x.1 := by ring
    have e2 : (1 - t) * (y.2 ^ 2 / y.1) = (1 - t) * y.2 ^ 2 / y.1 := by ring
    rw [e1, e2, div_add_div _ _ (ne_of_gt hx') (ne_of_gt hy'), div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos hx' hy')]
    have hst : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    nlinarith [mul_nonneg hst (sq_nonneg (x.2 * y.1 - y.2 * x.1))]

lemma h_convex {b : ℝ × ℝ} (hb : b ∈ B) {x y : ℝ × ℝ} (hx : x ∈ A) (hy : y ∈ A) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    h (t • x + (1 - t) • y) b ≤ t * h x b + (1 - t) * h y b := by
  have hq := q_convex hx hy ht0 ht1
  have hw := w_nonneg hb
  have hqw : q (t • x + (1 - t) • y) * w b ≤ (t * q x + (1 - t) * q y) * w b :=
    mul_le_mul_of_nonneg_right hq hw
  unfold h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hqw ⊢
  have hst : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  nlinarith [mul_nonneg hst (sq_nonneg (x.1 - y.1)), mul_nonneg hst (sq_nonneg (x.2 - y.2))]

lemma h_nonneg {a b : ℝ × ℝ} (ha : a ∈ A) (hb : b ∈ B) : 0 ≤ h a b := by
  unfold h
  have := mul_nonneg (q_nonneg ha) (w_nonneg hb)
  positivity

lemma f_convex {b : ℝ × ℝ} (hb : b ∈ B) : S_mo_371057.ConvexOnENN A (fun a => f a b) := by
  refine ⟨A_convex, ?_⟩
  intro x hx y hy t ht0 ht1
  have hxy := h_convex hb hx hy ht0 ht1
  have h1 : 0 ≤ 1 - t := by linarith
  simp only [f]
  rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul h1,
    ← ENNReal.ofReal_add (mul_nonneg ht0 (h_nonneg hx hb)) (mul_nonneg h1 (h_nonneg hy hb))]
  exact ENNReal.ofReal_le_ofReal hxy

lemma f_lsc {b : ℝ × ℝ} (hb : b ∈ B) : LowerSemicontinuousOn (fun a => f a b) A := by
  intro p hp
  rcases eq_or_lt_of_le (A_x_nonneg hp) with h0 | h0
  · -- p is the origin
    have hp2 : p.2 = 0 := A_snd_zero hp h0.symm
    let k : ℝ × ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)
    have hk : Continuous k := by
      apply ENNReal.continuous_ofReal.comp
      fun_prop
    have hkp : k p = f p b := by
      simp only [k, f, h, q_zero h0.symm, zero_mul, add_zero]
    have hkf : ∀ x ∈ A, k x ≤ f x b := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      have := mul_nonneg (q_nonneg hx) (w_nonneg hb)
      unfold h
      linarith
    intro y hy
    change y < f p b at hy
    show ∀ᶠ x in 𝓝[A] p, y < f x b
    rw [← hkp] at hy
    have h1 : ∀ᶠ x in 𝓝 p, y < k x := (hk.continuousAt).eventually (lt_mem_nhds hy)
    have h2 : ∀ᶠ x in 𝓝[A] p, y < k x := nhdsWithin_le_nhds h1
    filter_upwards [h2, self_mem_nhdsWithin] with x hx1 hx2
    exact lt_of_lt_of_le hx1 (hkf x hx2)
  · apply ContinuousWithinAt.lowerSemicontinuousWithinAt
    apply ContinuousAt.continuousWithinAt
    apply ENNReal.continuous_ofReal.continuousAt.comp
    unfold h q
    have hc : ContinuousAt (fun a : ℝ × ℝ => a.2 ^ 2 / a.1) p :=
      (continuous_snd.pow 2).continuousAt.div continuous_fst.continuousAt (ne_of_gt h0)
    have hc2 : ContinuousAt (fun a : ℝ × ℝ => (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) p := by
      apply Continuous.continuousAt
      fun_prop
    exact hc2.add (hc.mul continuousAt_const)

lemma f_cont {a : ℝ × ℝ} : Continuous (fun b => f a b) := by
  apply ENNReal.continuous_ofReal.comp
  unfold h w
  have : Continuous (fun b : ℝ × ℝ => min b.1 0) := continuous_fst.min continuous_const
  fun_prop

lemma f_min {a b : ℝ × ℝ} (ha : a ∈ A) (_hb : b ∈ B) (hne : b ≠ a) : f a a < f a b := by
  have haa : h a a = q a := by
    simp [h, w_A ha]
  have hq0 := q_nonneg ha
  have hq1 := q_le_one ha
  have ha0 := A_x_nonneg ha
  have key : h a a < h a b := by
    rw [haa]
    unfold h w
    rcases le_or_gt 0 b.1 with hb0 | hb0
    · rw [min_eq_right hb0]
      have : 0 < (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by
        by_contra hc
        apply hne
        have e1 : a.1 - b.1 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
        have e2 : a.2 - b.2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
        exact Prod.ext (by linarith) (by linarith)
      nlinarith
    · rw [min_eq_left hb0.le]
      have hb2 : 0 < b.1 ^ 2 := by nlinarith
      nlinarith [sq_nonneg (a.2 - b.2), mul_nonneg hq0 (sq_nonneg b.1)]
  have hpos : 0 < h a b := lt_of_le_of_lt (h_nonneg ha (A_sub_B ha)) key
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 key

/-- The real number g_b(a) for b = (-1, 0). -/
noncomputable def G (a : ℝ × ℝ) : ℝ := (a.1 + 1) ^ 2 + a.2 ^ 2 - q a / 2

lemma g_eq {a : ℝ × ℝ} (ha : a ∈ A) :
    f a (-1, 0) - f a a = ENNReal.ofReal (G a) := by
  simp only [f]
  rw [← ENNReal.ofReal_sub _ (h_nonneg ha (A_sub_B ha))]
  congr 1
  simp only [h, G]
  rw [w_A ha]
  simp only [w]
  norm_num
  ring

lemma G_pos {a : ℝ × ℝ} (ha : a ∈ A) : 0 < G a := by
  have := q_le_one ha
  have := A_x_nonneg ha
  unfold G
  nlinarith [sq_nonneg a.2]

lemma better {a : ℝ × ℝ} (ha : a ∈ A) : ∃ a' ∈ A, G a' < G a := by
  rcases eq_or_lt_of_le (A_x_nonneg ha) with h0 | h0
  · refine ⟨(1 / 9, 1 / 3), ⟨by norm_num, by norm_num⟩, ?_⟩
    have hp2 : a.2 = 0 := A_snd_zero ha h0.symm
    simp only [G, q, ← h0, hp2]
    norm_num
  · refine ⟨(a.1 ^ 2 / 4, a.1 / 2), ⟨by show (a.1 / 2) ^ 2 ≤ a.1 ^ 2 / 4; nlinarith, by show a.1 ^ 2 / 4 ≤ 1; nlinarith [ha.2]⟩, ?_⟩
    have hq : q (a.1 ^ 2 / 4, a.1 / 2) = 1 := by
      simp only [q]
      field_simp
      norm_num
    have hq1 := q_le_one ha
    have hx1 := ha.2
    simp only [G, hq]
    have h4 : a.1 ^ 2 * a.1 ^ 2 ≤ a.1 ^ 2 := by
      have : a.1 ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg a.1]
    nlinarith [sq_nonneg a.2]

end OMA.P_mo_371057

open OMA.P_mo_371057 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371057.main) := by
  intro hmain
  have hb0 : ((-1 : ℝ), (0 : ℝ)) ∈ B := ⟨⟨le_refl _, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨a, ha, hmin⟩ := hmain (ℝ × ℝ) A B f A_convex A_compact ⟨(0, 0), by simp [A]⟩
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc) A_sub_B
    (fun b hb => f_lsc hb) (fun b hb => f_convex hb) (fun a _ => f_cont.continuousOn)
    (fun a ha b hb hne => f_min ha hb hne) (-1, 0) hb0
  obtain ⟨a', ha', hlt⟩ := better ha
  have h1 := hmin a' ha'
  rw [g_eq ha, g_eq ha'] at h1
  have h2 := (ENNReal.ofReal_lt_ofReal_iff (G_pos ha)).2 hlt
  exact absurd h1 (not_le.2 h2)
