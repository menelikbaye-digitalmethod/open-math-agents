import OMAStatements.S_mo_247117
import Mathlib

namespace OMA.D247117

open Filter Topology

noncomputable def ee : ℕ → ℝ := TopologicalSpace.denseSeq ℝ

noncomputable def ca : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (k+2) => 1 / (1 + |ee k|)

noncomputable def cb : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (k+2) => - ee k / (1 + |ee k|)

lemma ca_le (n : ℕ) : |ca n| ≤ 1 := by
  rcases n with _ | _ | k
  · simp [ca]
  · simp [ca]
  · simp only [ca]
    have h : 0 < 1 + |ee k| := by positivity
    rw [abs_div, abs_one, abs_of_pos h, div_le_one h]
    linarith [abs_nonneg (ee k)]

lemma cb_le (n : ℕ) : |cb n| ≤ 1 := by
  rcases n with _ | _ | k
  · simp [cb]
  · simp [cb]
  · simp only [cb]
    have h : 0 < 1 + |ee k| := by positivity
    rw [abs_div, abs_neg, abs_of_pos h, div_le_one h]
    linarith

noncomputable def term (n : ℕ) (x : ℝ × ℝ) : ℝ := (1/2:ℝ)^n * |ca n * x.1 + cb n * x.2|

lemma term_nonneg (n : ℕ) (x : ℝ × ℝ) : 0 ≤ term n x := by unfold term; positivity

lemma term_le (n : ℕ) (x : ℝ × ℝ) : term n x ≤ (|x.1| + |x.2|) * (1/2:ℝ)^n := by
  unfold term
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc |ca n * x.1 + cb n * x.2| ≤ |ca n * x.1| + |cb n * x.2| := abs_add_le _ _
    _ = |ca n| * |x.1| + |cb n| * |x.2| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |x.1| + 1 * |x.2| := by
        gcongr
        · exact ca_le n
        · exact cb_le n
    _ = _ := by ring

lemma term_summable (x : ℝ × ℝ) : Summable (fun n => term n x) :=
  Summable.of_nonneg_of_le (term_nonneg · x) (term_le · x) (summable_geometric_two.mul_left _)

noncomputable def NN (x : ℝ × ℝ) : ℝ := ∑' n, term n x

lemma NN_nonneg (x : ℝ × ℝ) : 0 ≤ NN x := tsum_nonneg (term_nonneg · x)

lemma NN_le (x : ℝ × ℝ) : NN x ≤ 2 * (|x.1| + |x.2|) := by
  have := (term_summable x).tsum_le_tsum (term_le · x) (summable_geometric_two.mul_left _)
  rw [tsum_mul_left, tsum_geometric_two] at this
  unfold NN; linarith

lemma term_le_NN (n : ℕ) (x : ℝ × ℝ) : term n x ≤ NN x :=
  (term_summable x).le_tsum n (fun j _ => term_nonneg j x)

lemma NN_ge (x : ℝ × ℝ) : |x.2| ≤ NN x ∧ |x.1| ≤ 2 * NN x := by
  have h0 := term_le_NN 0 x
  have h1 := term_le_NN 1 x
  simp [term, ca, cb] at h0 h1
  constructor <;> linarith

lemma term_add (n : ℕ) (x y : ℝ × ℝ) : term n (x + y) ≤ term n x + term n y := by
  unfold term
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc _ = |(ca n * x.1 + cb n * x.2) + (ca n * y.1 + cb n * y.2)| := by
          congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring
    _ ≤ _ := abs_add_le _ _

lemma NN_add (x y : ℝ × ℝ) : NN (x + y) ≤ NN x + NN y := by
  unfold NN
  rw [← (term_summable x).tsum_add (term_summable y)]
  exact (term_summable _).tsum_le_tsum (term_add · x y) ((term_summable x).add (term_summable y))

lemma term_smul (n : ℕ) (t : ℝ) (x : ℝ × ℝ) : term n (t • x) = |t| * term n x := by
  unfold term
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show ca n * (t * x.1) + cb n * (t * x.2) = t * (ca n * x.1 + cb n * x.2) by ring, abs_mul]
  ring

lemma NN_smul (t : ℝ) (x : ℝ × ℝ) : NN (t • x) = |t| * NN x := by
  unfold NN
  simp_rw [term_smul]
  exact tsum_mul_left

lemma NN_neg (x : ℝ × ℝ) : NN (-x) = NN x := by
  rw [show -x = (-1:ℝ) • x by simp, NN_smul]; simp

lemma NN_lip : LipschitzWith 4 NN := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 := NN_add (x - y) y
  have h2 := NN_add (y - x) x
  simp only [sub_add_cancel] at h1 h2
  have h3 : NN (y - x) = NN (x - y) := by rw [← neg_sub, NN_neg]
  have h4 := NN_le (x - y)
  simp only [Prod.fst_sub, Prod.snd_sub] at h4
  have m1 := le_max_left |x.1 - y.1| |x.2 - y.2|
  have m2 := le_max_right |x.1 - y.1| |x.2 - y.2|
  rw [abs_le]
  push_cast
  constructor <;> linarith

lemma NN_cont : Continuous NN := NN_lip.continuous

lemma kink (m : ℕ) (c : ℝ × ℝ) (hl : ca m * c.1 + cb m * c.2 = 0) (v : ℝ × ℝ) (t : ℝ)
    (ht : 0 ≤ t) :
    2 * NN c + 2 * (1/2:ℝ)^m * t * |ca m * v.1 + cb m * v.2| ≤ NN (c + t • v) + NN (c - t • v) := by
  set h : ℕ → ℝ := fun n => term n (c + t • v) + term n (c - t • v) - 2 * term n c with hh
  have hnn : ∀ n, 0 ≤ h n := by
    intro n
    have := term_add n (c + t • v) (c - t • v)
    rw [show c + t • v + (c - t • v) = (2:ℝ) • c by rw [two_smul]; abel, term_smul] at this
    simp only [hh]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at this
    linarith
  have hs : Summable h :=
    (((term_summable _).add (term_summable _)).sub ((term_summable c).mul_left 2))
  have hle := hs.le_tsum m (fun j _ => hnn j)
  have hsum : ∑' n, h n = NN (c + t • v) + NN (c - t • v) - 2 * NN c := by
    simp only [hh, NN]
    rw [((term_summable _).add (term_summable _)).tsum_sub ((term_summable c).mul_left 2),
      (term_summable _).tsum_add (term_summable _), tsum_mul_left]
  have hm : h m = 2 * (1/2:ℝ)^m * t * |ca m * v.1 + cb m * v.2| := by
    simp only [hh, term, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    rw [show ca m * (c.1 + t * v.1) + cb m * (c.2 + t * v.2)
        = (ca m * c.1 + cb m * c.2) + t * (ca m * v.1 + cb m * v.2) by ring,
      show ca m * (c.1 - t * v.1) + cb m * (c.2 - t * v.2)
        = (ca m * c.1 + cb m * c.2) - t * (ca m * v.1 + cb m * v.2) by ring, hl]
    rw [zero_add, zero_sub, abs_neg, abs_zero, abs_mul, abs_of_nonneg ht]
    ring
  linarith

lemma eventually_neg {r : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {c : ℝ × ℝ}
    (hr : HasFDerivAt r L c) (hc : r c = 0) (hN : ∀ᶠ x in 𝓝 c, r x < 0 → NN x < 1)
    (a : ℝ × ℝ) (ha : L a < 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), NN (c + t • a) < 1 := by
  have hg : HasDerivAt (fun t : ℝ => r (c + t • a)) (L a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => c + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add c
    have h2 : HasFDerivAt r L (c + (0:ℝ) • a) := by simpa using hr
    exact h2.comp_hasDerivAt (0:ℝ) h1
  have hs := hasDerivAt_iff_tendsto_slope.mp hg
  have hev : ∀ᶠ t in 𝓝[≠] (0:ℝ), slope (fun t : ℝ => r (c + t • a)) 0 t < 0 :=
    hs.eventually (gt_mem_nhds ha)
  have hcont : Tendsto (fun t : ℝ => c + t • a) (𝓝 0) (𝓝 c) := by
    have hc2 : Continuous fun t : ℝ => c + t • a := by fun_prop
    have := hc2.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this
  have hN' : ∀ᶠ t in 𝓝 (0:ℝ), r (c + t • a) < 0 → NN (c + t • a) < 1 := hcont.eventually hN
  have hev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), slope (fun t : ℝ => r (c + t • a)) 0 t < 0 :=
    hev.filter_mono (nhdsWithin_mono _ (fun t (ht : (0:ℝ) < t) => ne_of_gt ht))
  filter_upwards [hev2, nhdsWithin_le_nhds hN', self_mem_nhdsWithin] with t h1 h2 h3
  apply h2
  rw [slope_def_field] at h1
  simp only [zero_smul, add_zero, hc, sub_zero] at h1
  have h3' : (0:ℝ) < t := h3
  by_contra hcon
  push Not at hcon
  have : 0 ≤ r (c + t • a) / t := div_nonneg hcon h3'.le
  linarith

lemma core {r : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {c : ℝ × ℝ}
    (hr : HasFDerivAt r L c) (hc : r c = 0) (hL : L ≠ 0) (hNc : NN c = 1)
    (hN : ∀ᶠ x in 𝓝 c, r x < 0 → NN x < 1)
    (α β w : ℝ) (hw : 0 < w) (hab : α ≠ 0 ∨ β ≠ 0) (hl : α * c.1 + β * c.2 = 0)
    (hk : ∀ (v : ℝ × ℝ) (t : ℝ), 0 ≤ t →
      2 + 2 * w * t * |α * v.1 + β * v.2| ≤ NN (c + t • v) + NN (c - t • v)) : False := by
  obtain ⟨u, hu⟩ : ∃ u, L u < 0 := by
    by_contra h
    push Not at h
    apply hL
    refine ContinuousLinearMap.ext (fun y => ?_)
    have h1 := h y
    have h2 := h (-y)
    simp only [map_neg] at h2
    show L y = 0
    linarith
  have hNu := NN_nonneg u
  by_cases hLc : L c = 0
  · set s := 1 / (NN u + 1) with hsdef
    have hs : 0 < s := by positivity
    have hsN : s * NN u < 1 := by
      rw [hsdef, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
    have hev := eventually_neg hr hc hN (c + s • u)
      (by rw [map_add, map_smul, hLc, smul_eq_mul]; nlinarith)
    obtain ⟨t, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    have h2' : (0:ℝ) < t := h2
    have := NN_add (c + t • (c + s • u)) ((-(t*s)) • u)
    have e : c + t • (c + s • u) + (-(t*s)) • u = (1+t) • c := by
      ext <;> simp <;> ring
    rw [e, NN_smul, NN_smul, hNc, abs_of_pos (by linarith : (0:ℝ) < 1 + t),
      abs_of_nonpos (by nlinarith : -(t*s) ≤ 0)] at this
    nlinarith
  · obtain ⟨y, hy⟩ : ∃ y : ℝ × ℝ, α * y.1 + β * y.2 ≠ 0 := by
      rcases hab with h | h
      · exact ⟨(1, 0), by simpa using h⟩
      · exact ⟨(0, 1), by simpa using h⟩
    set v := (L c) • y - (L y) • c with hv
    have hLv : L v = 0 := by
      rw [hv, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hlv : α * v.1 + β * v.2 = L c * (α * y.1 + β * y.2) := by
      simp only [hv, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (-(L y)) * hl
    set κ := w * |α * v.1 + β * v.2| with hκdef
    have hκ : 0 < κ := by
      rw [hκdef, hlv, abs_mul]
      have := abs_pos.mpr hLc
      have := abs_pos.mpr hy
      positivity
    set s := κ / (NN u + 1) with hsdef
    have hs : 0 < s := by positivity
    have hsN : s * NN u < κ := by
      rw [hsdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    have hev1 := eventually_neg hr hc hN (v + s • u)
      (by rw [map_add, map_smul, hLv, smul_eq_mul]; nlinarith)
    have hev2 := eventually_neg hr hc hN (-v + s • u)
      (by rw [map_add, map_smul, map_neg, hLv, smul_eq_mul]; nlinarith)
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
    have h3' : (0:ℝ) < t := h3
    have k := hk v t h3'.le
    have a1 := NN_add (c + t • (v + s • u)) ((-(t*s)) • u)
    have a2 := NN_add (c + t • (-v + s • u)) ((-(t*s)) • u)
    have e1 : c + t • (v + s • u) + (-(t*s)) • u = c + t • v := by
      ext <;> simp <;> ring
    have e2 : c + t • (-v + s • u) + (-(t*s)) • u = c - t • v := by
      ext <;> simp <;> ring
    rw [e1, NN_smul, abs_of_nonpos (by nlinarith : -(t*s) ≤ 0)] at a1
    rw [e2, NN_smul, abs_of_nonpos (by nlinarith : -(t*s) ≤ 0)] at a2
    have : 2 * w * t * |α * v.1 + β * v.2| = 2 * t * κ := by rw [hκdef]; ring
    rw [this] at k
    nlinarith

lemma corner (p : ℝ × ℝ) (hp : NN p = 1) (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ c ∈ U, NN c = 1 ∧ ∃ m : ℕ, (ca m ≠ 0 ∨ cb m ≠ 0) ∧ ca m * c.1 + cb m * c.2 = 0 := by
  by_cases hp2 : p.2 = 0
  · exact ⟨p, hpU, hp, 0, Or.inr (by simp [cb]), by simp [ca, cb, hp2]⟩
  · set z : ℝ → ℝ × ℝ := fun q => (q * p.2, p.2) with hz
    have hzpos : ∀ q, 0 < NN (z q) := by
      intro q
      have := (NN_ge (z q)).1
      simp only [hz] at this
      have := abs_pos.mpr hp2
      linarith
    set φ : ℝ → ℝ × ℝ := fun q => (NN (z q))⁻¹ • z q with hφ
    have hzc : Continuous z := by
      simp only [hz]; fun_prop
    have hφc : Continuous φ := by
      simp only [hφ]
      exact ((NN_cont.comp hzc).inv₀ (fun q => (hzpos q).ne')).smul hzc
    have hq0 : φ (p.1 / p.2) = p := by
      have : z (p.1 / p.2) = p := by
        simp only [hz]; ext
        · simp only; field_simp
        · rfl
      simp only [hφ, this, hp, inv_one, one_smul]
    have hopen : IsOpen (φ ⁻¹' U) := hU.preimage hφc
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (α := ℝ)).exists_mem_open hopen
      ⟨p.1 / p.2, by simp only [Set.mem_preimage, hq0]; exact hpU⟩
    refine ⟨φ (ee k), hk, ?_, k + 2, Or.inl ?_, ?_⟩
    · simp only [hφ]
      rw [NN_smul, abs_of_pos (inv_pos.mpr (hzpos _)), inv_mul_cancel₀ (hzpos _).ne']
    · simp only [ca]; have : 0 < 1 + |ee k| := by positivity
      positivity
    · simp only [hφ, hz, ca, cb, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have : 0 < 1 + |ee k| := by positivity
      field_simp
      ring

def DD : Set (ℝ × ℝ) := {x | NN x < 1}

lemma DD_open : IsOpen DD := isOpen_lt NN_cont continuous_const

lemma front_iff (p : ℝ × ℝ) : p ∈ frontier DD ↔ NN p = 1 := by
  rw [DD_open.frontier_eq]
  have hcl : closure DD ⊆ {x | NN x ≤ 1} :=
    closure_minimal (fun x (hx : NN x < 1) => le_of_lt hx) (isClosed_le NN_cont continuous_const)
  constructor
  · rintro ⟨h1, h2⟩
    have := hcl h1
    have h3 : NN p ≤ 1 := this
    have h4 : ¬ NN p < 1 := h2
    linarith [not_lt.mp h4]
  · intro hc
    refine ⟨?_, by simp [DD, hc]⟩
    have ht : Tendsto (fun t : ℝ => t • p) (𝓝[<] (1:ℝ)) (𝓝 p) := by
      have hc2 : Continuous fun t : ℝ => t • p := by fun_prop
      have := (hc2.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
      simpa using this
    apply mem_closure_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    show NN (t • p) < 1
    rw [NN_smul, hc, abs_of_pos ht.1]
    linarith [ht.2]

end OMA.D247117

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247117.main) := by
  intro h
  open OMA.D247117 in
  obtain ⟨p, hp, U, hU, hpU, r, hr, hD, hF, hd⟩ := h (ℝ × ℝ) DD ⟨0, by
      show NN 0 < 1
      rw [show (0 : ℝ × ℝ) = (0:ℝ) • (0 : ℝ × ℝ) by simp, NN_smul]; simp⟩ DD_open (by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
      refine ⟨2, fun x (hx : NN x < 1) => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have := NN_ge x
      apply max_le <;> linarith) (by
      intro x hx y hy a b ha hb hab
      show NN (a • x + b • y) < 1
      have hx' : NN x < 1 := hx
      have hy' : NN y < 1 := hy
      have := NN_add (a • x) (b • y)
      rw [NN_smul, NN_smul, abs_of_nonneg ha, abs_of_nonneg hb] at this
      rcases ha.eq_or_lt with ha0 | ha0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have h1 := mul_lt_mul_of_pos_left hx' ha0
        have h2 := mul_le_mul_of_nonneg_left hy'.le hb
        linarith)
  open OMA.D247117 in
  have hp1 : NN p = 1 := (front_iff p).mp hp
  open OMA.D247117 in
  obtain ⟨c, hcU, hc1, m, hab, hl⟩ := corner p hp1 U hU hpU
  open OMA.D247117 in
  have hcf : c ∈ frontier DD := (front_iff c).mpr hc1
  have hrc : r c = 0 := (hF c hcU).mp hcf
  have hL := hd c ⟨hcU, hcf⟩
  have hdiff : DifferentiableAt ℝ r c :=
    ((hr 1).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hcU)
  open OMA.D247117 in
  exact core hdiff.hasFDerivAt hrc hL hc1
    (by filter_upwards [hU.mem_nhds hcU] with x hx hrx using (hD x hx).mpr hrx)
    (ca m) (cb m) ((1/2:ℝ)^m) (by positivity) hab hl
    (fun v t ht => by have := kink m c hl v t ht; rw [hc1] at this; linarith)
