import OMAStatements.S_mo_368377
import Mathlib

namespace M368377

open Complex

def X : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 1 / 2 < ‖z - 1 / 2‖}
def Y : Set ℂ := {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 2 ≤ ‖z - 1 / 2‖}

noncomputable def Minv (w : ℂ) : ℂ := (w - 1) / (w + 1)
noncomputable def U (z : ℂ) : ℂ := (1 + 3 * z) / (2 * (1 - z))
noncomputable def g (ε : ℝ) (u : ℂ) : ℂ := (1 - ε) * u / (1 - ε * u ^ 2)
noncomputable def G (ε : ℝ) (z : ℂ) : ℂ :=
  2 * (1 - ε) * (1 + 3 * z) * (1 - z) / (4 * (1 - z) ^ 2 - ε * (1 + 3 * z) ^ 2)
noncomputable def φ (ε : ℝ) (z : ℂ) : ℂ := Minv (1 / 2 + G ε z)

lemma norm_lt_iff (a b : ℂ) : ‖a‖ < ‖b‖ ↔ a.re ^ 2 + a.im ^ 2 < b.re ^ 2 + b.im ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

lemma norm_le_iff (a b : ℂ) : ‖a‖ ≤ ‖b‖ ↔ a.re ^ 2 + a.im ^ 2 ≤ b.re ^ 2 + b.im ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

lemma Minv_mem (w : ℂ) (h0 : 0 < w.re) (h1 : w.re < 1) : Minv w ∈ X := by
  have hw : w + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  constructor
  · rw [Minv, norm_div, div_lt_one (norm_pos_iff.mpr hw), norm_lt_iff]
    simp; nlinarith
  · have : Minv w - 1 / 2 = (w - 3) / (2 * (w + 1)) := by
      rw [Minv]; field_simp; ring
    rw [this, norm_div, lt_div_iff₀ (norm_pos_iff.mpr (mul_ne_zero two_ne_zero hw))]
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
    have : ‖w + 1‖ < ‖w - 3‖ := by rw [norm_lt_iff]; simp; nlinarith
    linarith

lemma U_re (z : ℂ) (hz : z ∈ Y) (h1 : z ≠ 1) : |(U z).re| ≤ 1 / 2 := by
  obtain ⟨ha, hb⟩ := hz
  have ha' : ‖z‖ ≤ ‖(1 : ℂ)‖ := by simpa using ha
  rw [norm_le_iff] at ha'
  have hb' : (1 / 2 : ℂ).re ^ 2 + (1 / 2 : ℂ).im ^ 2 ≤ (z - 1 / 2).re ^ 2 + (z - 1 / 2).im ^ 2 := by
    rw [← norm_le_iff]; simpa using hb
  simp at ha' hb'
  have hd : (1 - z.re) ^ 2 + z.im ^ 2 ≠ 0 := by
    intro h
    apply h1
    have h2 : 1 - z.re = 0 := by nlinarith
    have h3 : z.im = 0 := by nlinarith
    apply Complex.ext <;> simp <;> linarith
  have hpos : 0 < (1 - z.re) ^ 2 + z.im ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hd)
  have hre : (U z).re = (1 / 2) * ((1 + 3 * z.re) * (1 - z.re) - 3 * z.im ^ 2) /
      ((1 - z.re) ^ 2 + z.im ^ 2) := by
    rw [U, Complex.div_re]
    simp [Complex.normSq_apply]
    field_simp
    ring
  rw [hre, abs_le]
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

lemma strip (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (u : ℂ) (hu : |u.re| ≤ 1 / 2) :
    1 - ε * u ^ 2 ≠ 0 ∧ |(g ε u).re| < 1 / 2 := by
  set s := u.re
  set t := u.im
  have hs := abs_le.mp hu
  have hD : (1 - ε * (s ^ 2 - t ^ 2)) ^ 2 + (2 * ε * s * t) ^ 2 > 0 := by
    have : 1 - ε * (s ^ 2 - t ^ 2) > 0 := by nlinarith
    positivity
  have hne : 1 - ε * u ^ 2 ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    simp [pow_two] at h1
    nlinarith
  refine ⟨hne, ?_⟩
  have hre : (g ε u).re = (1 - ε) * s * (1 - ε * (s ^ 2 + t ^ 2)) /
      ((1 - ε * (s ^ 2 - t ^ 2)) ^ 2 + (2 * ε * s * t) ^ 2) := by
    rw [g, Complex.div_re]
    simp [Complex.normSq_apply, pow_two, s, t]
    field_simp
    ring
  set A := 1 - ε * (s ^ 2 - t ^ 2) with hA
  set B := 1 - ε * (s ^ 2 + t ^ 2) with hB
  set Q := A ^ 2 + (2 * ε * s * t) ^ 2 with hQ
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hA1 : 1 - ε / 4 ≤ A := by nlinarith [sq_nonneg t]
  have hQA : A ^ 2 ≤ Q := by nlinarith [sq_nonneg (2 * ε * s * t)]
  have hQB : B ^ 2 ≤ Q := by
    have : A ^ 2 - B ^ 2 = (2 * ε * t ^ 2) * (2 - 2 * ε * s ^ 2) := by rw [hA, hB]; ring
    nlinarith [sq_nonneg t, sq_nonneg (2 * ε * s * t), mul_nonneg hε0.le (sq_nonneg t)]
  have hAB : A * |B| ≤ Q := by
    have := sq_nonneg (A - |B|)
    have : |B| ^ 2 = B ^ 2 := sq_abs B
    nlinarith
  have key : |(1 - ε) * s * B| < Q / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - ε)]
    have h1 : (1 - ε) * |s| * |B| ≤ (1 - ε) / 2 * |B| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      nlinarith [abs_nonneg s]
    rcases eq_or_ne B 0 with h0 | h0
    · rw [h0]; simp; linarith
    · have hBpos : 0 < |B| := abs_pos.mpr h0
      have h2 : (1 - ε) / 2 * |B| < A / 2 * |B| := by
        apply mul_lt_mul_of_pos_right _ hBpos; linarith
      linarith
  rw [hre, abs_div, abs_of_pos hD, div_lt_iff₀ hD]
  linarith


noncomputable def D (ε : ℝ) (z : ℂ) : ℂ := 4 * (1 - z) ^ 2 - ε * (1 + 3 * z) ^ 2

lemma D_eq (ε : ℝ) (z : ℂ) (h1 : z ≠ 1) : D ε z = 4 * (1 - z) ^ 2 * (1 - ε * (U z) ^ 2) := by
  have : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [D, U]; field_simp; ring

lemma G_eq (ε : ℝ) (z : ℂ) (h1 : z ≠ 1) (h2 : 1 - ε * (U z) ^ 2 ≠ 0) : G ε z = g ε (U z) := by
  have : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hD : 4 * (1 - z) ^ 2 - ε * (1 + 3 * z) ^ 2 = 4 * (1 - z) ^ 2 * (1 - ε * (U z) ^ 2) := D_eq ε z h1
  rw [G, g, hD]
  rw [U] at h2 ⊢
  field_simp
  ring

lemma onY (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (z : ℂ) (hz : z ∈ Y) :
    D ε z ≠ 0 ∧ |(G ε z).re| < 1 / 2 := by
  rcases eq_or_ne z 1 with h | h
  · subst h
    refine ⟨?_, ?_⟩
    · rw [D]; norm_num; exact_mod_cast hε0.ne'
    · simp [G]
  · obtain ⟨h2, h3⟩ := strip ε hε0 hε1 (U z) (U_re z hz h)
    refine ⟨?_, ?_⟩
    · rw [D_eq ε z h]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h)))) h2
    · rw [G_eq ε z h h2]; exact h3

lemma φ_mem (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (z : ℂ) (hz : z ∈ Y) : φ ε z ∈ X := by
  have := (abs_lt.mp (onY ε hε0 hε1 z hz).2)
  apply Minv_mem <;> simp <;> linarith

lemma Y_closed : IsClosed Y := by
  have : Y = {z : ℂ | ‖z‖ ≤ 1} ∩ {z : ℂ | 1 / 2 ≤ ‖z - 1 / 2‖} := rfl
  rw [this]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

lemma X_open : IsOpen X := by
  have : X = {z : ℂ | ‖z‖ < 1} ∩ {z : ℂ | 1 / 2 < ‖z - 1 / 2‖} := rfl
  rw [this]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

lemma closure_sub : closure X ⊆ Y :=
  closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩) Y_closed

lemma X_sub_Y : X ⊆ Y := fun _ hz => ⟨hz.1.le, hz.2.le⟩

lemma den_ne (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (z : ℂ) (hz : z ∈ Y) :
    1 / 2 + G ε z + 1 ≠ 0 := by
  have := (abs_lt.mp (onY ε hε0 hε1 z hz).2)
  intro h; have h' := congrArg Complex.re h; simp at h'; linarith

lemma φ_cont (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) : ContinuousOn (φ ε) Y := by
  have hG : ContinuousOn (G ε) Y := by
    unfold G
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun z hz => (onY ε hε0 hε1 z hz).1)
  unfold φ Minv
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun z hz => den_ne ε hε0 hε1 z hz)

lemma φ_diff (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) : DifferentiableOn ℂ (φ ε) X := by
  have hG : DifferentiableOn ℂ (G ε) X := by
    unfold G
    exact DifferentiableOn.div (by fun_prop) (by fun_prop)
      (fun z hz => (onY ε hε0 hε1 z (X_sub_Y hz)).1)
  unfold φ Minv
  exact DifferentiableOn.div (by fun_prop) (by fun_prop)
    (fun z hz => den_ne ε hε0 hε1 z (X_sub_Y hz))

lemma φ_zero (z : ℂ) (h1 : z ≠ 1) : φ 0 z = z := by
  have : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold φ Minv G
  push_cast
  have h2 : (1 : ℂ) / 2 + 2 * (1 - 0) * (1 + 3 * z) * (1 - z) / (4 * (1 - z) ^ 2 - 0 * (1 + 3 * z) ^ 2) =
      (1 + z) / (1 - z) := by
    field_simp; ring
  rw [h2]
  have h3 : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by field_simp; ring
  rw [h3]
  field_simp
  ring

lemma φ_tendsto (z : ℂ) (hz : z ∈ X) :
    Filter.Tendsto (fun k : ℕ => φ (1 / ((k : ℝ) + 4)) z) Filter.atTop (nhds z) := by
  have h1 : z ≠ 1 := by
    rintro rfl; have := hz.1; simp at this
  have hne : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hc : ContinuousAt (fun ε : ℝ => φ ε z) 0 := by
    have hG : ContinuousAt (fun ε : ℝ => G ε z) 0 := by
      unfold G
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp; exact hne
    unfold φ Minv
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    have : (1 : ℂ) / 2 + G 0 z + 1 ≠ 0 := by
      have h2 : (1 : ℂ) / 2 + G 0 z = (1 + z) / (1 - z) := by
        unfold G; push_cast; field_simp; ring
      rw [h2]
      have h3 : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by field_simp; ring
      rw [h3]; exact div_ne_zero two_ne_zero hne
    simpa using this
  have hlim : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 4)) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 3)
    refine this.congr (fun k => ?_)
    simp only [Function.comp_apply]; push_cast; ring_nf
  have := hc.tendsto.comp hlim
  rw [φ_zero z h1] at this
  exact this

lemma M_strip (z : ℂ) (hz : z ∈ X) :
    0 < ((1 + z) / (1 - z)).re ∧ ((1 + z) / (1 - z)).re < 1 := by
  obtain ⟨ha, hb⟩ := hz
  have ha' : ‖z‖ < ‖(1 : ℂ)‖ := by simpa using ha
  rw [norm_lt_iff] at ha'
  have hb' : (1 / 2 : ℂ).re ^ 2 + (1 / 2 : ℂ).im ^ 2 < (z - 1 / 2).re ^ 2 + (z - 1 / 2).im ^ 2 := by
    rw [← norm_lt_iff]; simpa using hb
  simp at ha' hb'
  have hpos : 0 < (1 - z.re) ^ 2 + z.im ^ 2 := by
    have : z.re < 1 := by nlinarith
    nlinarith
  have hre : ((1 + z) / (1 - z)).re = (1 - z.re ^ 2 - z.im ^ 2) / ((1 - z.re) ^ 2 + z.im ^ 2) := by
    rw [Complex.div_re]
    simp [Complex.normSq_apply]
    field_simp
    ring
  rw [hre]
  constructor
  · apply div_pos _ hpos; nlinarith
  · rw [div_lt_one hpos]; nlinarith

lemma X_conn : IsConnected X := by
  set S : Set ℂ := {w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < 1}
  have hS : IsConnected S := by
    refine ⟨⟨1 / 2, by simp [S]; norm_num⟩, ?_⟩
    exact ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hcont : ContinuousOn Minv S := by
    unfold Minv
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun w hw => by
      intro h; have := congrArg Complex.re h; simp at this; have := hw.1; simp at this; linarith)
  have heq : Minv '' S = X := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact Minv_mem w hw.1 hw.2
    · intro hz
      have h1 : z ≠ 1 := by rintro rfl; have := hz.1; simp at this
      have hne : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      refine ⟨(1 + z) / (1 - z), M_strip z hz, ?_⟩
      unfold Minv
      have h3 : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by field_simp; ring
      rw [h3]; field_simp; ring
  rw [← heq]; exact hS.image _ hcont

lemma X_bdd : Bornology.IsBounded X :=
  (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (fun z hz => by simpa using hz.1)

lemma circle_compl (c : Circle) : IsConnected ({c}ᶜ : Set Circle) := by
  set θ := (c : ℂ).arg
  have hc : Circle.exp θ = c := Circle.exp_arg c
  have heq : Circle.exp '' Set.Ioo θ (θ + 2 * Real.pi) = {c}ᶜ := by
    ext d
    constructor
    · rintro ⟨t, ht, rfl⟩
      intro hd
      rw [Set.mem_singleton_iff, ← hc, Circle.exp_eq_exp] at hd
      obtain ⟨m, hm⟩ := hd
      have h1 : θ < θ + m * (2 * Real.pi) := hm ▸ ht.1
      have h2 : θ + m * (2 * Real.pi) < θ + 2 * Real.pi := hm ▸ ht.2
      have hpi := Real.pi_pos
      have hm0 : (0 : ℝ) < m := by nlinarith
      have hm1 : (m : ℝ) < 1 := by nlinarith
      have : (0 : ℤ) < m := by exact_mod_cast hm0
      have : m < (1 : ℤ) := by exact_mod_cast hm1
      omega
    · intro hd
      obtain ⟨t, rfl⟩ := Circle.exp_surjective d
      have hp : (0 : ℝ) < 2 * Real.pi := by positivity
      set t' := toIcoMod hp θ t
      have hmem := toIcoMod_mem_Ico hp θ t
      have hexp : Circle.exp t' = Circle.exp t := by
        rw [Circle.exp_eq_exp]
        refine ⟨-(toIcoDiv hp θ t), ?_⟩
        simp only [t', toIcoMod]
        push_cast
        rw [zsmul_eq_mul]
        ring
      refine ⟨t', ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩, hexp⟩
      intro h
      apply hd
      rw [Set.mem_singleton_iff, ← hexp, ← h, hc]
  rw [← heq]
  exact (isConnected_Ioo (by linarith [Real.pi_pos])).image _ Circle.exp.continuous.continuousOn

lemma one_mem : (1 : ℂ) ∈ frontier X := by
  rw [X_open.frontier_eq]
  refine ⟨?_, fun h => by have := h.1; simp at this⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set T : ℝ := 2 / ε + 1
  have hT : 0 < T := by positivity
  set w : ℂ := 1 / 2 + T * I
  have hw0 : 0 < w.re := by simp [w]
  have hw1 : w.re < 1 := by simp [w]; norm_num
  refine ⟨Minv w, Minv_mem w hw0 hw1, ?_⟩
  have hwne : w + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [w] at this; linarith
  have : 1 - Minv w = 2 / (w + 1) := by unfold Minv; field_simp; ring
  rw [dist_eq_norm, this, norm_div]
  have hT' : T ≤ ‖w + 1‖ := by
    have := Complex.abs_im_le_norm (w + 1)
    simp [w] at this
    rw [abs_of_pos hT] at this
    convert this using 2; simp [w]
  rw [div_lt_iff₀ (by linarith)]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  have : ε * T = 2 + ε := by simp only [T]; field_simp
  nlinarith

lemma zero_mem : (0 : ℂ) ∈ frontier X := by
  rw [X_open.frontier_eq]
  refine ⟨?_, fun h => by have := h.2; norm_num at this⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ2 : δ ≤ ε / 2 := min_le_left _ _
  refine ⟨((-δ : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  · have : ((-δ : ℝ) : ℂ) - 1 / 2 = ((-δ - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  · rw [dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; linarith

lemma neg_one_mem : (-1 : ℂ) ∈ frontier X := by
  rw [X_open.frontier_eq]
  refine ⟨?_, fun h => by have := h.1; simp at this⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ2 : δ ≤ ε / 2 := min_le_left _ _
  refine ⟨((-1 + δ : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  · have : ((-1 + δ : ℝ) : ℂ) - 1 / 2 = ((-1 + δ - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  · have : (-1 : ℂ) - ((-1 + δ : ℝ) : ℂ) = ((-δ : ℝ) : ℂ) := by push_cast; ring
    rw [dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith

lemma cover (z : ℂ) (hz : z ∈ frontier X) (h1 : z ≠ 1) :
    z ∈ {z : ℂ | 1 / 2 < ‖z - 1 / 2‖} ∪ {z : ℂ | ‖z‖ < 1} := by
  rw [X_open.frontier_eq] at hz
  obtain ⟨ha, hb⟩ := closure_sub hz.1
  rcases lt_or_eq_of_le ha with h | h
  · exact Or.inr h
  · left
    rcases lt_or_eq_of_le hb with h' | h'
    · exact h'
    · exfalso
      have e1 : ‖z‖ ^ 2 = 1 := by rw [h]; norm_num
      have e2 : ‖z - 1 / 2‖ ^ 2 = 1 / 4 := by rw [← h']; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at e1 e2
      simp at e2
      apply h1
      have hx : z.re = 1 := by nlinarith
      have hy : z.im = 0 := by nlinarith
      apply Complex.ext <;> simp [hx, hy]

lemma not_homeo : ¬ Nonempty (Circle ≃ₜ ↥(frontier X)) := by
  rintro ⟨h⟩
  set c := h.symm ⟨1, one_mem⟩
  have hconn := (circle_compl c).image (fun x => ((h x : frontier X) : ℂ))
    (by fun_prop : Continuous (fun x => ((h x : frontier X) : ℂ))).continuousOn
  set Sd := (fun x => ((h x : frontier X) : ℂ)) '' ({c}ᶜ : Set Circle)
  have hsub : ∀ z ∈ Sd, z ∈ frontier X ∧ z ≠ 1 := by
    rintro z ⟨x, hx, rfl⟩
    refine ⟨(h x).2, ?_⟩
    intro h1
    apply hx
    rw [Set.mem_singleton_iff]
    have : h x = ⟨1, one_mem⟩ := Subtype.ext h1
    simp only [c, ← this, Homeomorph.symm_apply_apply]
  have hpt : ∀ (z : ℂ) (hz : z ∈ frontier X), z ≠ 1 → z ∈ Sd := by
    intro z hz h1
    refine ⟨h.symm ⟨z, hz⟩, ?_, by simp⟩
    intro hc
    rw [Set.mem_singleton_iff] at hc
    apply h1
    have := congrArg h hc
    simp only [c, Homeomorph.apply_symm_apply] at this
    exact congrArg Subtype.val this
  obtain ⟨z, hzS, hzU, hzV⟩ := hconn.2 {z : ℂ | 1 / 2 < ‖z - 1 / 2‖} {z : ℂ | ‖z‖ < 1}
    (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
    (fun z hz => cover z (hsub z hz).1 (hsub z hz).2)
    ⟨-1, hpt _ neg_one_mem (by norm_num), by simp; norm_num⟩
    ⟨0, hpt _ zero_mem (by norm_num), by simp⟩
  have hzF := (hsub z hzS).1
  rw [X_open.frontier_eq] at hzF
  exact hzF.2 ⟨hzV, hzU⟩

end M368377

theorem OMA.solution : type_of% @OMA.S_mo_368377.main := by
  intro h
  have := (h M368377.X M368377.X_open M368377.X_conn M368377.X_bdd).mp
    ⟨fun k => M368377.φ (1 / ((k : ℝ) + 4)), fun k => by
      have hε0 : (0 : ℝ) < 1 / ((k : ℝ) + 4) := by positivity
      have hε1 : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact ⟨(M368377.φ_cont _ hε0 hε1).mono M368377.closure_sub,
        fun z hz => M368377.φ_mem _ hε0 hε1 z (M368377.closure_sub hz),
        M368377.φ_diff _ hε0 hε1⟩, fun z hz => M368377.φ_tendsto z hz⟩
  exact M368377.not_homeo this
