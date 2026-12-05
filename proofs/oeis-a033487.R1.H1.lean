import OMAReductions.R_oeis_a033487_R1

open scoped BigOperators

namespace HHProof

open OMA.S_oeis_a033487

section AngleAndWinding

open Set Filter Topology

/-! ### Plane to Complex identification -/

def toC (p : Plane) : ℂ := ⟨p.1, p.2⟩

def fromC (z : ℂ) : Plane := (z.re, z.im)

lemma toC_fromC (z : ℂ) : toC (fromC z) = z := by
  apply Complex.ext <;> rfl

lemma fromC_toC (p : Plane) : fromC (toC p) = p := rfl

lemma toC_eq_add_mul_I (p : Plane) : toC p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [toC]

lemma continuous_toC : Continuous toC := by
  have : toC = fun p : Plane => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := funext toC_eq_add_mul_I
  rw [this]; fun_prop

lemma continuous_fromC : Continuous fromC :=
  Complex.continuous_re.prodMk Complex.continuous_im

lemma toC_injective : Function.Injective toC :=
  Function.LeftInverse.injective fromC_toC

lemma toC_zero : toC (0, 0) = 0 := by
  apply Complex.ext <;> rfl

lemma toC_eq_zero_iff (p : Plane) : toC p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h; exact toC_injective (h.trans toC_zero.symm)
  · rintro rfl; exact toC_zero

lemma toC_add (p q : Plane) : toC (p.1 + q.1, p.2 + q.2) = toC p + toC q := by
  apply Complex.ext <;> simp [toC]

lemma toC_sub (p q : Plane) : toC (p.1 - q.1, p.2 - q.2) = toC p - toC q := by
  apply Complex.ext <;> simp [toC]

/-! ### Continuous Angle Lifts -/

def IsAngleLift (f : ℝ → ℂ) (a b : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc a b) ∧
  ∀ t ∈ Icc a b, f t = (‖f t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)

lemma mem_slitPlane_of_norm_sub_one_lt_one {z : ℂ} (hz : ‖z - 1‖ < 1) :
    z ∈ Complex.slitPlane := by
  left
  have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
  have h2 : |z.re - 1| < 1 := lt_of_le_of_lt h1 hz
  linarith [(abs_lt.mp h2).1]

lemma continuousOn_arg_of_mapsTo_slitPlane {f : ℝ → ℂ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hslit : ∀ t ∈ s, f t ∈ Complex.slitPlane) :
    ContinuousOn (fun t => Complex.arg (f t)) s := by
  intro t ht
  exact (Complex.continuousAt_arg (hslit t ht)).comp_continuousWithinAt (hf t ht)

lemma exists_angleLift_step {f : ℝ → ℂ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Icc c b)) (hne : ∀ t ∈ Icc c b, f t ≠ 0)
    (hstep : ∀ t ∈ Icc c b, f t / f c ∈ Complex.slitPlane)
    {θ₀ : ℝ → ℝ} (hθ₀ : IsAngleLift f a c θ₀) :
    ∃ θ : ℝ → ℝ, IsAngleLift f a b θ := by
  let θ₁ : ℝ → ℝ := fun t => θ₀ c + Complex.arg (f t / f c)
  let θ : ℝ → ℝ := fun t => if t ≤ c then θ₀ t else θ₁ t
  have hfc : f c ≠ 0 := hne c ⟨le_rfl, hcb⟩
  have hθ₁_cont : ContinuousOn θ₁ (Icc c b) := by
    refine continuousOn_const.add (continuousOn_arg_of_mapsTo_slitPlane ?_ hstep)
    exact hf.div continuousOn_const (fun _ _ => hfc)
  have hθ₁_eq : θ₁ c = θ₀ c := by
    simp [θ₁, div_self hfc, Complex.arg_one]
  have hθ_cont : ContinuousOn θ (Icc a b) := by
    have hsub : Icc a b = Icc a c ∪ Icc c b := (Icc_union_Icc_eq_Icc hac hcb).symm
    rw [hsub]
    have h1 : ContinuousOn θ (Icc a c) :=
      hθ₀.1.congr (fun t ht => by simp [θ, ht.2])
    have h2 : ContinuousOn θ (Icc c b) :=
      hθ₁_cont.congr (fun t ht => by
        by_cases htc : t ≤ c
        · have heq : t = c := le_antisymm htc ht.1
          subst heq; simp [θ, hθ₁_eq]
        · simp [θ, htc])
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  refine ⟨θ, hθ_cont, ?_⟩
  intro t ht
  by_cases htc : t ≤ c
  · have htac : t ∈ Icc a c := ⟨ht.1, htc⟩
    simpa [θ, htc] using hθ₀.2 t htac
  · have htcb : t ∈ Icc c b := ⟨le_of_not_ge htc, ht.2⟩
    have h1 : f t / f c = (‖f t / f c‖ : ℂ) * Complex.exp ((Complex.arg (f t / f c) : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (f t / f c)).symm
    have h2 : f c = (‖f c‖ : ℂ) * Complex.exp ((θ₀ c : ℂ) * Complex.I) :=
      hθ₀.2 c ⟨hac, le_rfl⟩
    have h3 : f t = (f t / f c) * f c := (div_mul_cancel₀ (f t) hfc).symm
    have hnorm : (‖f t / f c‖ : ℂ) * (‖f c‖ : ℂ) = (‖f t‖ : ℂ) := by
      rw [norm_div, ← Complex.ofReal_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hfc)]
    simp only [θ, htc, ↓reduceIte, θ₁]
    push_cast
    rw [add_mul, Complex.exp_add]
    calc f t = (f t / f c) * f c := h3
      _ = ((‖f t / f c‖ : ℂ) * Complex.exp (↑(f t / f c).arg * Complex.I)) *
          ((‖f c‖ : ℂ) * Complex.exp (↑(θ₀ c) * Complex.I)) := by rw [← h1, ← h2]
      _ = ((‖f t / f c‖ : ℂ) * (‖f c‖ : ℂ)) *
          (Complex.exp (↑(θ₀ c) * Complex.I) * Complex.exp (↑(f t / f c).arg * Complex.I)) := by ring
      _ = (‖f t‖ : ℂ) *
          (Complex.exp (↑(θ₀ c) * Complex.I) * Complex.exp (↑(f t / f c).arg * Complex.I)) := by
            rw [hnorm]

lemma exists_angleLift {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ θ : ℝ → ℝ, IsAngleLift f a b θ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun _ => Complex.arg (f a), continuousOn_const, ?_⟩
    intro t ht
    have hta : t = a := le_antisymm ht.2 ht.1
    subst hta
    exact (Complex.norm_mul_exp_arg_mul_I (f t)).symm
  · have hne_icc : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
    have hnorm_cont : ContinuousOn (fun t => ‖f t‖) (Icc a b) := continuous_norm.comp_continuousOn hf
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_icc hnorm_cont
    set m := ‖f t₀‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hne t₀ ht₀)
    have huc : UniformContinuousOn f (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hf
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc m hm_pos
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      have : (0 : ℝ) < (N : ℝ) := lt_trans this hN
      exact_mod_cast this
    have hstep_lt : (b - a) / (N : ℝ) < δ := by
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [div_lt_iff₀ hNr, mul_comm, ← div_lt_iff₀ hδ_pos]
      exact hN
    let pt : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (N : ℝ))
    have hpt_mono : ∀ k ≤ N, pt k ≤ pt (k + 1) := by
      intro k _
      have : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
      dsimp [pt]; push_cast; nlinarith
    have hpt_mem : ∀ k ≤ N, pt k ∈ Icc a b := by
      intro k hk
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      have h1 : 0 ≤ (k : ℝ) * ((b - a) / (N : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg k) (div_nonneg (sub_nonneg.mpr hab) hNr.le)
      have h2 : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
        calc (k : ℝ) * ((b - a) / (N : ℝ))
            ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hk' (div_nonneg (sub_nonneg.mpr hab) hNr.le)
          _ = b - a := mul_div_cancel₀ _ hNr.ne'
      exact ⟨by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
    have hpt_end : pt N = b := by
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      dsimp [pt]; rw [mul_div_cancel₀ _ hNr]; ring
    have hind : ∀ k ≤ N, ∃ θ : ℝ → ℝ, IsAngleLift f a (pt k) θ := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : pt 0 = a := by simp [pt]
        rw [h0]
        refine ⟨fun _ => Complex.arg (f a), continuousOn_const, ?_⟩
        intro t ht
        have hta : t = a := le_antisymm ht.2 ht.1
        subst hta
        exact (Complex.norm_mul_exp_arg_mul_I (f t)).symm
      | succ k ih =>
        intro hk
        obtain ⟨θ₀, hθ₀⟩ := ih (Nat.le_of_succ_le hk)
        have hk_le : k ≤ N := Nat.le_of_succ_le hk
        have ha_ptk : a ≤ pt k := (hpt_mem k hk_le).1
        have hptk_le : pt k ≤ pt (k + 1) := hpt_mono k hk_le
        have hsub : Icc (pt k) (pt (k + 1)) ⊆ Icc a b :=
          Icc_subset_Icc ha_ptk (hpt_mem (k + 1) hk).2
        refine exists_angleLift_step ha_ptk hptk_le (hf.mono hsub) (fun t ht => hne t (hsub ht))
          ?_ hθ₀
        intro t ht
        apply mem_slitPlane_of_norm_sub_one_lt_one
        have hfc_ne : f (pt k) ≠ 0 := hne (pt k) (hpt_mem k hk_le)
        have hdist : dist t (pt k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hdiff : pt (k + 1) - pt k = (b - a) / (N : ℝ) := by
            dsimp [pt]; push_cast; ring
          linarith [ht.2]
        have hfdist : ‖f t - f (pt k)‖ < m := by
          simpa [dist_eq_norm] using hδ t (hsub ht) (pt k) (hpt_mem k hk_le) hdist
        have hm_le : m ≤ ‖f (pt k)‖ := hmin (hpt_mem k hk_le)
        have hpos : 0 < ‖f (pt k)‖ := lt_of_lt_of_le hm_pos hm_le
        calc ‖f t / f (pt k) - 1‖
            = ‖(f t - f (pt k)) / f (pt k)‖ := by rw [sub_div, div_self hfc_ne]
          _ = ‖f t - f (pt k)‖ / ‖f (pt k)‖ := norm_div _ _
          _ < m / ‖f (pt k)‖ := div_lt_div_of_pos_right hfdist hpos
          _ ≤ 1 := (div_le_one hpos).mpr hm_le
    simpa [hpt_end] using hind N le_rfl

lemma angleLift_sub_const {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hne : ∀ t ∈ Icc a b, f t ≠ 0) {θ₁ θ₂ : ℝ → ℝ}
    (h1 : IsAngleLift f a b θ₁) (h2 : IsAngleLift f a b θ₂) :
    ∀ t ∈ Icc a b, θ₁ t - θ₂ t = θ₁ a - θ₂ a := by
  let g : ℝ → ℝ := fun t => (θ₁ t - θ₂ t) / (2 * Real.pi)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (h1.1.sub h2.1).div_const (2 * Real.pi)
  have hg_int : ∀ t ∈ Icc a b, ∃ k : ℤ, g t = (k : ℝ) := by
    intro t ht
    have he1 := h1.2 t ht
    have he2 := h2.2 t ht
    have hnorm_ne : (‖f t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t ht))
    have hexp : Complex.exp ((θ₁ t : ℂ) * Complex.I) = Complex.exp ((θ₂ t : ℂ) * Complex.I) :=
      mul_left_cancel₀ hnorm_ne (he1.symm.trans he2)
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    refine ⟨k, ?_⟩
    have him := congr_arg Complex.im hk
    simp [Complex.add_im, Complex.mul_im] at him
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    dsimp [g]
    rw [div_eq_iff hpi]
    linarith
  have hg_eq : ∀ t ∈ Icc a b, g t = g a := by
    intro t ht
    by_contra hne_g
    obtain ⟨k₁, hk₁⟩ := hg_int a (left_mem_Icc.mpr hab)
    obtain ⟨k₂, hk₂⟩ := hg_int t ht
    have hk_ne : k₁ ≠ k₂ := by intro heq; apply hne_g; rw [hk₁, hk₂, heq]
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hmid_mem : (k₁ : ℝ) + 1 / 2 ∈ Icc (g a) (g t) := by
        rw [hk₁, hk₂]
        have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        constructor <;> linarith
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc ht.1 (hg_cont.mono hsub) hmid_mem
      obtain ⟨m, hm⟩ := hg_int c (hsub hc)
      have hbad : (m : ℝ) = (k₁ : ℝ) + 1 / 2 := hm.symm.trans hgc
      have h2m : (2 * m : ℤ) = 2 * k₁ + 1 := by
        have : ((2 * m : ℤ) : ℝ) = ((2 * k₁ + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · have hmid_mem : (k₂ : ℝ) + 1 / 2 ∈ Icc (g t) (g a) := by
        rw [hk₁, hk₂]
        have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        constructor <;> linarith
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' ht.1 (hg_cont.mono hsub) hmid_mem
      obtain ⟨m, hm⟩ := hg_int c (hsub hc)
      have hbad : (m : ℝ) = (k₂ : ℝ) + 1 / 2 := hm.symm.trans hgc
      have h2m : (2 * m : ℤ) = 2 * k₂ + 1 := by
        have : ((2 * m : ℤ) : ℝ) = ((2 * k₂ + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
  intro t ht
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have h := hg_eq t ht
  dsimp [g] at h
  exact (div_left_inj' hpi).mp h

noncomputable def angleChange (f : ℝ → ℂ) (a b : ℝ) : ℝ :=
  open Classical in
  if h : a ≤ b ∧ ContinuousOn f (Icc a b) ∧ ∀ t ∈ Icc a b, f t ≠ 0 then
    let θ := Classical.choose (exists_angleLift h.1 h.2.1 h.2.2)
    (θ b - θ a) / (2 * Real.pi)
  else 0

lemma angleChange_eq_of_lift {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0)
    {θ : ℝ → ℝ} (hθ : IsAngleLift f a b θ) :
    angleChange f a b = (θ b - θ a) / (2 * Real.pi) := by
  classical
  have h : a ≤ b ∧ ContinuousOn f (Icc a b) ∧ ∀ t ∈ Icc a b, f t ≠ 0 := ⟨hab, hf, hne⟩
  unfold angleChange
  rw [dif_pos h]
  dsimp only
  have hspec := Classical.choose_spec (exists_angleLift h.1 h.2.1 h.2.2)
  have hdiff := angleLift_sub_const hab hne hspec hθ b (right_mem_Icc.mpr hab)
  congr 1
  linarith

lemma angleChange_self (f : ℝ → ℂ) (a : ℝ) : angleChange f a a = 0 := by
  classical
  unfold angleChange
  split_ifs <;> simp

lemma angleChange_congr {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ t ∈ Icc a b, f t = g t) :
    angleChange f a b = angleChange g a b := by
  by_cases hf : ContinuousOn f (Icc a b) ∧ ∀ t ∈ Icc a b, f t ≠ 0
  · have hg1 : ContinuousOn g (Icc a b) := hf.1.congr (fun t ht => (hfg t ht).symm)
    have hg2 : ∀ t ∈ Icc a b, g t ≠ 0 := fun t ht => by rw [← hfg t ht]; exact hf.2 t ht
    obtain ⟨θ, hθ⟩ := exists_angleLift hab hf.1 hf.2
    have hθg : IsAngleLift g a b θ :=
      ⟨hθ.1, fun t ht => by rw [← hfg t ht]; exact hθ.2 t ht⟩
    rw [angleChange_eq_of_lift hab hf.1 hf.2 hθ, angleChange_eq_of_lift hab hg1 hg2 hθg]
  · have hg : ¬ (ContinuousOn g (Icc a b) ∧ ∀ t ∈ Icc a b, g t ≠ 0) := by
      rintro ⟨hg1, hg2⟩
      exact hf ⟨hg1.congr hfg, fun t ht => by rw [hfg t ht]; exact hg2 t ht⟩
    have hf' : ¬ (a ≤ b ∧ ContinuousOn f (Icc a b) ∧ ∀ t ∈ Icc a b, f t ≠ 0) :=
      fun h => hf h.2
    have hg' : ¬ (a ≤ b ∧ ContinuousOn g (Icc a b) ∧ ∀ t ∈ Icc a b, g t ≠ 0) :=
      fun h => hg h.2
    classical
    unfold angleChange
    rw [dif_neg hf', dif_neg hg']

lemma angleChange_add {f : ℝ → ℂ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    angleChange f a c + angleChange f c b = angleChange f a b := by
  have hab : a ≤ b := le_trans hac hcb
  obtain ⟨θ, hθ⟩ := exists_angleLift hab hf hne
  have h1 : IsAngleLift f a c θ :=
    ⟨hθ.1.mono (Icc_subset_Icc_right hcb), fun t ht => hθ.2 t (Icc_subset_Icc_right hcb ht)⟩
  have h2 : IsAngleLift f c b θ :=
    ⟨hθ.1.mono (Icc_subset_Icc_left hac), fun t ht => hθ.2 t (Icc_subset_Icc_left hac ht)⟩
  rw [angleChange_eq_of_lift hac (hf.mono (Icc_subset_Icc_right hcb))
        (fun t ht => hne t (Icc_subset_Icc_right hcb ht)) h1,
      angleChange_eq_of_lift hcb (hf.mono (Icc_subset_Icc_left hac))
        (fun t ht => hne t (Icc_subset_Icc_left hac ht)) h2,
      angleChange_eq_of_lift hab hf hne hθ]
  ring

lemma angleChange_comp {f : ℝ → ℂ} {g : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0)
    (hg : ContinuousOn g (Icc c d)) (hmaps : MapsTo g (Icc c d) (Icc a b)) :
    ∀ θ, IsAngleLift f a b θ →
      angleChange (f ∘ g) c d = (θ (g d) - θ (g c)) / (2 * Real.pi) := by
  intro θ hθ
  have hfg : ContinuousOn (f ∘ g) (Icc c d) := hf.comp hg hmaps
  have hfg_ne : ∀ t ∈ Icc c d, (f ∘ g) t ≠ 0 := fun t ht => hne (g t) (hmaps ht)
  have hlift : IsAngleLift (f ∘ g) c d (θ ∘ g) :=
    ⟨hθ.1.comp hg hmaps, fun t ht => hθ.2 (g t) (hmaps ht)⟩
  exact angleChange_eq_of_lift hcd hfg hfg_ne hlift

lemma angleChange_comp_endpoints {f : ℝ → ℂ} {g : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0)
    (hg : ContinuousOn g (Icc c d)) (hmaps : MapsTo g (Icc c d) (Icc a b))
    (hgc : g c = a) (hgd : g d = b) :
    angleChange (f ∘ g) c d = angleChange f a b := by
  obtain ⟨θ, hθ⟩ := exists_angleLift hab hf hne
  rw [angleChange_comp hab hcd hf hne hg hmaps θ hθ, hgc, hgd,
      angleChange_eq_of_lift hab hf hne hθ]

lemma angleChange_comp_anti {f : ℝ → ℂ} {g : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0)
    (hg : ContinuousOn g (Icc c d)) (hmaps : MapsTo g (Icc c d) (Icc a b))
    (hgc : g c = b) (hgd : g d = a) :
    angleChange (f ∘ g) c d = - angleChange f a b := by
  obtain ⟨θ, hθ⟩ := exists_angleLift hab hf hne
  rw [angleChange_comp hab hcd hf hne hg hmaps θ hθ, hgc, hgd,
      angleChange_eq_of_lift hab hf hne hθ]
  ring

lemma angleChange_rev {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    angleChange (fun t => f (a + b - t)) a b = - angleChange f a b := by
  exact angleChange_comp_anti hab hab hf hne
    (continuous_const.sub continuous_id).continuousOn
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by ring) (by ring)

lemma angleChange_mul {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hfne : ∀ t ∈ Icc a b, f t ≠ 0)
    (hg : ContinuousOn g (Icc a b)) (hgne : ∀ t ∈ Icc a b, g t ≠ 0) :
    angleChange (fun t => f t * g t) a b = angleChange f a b + angleChange g a b := by
  obtain ⟨θ₁, hθ₁⟩ := exists_angleLift hab hf hfne
  obtain ⟨θ₂, hθ₂⟩ := exists_angleLift hab hg hgne
  have hlift : IsAngleLift (fun t => f t * g t) a b (fun t => θ₁ t + θ₂ t) := by
    refine ⟨hθ₁.1.add hθ₂.1, fun t ht => ?_⟩
    rw [norm_mul, Complex.ofReal_mul]
    push_cast
    rw [add_mul, Complex.exp_add]
    calc f t * g t
        = ((‖f t‖ : ℂ) * Complex.exp ((θ₁ t : ℂ) * Complex.I)) *
          ((‖g t‖ : ℂ) * Complex.exp ((θ₂ t : ℂ) * Complex.I)) := by
            rw [← hθ₁.2 t ht, ← hθ₂.2 t ht]
      _ = (‖f t‖ : ℂ) * (‖g t‖ : ℂ) *
          (Complex.exp ((θ₁ t : ℂ) * Complex.I) * Complex.exp ((θ₂ t : ℂ) * Complex.I)) := by ring
  have hfg_cont : ContinuousOn (fun t => f t * g t) (Icc a b) := hf.mul hg
  rw [angleChange_eq_of_lift hab hfg_cont (fun t ht => mul_ne_zero (hfne t ht) (hgne t ht)) hlift,
      angleChange_eq_of_lift hab hf hfne hθ₁, angleChange_eq_of_lift hab hg hgne hθ₂]
  ring

lemma angleChange_const {c : ℂ} (hc : c ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    angleChange (fun _ => c) a b = 0 := by
  have hlift : IsAngleLift (fun _ => c) a b (fun _ => Complex.arg c) :=
    ⟨continuousOn_const, fun _ _ => (Complex.norm_mul_exp_arg_mul_I c).symm⟩
  rw [angleChange_eq_of_lift hab continuousOn_const (fun _ _ => hc) hlift]
  simp

lemma angleChange_neg {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    angleChange (fun t => - f t) a b = angleChange f a b := by
  have h : (fun t => - f t) = (fun t => (-1 : ℂ) * f t) := by ext t; ring
  rw [h, angleChange_mul hab continuousOn_const (fun _ _ => by norm_num) hf hne,
      angleChange_const (by norm_num) hab, zero_add]

lemma angleChange_div {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hfne : ∀ t ∈ Icc a b, f t ≠ 0)
    (hg : ContinuousOn g (Icc a b)) (hgne : ∀ t ∈ Icc a b, g t ≠ 0) :
    angleChange (fun t => f t / g t) a b = angleChange f a b - angleChange g a b := by
  have hmul : angleChange (fun t => (f t / g t) * g t) a b =
      angleChange (fun t => f t / g t) a b + angleChange g a b :=
    angleChange_mul hab (hf.div hg hgne) (fun t ht => div_ne_zero (hfne t ht) (hgne t ht)) hg hgne
  have hcongr : angleChange (fun t => (f t / g t) * g t) a b = angleChange f a b :=
    angleChange_congr hab (fun t ht => div_mul_cancel₀ (f t) (hgne t ht))
  linarith

lemma angleChange_slitPlane {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hslit : ∀ t ∈ Icc a b, f t ∈ Complex.slitPlane) :
    angleChange f a b = (Complex.arg (f b) - Complex.arg (f a)) / (2 * Real.pi) := by
  have hne : ∀ t ∈ Icc a b, f t ≠ 0 := fun t ht => Complex.slitPlane_ne_zero (hslit t ht)
  have hlift : IsAngleLift f a b (fun t => Complex.arg (f t)) :=
    ⟨continuousOn_arg_of_mapsTo_slitPlane hf hslit,
     fun t _ => (Complex.norm_mul_exp_arg_mul_I (f t)).symm⟩
  exact angleChange_eq_of_lift hab hf hne hlift

lemma angleChange_closed_isInt {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) (hclosed : f a = f b) :
    ∃ k : ℤ, angleChange f a b = (k : ℝ) := by
  obtain ⟨θ, hθ⟩ := exists_angleLift hab hf hne
  have ha := hθ.2 a (left_mem_Icc.mpr hab)
  have hb := hθ.2 b (right_mem_Icc.mpr hab)
  rw [hclosed] at ha
  have hnorm_ne : (‖f b‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne b (right_mem_Icc.mpr hab)))
  have hexp : Complex.exp ((θ b : ℂ) * Complex.I) = Complex.exp ((θ a : ℂ) * Complex.I) :=
    mul_left_cancel₀ hnorm_ne (hb.symm.trans ha)
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  refine ⟨k, ?_⟩
  have him := congr_arg Complex.im hk
  simp [Complex.add_im, Complex.mul_im] at him
  rw [angleChange_eq_of_lift hab hf hne hθ]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [div_eq_iff hpi]
  linarith

lemma angleChange_exp_linear {r α β : ℝ} (hr : 0 < r) {a b : ℝ} (hab : a ≤ b) :
    angleChange (fun t => (r : ℂ) * Complex.exp (((α + β * t : ℝ) : ℂ) * Complex.I)) a b =
      β * (b - a) / (2 * Real.pi) := by
  have hf : ContinuousOn (fun t => (r : ℂ) * Complex.exp (((α + β * t : ℝ) : ℂ) * Complex.I)) (Icc a b) := by
    fun_prop
  have hne : ∀ t ∈ Icc a b, (r : ℂ) * Complex.exp (((α + β * t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro t _
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hlift : IsAngleLift (fun t => (r : ℂ) * Complex.exp (((α + β * t : ℝ) : ℂ) * Complex.I))
      a b (fun t => α + β * t) := by
    refine ⟨by fun_prop, fun t _ => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [angleChange_eq_of_lift hab hf hne hlift]
  ring

lemma angleChange_homotopy_closed {H : ℝ × ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, H p ≠ 0)
    (hclosed : ∀ τ ∈ Icc (0 : ℝ) 1, H (τ, a) = H (τ, b)) :
    angleChange (fun t => H (0, t)) a b = angleChange (fun t => H (1, t)) a b := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc a b
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0, a), left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr hab⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hS_comp.exists_isMinOn hS_ne (continuous_norm.comp_continuousOn hH)
  set m := ‖H p₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne p₀ hp₀)
  have huc : UniformContinuousOn H S := hS_comp.uniformContinuousOn_of_continuous hH
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc m hm_pos
  let W : ℝ → ℝ := fun τ => angleChange (fun t => H (τ, t)) a b
  have hloc : ∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ τ₂ ∈ Icc (0 : ℝ) 1, |τ₁ - τ₂| < δ → W τ₁ = W τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hdist
    have hf1 : ContinuousOn (fun t => H (τ₁, t)) (Icc a b) :=
      hH.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hτ₁, ht⟩)
    have hf2 : ContinuousOn (fun t => H (τ₂, t)) (Icc a b) :=
      hH.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hτ₂, ht⟩)
    have hne1 : ∀ t ∈ Icc a b, H (τ₁, t) ≠ 0 := fun t ht => hne (τ₁, t) ⟨hτ₁, ht⟩
    have hne2 : ∀ t ∈ Icc a b, H (τ₂, t) ≠ 0 := fun t ht => hne (τ₂, t) ⟨hτ₂, ht⟩
    have hslit : ∀ t ∈ Icc a b, H (τ₁, t) / H (τ₂, t) ∈ Complex.slitPlane := by
      intro t ht
      apply mem_slitPlane_of_norm_sub_one_lt_one
      have hpd : dist (τ₁, t) (τ₂, t) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
        exact hdist
      have hHd : ‖H (τ₁, t) - H (τ₂, t)‖ < m := by
        simpa [dist_eq_norm] using hδ (τ₁, t) ⟨hτ₁, ht⟩ (τ₂, t) ⟨hτ₂, ht⟩ hpd
      have hm_le : m ≤ ‖H (τ₂, t)‖ := hmin ⟨hτ₂, ht⟩
      have hpos : 0 < ‖H (τ₂, t)‖ := lt_of_lt_of_le hm_pos hm_le
      calc ‖H (τ₁, t) / H (τ₂, t) - 1‖
          = ‖(H (τ₁, t) - H (τ₂, t)) / H (τ₂, t)‖ := by rw [sub_div, div_self (hne2 t ht)]
        _ = ‖H (τ₁, t) - H (τ₂, t)‖ / ‖H (τ₂, t)‖ := norm_div _ _
        _ < m / ‖H (τ₂, t)‖ := div_lt_div_of_pos_right hHd hpos
        _ ≤ 1 := (div_le_one hpos).mpr hm_le
    have hdiv := angleChange_div hab hf1 hne1 hf2 hne2
    have hdiv_cont : ContinuousOn (fun t => H (τ₁, t) / H (τ₂, t)) (Icc a b) := hf1.div hf2 hne2
    have hval := angleChange_slitPlane hab hdiv_cont hslit
    rw [hclosed τ₁ hτ₁, hclosed τ₂ hτ₂, sub_self, zero_div] at hval
    dsimp [W]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < 1 / δ := div_pos one_pos hδ_pos
    exact_mod_cast lt_trans this hN
  have hstep : 1 / (N : ℝ) < δ := by
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hNr, mul_comm, ← div_lt_iff₀ hδ_pos]
    exact hN
  have hind : ∀ k ≤ N, W ((k : ℝ) / (N : ℝ)) = W 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hm1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hNr.le, (div_le_one hNr).mpr (Nat.cast_le.mpr hk)⟩
      have hm2 : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hNr.le, (div_le_one hNr).mpr (Nat.cast_le.mpr hk_le)⟩
      have hd : |((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)| < δ := by
        have : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; ring
        rw [this, abs_of_pos (div_pos one_pos hNr)]
        exact hstep
      exact (hloc _ hm1 _ hm2 hd).trans (ih hk_le)
  have h1 := hind N le_rfl
  rw [div_self (Nat.cast_ne_zero.mpr hN_pos.ne')] at h1
  exact h1.symm


/-! ### Rectangle Winding Number -/

noncomputable def rectWind (Φ : ℝ × ℝ → ℂ) (a b c d : ℝ) : ℝ :=
  angleChange (fun s => Φ (s, c)) a b +
  angleChange (fun t => Φ (b, t)) c d -
  angleChange (fun s => Φ (s, d)) a b -
  angleChange (fun t => Φ (a, t)) c d

def rectBoundarySet (a b c d : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Icc a b ×ˢ Icc c d ∧ (p.1 = a ∨ p.1 = b ∨ p.2 = c ∨ p.2 = d)}

noncomputable def rectBoundary (a b c d : ℝ) (u : ℝ) : ℝ × ℝ :=
  if u ≤ 1 then (a + u * (b - a), c)
  else if u ≤ 2 then (b, c + (u - 1) * (d - c))
  else if u ≤ 3 then (b - (u - 2) * (b - a), d)
  else (a, d - (u - 3) * (d - c))

lemma continuousOn_rectBoundary (a b c d : ℝ) :
    ContinuousOn (rectBoundary a b c d) (Icc (0 : ℝ) 4) := by
  have h01 : ContinuousOn (rectBoundary a b c d) (Icc (0 : ℝ) 1) := by
    have : ContinuousOn (fun u : ℝ => (a + u * (b - a), c)) (Icc 0 1) := by fun_prop
    exact this.congr (fun u hu => by simp [rectBoundary, hu.2])
  have h12 : ContinuousOn (rectBoundary a b c d) (Icc (1 : ℝ) 2) := by
    have : ContinuousOn (fun u : ℝ => (b, c + (u - 1) * (d - c))) (Icc 1 2) := by fun_prop
    exact this.congr (fun u hu => by
      by_cases h1 : u ≤ 1
      · have heq : u = 1 := le_antisymm h1 hu.1
        subst heq; simp [rectBoundary]
      · simp [rectBoundary, h1, hu.2])
  have h23 : ContinuousOn (rectBoundary a b c d) (Icc (2 : ℝ) 3) := by
    have : ContinuousOn (fun u : ℝ => (b - (u - 2) * (b - a), d)) (Icc 2 3) := by fun_prop
    exact this.congr (fun u hu => by
      have h1 : ¬ u ≤ 1 := by linarith [hu.1]
      by_cases h2 : u ≤ 2
      · have heq : u = 2 := le_antisymm h2 hu.1
        subst heq; simp [rectBoundary]; norm_num
      · simp [rectBoundary, h1, h2, hu.2])
  have h34 : ContinuousOn (rectBoundary a b c d) (Icc (3 : ℝ) 4) := by
    have : ContinuousOn (fun u : ℝ => (a, d - (u - 3) * (d - c))) (Icc 3 4) := by fun_prop
    exact this.congr (fun u hu => by
      have h1 : ¬ u ≤ 1 := by linarith [hu.1]
      have h2 : ¬ u ≤ 2 := by linarith [hu.1]
      by_cases h3 : u ≤ 3
      · have heq : u = 3 := le_antisymm h3 hu.1
        subst heq; simp [rectBoundary]; norm_num
      · simp [rectBoundary, h1, h2, h3])
  have h02 : ContinuousOn (rectBoundary a b c d) (Icc (0 : ℝ) 2) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
    exact h01.union_of_isClosed h12 isClosed_Icc isClosed_Icc
  have h03 : ContinuousOn (rectBoundary a b c d) (Icc (0 : ℝ) 3) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)]
    exact h02.union_of_isClosed h23 isClosed_Icc isClosed_Icc
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)]
  exact h03.union_of_isClosed h34 isClosed_Icc isClosed_Icc

lemma rectBoundary_mapsTo {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    MapsTo (rectBoundary a b c d) (Icc (0 : ℝ) 4) (rectBoundarySet a b c d) := by
  intro u hu
  unfold rectBoundary rectBoundarySet
  split_ifs with h1 h2 h3
  · refine ⟨⟨⟨by nlinarith [hu.1], by nlinarith⟩, ⟨le_rfl, hcd⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  · refine ⟨⟨⟨hab, le_rfl⟩, ⟨by nlinarith, by nlinarith⟩⟩, Or.inr (Or.inl rfl)⟩
  · refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨hcd, le_rfl⟩⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  · refine ⟨⟨⟨le_rfl, hab⟩, ⟨by nlinarith [hu.2], by nlinarith⟩⟩, Or.inl rfl⟩

lemma rectBoundary_zero (a b c d : ℝ) : rectBoundary a b c d 0 = (a, c) := by
  simp [rectBoundary]

lemma rectBoundary_four (a b c d : ℝ) : rectBoundary a b c d 4 = (a, c) := by
  simp [rectBoundary]
  norm_num

lemma rectWind_eq_angleChange_boundary {Φ : ℝ × ℝ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hΦ : ContinuousOn Φ (rectBoundarySet a b c d))
    (hne : ∀ p ∈ rectBoundarySet a b c d, Φ p ≠ 0) :
    rectWind Φ a b c d = angleChange (Φ ∘ rectBoundary a b c d) 0 4 := by
  have hcomp_cont : ContinuousOn (Φ ∘ rectBoundary a b c d) (Icc 0 4) :=
    hΦ.comp (continuousOn_rectBoundary a b c d) (rectBoundary_mapsTo hab hcd)
  have hcomp_ne : ∀ u ∈ Icc (0 : ℝ) 4, (Φ ∘ rectBoundary a b c d) u ≠ 0 :=
    fun u hu => hne _ (rectBoundary_mapsTo hab hcd hu)
  have hs1 := angleChange_add (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 4) hcomp_cont hcomp_ne
  have hs2 := angleChange_add (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)
    (hcomp_cont.mono (Icc_subset_Icc_left (by norm_num)))
    (fun u hu => hcomp_ne u (Icc_subset_Icc_left (by norm_num) hu))
  have hs3 := angleChange_add (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)
    (hcomp_cont.mono (Icc_subset_Icc_left (by norm_num)))
    (fun u hu => hcomp_ne u (Icc_subset_Icc_left (by norm_num) hu))
  have hb_cont : ContinuousOn (fun s => Φ (s, c)) (Icc a b) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨⟨hs, left_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
  have hb_ne : ∀ s ∈ Icc a b, Φ (s, c) ≠ 0 :=
    fun s hs => hne (s, c) ⟨⟨hs, left_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  have hr_cont : ContinuousOn (fun t => Φ (b, t)) (Icc c d) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨right_mem_Icc.mpr hab, ht⟩, Or.inr (Or.inl rfl)⟩)
  have hr_ne : ∀ t ∈ Icc c d, Φ (b, t) ≠ 0 :=
    fun t ht => hne (b, t) ⟨⟨right_mem_Icc.mpr hab, ht⟩, Or.inr (Or.inl rfl)⟩
  have ht_cont : ContinuousOn (fun s => Φ (s, d)) (Icc a b) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨⟨hs, right_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inr rfl))⟩)
  have ht_ne : ∀ s ∈ Icc a b, Φ (s, d) ≠ 0 :=
    fun s hs => hne (s, d) ⟨⟨hs, right_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  have hl_cont : ContinuousOn (fun t => Φ (a, t)) (Icc c d) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨left_mem_Icc.mpr hab, ht⟩, Or.inl rfl⟩)
  have hl_ne : ∀ t ∈ Icc c d, Φ (a, t) ≠ 0 :=
    fun t ht => hne (a, t) ⟨⟨left_mem_Icc.mpr hab, ht⟩, Or.inl rfl⟩
  have he1 : angleChange (Φ ∘ rectBoundary a b c d) 0 1 = angleChange (fun s => Φ (s, c)) a b := by
    rw [← angleChange_comp_endpoints hab (by norm_num : (0 : ℝ) ≤ 1) hb_cont hb_ne
      (by fun_prop : ContinuousOn (fun u : ℝ => a + u * (b - a)) (Icc 0 1))
      (fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)
      (by ring) (by ring)]
    exact angleChange_congr (by norm_num) (fun u hu => by simp [rectBoundary, hu.2])
  have he2 : angleChange (Φ ∘ rectBoundary a b c d) 1 2 = angleChange (fun t => Φ (b, t)) c d := by
    rw [← angleChange_comp_endpoints hcd (by norm_num : (1 : ℝ) ≤ 2) hr_cont hr_ne
      (by fun_prop : ContinuousOn (fun u : ℝ => c + (u - 1) * (d - c)) (Icc 1 2))
      (fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)
      (by ring) (by ring)]
    exact angleChange_congr (by norm_num) (fun u hu => by
      by_cases h1 : u ≤ 1
      · have heq : u = 1 := le_antisymm h1 hu.1
        subst heq; simp [rectBoundary]
      · simp [rectBoundary, h1, hu.2])
  have he3 : angleChange (Φ ∘ rectBoundary a b c d) 2 3 = - angleChange (fun s => Φ (s, d)) a b := by
    rw [← angleChange_comp_anti hab (by norm_num : (2 : ℝ) ≤ 3) ht_cont ht_ne
      (by fun_prop : ContinuousOn (fun u : ℝ => b - (u - 2) * (b - a)) (Icc 2 3))
      (fun u hu => ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩)
      (by ring) (by ring)]
    exact angleChange_congr (by norm_num) (fun u hu => by
      have h1 : ¬ u ≤ 1 := by linarith [hu.1]
      by_cases h2 : u ≤ 2
      · have heq : u = 2 := le_antisymm h2 hu.1
        subst heq; simp [rectBoundary]; norm_num
      · simp [rectBoundary, h1, h2, hu.2])
  have he4 : angleChange (Φ ∘ rectBoundary a b c d) 3 4 = - angleChange (fun t => Φ (a, t)) c d := by
    rw [← angleChange_comp_anti hcd (by norm_num : (3 : ℝ) ≤ 4) hl_cont hl_ne
      (by fun_prop : ContinuousOn (fun u : ℝ => d - (u - 3) * (d - c)) (Icc 3 4))
      (fun u hu => ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩)
      (by ring) (by ring)]
    exact angleChange_congr (by norm_num) (fun u hu => by
      have h1 : ¬ u ≤ 1 := by linarith [hu.1]
      have h2 : ¬ u ≤ 2 := by linarith [hu.1]
      by_cases h3 : u ≤ 3
      · have heq : u = 3 := le_antisymm h3 hu.1
        subst heq; simp [rectBoundary]; norm_num
      · simp [rectBoundary, h1, h2, h3])
  unfold rectWind
  linarith

lemma rectWind_homotopy {H : ℝ × (ℝ × ℝ) → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ rectBoundarySet a b c d))
    (hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ rectBoundarySet a b c d, H p ≠ 0) :
    rectWind (fun z => H (0, z)) a b c d = rectWind (fun z => H (1, z)) a b c d := by
  have h0 : ContinuousOn (fun z => H (0, z)) (rectBoundarySet a b c d) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨left_mem_Icc.mpr zero_le_one, hz⟩)
  have h1 : ContinuousOn (fun z => H (1, z)) (rectBoundarySet a b c d) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨right_mem_Icc.mpr zero_le_one, hz⟩)
  rw [rectWind_eq_angleChange_boundary hab hcd h0 (fun z hz => hne (0, z) ⟨left_mem_Icc.mpr zero_le_one, hz⟩),
      rectWind_eq_angleChange_boundary hab hcd h1 (fun z hz => hne (1, z) ⟨right_mem_Icc.mpr zero_le_one, hz⟩)]
  let G : ℝ × ℝ → ℂ := fun p => H (p.1, rectBoundary a b c d p.2)
  have hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 4) :=
    hH.comp (continuousOn_fst.prodMk ((continuousOn_rectBoundary a b c d).comp continuousOn_snd
      (fun _ hp => hp.2))) (fun p hp => ⟨hp.1, rectBoundary_mapsTo hab hcd hp.2⟩)
  have hGne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 4, G p ≠ 0 :=
    fun p hp => hne _ ⟨hp.1, rectBoundary_mapsTo hab hcd hp.2⟩
  have hGcl : ∀ τ ∈ Icc (0 : ℝ) 1, G (τ, 0) = G (τ, 4) := by
    intro τ _; dsimp [G]; rw [rectBoundary_zero, rectBoundary_four]
  exact angleChange_homotopy_closed (by norm_num) hG hGne hGcl

lemma rectWind_eq_zero_of_ne_zero {Φ : ℝ × ℝ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hΦ : ContinuousOn Φ (Icc a b ×ˢ Icc c d))
    (hne : ∀ p ∈ Icc a b ×ˢ Icc c d, Φ p ≠ 0) :
    rectWind Φ a b c d = 0 := by
  let H : ℝ × (ℝ × ℝ) → ℂ :=
    fun q => Φ ((1 - q.1) * q.2.1 + q.1 * a, (1 - q.1) * q.2.2 + q.1 * c)
  have hmaps : MapsTo (fun q : ℝ × (ℝ × ℝ) => ((1 - q.1) * q.2.1 + q.1 * a, (1 - q.1) * q.2.2 + q.1 * c))
      (Icc (0 : ℝ) 1 ×ˢ rectBoundarySet a b c d) (Icc a b ×ˢ Icc c d) := by
    rintro ⟨τ, x, y⟩ ⟨⟨hτ0, hτ1⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, _⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ rectBoundarySet a b c d) :=
    hΦ.comp (by fun_prop) hmaps
  have hHne : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ rectBoundarySet a b c d, H q ≠ 0 :=
    fun q hq => hne _ (hmaps hq)
  have hhom := rectWind_homotopy hab hcd hH hHne
  have h0 : rectWind (fun z => H (0, z)) a b c d = rectWind Φ a b c d := by
    dsimp [H]; simp
  have h1 : rectWind (fun z => H (1, z)) a b c d = 0 := by
    have hconst : (fun z => H (1, z)) = (fun _ => Φ (a, c)) := by
      ext ⟨x, y⟩; dsimp [H]; ring_nf
    rw [hconst]
    have hfac : Φ (a, c) ≠ 0 := hne (a, c) ⟨left_mem_Icc.mpr hab, left_mem_Icc.mpr hcd⟩
    unfold rectWind
    rw [angleChange_const hfac hab, angleChange_const hfac hcd]
    ring
  linarith

lemma rectWind_split_x {Φ : ℝ × ℝ → ℂ} {a m b c d : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d)
    (hΦ : ContinuousOn Φ (Icc a b ×ˢ Icc c d))
    (hbot : ∀ s ∈ Icc a b, Φ (s, c) ≠ 0)
    (htop : ∀ s ∈ Icc a b, Φ (s, d) ≠ 0)
    (hmid : ∀ t ∈ Icc c d, Φ (m, t) ≠ 0) :
    rectWind Φ a m c d + rectWind Φ m b c d = rectWind Φ a b c d := by
  have hb_cont : ContinuousOn (fun s => Φ (s, c)) (Icc a b) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, left_mem_Icc.mpr hcd⟩)
  have ht_cont : ContinuousOn (fun s => Φ (s, d)) (Icc a b) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, right_mem_Icc.mpr hcd⟩)
  have h1 := angleChange_add ham hmb hb_cont hbot
  have h2 := angleChange_add ham hmb ht_cont htop
  unfold rectWind
  linarith

lemma rectWind_split_y {Φ : ℝ × ℝ → ℂ} {a b c m d : ℝ}
    (hab : a ≤ b) (hcm : c ≤ m) (hmd : m ≤ d)
    (hΦ : ContinuousOn Φ (Icc a b ×ˢ Icc c d))
    (hleft : ∀ t ∈ Icc c d, Φ (a, t) ≠ 0)
    (hright : ∀ t ∈ Icc c d, Φ (b, t) ≠ 0)
    (hmid : ∀ s ∈ Icc a b, Φ (s, m) ≠ 0) :
    rectWind Φ a b c m + rectWind Φ a b m d = rectWind Φ a b c d := by
  have hl_cont : ContinuousOn (fun t => Φ (a, t)) (Icc c d) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨left_mem_Icc.mpr hab, ht⟩)
  have hr_cont : ContinuousOn (fun t => Φ (b, t)) (Icc c d) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨right_mem_Icc.mpr hab, ht⟩)
  have h1 := angleChange_add hcm hmd hl_cont hleft
  have h2 := angleChange_add hcm hmd hr_cont hright
  unfold rectWind
  linarith

lemma rectWind_swap {Φ : ℝ × ℝ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hΦ : ContinuousOn Φ (rectBoundarySet a b c d))
    (hne : ∀ p ∈ rectBoundarySet a b c d, Φ p ≠ 0) :
    rectWind (fun p => - Φ (p.2, p.1)) c d a b = - rectWind Φ a b c d := by
  have hb_cont : ContinuousOn (fun s => Φ (s, c)) (Icc a b) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨⟨hs, left_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
  have hb_ne : ∀ s ∈ Icc a b, Φ (s, c) ≠ 0 :=
    fun s hs => hne (s, c) ⟨⟨hs, left_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  have hr_cont : ContinuousOn (fun t => Φ (b, t)) (Icc c d) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨right_mem_Icc.mpr hab, ht⟩, Or.inr (Or.inl rfl)⟩)
  have hr_ne : ∀ t ∈ Icc c d, Φ (b, t) ≠ 0 :=
    fun t ht => hne (b, t) ⟨⟨right_mem_Icc.mpr hab, ht⟩, Or.inr (Or.inl rfl)⟩
  have ht_cont : ContinuousOn (fun s => Φ (s, d)) (Icc a b) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨⟨hs, right_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inr rfl))⟩)
  have ht_ne : ∀ s ∈ Icc a b, Φ (s, d) ≠ 0 :=
    fun s hs => hne (s, d) ⟨⟨hs, right_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  have hl_cont : ContinuousOn (fun t => Φ (a, t)) (Icc c d) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨left_mem_Icc.mpr hab, ht⟩, Or.inl rfl⟩)
  have hl_ne : ∀ t ∈ Icc c d, Φ (a, t) ≠ 0 :=
    fun t ht => hne (a, t) ⟨⟨left_mem_Icc.mpr hab, ht⟩, Or.inl rfl⟩
  unfold rectWind
  rw [angleChange_neg hcd hl_cont hl_ne, angleChange_neg hab ht_cont ht_ne,
      angleChange_neg hcd hr_cont hr_ne, angleChange_neg hab hb_cont hb_ne]
  ring

lemma rectWind_neg_y {Φ : ℝ × ℝ → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hΦ : ContinuousOn Φ (rectBoundarySet (-ε) ε (-ε) ε))
    (hne : ∀ p ∈ rectBoundarySet (-ε) ε (-ε) ε, Φ p ≠ 0) :
    rectWind (fun p => Φ (p.1, -p.2)) (-ε) ε (-ε) ε = - rectWind Φ (-ε) ε (-ε) ε := by
  have hle : -ε ≤ ε := by linarith
  have hr_cont : ContinuousOn (fun t => Φ (ε, t)) (Icc (-ε) ε) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨right_mem_Icc.mpr hle, ht⟩, Or.inr (Or.inl rfl)⟩)
  have hr_ne : ∀ t ∈ Icc (-ε) ε, Φ (ε, t) ≠ 0 :=
    fun t ht => hne (ε, t) ⟨⟨right_mem_Icc.mpr hle, ht⟩, Or.inr (Or.inl rfl)⟩
  have hl_cont : ContinuousOn (fun t => Φ (-ε, t)) (Icc (-ε) ε) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨left_mem_Icc.mpr hle, ht⟩, Or.inl rfl⟩)
  have hl_ne : ∀ t ∈ Icc (-ε) ε, Φ (-ε, t) ≠ 0 :=
    fun t ht => hne (-ε, t) ⟨⟨left_mem_Icc.mpr hle, ht⟩, Or.inl rfl⟩
  have hr_rev : angleChange (fun t => Φ (ε, -t)) (-ε) ε = - angleChange (fun t => Φ (ε, t)) (-ε) ε := by
    have h := angleChange_rev hle hr_cont hr_ne
    convert h using 1
    exact angleChange_congr hle (fun t _ => by ring_nf)
  have hl_rev : angleChange (fun t => Φ (-ε, -t)) (-ε) ε = - angleChange (fun t => Φ (-ε, t)) (-ε) ε := by
    have h := angleChange_rev hle hl_cont hl_ne
    convert h using 1
    exact angleChange_congr hle (fun t _ => by ring_nf)
  unfold rectWind
  simp only [neg_neg]
  rw [hr_rev, hl_rev]
  ring

lemma rectWind_comp_rev_x {Φ : ℝ × ℝ → ℂ} {u v : ℝ → ℝ}
    {a b c d s₁ s₂ t₁ t₂ : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    (hΦ : ContinuousOn Φ (rectBoundarySet a b c d))
    (hne : ∀ p ∈ rectBoundarySet a b c d, Φ p ≠ 0)
    (hu : ContinuousOn u (Icc s₁ s₂)) (humaps : MapsTo u (Icc s₁ s₂) (Icc a b))
    (hv : ContinuousOn v (Icc t₁ t₂)) (hvmaps : MapsTo v (Icc t₁ t₂) (Icc c d))
    (hux : (u s₁ = a ∧ u s₂ = b) ∨ (u s₁ = b ∧ u s₂ = a))
    (hvy : (v t₁ = c ∧ v t₂ = d) ∨ (v t₁ = d ∧ v t₂ = c)) :
    rectWind (fun p => Φ (u p.1, v p.2)) s₁ s₂ t₁ t₂ = rectWind Φ a b c d ∨
    rectWind (fun p => Φ (u p.1, v p.2)) s₁ s₂ t₁ t₂ = - rectWind Φ a b c d := by
  have hb_cont : ContinuousOn (fun s => Φ (s, c)) (Icc a b) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s h => ⟨⟨h, left_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
  have hb_ne : ∀ s ∈ Icc a b, Φ (s, c) ≠ 0 :=
    fun s h => hne (s, c) ⟨⟨h, left_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  have ht_cont : ContinuousOn (fun s => Φ (s, d)) (Icc a b) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s h => ⟨⟨h, right_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inr rfl))⟩)
  have ht_ne : ∀ s ∈ Icc a b, Φ (s, d) ≠ 0 :=
    fun s h => hne (s, d) ⟨⟨h, right_mem_Icc.mpr hcd⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  have hl_cont : ContinuousOn (fun t => Φ (a, t)) (Icc c d) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t h => ⟨⟨left_mem_Icc.mpr hab, h⟩, Or.inl rfl⟩)
  have hl_ne : ∀ t ∈ Icc c d, Φ (a, t) ≠ 0 :=
    fun t h => hne (a, t) ⟨⟨left_mem_Icc.mpr hab, h⟩, Or.inl rfl⟩
  have hr_cont : ContinuousOn (fun t => Φ (b, t)) (Icc c d) :=
    hΦ.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t h => ⟨⟨right_mem_Icc.mpr hab, h⟩, Or.inr (Or.inl rfl)⟩)
  have hr_ne : ∀ t ∈ Icc c d, Φ (b, t) ≠ 0 :=
    fun t h => hne (b, t) ⟨⟨right_mem_Icc.mpr hab, h⟩, Or.inr (Or.inl rfl)⟩
  unfold rectWind
  dsimp only
  rcases hux with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;> rcases hvy with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
  · left
    have e1 : angleChange (fun s => Φ (u s, c)) s₁ s₂ = angleChange (fun s => Φ (s, c)) a b :=
      angleChange_comp_endpoints hab hs hb_cont hb_ne hu humaps hu1 hu2
    have e2 : angleChange (fun t => Φ (b, v t)) t₁ t₂ = angleChange (fun t => Φ (b, t)) c d :=
      angleChange_comp_endpoints hcd ht hr_cont hr_ne hv hvmaps hv1 hv2
    have e3 : angleChange (fun s => Φ (u s, d)) s₁ s₂ = angleChange (fun s => Φ (s, d)) a b :=
      angleChange_comp_endpoints hab hs ht_cont ht_ne hu humaps hu1 hu2
    have e4 : angleChange (fun t => Φ (a, v t)) t₁ t₂ = angleChange (fun t => Φ (a, t)) c d :=
      angleChange_comp_endpoints hcd ht hl_cont hl_ne hv hvmaps hv1 hv2
    rw [hu1, hu2, hv1, hv2, e1, e2, e3, e4]
  · right
    have e1 : angleChange (fun s => Φ (u s, d)) s₁ s₂ = angleChange (fun s => Φ (s, d)) a b :=
      angleChange_comp_endpoints hab hs ht_cont ht_ne hu humaps hu1 hu2
    have e2 : angleChange (fun t => Φ (b, v t)) t₁ t₂ = - angleChange (fun t => Φ (b, t)) c d :=
      angleChange_comp_anti hcd ht hr_cont hr_ne hv hvmaps hv1 hv2
    have e3 : angleChange (fun s => Φ (u s, c)) s₁ s₂ = angleChange (fun s => Φ (s, c)) a b :=
      angleChange_comp_endpoints hab hs hb_cont hb_ne hu humaps hu1 hu2
    have e4 : angleChange (fun t => Φ (a, v t)) t₁ t₂ = - angleChange (fun t => Φ (a, t)) c d :=
      angleChange_comp_anti hcd ht hl_cont hl_ne hv hvmaps hv1 hv2
    rw [hu1, hu2, hv1, hv2, e1, e2, e3, e4]; ring
  · right
    have e1 : angleChange (fun s => Φ (u s, c)) s₁ s₂ = - angleChange (fun s => Φ (s, c)) a b :=
      angleChange_comp_anti hab hs hb_cont hb_ne hu humaps hu1 hu2
    have e2 : angleChange (fun t => Φ (a, v t)) t₁ t₂ = angleChange (fun t => Φ (a, t)) c d :=
      angleChange_comp_endpoints hcd ht hl_cont hl_ne hv hvmaps hv1 hv2
    have e3 : angleChange (fun s => Φ (u s, d)) s₁ s₂ = - angleChange (fun s => Φ (s, d)) a b :=
      angleChange_comp_anti hab hs ht_cont ht_ne hu humaps hu1 hu2
    have e4 : angleChange (fun t => Φ (b, v t)) t₁ t₂ = angleChange (fun t => Φ (b, t)) c d :=
      angleChange_comp_endpoints hcd ht hr_cont hr_ne hv hvmaps hv1 hv2
    rw [hu1, hu2, hv1, hv2, e1, e2, e3, e4]; ring
  · left
    have e1 : angleChange (fun s => Φ (u s, d)) s₁ s₂ = - angleChange (fun s => Φ (s, d)) a b :=
      angleChange_comp_anti hab hs ht_cont ht_ne hu humaps hu1 hu2
    have e2 : angleChange (fun t => Φ (a, v t)) t₁ t₂ = - angleChange (fun t => Φ (a, t)) c d :=
      angleChange_comp_anti hcd ht hl_cont hl_ne hv hvmaps hv1 hv2
    have e3 : angleChange (fun s => Φ (u s, c)) s₁ s₂ = - angleChange (fun s => Φ (s, c)) a b :=
      angleChange_comp_anti hab hs hb_cont hb_ne hu humaps hu1 hu2
    have e4 : angleChange (fun t => Φ (b, v t)) t₁ t₂ = - angleChange (fun t => Φ (b, t)) c d :=
      angleChange_comp_anti hcd ht hr_cont hr_ne hv hvmaps hv1 hv2
    rw [hu1, hu2, hv1, hv2, e1, e2, e3, e4]; ring


lemma continuous_injOn_opposite_signs {u : ℝ → ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn u (Icc (t₀ - δ) (t₀ + δ)))
    (hinj : InjOn u (Icc (t₀ - δ) (t₀ + δ))) (hu0 : u t₀ = 0) :
    (u (t₀ - δ) < 0 ∧ 0 < u (t₀ + δ)) ∨ (0 < u (t₀ - δ) ∧ u (t₀ + δ) < 0) := by
  have hne_l : u (t₀ - δ) ≠ 0 := fun h => by
    have := hinj ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (h.trans hu0.symm)
    linarith
  have hne_r : u (t₀ + δ) ≠ 0 := fun h => by
    have := hinj ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩ (h.trans hu0.symm)
    linarith
  rcases lt_or_gt_of_ne hne_l with hl | hl <;> rcases lt_or_gt_of_ne hne_r with hr | hr
  · exfalso
    let m := max (u (t₀ - δ)) (u (t₀ + δ)) / 2
    have hm_lt : m < 0 := by
      have : max (u (t₀ - δ)) (u (t₀ + δ)) < 0 := max_lt hl hr
      dsimp [m]; linarith
    have hm_gt_l : u (t₀ - δ) < m := by
      have : u (t₀ - δ) ≤ max (u (t₀ - δ)) (u (t₀ + δ)) := le_max_left _ _
      dsimp [m]; linarith
    have hm_gt_r : u (t₀ + δ) < m := by
      have : u (t₀ + δ) ≤ max (u (t₀ - δ)) (u (t₀ + δ)) := le_max_right _ _
      dsimp [m]; linarith
    obtain ⟨c₁, hc₁, huc₁⟩ := intermediate_value_Icc (by linarith : t₀ - δ ≤ t₀)
      (hu.mono (Icc_subset_Icc_right (by linarith))) ⟨hm_gt_l.le, by rw [hu0]; exact hm_lt.le⟩
    obtain ⟨c₂, hc₂, huc₂⟩ := intermediate_value_Icc' (by linarith : t₀ ≤ t₀ + δ)
      (hu.mono (Icc_subset_Icc_left (by linarith))) ⟨hm_gt_r.le, by rw [hu0]; exact hm_lt.le⟩
    have heq := hinj ⟨hc₁.1, by linarith [hc₁.2]⟩ ⟨by linarith [hc₂.1], hc₂.2⟩ (huc₁.trans huc₂.symm)
    have hc1_eq : c₁ = t₀ := le_antisymm hc₁.2 (by linarith [hc₂.1])
    rw [hc1_eq, hu0] at huc₁
    linarith
  · exact Or.inl ⟨hl, hr⟩
  · exact Or.inr ⟨hl, hr⟩
  · exfalso
    let m := min (u (t₀ - δ)) (u (t₀ + δ)) / 2
    have hm_pos : 0 < m := by
      have : 0 < min (u (t₀ - δ)) (u (t₀ + δ)) := lt_min hl hr
      dsimp [m]; linarith
    have hm_lt_l : m < u (t₀ - δ) := by
      have : min (u (t₀ - δ)) (u (t₀ + δ)) ≤ u (t₀ - δ) := min_le_left _ _
      dsimp [m]; linarith
    have hm_lt_r : m < u (t₀ + δ) := by
      have : min (u (t₀ - δ)) (u (t₀ + δ)) ≤ u (t₀ + δ) := min_le_right _ _
      dsimp [m]; linarith
    obtain ⟨c₁, hc₁, huc₁⟩ := intermediate_value_Icc' (by linarith : t₀ - δ ≤ t₀)
      (hu.mono (Icc_subset_Icc_right (by linarith))) ⟨by rw [hu0]; exact hm_pos.le, hm_lt_l.le⟩
    obtain ⟨c₂, hc₂, huc₂⟩ := intermediate_value_Icc (by linarith : t₀ ≤ t₀ + δ)
      (hu.mono (Icc_subset_Icc_left (by linarith))) ⟨by rw [hu0]; exact hm_pos.le, hm_lt_r.le⟩
    have heq := hinj ⟨hc₁.1, by linarith [hc₁.2]⟩ ⟨by linarith [hc₂.1], hc₂.2⟩ (huc₁.trans huc₂.symm)
    have hc1_eq : c₁ = t₀ := le_antisymm hc₁.2 (by linarith [hc₂.1])
    rw [hc1_eq, hu0] at huc₁
    linarith

lemma continuous_injOn_subinterval_hits {u : ℝ → ℝ} {t₀ δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hu : ContinuousOn u (Icc (t₀ - δ) (t₀ + δ)))
    (hinj : InjOn u (Icc (t₀ - δ) (t₀ + δ))) (hu0 : u t₀ = 0)
    (hle_l : ε ≤ |u (t₀ - δ)|) (hle_r : ε ≤ |u (t₀ + δ)|) :
    ∃ t₁ t₂ : ℝ, t₀ - δ ≤ t₁ ∧ t₁ < t₀ ∧ t₀ < t₂ ∧ t₂ ≤ t₀ + δ ∧
      MapsTo u (Icc t₁ t₂) (Icc (-ε) ε) ∧
      ((u t₁ = -ε ∧ u t₂ = ε) ∨ (u t₁ = ε ∧ u t₂ = -ε)) := by
  have hmaps_of_mono : ∀ t₁ t₂, t₀ - δ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ + δ →
      ((u t₁ = -ε ∧ u t₂ = ε) ∨ (u t₁ = ε ∧ u t₂ = -ε)) →
      MapsTo u (Icc t₁ t₂) (Icc (-ε) ε) := by
    intro t₁ t₂ h1 h12 h2 hvals t ht
    have hsub : Icc t₁ t₂ ⊆ Icc (t₀ - δ) (t₀ + δ) := Icc_subset_Icc h1 h2
    have hne_end : ∀ y, (y < -ε ∨ ε < y) → u t ≠ y := by
      intro y hy heq
      rcases hvals with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
      · rcases hy with hyl | hyr
        · obtain ⟨c, hc, huc⟩ := intermediate_value_Icc ht.2
            (hu.mono (Icc_subset_Icc (le_trans h1 ht.1) h2))
            (show -ε ∈ Icc (u t) (u t₂) from ⟨by linarith, by linarith⟩)
          have hc_eq := hinj (hsub ⟨le_rfl, h12⟩) (hsub ⟨le_trans ht.1 hc.1, hc.2⟩) (hu1.trans huc.symm)
          have ht1_eq : t = t₁ := le_antisymm (by linarith [hc.1]) ht.1
          rw [ht1_eq, hu1] at heq; linarith
        · obtain ⟨c, hc, huc⟩ := intermediate_value_Icc ht.1
            (hu.mono (Icc_subset_Icc h1 (le_trans ht.2 h2)))
            (show ε ∈ Icc (u t₁) (u t) from ⟨by linarith, by linarith⟩)
          have hc_eq := hinj (hsub ⟨h12, le_rfl⟩) (hsub ⟨hc.1, le_trans hc.2 ht.2⟩) (hu2.trans huc.symm)
          have ht2_eq : t = t₂ := le_antisymm ht.2 (by linarith [hc.2])
          rw [ht2_eq, hu2] at heq; linarith
      · rcases hy with hyl | hyr
        · obtain ⟨c, hc, huc⟩ := intermediate_value_Icc' ht.1
            (hu.mono (Icc_subset_Icc h1 (le_trans ht.2 h2)))
            (show -ε ∈ Icc (u t) (u t₁) from ⟨by linarith, by linarith⟩)
          have hc_eq := hinj (hsub ⟨h12, le_rfl⟩) (hsub ⟨hc.1, le_trans hc.2 ht.2⟩) (hu2.trans huc.symm)
          have ht2_eq : t = t₂ := le_antisymm ht.2 (by linarith [hc.2])
          rw [ht2_eq, hu2] at heq; linarith
        · obtain ⟨c, hc, huc⟩ := intermediate_value_Icc' ht.2
            (hu.mono (Icc_subset_Icc (le_trans h1 ht.1) h2))
            (show ε ∈ Icc (u t₂) (u t) from ⟨by linarith, by linarith⟩)
          have hc_eq := hinj (hsub ⟨le_rfl, h12⟩) (hsub ⟨le_trans ht.1 hc.1, hc.2⟩) (hu1.trans huc.symm)
          have ht1_eq : t = t₁ := le_antisymm (by linarith [hc.1]) ht.1
          rw [ht1_eq, hu1] at heq; linarith
    constructor
    · by_contra hlt; push Not at hlt; exact hne_end (u t) (Or.inl hlt) rfl
    · by_contra hgt; push Not at hgt; exact hne_end (u t) (Or.inr hgt) rfl
  rcases continuous_injOn_opposite_signs hδ hu hinj hu0 with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hul : u (t₀ - δ) ≤ -ε := by rw [abs_of_neg hl] at hle_l; linarith
    have hur : ε ≤ u (t₀ + δ) := by rw [abs_of_pos hr] at hle_r; linarith
    obtain ⟨t₁, ht₁, hut₁⟩ := intermediate_value_Icc (by linarith : t₀ - δ ≤ t₀)
      (hu.mono (Icc_subset_Icc_right (by linarith))) ⟨hul, by rw [hu0]; linarith⟩
    obtain ⟨t₂, ht₂, hut₂⟩ := intermediate_value_Icc (by linarith : t₀ ≤ t₀ + δ)
      (hu.mono (Icc_subset_Icc_left (by linarith))) ⟨by rw [hu0]; linarith, hur⟩
    have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁.2 (fun h => by rw [h, hu0] at hut₁; linarith)
    have ht₂_gt : t₀ < t₂ := lt_of_le_of_ne ht₂.1 (fun h => by rw [← h, hu0] at hut₂; linarith)
    exact ⟨t₁, t₂, ht₁.1, ht₁_lt, ht₂_gt, ht₂.2,
      hmaps_of_mono t₁ t₂ ht₁.1 (le_trans ht₁.2 ht₂.1) ht₂.2 (Or.inl ⟨hut₁, hut₂⟩),
      Or.inl ⟨hut₁, hut₂⟩⟩
  · have hul : ε ≤ u (t₀ - δ) := by rw [abs_of_pos hl] at hle_l; linarith
    have hur : u (t₀ + δ) ≤ -ε := by rw [abs_of_neg hr] at hle_r; linarith
    obtain ⟨t₁, ht₁, hut₁⟩ := intermediate_value_Icc' (by linarith : t₀ - δ ≤ t₀)
      (hu.mono (Icc_subset_Icc_right (by linarith))) ⟨by rw [hu0]; linarith, hul⟩
    obtain ⟨t₂, ht₂, hut₂⟩ := intermediate_value_Icc' (by linarith : t₀ ≤ t₀ + δ)
      (hu.mono (Icc_subset_Icc_left (by linarith))) ⟨hur, by rw [hu0]; linarith⟩
    have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁.2 (fun h => by rw [h, hu0] at hut₁; linarith)
    have ht₂_gt : t₀ < t₂ := lt_of_le_of_ne ht₂.1 (fun h => by rw [← h, hu0] at hut₂; linarith)
    exact ⟨t₁, t₂, ht₁.1, ht₁_lt, ht₂_gt, ht₂.2,
      hmaps_of_mono t₁ t₂ ht₁.1 (le_trans ht₁.2 ht₂.1) ht₂.2 (Or.inr ⟨hut₁, hut₂⟩),
      Or.inr ⟨hut₁, hut₂⟩⟩


end AngleAndWinding

section SurgeryAndStraightening

open Set Filter Topology

/-! ### Structure for Admissible Drawings of K_m -/

structure AdmissibleK (m : ℕ) where
  pos : Fin m → Plane
  arc : (e : {e : Fin m × Fin m // e.1 < e.2}) → Path (pos e.1.1) (pos e.1.2)
  pos_inj : Function.Injective pos
  arc_inj : ∀ e, Function.Injective (arc e)
  avoids : ∀ e, ∀ p ∈ arc e '' Ioo (0 : unitInterval) 1, ∀ v, p ≠ pos v
  cr_fin : {p | ∃ e f : {e : Fin m × Fin m // e.1 < e.2}, e ≠ f ∧
    p ∈ arc e '' Ioo (0 : unitInterval) 1 ∧ p ∈ arc f '' Ioo (0 : unitInterval) 1}.Finite
  proper : ∀ e f : {e : Fin m × Fin m // e.1 < e.2}, e ≠ f →
    ∀ p ∈ (arc e '' Ioo (0 : unitInterval) 1) ∩ (arc f '' Ioo (0 : unitInterval) 1),
      crossesAt (arc e '' Ioo (0 : unitInterval) 1) (arc f '' Ioo (0 : unitInterval) 1) p
  no_triple : ∀ e f g : {e : Fin m × Fin m // e.1 < e.2}, e ≠ f → f ≠ g → e ≠ g →
    (arc e '' Ioo (0 : unitInterval) 1) ∩ (arc f '' Ioo (0 : unitInterval) 1) ∩
      (arc g '' Ioo (0 : unitInterval) 1) = ∅

abbrev EdgeK (m : ℕ) := {e : Fin m × Fin m // e.1 < e.2}

def AdmissibleK.interior {m : ℕ} (D : AdmissibleK m) (e : EdgeK m) : Set Plane :=
  D.arc e '' Ioo (0 : unitInterval) 1

def AdmissibleK.crossings {m : ℕ} (D : AdmissibleK m) : Set Plane :=
  {p | ∃ e f : EdgeK m, e ≠ f ∧ p ∈ D.interior e ∧ p ∈ D.interior f}

def sharesVertex {m : ℕ} (e f : EdgeK m) : Prop :=
  e.1.1 = f.1.1 ∨ e.1.1 = f.1.2 ∨ e.1.2 = f.1.1 ∨ e.1.2 = f.1.2

def AdmissibleK.Semisimple {m : ℕ} (D : AdmissibleK m) : Prop :=
  ∀ e f : EdgeK m, e ≠ f → sharesVertex e f → D.interior e ∩ D.interior f = ∅

lemma crossesAt_symm {A B : Set Plane} {p : Plane} (h : crossesAt A B p) : crossesAt B A p := by
  obtain ⟨chart, hp, hp0, hA, hB⟩ := h
  let sw : Plane ≃ₜ Plane := Homeomorph.prodComm ℝ ℝ
  refine ⟨chart.transHomeomorph sw, hp, by simp [sw, hp0], ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.transHomeomorph_apply,
      Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, sw,
      Homeomorph.prodComm_symm]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, hxy⟩
      have hch : chart q ∈ chart.target ∩ {z : Plane | z.1 = 0} := by
        rw [← hB]; exact ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have h1 : (chart q).2 = x := congrArg Prod.fst hxy
      have h2 : (chart q).1 = y := congrArg Prod.snd hxy
      exact ⟨by simpa [← h1, ← h2] using hch.1, by rw [← h2]; exact hch.2⟩
    · rintro ⟨htgt, hy0⟩
      have hmem : (y, x) ∈ chart '' (chart.source ∩ B) := by
        rw [hB]; exact ⟨htgt, hy0⟩
      obtain ⟨q, ⟨hq1, hq2⟩, hqeq⟩ := hmem
      exact ⟨q, ⟨hq1, hq2⟩, by change ((chart q).2, (chart q).1) = (x, y); rw [hqeq]⟩
  · ext ⟨x, y⟩
    simp only [OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.transHomeomorph_apply,
      Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, sw,
      Homeomorph.prodComm_symm]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, hxy⟩
      have hch : chart q ∈ chart.target ∩ {z : Plane | z.2 = 0} := by
        rw [← hA]; exact ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have h1 : (chart q).2 = x := congrArg Prod.fst hxy
      have h2 : (chart q).1 = y := congrArg Prod.snd hxy
      exact ⟨by simpa [← h1, ← h2] using hch.1, by rw [← h1]; exact hch.2⟩
    · rintro ⟨htgt, hx0⟩
      have hmem : (y, x) ∈ chart '' (chart.source ∩ A) := by
        rw [hA]; exact ⟨htgt, hx0⟩
      obtain ⟨q, ⟨hq1, hq2⟩, hqeq⟩ := hmem
      exact ⟨q, ⟨hq1, hq2⟩, by change ((chart q).2, (chart q).1) = (x, y); rw [hqeq]⟩

lemma crossesAt_of_eq_on_nhds {A B A' B' W : Set Plane} {p : Plane}
    (hcross : crossesAt A B p) (hW : IsOpen W) (hpW : p ∈ W)
    (hA : W ∩ A' = W ∩ A) (hB : W ∩ B' = W ∩ B) :
    crossesAt A' B' p := by
  obtain ⟨chart, hp_src, hp0, hcA, hcB⟩ := hcross
  refine ⟨chart.restrOpen W hW, ⟨hp_src, hpW⟩, hp0, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨q, ⟨⟨hq_src, hqW⟩, hqA'⟩, rfl⟩
      have hqA : q ∈ W ∩ A := by rw [← hA]; exact ⟨hqW, hqA'⟩
      have hch : chart q ∈ chart.target ∩ {z : Plane | z.2 = 0} := by
        rw [← hcA]; exact ⟨q, ⟨hq_src, hqA.2⟩, rfl⟩
      refine ⟨⟨hch.1, ?_⟩, hch.2⟩
      change chart.symm (chart q) ∈ W
      rw [chart.left_inv hq_src]; exact hqW
    · rintro ⟨⟨hz_tgt, hzW⟩, hz2⟩
      have hmem : z ∈ chart '' (chart.source ∩ A) := by rw [hcA]; exact ⟨hz_tgt, hz2⟩
      obtain ⟨q, ⟨hq_src, hqA⟩, rfl⟩ := hmem
      have hqW : q ∈ W := by
        have h1 : chart.symm (chart q) ∈ W := hzW
        rwa [chart.left_inv hq_src] at h1
      have hqA' : q ∈ W ∩ A' := by rw [hA]; exact ⟨hqW, hqA⟩
      exact ⟨q, ⟨⟨hq_src, hqW⟩, hqA'.2⟩, rfl⟩
  · ext z
    constructor
    · rintro ⟨q, ⟨⟨hq_src, hqW⟩, hqB'⟩, rfl⟩
      have hqB : q ∈ W ∩ B := by rw [← hB]; exact ⟨hqW, hqB'⟩
      have hch : chart q ∈ chart.target ∩ {z : Plane | z.1 = 0} := by
        rw [← hcB]; exact ⟨q, ⟨hq_src, hqB.2⟩, rfl⟩
      refine ⟨⟨hch.1, ?_⟩, hch.2⟩
      change chart.symm (chart q) ∈ W
      rw [chart.left_inv hq_src]; exact hqW
    · rintro ⟨⟨hz_tgt, hzW⟩, hz1⟩
      have hmem : z ∈ chart '' (chart.source ∩ B) := by rw [hcB]; exact ⟨hz_tgt, hz1⟩
      obtain ⟨q, ⟨hq_src, hqB⟩, rfl⟩ := hmem
      have hqW : q ∈ W := by
        have h1 : chart.symm (chart q) ∈ W := hzW
        rwa [chart.left_inv hq_src] at h1
      have hqB' : q ∈ W ∩ B' := by rw [hB]; exact ⟨hqW, hqB⟩
      exact ⟨q, ⟨⟨hq_src, hqW⟩, hqB'.2⟩, rfl⟩

lemma path_symm_interior {a b : Plane} (γ : Path a b) :
    γ.symm '' Ioo (0 : unitInterval) 1 = γ '' Ioo (0 : unitInterval) 1 := by
  ext p
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, rfl⟩
    · change (0 : ℝ) < 1 - (t : ℝ); linarith [show (t : ℝ) < 1 from ht1]
    · change 1 - (t : ℝ) < 1; linarith [show (0 : ℝ) < (t : ℝ) from ht0]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
    · change (0 : ℝ) < 1 - (t : ℝ); linarith [show (t : ℝ) < 1 from ht1]
    · change 1 - (t : ℝ) < 1; linarith [show (0 : ℝ) < (t : ℝ) from ht0]
    · simp [Path.symm_apply]

lemma path_symm_injective {a b : Plane} {γ : Path a b} (hγ : Function.Injective γ) :
    Function.Injective γ.symm := by
  intro s t h
  have h1 := congrArg Subtype.val (hγ h)
  change 1 - (s : ℝ) = 1 - (t : ℝ) at h1
  exact Subtype.ext (by linarith)

/-! ### Path Splicing Helper -/

noncomputable def spliceThree {a b : Plane} (f₁ f₂ f₃ : ℝ → Plane)
    (h1 : ContinuousOn f₁ (Icc 0 1)) (h2 : ContinuousOn f₂ (Icc 0 1))
    (h3 : ContinuousOn f₃ (Icc 0 1))
    (h0 : f₁ 0 = a) (h12 : f₁ 1 = f₂ 0) (h23 : f₂ 1 = f₃ 0) (h3b : f₃ 1 = b) : Path a b where
  toFun t :=
    if (t : ℝ) ≤ 1 / 3 then f₁ (3 * (t : ℝ))
    else if (t : ℝ) ≤ 2 / 3 then f₂ (3 * (t : ℝ) - 1)
    else f₃ (3 * (t : ℝ) - 2)
  continuous_toFun := by
    let g : ℝ → Plane := fun x =>
      if x ≤ 1 / 3 then f₁ (3 * x)
      else if x ≤ 2 / 3 then f₂ (3 * x - 1)
      else f₃ (3 * x - 2)
    have hg1 : ContinuousOn g (Icc (0 : ℝ) (1 / 3)) :=
      (h1.comp (by fun_prop : ContinuousOn (fun x : ℝ => 3 * x) (Icc 0 (1 / 3)))
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)).congr
        (fun x hx => by change (if x ≤ 1 / 3 then _ else _) = _; rw [if_pos hx.2]; rfl)
    have hg2 : ContinuousOn g (Icc (1 / 3 : ℝ) (2 / 3)) :=
      (h2.comp (by fun_prop : ContinuousOn (fun x : ℝ => 3 * x - 1) (Icc (1 / 3) (2 / 3)))
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)).congr
        (fun x hx => by
          by_cases h : x ≤ 1 / 3
          · have hx' : x = 1 / 3 := le_antisymm h hx.1
            subst hx'; simp [g]; norm_num; exact h12
          · change (if x ≤ 1 / 3 then _ else if x ≤ 2 / 3 then _ else _) = _; rw [if_neg h, if_pos hx.2]; rfl)
    have hg3 : ContinuousOn g (Icc (2 / 3 : ℝ) 1) :=
      (h3.comp (by fun_prop : ContinuousOn (fun x : ℝ => 3 * x - 2) (Icc (2 / 3) 1))
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)).congr
        (fun x hx => by
          have h1' : ¬ x ≤ 1 / 3 := by linarith [hx.1]
          by_cases h2' : x ≤ 2 / 3
          · have hx' : x = 2 / 3 := le_antisymm h2' hx.1
            subst hx'; simp [g, h1']; norm_num; exact h23
          · change (if x ≤ 1 / 3 then _ else if x ≤ 2 / 3 then _ else _) = _; rw [if_neg h1', if_neg h2']; rfl)
    have hg12 : ContinuousOn g (Icc (0 : ℝ) (2 / 3)) := by
      rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
      exact hg1.union_of_isClosed hg2 isClosed_Icc isClosed_Icc
    have hg123 : ContinuousOn g (Icc (0 : ℝ) 1) := by
      rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)]
      exact hg12.union_of_isClosed hg3 isClosed_Icc isClosed_Icc
    exact hg123.comp_continuous continuous_subtype_val (fun t => t.2)
  source' := by
    change (if (0 : ℝ) ≤ 1 / 3 then f₁ (3 * 0) else _) = a
    norm_num; exact h0
  target' := by
    change (if (1 : ℝ) ≤ 1 / 3 then _ else if (1 : ℝ) ≤ 2 / 3 then _ else f₃ (3 * 1 - 2)) = b
    norm_num; exact h3b

lemma spliceThree_injective {a b : Plane} {f₁ f₂ f₃ : ℝ → Plane}
    (h1 : ContinuousOn f₁ (Icc 0 1)) (h2 : ContinuousOn f₂ (Icc 0 1))
    (h3 : ContinuousOn f₃ (Icc 0 1))
    (h0 : f₁ 0 = a) (h12 : f₁ 1 = f₂ 0) (h23 : f₂ 1 = f₃ 0) (h3b : f₃ 1 = b)
    (hi1 : InjOn f₁ (Icc 0 1)) (hi2 : InjOn f₂ (Ioo 0 1)) (hi3 : InjOn f₃ (Icc 0 1))
    (hd13 : Disjoint (f₁ '' Icc 0 1) (f₃ '' Icc 0 1))
    (hd21 : Disjoint (f₂ '' Ioo 0 1) (f₁ '' Icc 0 1))
    (hd23 : Disjoint (f₂ '' Ioo 0 1) (f₃ '' Icc 0 1)) :
    Function.Injective (spliceThree f₁ f₂ f₃ h1 h2 h3 h0 h12 h23 h3b) := by
  intro s t hst
  have hmem : ∀ x : unitInterval,
      ((x : ℝ) ≤ 1 / 3 ∧ (spliceThree f₁ f₂ f₃ h1 h2 h3 h0 h12 h23 h3b x) = f₁ (3 * (x : ℝ)) ∧
        3 * (x : ℝ) ∈ Icc (0 : ℝ) 1) ∨
      (1 / 3 < (x : ℝ) ∧ (x : ℝ) < 2 / 3 ∧
        (spliceThree f₁ f₂ f₃ h1 h2 h3 h0 h12 h23 h3b x) = f₂ (3 * (x : ℝ) - 1) ∧
        3 * (x : ℝ) - 1 ∈ Ioo (0 : ℝ) 1) ∨
      (2 / 3 ≤ (x : ℝ) ∧ (spliceThree f₁ f₂ f₃ h1 h2 h3 h0 h12 h23 h3b x) = f₃ (3 * (x : ℝ) - 2) ∧
        3 * (x : ℝ) - 2 ∈ Icc (0 : ℝ) 1) := by
    intro x
    by_cases h1x : (x : ℝ) ≤ 1 / 3
    · left
      exact ⟨h1x, by change (if (x : ℝ) ≤ 1 / 3 then _ else _) = _; rw [if_pos h1x],
        ⟨by linarith [x.2.1], by linarith⟩⟩
    · by_cases h2x : (x : ℝ) < 2 / 3
      · right; left
        exact ⟨lt_of_not_ge h1x, h2x,
          by change (if (x : ℝ) ≤ 1 / 3 then _ else if (x : ℝ) ≤ 2 / 3 then _ else _) = _; rw [if_neg h1x, if_pos h2x.le],
          ⟨by linarith, by linarith⟩⟩
      · right; right
        have hge : 2 / 3 ≤ (x : ℝ) := le_of_not_gt h2x
        refine ⟨hge, ?_, ⟨by linarith, by linarith [x.2.2]⟩⟩
        by_cases heq : (x : ℝ) = 2 / 3
        · change (if (x : ℝ) ≤ 1 / 3 then _ else if (x : ℝ) ≤ 2 / 3 then _ else _) = _
          rw [if_neg h1x, if_pos heq.le, heq]; norm_num; exact h23
        · have hgt : ¬ (x : ℝ) ≤ 2 / 3 := not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
          change (if (x : ℝ) ≤ 1 / 3 then _ else if (x : ℝ) ≤ 2 / 3 then _ else _) = _
          rw [if_neg h1x, if_neg hgt]
  rcases hmem s with ⟨_, hse, hsm⟩ | ⟨_, _, hse, hsm⟩ | ⟨_, hse, hsm⟩ <;>
  rcases hmem t with ⟨_, hte, htm⟩ | ⟨_, _, hte, htm⟩ | ⟨_, hte, htm⟩
  · rw [hse, hte] at hst
    have := hi1 hsm htm hst; exact Subtype.ext (by linarith)
  · exfalso; rw [hse, hte] at hst
    exact Set.disjoint_left.mp hd21 ⟨_, htm, rfl⟩ ⟨_, hsm, hst⟩
  · exfalso; rw [hse, hte] at hst
    exact Set.disjoint_left.mp hd13 ⟨_, hsm, rfl⟩ ⟨_, htm, hst.symm⟩
  · exfalso; rw [hse, hte] at hst
    exact Set.disjoint_left.mp hd21 ⟨_, hsm, rfl⟩ ⟨_, htm, hst.symm⟩
  · rw [hse, hte] at hst
    have := hi2 hsm htm hst; exact Subtype.ext (by linarith)
  · exfalso; rw [hse, hte] at hst
    exact Set.disjoint_left.mp hd23 ⟨_, hsm, rfl⟩ ⟨_, htm, hst.symm⟩
  · exfalso; rw [hse, hte] at hst
    exact Set.disjoint_left.mp hd13 ⟨_, htm, rfl⟩ ⟨_, hsm, hst⟩
  · exfalso; rw [hse, hte] at hst
    exact Set.disjoint_left.mp hd23 ⟨_, htm, rfl⟩ ⟨_, hsm, hst⟩
  · rw [hse, hte] at hst
    have := hi3 hsm htm hst; exact Subtype.ext (by linarith)

lemma spliceThree_interior {a b : Plane} {f₁ f₂ f₃ : ℝ → Plane}
    (h1 : ContinuousOn f₁ (Icc 0 1)) (h2 : ContinuousOn f₂ (Icc 0 1))
    (h3 : ContinuousOn f₃ (Icc 0 1))
    (h0 : f₁ 0 = a) (h12 : f₁ 1 = f₂ 0) (h23 : f₂ 1 = f₃ 0) (h3b : f₃ 1 = b) :
    spliceThree f₁ f₂ f₃ h1 h2 h3 h0 h12 h23 h3b '' Ioo (0 : unitInterval) 1 =
      f₁ '' Ioc 0 1 ∪ f₂ '' Ioo 0 1 ∪ f₃ '' Ico 0 1 := by
  ext p
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    change (if (t : ℝ) ≤ 1 / 3 then f₁ (3 * (t : ℝ))
            else if (t : ℝ) ≤ 2 / 3 then f₂ (3 * (t : ℝ) - 1)
            else f₃ (3 * (t : ℝ) - 2)) ∈ _
    split_ifs with h1t h2t
    · left; left; exact ⟨3 * (t : ℝ), ⟨by linarith, by linarith⟩, rfl⟩
    · by_cases heq : (t : ℝ) = 2 / 3
      · right; refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
        rw [heq]; norm_num; exact h23.symm
      · left; right; exact ⟨3 * (t : ℝ) - 1, ⟨by linarith, by linarith [lt_of_le_of_ne h2t heq]⟩, rfl⟩
    · right; exact ⟨3 * (t : ℝ) - 2, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ((⟨u, ⟨hu0, hu1⟩, rfl⟩ | ⟨u, ⟨hu0, hu1⟩, rfl⟩) | ⟨u, ⟨hu0, hu1⟩, rfl⟩)
    · refine ⟨⟨u / 3, ⟨by linarith, by linarith⟩⟩, ⟨by change (0 : ℝ) < u / 3; linarith,
        by change u / 3 < 1; linarith⟩, ?_⟩
      change (if u / 3 ≤ 1 / 3 then f₁ (3 * (u / 3)) else _) = f₁ u
      rw [if_pos (by linarith)]; congr 1; ring
    · refine ⟨⟨(u + 1) / 3, ⟨by linarith, by linarith⟩⟩, ⟨by change (0 : ℝ) < (u + 1) / 3; linarith,
        by change (u + 1) / 3 < 1; linarith⟩, ?_⟩
      change (if (u + 1) / 3 ≤ 1 / 3 then _ else if (u + 1) / 3 ≤ 2 / 3 then f₂ (3 * ((u + 1) / 3) - 1) else _) = f₂ u
      rw [if_neg (by linarith), if_pos (by linarith)]; congr 1; ring
    · refine ⟨⟨(u + 2) / 3, ⟨by linarith, by linarith⟩⟩, ⟨by change (0 : ℝ) < (u + 2) / 3; linarith,
        by change (u + 2) / 3 < 1; linarith⟩, ?_⟩
      change (if (u + 2) / 3 ≤ 1 / 3 then _ else if (u + 2) / 3 ≤ 2 / 3 then f₂ (3 * ((u + 2) / 3) - 1) else f₃ (3 * ((u + 2) / 3) - 2)) = f₃ u
      rw [if_neg (by linarith)]
      by_cases hu0' : u = 0
      · subst hu0'; rw [if_pos (by norm_num)]; norm_num; exact h23
      · rw [if_neg (by linarith [lt_of_le_of_ne hu0 (Ne.symm hu0')])]; congr 1; ring

/-! ### Local Crossing Box Extraction -/

lemma continuous_injOn_outside_interval {u : ℝ → ℝ} {t₀ δ ε t₁ t₂ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hu : ContinuousOn u (Icc (t₀ - δ) (t₀ + δ)))
    (hinj : InjOn u (Icc (t₀ - δ) (t₀ + δ))) (hu0 : u t₀ = 0)
    (h1ge : t₀ - δ ≤ t₁) (h1lt : t₁ < t₀) (h2gt : t₀ < t₂) (h2le : t₂ ≤ t₀ + δ)
    (hvals : (u t₁ = -ε ∧ u t₂ = ε) ∨ (u t₁ = ε ∧ u t₂ = -ε)) :
    (∀ t ∈ Ico (t₀ - δ) t₁, ε < |u t|) ∧ (∀ t ∈ Ioc t₂ (t₀ + δ), ε < |u t|) := by
  have hne_val : ∀ a b c : ℝ, t₀ - δ ≤ a → a < b → b < c → c ≤ t₀ + δ →
      ¬ (u a ∈ Icc (min (u b) (u c)) (max (u b) (u c))) ∧
      ¬ (u c ∈ Icc (min (u a) (u b)) (max (u a) (u b))) := by
    intro a b c ha hab hbc hc
    have hsub : Icc a c ⊆ Icc (t₀ - δ) (t₀ + δ) := Icc_subset_Icc ha hc
    constructor
    · intro hmem
      rcases le_total (u b) (u c) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hmem
        obtain ⟨x, hx, hux⟩ := intermediate_value_Icc hbc.le
          (hu.mono (Icc_subset_Icc (le_trans ha hab.le) hc)) hmem
        have := hinj (hsub ⟨le_rfl, (lt_trans hab hbc).le⟩) (hsub ⟨le_trans hab.le hx.1, hx.2⟩) hux.symm
        linarith [hx.1]
      · rw [min_eq_right hle, max_eq_left hle] at hmem
        obtain ⟨x, hx, hux⟩ := intermediate_value_Icc' hbc.le
          (hu.mono (Icc_subset_Icc (le_trans ha hab.le) hc)) hmem
        have := hinj (hsub ⟨le_rfl, (lt_trans hab hbc).le⟩) (hsub ⟨le_trans hab.le hx.1, hx.2⟩) hux.symm
        linarith [hx.1]
    · intro hmem
      rcases le_total (u a) (u b) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hmem
        obtain ⟨x, hx, hux⟩ := intermediate_value_Icc hab.le
          (hu.mono (Icc_subset_Icc ha (le_trans hbc.le hc))) hmem
        have := hinj (hsub ⟨(lt_trans hab hbc).le, le_rfl⟩) (hsub ⟨hx.1, le_trans hx.2 hbc.le⟩) hux.symm
        linarith [hx.2]
      · rw [min_eq_right hle, max_eq_left hle] at hmem
        obtain ⟨x, hx, hux⟩ := intermediate_value_Icc' hab.le
          (hu.mono (Icc_subset_Icc ha (le_trans hbc.le hc))) hmem
        have := hinj (hsub ⟨(lt_trans hab hbc).le, le_rfl⟩) (hsub ⟨hx.1, le_trans hx.2 hbc.le⟩) hux.symm
        linarith [hx.2]
  constructor
  · intro t ⟨ht1, ht2⟩
    have hnot := (hne_val t t₁ t₂ ht1 ht2 (lt_trans h1lt h2gt) h2le).1
    rcases hvals with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · rw [hu1, hu2, min_eq_left (by linarith), max_eq_right (by linarith)] at hnot
      by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
    · rw [hu1, hu2, min_eq_right (by linarith), max_eq_left (by linarith)] at hnot
      by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
  · intro t ⟨ht1, ht2⟩
    have hnot := (hne_val t₁ t₂ t h1ge (lt_trans h1lt h2gt) ht1 ht2).2
    rcases hvals with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · rw [hu1, hu2, min_eq_left (by linarith), max_eq_right (by linarith)] at hnot
      by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
    · rw [hu1, hu2, min_eq_right (by linarith), max_eq_left (by linarith)] at hnot
      by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)

lemma exists_crossing_box {a₁ b₁ a₂ b₂ : Plane}
    (γ₁ : Path a₁ b₁) (γ₂ : Path a₂ b₂)
    (hγ₁ : Function.Injective γ₁) (hγ₂ : Function.Injective γ₂)
    {s₀ t₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (heq : γ₁ ⟨s₀, ⟨hs₀.1.le, hs₀.2.le⟩⟩ = γ₂ ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩⟩)
    (hcross : crossesAt (γ₁ '' Ioo (0 : unitInterval) 1) (γ₂ '' Ioo (0 : unitInterval) 1)
      (γ₁ ⟨s₀, ⟨hs₀.1.le, hs₀.2.le⟩⟩))
    {U : Set Plane} (hU : IsOpen U) (hpU : γ₁ ⟨s₀, ⟨hs₀.1.le, hs₀.2.le⟩⟩ ∈ U) :
    ∃ (chart : OpenPartialHomeomorph Plane Plane) (ε s₁ s₂ t₁ t₂ σ τ : ℝ),
      0 < ε ∧
      0 < s₁ ∧ s₁ < s₀ ∧ s₀ < s₂ ∧ s₂ < 1 ∧
      0 < t₁ ∧ t₁ < t₀ ∧ t₀ < t₂ ∧ t₂ < 1 ∧
      (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      let K : Set Plane := chart.symm '' (Icc (-ε) ε ×ˢ Icc (-ε) ε)
      Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ chart.target ∧
      K ⊆ U ∧ K ⊆ chart.source ∧ IsCompact K ∧
      (∀ h : s₁ ∈ Icc (0 : ℝ) 1, chart.symm (σ * ε, 0) = γ₁ ⟨s₁, h⟩) ∧
      (∀ h : s₂ ∈ Icc (0 : ℝ) 1, chart.symm (-σ * ε, 0) = γ₁ ⟨s₂, h⟩) ∧
      (∀ h : t₁ ∈ Icc (0 : ℝ) 1, chart.symm (0, τ * ε) = γ₂ ⟨t₁, h⟩) ∧
      (∀ h : t₂ ∈ Icc (0 : ℝ) 1, chart.symm (0, -τ * ε) = γ₂ ⟨t₂, h⟩) ∧
      (∀ z ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, z.1 ≠ 0 → z.2 ≠ 0 →
        chart.symm z ∉ γ₁ '' Icc (0 : unitInterval) 1 ∧
        chart.symm z ∉ γ₂ '' Icc (0 : unitInterval) 1) ∧
      (∀ s : unitInterval, (s : ℝ) < s₁ → γ₁ s ∉ K) ∧
      (∀ s : unitInterval, s₂ < (s : ℝ) → γ₁ s ∉ K) ∧
      (∀ t : unitInterval, (t : ℝ) < t₁ → γ₂ t ∉ K) ∧
      (∀ t : unitInterval, t₂ < (t : ℝ) → γ₂ t ∉ K) ∧
      γ₁ ⟨s₀, ⟨hs₀.1.le, hs₀.2.le⟩⟩ ∈ K ∧
      chart (γ₁ ⟨s₀, ⟨hs₀.1.le, hs₀.2.le⟩⟩) = (0, 0) := by
  obtain ⟨chart, hp_src, hp0, hA, hB⟩ := hcross
  set p := γ₁ ⟨s₀, ⟨hs₀.1.le, hs₀.2.le⟩⟩
  let f₁ : ℝ → Plane := fun s => γ₁ (Set.projIcc 0 1 zero_le_one s)
  let f₂ : ℝ → Plane := fun t => γ₂ (Set.projIcc 0 1 zero_le_one t)
  have hf₁_cont : Continuous f₁ := γ₁.continuous.comp continuous_projIcc
  have hf₂_cont : Continuous f₂ := γ₂.continuous.comp continuous_projIcc
  have hf₁_s₀ : f₁ s₀ = p := by
    dsimp [f₁, p]; congr 1; exact Set.projIcc_of_mem zero_le_one ⟨hs₀.1.le, hs₀.2.le⟩
  have hf₂_t₀ : f₂ t₀ = p := by
    dsimp only [f₂]; rw [heq]; congr 1; exact Set.projIcc_of_mem zero_le_one ⟨ht₀.1.le, ht₀.2.le⟩
  have hnhds₁ : ∀ᶠ s in 𝓝 s₀, f₁ s ∈ chart.source :=
    hf₁_cont.continuousAt.eventually (by rw [hf₁_s₀]; exact chart.open_source.mem_nhds hp_src)
  have hnhds₂ : ∀ᶠ t in 𝓝 t₀, f₂ t ∈ chart.source :=
    hf₂_cont.continuousAt.eventually (by rw [hf₂_t₀]; exact chart.open_source.mem_nhds hp_src)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hnhds₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hnhds₂
  set δ := min (min (δ₁ / 2) (δ₂ / 2))
    (min (min (s₀ / 2) ((1 - s₀) / 2)) (min (t₀ / 2) ((1 - t₀) / 2)))
  have hδ_pos : 0 < δ := by
    have : 0 < s₀ := hs₀.1
    have : 0 < 1 - s₀ := sub_pos.mpr hs₀.2
    have : 0 < t₀ := ht₀.1
    have : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    positivity
  have hs_sub : Icc (s₀ - δ) (s₀ + δ) ⊆ Ioo (0 : ℝ) 1 := by
    intro s ⟨h1, h2⟩
    have hs1 : δ ≤ s₀ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 : δ ≤ (1 - s₀) / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have ht_sub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo (0 : ℝ) 1 := by
    intro t ⟨h1, h2⟩
    have ht1 : δ ≤ t₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht2 : δ ≤ (1 - t₀) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hf₁_src : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), f₁ s ∈ chart.source := by
    intro s hs; apply hδ₁; rw [Real.dist_eq, abs_lt]
    have hle : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf₂_src : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f₂ t ∈ chart.source := by
    intro t ht; apply hδ₂; rw [Real.dist_eq, abs_lt]
    have hle : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let out₁ : Set Plane := f₁ '' (Icc 0 (s₀ - δ) ∪ Icc (s₀ + δ) 1)
  let out₂ : Set Plane := f₂ '' (Icc 0 (t₀ - δ) ∪ Icc (t₀ + δ) 1)
  have hout₁_closed : IsClosed out₁ :=
    ((isCompact_Icc.union isCompact_Icc).image hf₁_cont).isClosed
  have hout₂_closed : IsClosed out₂ :=
    ((isCompact_Icc.union isCompact_Icc).image hf₂_cont).isClosed
  have hp_not1 : p ∉ out₁ := by
    rintro ⟨s, hs, hse⟩
    have hs01 : s ∈ Icc (0 : ℝ) 1 := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith [hs₀.2]⟩
      · exact ⟨by linarith [hs₀.1], h2⟩
    have hproj := congrArg Subtype.val (hγ₁ (hse.trans hf₁_s₀.symm))
    rw [Set.projIcc_of_mem zero_le_one hs01, Set.projIcc_of_mem zero_le_one ⟨hs₀.1.le, hs₀.2.le⟩] at hproj
    rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  have hp_not2 : p ∉ out₂ := by
    rintro ⟨t, ht, hte⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith [ht₀.2]⟩
      · exact ⟨by linarith [ht₀.1], h2⟩
    have hproj := congrArg Subtype.val (hγ₂ (hte.trans hf₂_t₀.symm))
    rw [Set.projIcc_of_mem zero_le_one ht01, Set.projIcc_of_mem zero_le_one ⟨ht₀.1.le, ht₀.2.le⟩] at hproj
    rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  let V : Set Plane := U ∩ chart.source ∩ out₁ᶜ ∩ out₂ᶜ
  have hV_open : IsOpen V :=
    ((hU.inter chart.open_source).inter hout₁_closed.isOpen_compl).inter hout₂_closed.isOpen_compl
  have hpV : p ∈ V := ⟨⟨⟨hpU, hp_src⟩, hp_not1⟩, hp_not2⟩
  have h0_tgt : (0, 0) ∈ chart.target := by rw [← hp0]; exact chart.map_source hp_src
  have hsymm_cont : ContinuousAt chart.symm (0, 0) :=
    chart.continuousOn_symm.continuousAt (chart.open_target.mem_nhds h0_tgt)
  have hsymm_0 : chart.symm (0, 0) = p := by rw [← hp0, chart.left_inv hp_src]
  have hpreV : ∀ᶠ z in 𝓝 (0, 0), z ∈ chart.target ∧ chart.symm z ∈ V :=
    Filter.inter_mem (chart.open_target.mem_nhds h0_tgt)
      (hsymm_cont.eventually (by rw [hsymm_0]; exact hV_open.mem_nhds hpV))
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.eventually_nhds_iff.mp hpreV
  let u : ℝ → ℝ := fun s => (chart (f₁ s)).1
  let v : ℝ → ℝ := fun t => (chart (f₂ t)).2
  have hchart_f₁ : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), chart (f₁ s) = (u s, 0) := by
    intro s hs
    have hs01 := hs_sub hs
    have hmemA : f₁ s ∈ γ₁ '' Ioo (0 : unitInterval) 1 := by
      refine ⟨⟨s, ⟨hs01.1.le, hs01.2.le⟩⟩, ⟨hs01.1, hs01.2⟩, ?_⟩
      dsimp [f₁]; congr 1; exact (Set.projIcc_of_mem zero_le_one ⟨hs01.1.le, hs01.2.le⟩).symm
    have hmem : chart (f₁ s) ∈ chart.target ∩ {z : Plane | z.2 = 0} := by
      rw [← hA]; exact ⟨f₁ s, ⟨hf₁_src s hs, hmemA⟩, rfl⟩
    exact Prod.ext rfl hmem.2
  have hchart_f₂ : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), chart (f₂ t) = (0, v t) := by
    intro t ht
    have ht01 := ht_sub ht
    have hmemB : f₂ t ∈ γ₂ '' Ioo (0 : unitInterval) 1 := by
      refine ⟨⟨t, ⟨ht01.1.le, ht01.2.le⟩⟩, ⟨ht01.1, ht01.2⟩, ?_⟩
      dsimp [f₂]; congr 1; exact (Set.projIcc_of_mem zero_le_one ⟨ht01.1.le, ht01.2.le⟩).symm
    have hmem : chart (f₂ t) ∈ chart.target ∩ {z : Plane | z.1 = 0} := by
      rw [← hB]; exact ⟨f₂ t, ⟨hf₂_src t ht, hmemB⟩, rfl⟩
    exact Prod.ext hmem.2 rfl
  have hu_cont : ContinuousOn u (Icc (s₀ - δ) (s₀ + δ)) :=
    continuous_fst.comp_continuousOn (chart.continuousOn.comp hf₁_cont.continuousOn hf₁_src)
  have hv_cont : ContinuousOn v (Icc (t₀ - δ) (t₀ + δ)) :=
    continuous_snd.comp_continuousOn (chart.continuousOn.comp hf₂_cont.continuousOn hf₂_src)
  have hu_inj : InjOn u (Icc (s₀ - δ) (s₀ + δ)) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    have hch : chart (f₁ s₁) = chart (f₁ s₂) := by
      rw [hchart_f₁ s₁ hs₁, hchart_f₁ s₂ hs₂, hEq]
    have hf_eq := chart.injOn (hf₁_src s₁ hs₁) (hf₁_src s₂ hs₂) hch
    have hproj := congrArg Subtype.val (hγ₁ hf_eq)
    rw [Set.projIcc_of_mem zero_le_one ⟨(hs_sub hs₁).1.le, (hs_sub hs₁).2.le⟩,
        Set.projIcc_of_mem zero_le_one ⟨(hs_sub hs₂).1.le, (hs_sub hs₂).2.le⟩] at hproj
    exact hproj
  have hv_inj : InjOn v (Icc (t₀ - δ) (t₀ + δ)) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have hch : chart (f₂ t₁) = chart (f₂ t₂) := by
      rw [hchart_f₂ t₁ ht₁, hchart_f₂ t₂ ht₂, hEq]
    have hf_eq := chart.injOn (hf₂_src t₁ ht₁) (hf₂_src t₂ ht₂) hch
    have hproj := congrArg Subtype.val (hγ₂ hf_eq)
    rw [Set.projIcc_of_mem zero_le_one ⟨(ht_sub ht₁).1.le, (ht_sub ht₁).2.le⟩,
        Set.projIcc_of_mem zero_le_one ⟨(ht_sub ht₂).1.le, (ht_sub ht₂).2.le⟩] at hproj
    exact hproj
  have hu0 : u s₀ = 0 := by dsimp [u]; rw [hf₁_s₀, hp0]
  have hv0 : v t₀ = 0 := by dsimp [v]; rw [hf₂_t₀, hp0]
  have hne_u1 : u (s₀ - δ) ≠ 0 := fun h => by
    have := hu_inj ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (h.trans hu0.symm); linarith
  have hne_u2 : u (s₀ + δ) ≠ 0 := fun h => by
    have := hu_inj ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩ (h.trans hu0.symm); linarith
  have hne_v1 : v (t₀ - δ) ≠ 0 := fun h => by
    have := hv_inj ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (h.trans hv0.symm); linarith
  have hne_v2 : v (t₀ + δ) ≠ 0 := fun h => by
    have := hv_inj ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩ (h.trans hv0.symm); linarith
  set ε := min (ε₀ / 2) (min (min |u (s₀ - δ)| |u (s₀ + δ)|) (min |v (t₀ - δ)| |v (t₀ + δ)|))
  have hε_pos : 0 < ε := by
    have : 0 < |u (s₀ - δ)| := abs_pos.mpr hne_u1
    have : 0 < |u (s₀ + δ)| := abs_pos.mpr hne_u2
    have : 0 < |v (t₀ - δ)| := abs_pos.mpr hne_v1
    have : 0 < |v (t₀ + δ)| := abs_pos.mpr hne_v2
    positivity
  have hsq_prop : ∀ z ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, z ∈ chart.target ∧ chart.symm z ∈ V := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply hε₀
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    have hle : ε ≤ ε₀ / 2 := min_le_left _ _
    exact max_lt (by rw [abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
                 (by rw [abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  obtain ⟨s₁, s₂, hs1_ge, hs1_lt, hs2_gt, hs2_le, _, hux⟩ :=
    continuous_injOn_subinterval_hits hδ_pos hε_pos hu_cont hu_inj hu0
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨t₁, t₂, ht1_ge, ht1_lt, ht2_gt, ht2_le, _, hvy⟩ :=
    continuous_injOn_subinterval_hits hδ_pos hε_pos hv_cont hv_inj hv0
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hout_u := continuous_injOn_outside_interval hδ_pos hε_pos hu_cont hu_inj hu0
    hs1_ge hs1_lt hs2_gt hs2_le hux
  have hout_v := continuous_injOn_outside_interval hδ_pos hε_pos hv_cont hv_inj hv0
    ht1_ge ht1_lt ht2_gt ht2_le hvy
  have hs1_01 := hs_sub ⟨hs1_ge, by linarith⟩
  have hs2_01 := hs_sub ⟨by linarith, hs2_le⟩
  have ht1_01 := ht_sub ⟨ht1_ge, by linarith⟩
  have ht2_01 := ht_sub ⟨by linarith, ht2_le⟩
  let σ : ℝ := if u s₁ = ε then 1 else -1
  let τ : ℝ := if v t₁ = ε then 1 else -1
  have hσ_pm : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hτ_pm : τ = 1 ∨ τ = -1 := by dsimp [τ]; split_ifs <;> simp
  have hu_s1 : u s₁ = σ * ε := by
    dsimp [σ]; rcases hux with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [if_neg (by linarith)]; linarith
    · rw [if_pos h1]; linarith
  have hu_s2 : u s₂ = -σ * ε := by
    dsimp [σ]; rcases hux with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_neg (by linarith)]; linarith
    · rw [if_pos h1]; linarith
  have hv_t1 : v t₁ = τ * ε := by
    dsimp [τ]; rcases hvy with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [if_neg (by linarith)]; linarith
    · rw [if_pos h1]; linarith
  have hv_t2 : v t₂ = -τ * ε := by
    dsimp [τ]; rcases hvy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_neg (by linarith)]; linarith
    · rw [if_pos h1]; linarith
  have hsq_tgt : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ chart.target := fun z hz => (hsq_prop z hz).1
  refine ⟨chart, ε, s₁, s₂, t₁, t₂, σ, τ, hε_pos,
    hs1_01.1, hs1_lt, hs2_gt, hs2_01.2, ht1_01.1, ht1_lt, ht2_gt, ht2_01.2,
    hσ_pm, hτ_pm, hsq_tgt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (hsq_prop z hz).2.1.1.1
  · rintro _ ⟨z, hz, rfl⟩; exact (hsq_prop z hz).2.1.1.2
  · exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (chart.continuousOn_symm.mono hsq_tgt)
  · intro _
    have h1 := hchart_f₁ s₁ ⟨hs1_ge, by linarith⟩
    have hf1 : f₁ s₁ = γ₁ ⟨s₁, ⟨hs1_01.1.le, hs1_01.2.le⟩⟩ := by
      dsimp [f₁]; congr 1; exact Set.projIcc_of_mem zero_le_one ⟨hs1_01.1.le, hs1_01.2.le⟩
    rw [← hu_s1, ← h1, chart.left_inv (hf₁_src s₁ ⟨hs1_ge, by linarith⟩), hf1]
  · intro _
    have h2 := hchart_f₁ s₂ ⟨by linarith, hs2_le⟩
    have hf2 : f₁ s₂ = γ₁ ⟨s₂, ⟨hs2_01.1.le, hs2_01.2.le⟩⟩ := by
      dsimp [f₁]; congr 1; exact Set.projIcc_of_mem zero_le_one ⟨hs2_01.1.le, hs2_01.2.le⟩
    rw [← hu_s2, ← h2, chart.left_inv (hf₁_src s₂ ⟨by linarith, hs2_le⟩), hf2]
  · intro _
    have h1 := hchart_f₂ t₁ ⟨ht1_ge, by linarith⟩
    have hf1 : f₂ t₁ = γ₂ ⟨t₁, ⟨ht1_01.1.le, ht1_01.2.le⟩⟩ := by
      dsimp [f₂]; congr 1; exact Set.projIcc_of_mem zero_le_one ⟨ht1_01.1.le, ht1_01.2.le⟩
    rw [← hv_t1, ← h1, chart.left_inv (hf₂_src t₁ ⟨ht1_ge, by linarith⟩), hf1]
  · intro _
    have h2 := hchart_f₂ t₂ ⟨by linarith, ht2_le⟩
    have hf2 : f₂ t₂ = γ₂ ⟨t₂, ⟨ht2_01.1.le, ht2_01.2.le⟩⟩ := by
      dsimp [f₂]; congr 1; exact Set.projIcc_of_mem zero_le_one ⟨ht2_01.1.le, ht2_01.2.le⟩
    rw [← hv_t2, ← h2, chart.left_inv (hf₂_src t₂ ⟨by linarith, ht2_le⟩), hf2]
  · intro z hz hz1 hz2
    have hmemV := (hsq_prop z hz).2
    have hnot1 : chart.symm z ∉ out₁ := hmemV.1.2
    have hnot2 : chart.symm z ∉ out₂ := hmemV.2
    constructor
    · rintro ⟨s, _, hse⟩
      have hsf : f₁ (s : ℝ) = chart.symm z := by
        dsimp [f₁]; rw [Set.projIcc_of_mem zero_le_one s.2]; exact hse
      by_cases hs_in : (s : ℝ) ∈ Icc (s₀ - δ) (s₀ + δ)
      · have hch := hchart_f₁ (s : ℝ) hs_in
        rw [hsf, chart.right_inv (hsq_tgt hz)] at hch
        exact hz2 (congrArg Prod.snd hch)
      · apply hnot1
        refine ⟨(s : ℝ), ?_, hsf⟩
        by_cases hl : (s : ℝ) ≤ s₀ - δ
        · exact Or.inl ⟨s.2.1, hl⟩
        · exact Or.inr ⟨by rcases not_and_or.mp hs_in with h | h <;> linarith, s.2.2⟩
    · rintro ⟨t, _, hte⟩
      have htf : f₂ (t : ℝ) = chart.symm z := by
        dsimp [f₂]; rw [Set.projIcc_of_mem zero_le_one t.2]; exact hte
      by_cases ht_in : (t : ℝ) ∈ Icc (t₀ - δ) (t₀ + δ)
      · have hch := hchart_f₂ (t : ℝ) ht_in
        rw [htf, chart.right_inv (hsq_tgt hz)] at hch
        exact hz1 (congrArg Prod.fst hch)
      · apply hnot2
        refine ⟨(t : ℝ), ?_, htf⟩
        by_cases hl : (t : ℝ) ≤ t₀ - δ
        · exact Or.inl ⟨t.2.1, hl⟩
        · exact Or.inr ⟨by rcases not_and_or.mp ht_in with h | h <;> linarith, t.2.2⟩
  · intro s hs ⟨z, hz, hze⟩
    have hsf : f₁ (s : ℝ) = chart.symm z := by
      dsimp [f₁]; rw [Set.projIcc_of_mem zero_le_one s.2]; exact hze.symm
    by_cases hl : (s : ℝ) ≤ s₀ - δ
    · exact (hsq_prop z hz).2.1.2 ⟨(s : ℝ), Or.inl ⟨s.2.1, hl⟩, hsf⟩
    · have hgt := hout_u.1 (s : ℝ) ⟨le_of_not_ge hl, hs⟩
      have hch := hchart_f₁ (s : ℝ) ⟨le_of_not_ge hl, by linarith⟩
      rw [hsf, chart.right_inv (hsq_tgt hz)] at hch
      have hz1 : z.1 = u (s : ℝ) := by rw [hch]
      have habs : |u (s : ℝ)| ≤ ε := by rw [← hz1]; exact abs_le.mpr hz.1
      linarith
  · intro s hs ⟨z, hz, hze⟩
    have hsf : f₁ (s : ℝ) = chart.symm z := by
      dsimp [f₁]; rw [Set.projIcc_of_mem zero_le_one s.2]; exact hze.symm
    by_cases hr : s₀ + δ ≤ (s : ℝ)
    · exact (hsq_prop z hz).2.1.2 ⟨(s : ℝ), Or.inr ⟨hr, s.2.2⟩, hsf⟩
    · have hgt := hout_u.2 (s : ℝ) ⟨hs, le_of_not_ge hr⟩
      have hch := hchart_f₁ (s : ℝ) ⟨by linarith, le_of_not_ge hr⟩
      rw [hsf, chart.right_inv (hsq_tgt hz)] at hch
      have hz1 : z.1 = u (s : ℝ) := by rw [hch]
      have habs : |u (s : ℝ)| ≤ ε := by rw [← hz1]; exact abs_le.mpr hz.1
      linarith
  · intro t ht ⟨z, hz, hze⟩
    have htf : f₂ (t : ℝ) = chart.symm z := by
      dsimp [f₂]; rw [Set.projIcc_of_mem zero_le_one t.2]; exact hze.symm
    by_cases hl : (t : ℝ) ≤ t₀ - δ
    · exact (hsq_prop z hz).2.2 ⟨(t : ℝ), Or.inl ⟨t.2.1, hl⟩, htf⟩
    · have hgt := hout_v.1 (t : ℝ) ⟨le_of_not_ge hl, ht⟩
      have hch := hchart_f₂ (t : ℝ) ⟨le_of_not_ge hl, by linarith⟩
      rw [htf, chart.right_inv (hsq_tgt hz)] at hch
      have hz2 : z.2 = v (t : ℝ) := by rw [hch]
      have habs : |v (t : ℝ)| ≤ ε := by rw [← hz2]; exact abs_le.mpr hz.2
      linarith
  · intro t ht ⟨z, hz, hze⟩
    have htf : f₂ (t : ℝ) = chart.symm z := by
      dsimp [f₂]; rw [Set.projIcc_of_mem zero_le_one t.2]; exact hze.symm
    by_cases hr : t₀ + δ ≤ (t : ℝ)
    · exact (hsq_prop z hz).2.2 ⟨(t : ℝ), Or.inr ⟨hr, t.2.2⟩, htf⟩
    · have hgt := hout_v.2 (t : ℝ) ⟨ht, le_of_not_ge hr⟩
      have hch := hchart_f₂ (t : ℝ) ⟨by linarith, le_of_not_ge hr⟩
      rw [htf, chart.right_inv (hsq_tgt hz)] at hch
      have hz2 : z.2 = v (t : ℝ) := by rw [hch]
      have habs : |v (t : ℝ)| ≤ ε := by rw [← hz2]; exact abs_le.mpr hz.2
      linarith
  · exact ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hsymm_0⟩
  · exact hp0

/-! ### Helper for splicing a corner path through a crossing box -/

lemma build_corner_path {a₁ b₁ a₂ b₂ : Plane}
    (γ₁ : Path a₁ b₁) (γ₂ : Path a₂ b₂)
    (hγ₁ : Function.Injective γ₁) (hγ₂ : Function.Injective γ₂)
    (chart : OpenPartialHomeomorph Plane Plane) {ε a b : ℝ}
    (hε : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {zA zB : Plane} (hzA : zA ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε) (hzB : zB ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε)
    (hzA_eq : chart.symm zA = γ₁ ⟨a, ⟨ha0.le, ha1.le⟩⟩)
    (hzB_eq : chart.symm zB = γ₂ ⟨b, ⟨hb0.le, hb1.le⟩⟩)
    (hsq_tgt : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ chart.target)
    (hdiag_ne : ∀ x ∈ Ioo (0 : ℝ) 1,
      ((1 - x) * zA.1 + x * zB.1) ≠ 0 ∧ ((1 - x) * zA.2 + x * zB.2) ≠ 0)
    (hdiag_disj : ∀ z ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, z.1 ≠ 0 → z.2 ≠ 0 →
      chart.symm z ∉ γ₁ '' Icc (0 : unitInterval) 1 ∧
      chart.symm z ∉ γ₂ '' Icc (0 : unitInterval) 1)
    (hdisj_ab : Disjoint (γ₁ '' {s : unitInterval | (s : ℝ) ≤ a})
                         (γ₂ '' {t : unitInterval | b ≤ (t : ℝ)}))
    (hout_a : ∀ s : unitInterval, (s : ℝ) < a → γ₁ s ∉ chart.symm '' (Icc (-ε) ε ×ˢ Icc (-ε) ε))
    (hout_b : ∀ t : unitInterval, b < (t : ℝ) → γ₂ t ∉ chart.symm '' (Icc (-ε) ε ×ˢ Icc (-ε) ε))
    (hzAB_ne : zA ≠ zB) :
    ∃ γ : Path a₁ b₂,
      Function.Injective γ ∧
      let K : Set Plane := chart.symm '' (Icc (-ε) ε ×ˢ Icc (-ε) ε)
      let seg : Set Plane := (fun x : ℝ => chart.symm ((1 - x) * zA.1 + x * zB.1, (1 - x) * zA.2 + x * zB.2)) '' Ioo 0 1
      seg ⊆ K ∧
      γ '' Ioo (0 : unitInterval) 1 =
        (γ₁ '' {s : unitInterval | (0 : ℝ) < (s : ℝ) ∧ (s : ℝ) ≤ a}) ∪ seg ∪
        (γ₂ '' {t : unitInterval | b ≤ (t : ℝ) ∧ (t : ℝ) < 1}) ∧
      γ '' Ioo (0 : unitInterval) 1 ∩ K =
        (fun x : ℝ => chart.symm ((1 - x) * zA.1 + x * zB.1, (1 - x) * zA.2 + x * zB.2)) '' Icc 0 1 ∧
      γ '' Ioo (0 : unitInterval) 1 ∩ Kᶜ =
        (γ₁ '' {s : unitInterval | (0 : ℝ) < (s : ℝ) ∧ (s : ℝ) < a}) ∪
        (γ₂ '' {t : unitInterval | b < (t : ℝ) ∧ (t : ℝ) < 1}) := by
  let f₁ : ℝ → Plane := fun x => γ₁ (Set.projIcc 0 1 zero_le_one (x * a))
  let c : ℝ → Plane := fun x => ((1 - x) * zA.1 + x * zB.1, (1 - x) * zA.2 + x * zB.2)
  let f₂ : ℝ → Plane := fun x => chart.symm (c x)
  let f₃ : ℝ → Plane := fun x => γ₂ (Set.projIcc 0 1 zero_le_one (b + x * (1 - b)))
  have hc_maps : MapsTo c (Icc (0 : ℝ) 1) (Icc (-ε) ε ×ˢ Icc (-ε) ε) := by
    intro x ⟨hx0, hx1⟩
    exact ⟨⟨by nlinarith [hzA.1.1, hzB.1.1], by nlinarith [hzA.1.2, hzB.1.2]⟩,
           ⟨by nlinarith [hzA.2.1, hzB.2.1], by nlinarith [hzA.2.2, hzB.2.2]⟩⟩
  have hf1_cont : ContinuousOn f₁ (Icc 0 1) :=
    (γ₁.continuous.comp (continuous_projIcc.comp (continuous_id.mul continuous_const))).continuousOn
  have hf2_cont : ContinuousOn f₂ (Icc 0 1) :=
    chart.continuousOn_symm.comp (by fun_prop) (fun x hx => hsq_tgt (hc_maps hx))
  have hf3_cont : ContinuousOn f₃ (Icc 0 1) :=
    (γ₂.continuous.comp (continuous_projIcc.comp (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
  have hf1_0 : f₁ 0 = a₁ := by
    dsimp [f₁]; rw [zero_mul, Set.projIcc_left]; exact γ₁.source
  have hf12 : f₁ 1 = f₂ 0 := by
    dsimp [f₁, f₂, c]; rw [one_mul, Set.projIcc_of_mem zero_le_one ⟨ha0.le, ha1.le⟩]
    simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hzA_eq.symm
  have hf23 : f₂ 1 = f₃ 0 := by
    dsimp [f₂, f₃, c]; rw [zero_mul, add_zero, Set.projIcc_of_mem zero_le_one ⟨hb0.le, hb1.le⟩]
    simp only [sub_self, zero_mul, one_mul, zero_add]; exact hzB_eq
  have hf3_1 : f₃ 1 = b₂ := by
    dsimp [f₃]; rw [one_mul, add_sub_cancel, Set.projIcc_right]; exact γ₂.target
  have hf1_inj : InjOn f₁ (Icc 0 1) := by
    intro x hx y hy hEq
    have := congrArg Subtype.val (hγ₁ hEq)
    rw [Set.projIcc_of_mem zero_le_one ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
        Set.projIcc_of_mem zero_le_one ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩] at this
    exact mul_right_cancel₀ ha0.ne' this
  have hf2_inj : InjOn f₂ (Ioo 0 1) := by
    intro x hx y hy hEq
    have hceq := chart.symm.injOn (hsq_tgt (hc_maps ⟨hx.1.le, hx.2.le⟩))
      (hsq_tgt (hc_maps ⟨hy.1.le, hy.2.le⟩)) hEq
    have h1 : (y - x) * (zB.1 - zA.1) = 0 := by linarith [congrArg Prod.fst hceq]
    have h2 : (y - x) * (zB.2 - zA.2) = 0 := by linarith [congrArg Prod.snd hceq]
    by_contra hxy
    have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have h1' : zA.1 = zB.1 := by linarith [(mul_eq_zero.mp h1).resolve_left hne]
    have h2' : zA.2 = zB.2 := by linarith [(mul_eq_zero.mp h2).resolve_left hne]
    exact hzAB_ne (Prod.ext h1' h2')
  have hf3_inj : InjOn f₃ (Icc 0 1) := by
    intro x hx y hy hEq
    have := congrArg Subtype.val (hγ₂ hEq)
    rw [Set.projIcc_of_mem zero_le_one ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
        Set.projIcc_of_mem zero_le_one ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩] at this
    have h1b : 1 - b ≠ 0 := by linarith
    exact mul_right_cancel₀ h1b (by linarith)
  have hf1_img : f₁ '' Icc 0 1 = γ₁ '' {s : unitInterval | (s : ℝ) ≤ a} := by
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x * a, ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩⟩, by change x * a ≤ a; nlinarith [hx.2], ?_⟩
      dsimp [f₁]; congr 1; exact (Set.projIcc_of_mem zero_le_one ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩).symm
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(s : ℝ) / a, ⟨div_nonneg s.2.1 ha0.le, (div_le_one ha0).mpr hs⟩, ?_⟩
      dsimp [f₁]; rw [div_mul_cancel₀ _ ha0.ne', Set.projIcc_of_mem zero_le_one s.2]
  have hf3_img : f₃ '' Icc 0 1 = γ₂ '' {t : unitInterval | b ≤ (t : ℝ)} := by
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨b + x * (1 - b), ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩⟩,
        by change b ≤ b + x * (1 - b); nlinarith [hx.1], ?_⟩
      dsimp [f₃]; congr 1; exact (Set.projIcc_of_mem zero_le_one ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩).symm
    · rintro ⟨t, ht, rfl⟩
      have h1b : 0 < 1 - b := by linarith
      refine ⟨((t : ℝ) - b) / (1 - b), ⟨div_nonneg (sub_nonneg.mpr ht) h1b.le,
        (div_le_one h1b).mpr (by linarith [t.2.2])⟩, ?_⟩
      dsimp [f₃]; rw [div_mul_cancel₀ _ h1b.ne', add_sub_cancel, Set.projIcc_of_mem zero_le_one t.2]
  have hd13 : Disjoint (f₁ '' Icc 0 1) (f₃ '' Icc 0 1) := by rw [hf1_img, hf3_img]; exact hdisj_ab
  have hd21 : Disjoint (f₂ '' Ioo 0 1) (f₁ '' Icc 0 1) := by
    rw [hf1_img, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨s, _, hs⟩
    have hd := hdiag_disj (c x) (hc_maps ⟨hx.1.le, hx.2.le⟩) (hdiag_ne x hx).1 (hdiag_ne x hx).2
    exact hd.1 ⟨s, ⟨s.2.1, s.2.2⟩, hs⟩
  have hd23 : Disjoint (f₂ '' Ioo 0 1) (f₃ '' Icc 0 1) := by
    rw [hf3_img, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨t, _, ht⟩
    have hd := hdiag_disj (c x) (hc_maps ⟨hx.1.le, hx.2.le⟩) (hdiag_ne x hx).1 (hdiag_ne x hx).2
    exact hd.2 ⟨t, ⟨t.2.1, t.2.2⟩, ht⟩
  let γ := spliceThree f₁ f₂ f₃ hf1_cont hf2_cont hf3_cont hf1_0 hf12 hf23 hf3_1
  have hf1_ioc : f₁ '' Ioc 0 1 = γ₁ '' {s : unitInterval | (0 : ℝ) < (s : ℝ) ∧ (s : ℝ) ≤ a} := by
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x * a, ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩⟩,
        ⟨by change (0 : ℝ) < x * a; nlinarith [hx.1], by change x * a ≤ a; nlinarith [hx.2]⟩, ?_⟩
      dsimp [f₁]; congr 1; exact (Set.projIcc_of_mem zero_le_one ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩).symm
    · rintro ⟨s, ⟨hs0, hsa⟩, rfl⟩
      refine ⟨(s : ℝ) / a, ⟨div_pos hs0 ha0, (div_le_one ha0).mpr hsa⟩, ?_⟩
      dsimp [f₁]; rw [div_mul_cancel₀ _ ha0.ne', Set.projIcc_of_mem zero_le_one s.2]
  have hf3_ico : f₃ '' Ico 0 1 = γ₂ '' {t : unitInterval | b ≤ (t : ℝ) ∧ (t : ℝ) < 1} := by
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨b + x * (1 - b), ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩⟩,
        ⟨by change b ≤ b + x * (1 - b); nlinarith [hx.1],
         by change b + x * (1 - b) < 1; nlinarith [hx.2]⟩, ?_⟩
      dsimp [f₃]; congr 1; exact (Set.projIcc_of_mem zero_le_one ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩).symm
    · rintro ⟨t, ⟨hbt, ht1⟩, rfl⟩
      have h1b : 0 < 1 - b := by linarith
      refine ⟨((t : ℝ) - b) / (1 - b), ⟨div_nonneg (by linarith) h1b.le,
        (div_lt_one h1b).mpr (by linarith)⟩, ?_⟩
      dsimp [f₃]; rw [div_mul_cancel₀ _ h1b.ne', add_sub_cancel, Set.projIcc_of_mem zero_le_one t.2]
  have hint : γ '' Ioo (0 : unitInterval) 1 =
      (γ₁ '' {s : unitInterval | (0 : ℝ) < (s : ℝ) ∧ (s : ℝ) ≤ a}) ∪
      f₂ '' Ioo 0 1 ∪
      (γ₂ '' {t : unitInterval | b ≤ (t : ℝ) ∧ (t : ℝ) < 1}) := by
    rw [spliceThree_interior, hf1_ioc, hf3_ico]
  have hseg_sub : f₂ '' Ioo 0 1 ⊆ chart.symm '' (Icc (-ε) ε ×ˢ Icc (-ε) ε) := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨c x, hc_maps ⟨hx.1.le, hx.2.le⟩, rfl⟩
  refine ⟨γ, spliceThree_injective hf1_cont hf2_cont hf3_cont hf1_0 hf12 hf23 hf3_1
    hf1_inj hf2_inj hf3_inj hd13 hd21 hd23, hseg_sub, hint, ?_, ?_⟩
  · ext p; rw [hint]
    constructor
    · rintro ⟨((⟨s, ⟨hs0, hsa⟩, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨t, ⟨hbt, ht1⟩, rfl⟩), hpK⟩
      · have hseq : (s : ℝ) = a := le_antisymm hsa (not_lt.mp fun hlt => hout_a s hlt hpK)
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        dsimp [c]; simp only [sub_zero, one_mul, zero_mul, add_zero]
        rw [hzA_eq]; congr 1; exact Subtype.ext hseq.symm
      · exact ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩
      · have hteq : (t : ℝ) = b := le_antisymm (not_lt.mp fun hlt => hout_b t hlt hpK) hbt
        refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        dsimp [c]; simp only [sub_self, zero_mul, one_mul, zero_add]
        rw [hzB_eq]; congr 1; exact Subtype.ext hteq.symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ⟨c x, hc_maps hx, rfl⟩⟩
      by_cases hx0 : x = 0
      · subst hx0; left; left
        refine ⟨⟨a, ⟨ha0.le, ha1.le⟩⟩, ⟨ha0, le_rfl⟩, ?_⟩
        dsimp [c]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hzA_eq.symm
      · by_cases hx1 : x = 1
        · subst hx1; right
          refine ⟨⟨b, ⟨hb0.le, hb1.le⟩⟩, ⟨le_rfl, hb1⟩, ?_⟩
          dsimp [c]; simp only [sub_self, zero_mul, one_mul, zero_add]; exact hzB_eq.symm
        · left; right
          exact ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩, rfl⟩
  · ext p; rw [hint]
    constructor
    · rintro ⟨((⟨s, ⟨hs0, hsa⟩, rfl⟩ | hp2) | ⟨t, ⟨hbt, ht1⟩, rfl⟩), hpnotK⟩
      · left
        have hlt : (s : ℝ) < a := lt_of_le_of_ne hsa fun heq => by
          apply hpnotK; refine ⟨zA, hzA, ?_⟩; rw [hzA_eq]; congr 1; exact Subtype.ext heq.symm
        exact ⟨s, ⟨hs0, hlt⟩, rfl⟩
      · exact (hpnotK (hseg_sub hp2)).elim
      · right
        have hgt : b < (t : ℝ) := lt_of_le_of_ne hbt fun heq => by
          apply hpnotK; refine ⟨zB, hzB, ?_⟩; rw [hzB_eq]; congr 1; exact Subtype.ext heq
        exact ⟨t, ⟨hgt, ht1⟩, rfl⟩
    · rintro (⟨s, ⟨hs0, hsa⟩, rfl⟩ | ⟨t, ⟨hbt, ht1⟩, rfl⟩)
      · exact ⟨Or.inl (Or.inl ⟨s, ⟨hs0, hsa.le⟩, rfl⟩), hout_a s hsa⟩
      · exact ⟨Or.inr ⟨t, ⟨hbt.le, ht1⟩, rfl⟩, hout_b t hbt⟩

/-! ### Part 2: Adjacent-Crossing Surgery -/

private lemma pm_one_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ ≠ 0 := by
  rcases hσ with rfl | rfl <;> norm_num

private lemma pm_one_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

private lemma pm_one_box_mem {σ ε : ℝ} (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1) :
    (σ * ε, (0 : ℝ)) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε ∧
    (-σ * ε, (0 : ℝ)) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε ∧
    ((0 : ℝ), σ * ε) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε ∧
    ((0 : ℝ), -σ * ε) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := by
  rcases hσ with rfl | rfl <;>
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

private lemma pm_one_diag_ne {σ τ ε x : ℝ} (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ((1 - x) * (σ * ε) + x * 0 ≠ 0 ∧ (1 - x) * 0 + x * (-τ * ε) ≠ 0) ∧
    ((1 - x) * 0 + x * (-σ * ε) ≠ 0 ∧ (1 - x) * (τ * ε) + x * 0 ≠ 0) := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma pm_one_diag_mem {σ τ ε x : ℝ} (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((1 - x) * (σ * ε) + x * 0, (1 - x) * 0 + x * (-τ * ε)) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε ∧
    ((1 - x) * 0 + x * (-σ * ε), (1 - x) * (τ * ε) + x * 0) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
    exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
           ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩⟩

lemma surgery_step {m : ℕ} (D : AdmissibleK m) (hnot : ¬ D.Semisimple) :
    ∃ D' : AdmissibleK m, D'.pos = D.pos ∧ D'.crossings.ncard < D.crossings.ncard := by
  classical
  unfold AdmissibleK.Semisimple at hnot
  push Not at hnot
  obtain ⟨e₀, f₀, hef, hsh, hne_int⟩ := hnot
  have hshared : ∃ v : Fin m, (v = e₀.1.1 ∨ v = e₀.1.2) ∧ (v = f₀.1.1 ∨ v = f₀.1.2) := by
    rcases hsh with h | h | h | h
    · exact ⟨e₀.1.1, Or.inl rfl, Or.inl h⟩
    · exact ⟨e₀.1.1, Or.inl rfl, Or.inr h⟩
    · exact ⟨e₀.1.2, Or.inr rfl, Or.inl h⟩
    · exact ⟨e₀.1.2, Or.inr rfl, Or.inr h⟩
  obtain ⟨v, hv_e, hv_f⟩ := hshared
  let u : Fin m := if v = e₀.1.1 then e₀.1.2 else e₀.1.1
  let w : Fin m := if v = f₀.1.1 then f₀.1.2 else f₀.1.1
  let γ₁ : Path (D.pos v) (D.pos u) :=
    if h : v = e₀.1.1 then
      (D.arc e₀).cast (by rw [h]) (by dsimp [u]; rw [if_pos h])
    else
      (D.arc e₀).symm.cast (by rw [hv_e.resolve_left h]) (by dsimp [u]; rw [if_neg h])
  let γ₂ : Path (D.pos v) (D.pos w) :=
    if h : v = f₀.1.1 then
      (D.arc f₀).cast (by rw [h]) (by dsimp [w]; rw [if_pos h])
    else
      (D.arc f₀).symm.cast (by rw [hv_f.resolve_left h]) (by dsimp [w]; rw [if_neg h])
  have hγ₁_inj : Function.Injective γ₁ := by
    dsimp [γ₁]; split_ifs
    · exact D.arc_inj e₀
    · exact path_symm_injective (D.arc_inj e₀)
  have hγ₂_inj : Function.Injective γ₂ := by
    dsimp [γ₂]; split_ifs
    · exact D.arc_inj f₀
    · exact path_symm_injective (D.arc_inj f₀)
  have hγ₁_int : γ₁ '' Ioo (0 : unitInterval) 1 = D.interior e₀ := by
    dsimp [γ₁, AdmissibleK.interior]; split_ifs
    · rfl
    · exact path_symm_interior (D.arc e₀)
  have hγ₂_int : γ₂ '' Ioo (0 : unitInterval) 1 = D.interior f₀ := by
    dsimp [γ₂, AdmissibleK.interior]; split_ifs
    · rfl
    · exact path_symm_interior (D.arc f₀)
  have hvu : v ≠ u := by
    dsimp [u]; split_ifs with h
    · rw [h]; exact ne_of_lt e₀.2
    · rw [hv_e.resolve_left h]; exact ne_of_gt e₀.2
  have hvw : v ≠ w := by
    dsimp [w]; split_ifs with h
    · rw [h]; exact ne_of_lt f₀.2
    · rw [hv_f.resolve_left h]; exact ne_of_gt f₀.2
  have huw : u ≠ w := by
    intro h
    apply hef
    apply Subtype.ext
    dsimp [u, w] at h
    split_ifs at h with h1 h2 h3
    · exact Prod.ext (h1.symm.trans h2) h
    · have he := e₀.2; have hf := f₀.2; have hvf := hv_f.resolve_left h2
      have h12 : e₀.1.2 = f₀.1.1 := h
      have h21 : f₀.1.2 = e₀.1.1 := hvf.symm.trans h1
      exact absurd (lt_trans (h12 ▸ he) hf) (by rw [h21]; exact lt_irrefl _)
    · have he := e₀.2; have hf := f₀.2; have hve := hv_e.resolve_left h1
      have h12 : e₀.1.1 = f₀.1.2 := h
      have h21 : e₀.1.2 = f₀.1.1 := hve.symm.trans h3
      exact absurd (lt_trans (h12.symm ▸ hf) he) (by rw [h21]; exact lt_irrefl _)
    · exact Prod.ext h ((hv_e.resolve_left h1).symm.trans (hv_f.resolve_left h3))
  let Pset : Set (unitInterval × unitInterval) :=
    {st | st.1 ∈ Ioo 0 1 ∧ st.2 ∈ Ioo 0 1 ∧ γ₁ st.1 = γ₂ st.2}
  have hPset_fin : Pset.Finite := by
    have hinj : Set.InjOn (fun st : unitInterval × unitInterval => γ₁ st.1) Pset := by
      rintro ⟨s1, t1⟩ h1 ⟨s2, t2⟩ h2 hEq
      have hs : s1 = s2 := hγ₁_inj hEq
      subst hs
      exact Prod.ext rfl (hγ₂_inj (h1.2.2.symm.trans h2.2.2))
    have hmaps : MapsTo (fun st : unitInterval × unitInterval => γ₁ st.1) Pset D.crossings := by
      rintro ⟨s, t⟩ ⟨hs, ht, hst⟩
      exact ⟨e₀, f₀, hef, by rw [← hγ₁_int]; exact ⟨s, hs, rfl⟩,
        by rw [← hγ₂_int]; exact ⟨t, ht, hst.symm⟩⟩
    exact Set.Finite.of_finite_image (D.cr_fin.subset hmaps.image_subset) hinj
  have hPset_ne : Pset.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := hne_int
    rw [← hγ₁_int] at hp1; rw [← hγ₂_int] at hp2
    obtain ⟨s, hs, rfl⟩ := hp1; obtain ⟨t, ht, hte⟩ := hp2
    exact ⟨(s, t), hs, ht, hte.symm⟩
  let Pfin : Finset (unitInterval × unitInterval) := hPset_fin.toFinset
  have hPfin_ne : Pfin.Nonempty := hPset_fin.toFinset_nonempty.mpr hPset_ne
  obtain ⟨⟨s₁, t₁⟩, hst1_mem, hst1_min⟩ := Pfin.exists_min_image (fun st => (st.1 : ℝ)) hPfin_ne
  have hst1 : (s₁, t₁) ∈ Pset := (Set.Finite.mem_toFinset _).mp hst1_mem
  have hs1_min : ∀ s t : unitInterval, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 → γ₁ s = γ₂ t → (s₁ : ℝ) ≤ (s : ℝ) :=
    fun s t hs ht h => hst1_min (s, t) ((Set.Finite.mem_toFinset _).mpr ⟨hs, ht, h⟩)
  let Qfin : Finset (unitInterval × unitInterval) :=
    Pfin.filter fun st => (st.2 : ℝ) ≤ (t₁ : ℝ) ∧ (s₁ : ℝ) ≤ (st.1 : ℝ)
  have hQfin_ne : Qfin.Nonempty := ⟨(s₁, t₁), Finset.mem_filter.mpr ⟨hst1_mem, le_rfl, le_rfl⟩⟩
  obtain ⟨⟨s₂, t₂⟩, hst2_mem, hst2_min⟩ := Qfin.exists_min_image (fun st => (st.2 : ℝ)) hQfin_ne
  have hst2_f := Finset.mem_filter.mp hst2_mem
  have hst2 : (s₂, t₂) ∈ Pset := (Set.Finite.mem_toFinset _).mp hst2_f.1
  have ht2_le_t1 : (t₂ : ℝ) ≤ (t₁ : ℝ) := hst2_f.2.1
  have hs1_le_s2 : (s₁ : ℝ) ≤ (s₂ : ℝ) := hst2_f.2.2
  have ht2_min : ∀ s t : unitInterval, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 → γ₁ s = γ₂ t → (t₂ : ℝ) ≤ (t : ℝ) := by
    intro s t hs ht h
    by_cases htl : (t : ℝ) ≤ (t₁ : ℝ)
    · exact hst2_min (s, t) (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hs, ht, h⟩,
        htl, hs1_min s t hs ht h⟩)
    · linarith
  set p := γ₁ s₁
  set q := γ₁ s₂
  have hp_in_cr : p ∈ D.crossings :=
    ⟨e₀, f₀, hef, by rw [← hγ₁_int]; exact ⟨s₁, hst1.1, rfl⟩,
      by rw [← hγ₂_int]; exact ⟨t₁, hst1.2.1, hst1.2.2.symm⟩⟩
  let avoidSet (r : Plane) : Set Plane :=
    ((⋃ v' : Fin m, {D.pos v'}) ∪
     (⋃ g : {g : EdgeK m // g ≠ e₀ ∧ g ≠ f₀}, D.arc g.1 '' Icc (0 : unitInterval) 1) ∪
     (D.crossings \ {r}))ᶜ
  have havoid_open : ∀ r : Plane, IsOpen (avoidSet r) := by
    intro r
    rw [isOpen_compl_iff]
    refine (IsClosed.union ?_ ?_).union ?_
    · exact isClosed_iUnion_of_finite (fun _ => isClosed_singleton)
    · exact isClosed_iUnion_of_finite (fun g => (isCompact_Icc.image (D.arc g.1).continuous).isClosed)
    · exact (D.cr_fin.diff).isClosed
  have havoid_pt : ∀ (s t : unitInterval), s ∈ Ioo 0 1 → t ∈ Ioo 0 1 → γ₁ s = γ₂ t →
      γ₁ s ∈ avoidSet (γ₁ s) := by
    intro s t hs ht hst
    rintro ((h1 | h2) | h3)
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at h1
      obtain ⟨v', hv'⟩ := h1
      exact D.avoids e₀ (γ₁ s) (by change γ₁ s ∈ D.interior e₀; rw [← hγ₁_int]; exact ⟨s, hs, rfl⟩) v' hv'
    · simp only [Set.mem_iUnion, Set.mem_image] at h2
      obtain ⟨⟨g, hg1, hg2⟩, x, hx, hxg⟩ := h2
      by_cases hx0 : x = 0
      · rw [hx0, Path.source] at hxg
        exact D.avoids e₀ (γ₁ s) (by change γ₁ s ∈ D.interior e₀; rw [← hγ₁_int]; exact ⟨s, hs, rfl⟩) g.1.1 hxg.symm
      · by_cases hx1 : x = 1
        · rw [hx1, Path.target] at hxg
          exact D.avoids e₀ (γ₁ s) (by change γ₁ s ∈ D.interior e₀; rw [← hγ₁_int]; exact ⟨s, hs, rfl⟩) g.1.2 hxg.symm
        · have hx_ioo : x ∈ Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
          have he : γ₁ s ∈ D.interior e₀ := by rw [← hγ₁_int]; exact ⟨s, hs, rfl⟩
          have hf : γ₁ s ∈ D.interior f₀ := by rw [← hγ₂_int]; exact ⟨t, ht, hst.symm⟩
          have hg : γ₁ s ∈ D.interior g := ⟨x, hx_ioo, hxg⟩
          exact Set.notMem_empty (γ₁ s) (D.no_triple e₀ f₀ g hef hg2.symm hg1.symm ▸ ⟨⟨he, hf⟩, hg⟩)
    · exact h3.2 rfl
  have hp_cross : crossesAt (γ₁ '' Ioo (0 : unitInterval) 1) (γ₂ '' Ioo (0 : unitInterval) 1) p := by
    rw [hγ₁_int, hγ₂_int]
    exact D.proper e₀ f₀ hef p ⟨by change p ∈ D.interior e₀; rw [← hγ₁_int]; exact ⟨s₁, hst1.1, rfl⟩,
      by change p ∈ D.interior f₀; rw [← hγ₂_int]; exact ⟨t₁, hst1.2.1, hst1.2.2.symm⟩⟩
  have hq_cross : crossesAt (γ₁ '' Ioo (0 : unitInterval) 1) (γ₂ '' Ioo (0 : unitInterval) 1) q := by
    rw [hγ₁_int, hγ₂_int]
    exact D.proper e₀ f₀ hef q ⟨by change q ∈ D.interior e₀; rw [← hγ₁_int]; exact ⟨s₂, hst2.1, rfl⟩,
      by change q ∈ D.interior f₀; rw [← hγ₂_int]; exact ⟨t₂, hst2.2.1, hst2.2.2.symm⟩⟩
  -- Disjointness helper for prefixes of γ₁ / γ₂ against suffixes of γ₂ / γ₁
  have hdisj_pref1 : ∀ a b : ℝ, a < (s₁ : ℝ) → 0 < b →
      Disjoint (γ₁ '' {s : unitInterval | (s : ℝ) ≤ a}) (γ₂ '' {t : unitInterval | b ≤ (t : ℝ)}) := by
    intro a b ha hb
    rw [Set.disjoint_left]
    rintro _ ⟨s, hsa, rfl⟩ ⟨t, hbt, hst⟩
    change (s : ℝ) ≤ a at hsa; change b ≤ (t : ℝ) at hbt
    by_cases hs0 : s = 0
    · rw [hs0, Path.source] at hst
      by_cases ht1 : t = 1
      · rw [ht1, Path.target] at hst; exact hvw (D.pos_inj hst.symm)
      · exact D.avoids f₀ (γ₂ t) (by change γ₂ t ∈ D.interior f₀; rw [← hγ₂_int]; exact ⟨t, ⟨by change (0 : ℝ) < (t : ℝ); linarith [show b ≤ (t : ℝ) from hbt],
          lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩) v hst
    · have hs_ioo : s ∈ Ioo (0 : unitInterval) 1 :=
        ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), show (s : ℝ) < 1 from lt_trans (lt_of_le_of_lt hsa ha) hst1.1.2⟩
      by_cases ht1 : t = 1
      · rw [ht1, Path.target] at hst
        exact D.avoids e₀ (γ₁ s) (by change γ₁ s ∈ D.interior e₀; rw [← hγ₁_int]; exact ⟨s, hs_ioo, rfl⟩) w hst.symm
      · have ht_ioo : t ∈ Ioo (0 : unitInterval) 1 :=
          ⟨by change (0 : ℝ) < (t : ℝ); linarith, lt_of_le_of_ne t.2.2 ht1⟩
        have hle := hs1_min s t hs_ioo ht_ioo hst.symm
        linarith
  have hdisj_pref2 : ∀ a b : ℝ, a < (t₂ : ℝ) → 0 < b →
      Disjoint (γ₂ '' {t : unitInterval | (t : ℝ) ≤ a}) (γ₁ '' {s : unitInterval | b ≤ (s : ℝ)}) := by
    intro a b ha hb
    rw [Set.disjoint_left]
    rintro _ ⟨t, hta, rfl⟩ ⟨s, hbs, hst⟩
    change (t : ℝ) ≤ a at hta; change b ≤ (s : ℝ) at hbs
    by_cases ht0 : t = 0
    · rw [ht0, Path.source] at hst
      by_cases hs1 : s = 1
      · rw [hs1, Path.target] at hst; exact hvu (D.pos_inj hst.symm)
      · exact D.avoids e₀ (γ₁ s) (by change γ₁ s ∈ D.interior e₀; rw [← hγ₁_int]; exact ⟨s, ⟨by change (0 : ℝ) < (s : ℝ); linarith [show b ≤ (s : ℝ) from hbs],
          lt_of_le_of_ne s.2.2 hs1⟩, rfl⟩) v hst
    · have ht_ioo : t ∈ Ioo (0 : unitInterval) 1 :=
        ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), show (t : ℝ) < 1 from lt_trans (lt_of_le_of_lt hta ha) hst2.2.1.2⟩
      by_cases hs1 : s = 1
      · rw [hs1, Path.target] at hst
        exact D.avoids f₀ (γ₂ t) (by change γ₂ t ∈ D.interior f₀; rw [← hγ₂_int]; exact ⟨t, ht_ioo, rfl⟩) u hst.symm
      · have hs_ioo : s ∈ Ioo (0 : unitInterval) 1 :=
          ⟨by change (0 : ℝ) < (s : ℝ); linarith, lt_of_le_of_ne s.2.2 hs1⟩
        have hle := ht2_min s t hs_ioo ht_ioo hst
        linarith
  -- Construct γ_w (v → w), γ_u (v → u), compact modified set M, and cut parameters
  have hbuild : ∃ (γ_w : Path (D.pos v) (D.pos w)) (γ_u : Path (D.pos v) (D.pos u))
      (M : Set Plane) (a1 b1 a2 b2 : ℝ),
      0 < a1 ∧ a1 < (s₁ : ℝ) ∧ (t₁ : ℝ) < b1 ∧ b1 < 1 ∧
      0 < a2 ∧ a2 < (t₂ : ℝ) ∧ (s₂ : ℝ) < b2 ∧ b2 < 1 ∧
      IsCompact M ∧
      Function.Injective γ_w ∧ Function.Injective γ_u ∧
      (∀ z ∈ M, (∀ v' : Fin m, z ≠ D.pos v') ∧
        (∀ g : EdgeK m, g ≠ e₀ → g ≠ f₀ → z ∉ D.arc g '' Icc (0 : unitInterval) 1)) ∧
      (γ_w '' Ioo (0 : unitInterval) 1 ∩ γ_u '' Ioo (0 : unitInterval) 1 ∩ M = ∅) ∧
      (p ∉ γ_w '' Ioo (0 : unitInterval) 1) ∧ (p ∉ γ_u '' Ioo (0 : unitInterval) 1) ∧
      (γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ =
        (γ₁ '' {s : unitInterval | (0 : ℝ) < (s : ℝ) ∧ (s : ℝ) < a1}) ∪
        (γ₂ '' {t : unitInterval | b1 < (t : ℝ) ∧ (t : ℝ) < 1})) ∧
      (γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ =
        (γ₂ '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < a2}) ∪
        (γ₁ '' {s : unitInterval | b2 < (s : ℝ) ∧ (s : ℝ) < 1})) := by
    by_cases hpq : p = q
    · -- Case 1: p = q, so s₁ = s₂ and t₁ = t₂
      have hs12 : s₁ = s₂ := hγ₁_inj hpq
      have ht12 : t₁ = t₂ := hγ₂_inj (hst1.2.2.symm.trans (hpq.trans hst2.2.2))
      obtain ⟨chart, ε, s1m, s1p, t1m, t1p, σ, τ, hε, hs1m0, hs1m_lt, hs1p_gt, hs1p1,
        ht1m0, ht1m_lt, ht1p_gt, ht1p1, hσ, hτ, hsq_tgt, hKU, hKsrc, hKcomp,
        hc_s1m, hc_s1p, hc_t1m, hc_t1p, hdiag_disj,
        hout_s1m, hout_s1p, hout_t1m, hout_t1p, hpK, hp0⟩ :=
        exists_crossing_box γ₁ γ₂ hγ₁_inj hγ₂_inj hst1.1 hst1.2.1 hst1.2.2 hp_cross
          (havoid_open p) (havoid_pt s₁ t₁ hst1.1 hst1.2.1 hst1.2.2)
      set K : Set Plane := chart.symm '' (Icc (-ε) ε ×ˢ Icc (-ε) ε)
      have hzA1_mem : (σ * ε, (0 : ℝ)) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := (pm_one_box_mem hε hσ).1
      have hzB1_mem : ((0 : ℝ), -τ * ε) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := (pm_one_box_mem hε hτ).2.2.2
      have hzA2_mem : ((0 : ℝ), τ * ε) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := (pm_one_box_mem hε hτ).2.2.1
      have hzB2_mem : (-σ * ε, (0 : ℝ)) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := (pm_one_box_mem hε hσ).2.1
      have hσ_ne : σ ≠ 0 := pm_one_ne_zero hσ
      have hτ_ne : τ ≠ 0 := pm_one_ne_zero hτ
      obtain ⟨γ_w, hγw_inj, hseg1_sub, hγw_int, hγw_K, hγw_Kc⟩ :=
        build_corner_path γ₁ γ₂ hγ₁_inj hγ₂_inj chart hε hs1m0 (lt_trans hs1m_lt hst1.1.2)
          (lt_trans hst1.2.1.1 ht1p_gt) ht1p1 hzA1_mem hzB1_mem (hc_s1m _) (hc_t1p _) hsq_tgt
          (fun x ⟨hx0, hx1⟩ => (pm_one_diag_ne hε hσ hτ hx0 hx1).1)
          hdiag_disj (hdisj_pref1 s1m t1p hs1m_lt (lt_trans hst1.2.1.1 ht1p_gt))
          hout_s1m hout_t1p (fun h => by have := congrArg Prod.fst h; dsimp at this; exact mul_ne_zero hσ_ne hε.ne' this)
      obtain ⟨γ_u, hγu_inj, hseg2_sub, hγu_int, hγu_K, hγu_Kc⟩ :=
        build_corner_path γ₂ γ₁ hγ₂_inj hγ₁_inj chart hε ht1m0 (lt_trans ht1m_lt hst1.2.1.2)
          (lt_trans hst1.1.1 hs1p_gt) hs1p1 hzA2_mem hzB2_mem (hc_t1m _) (hc_s1p _) hsq_tgt
          (fun x ⟨hx0, hx1⟩ => (pm_one_diag_ne hε hσ hτ hx0 hx1).2)
          (fun z hz h1 h2 => (hdiag_disj z hz h1 h2).symm)
          (hdisj_pref2 t1m s1p (by rw [← ht12]; exact ht1m_lt) (lt_trans hst1.1.1 hs1p_gt))
          hout_t1m hout_s1p (fun h => by have := congrArg Prod.snd h; dsimp at this; exact mul_ne_zero hτ_ne hε.ne' this)
      have hK_avoid : ∀ z ∈ K, (∀ v' : Fin m, z ≠ D.pos v') ∧
          (∀ g : EdgeK m, g ≠ e₀ → g ≠ f₀ → z ∉ D.arc g '' Icc (0 : unitInterval) 1) := by
        intro z hz
        have hzU := hKU hz
        refine ⟨fun v' hv' => hzU (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨v', hv'⟩))),
          fun g hg1 hg2 hzg => hzU (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨g, hg1, hg2⟩, hzg⟩)))⟩
      have hK_disj : γ_w '' Ioo (0 : unitInterval) 1 ∩ γ_u '' Ioo (0 : unitInterval) 1 ∩ K = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hzw, hzu⟩, hzK⟩
        have hw' : z ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ K := ⟨hzw, hzK⟩
        have hu' : z ∈ γ_u '' Ioo (0 : unitInterval) 1 ∩ K := ⟨hzu, hzK⟩
        rw [hγw_K] at hw'; rw [hγu_K] at hu'
        obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hw'
        obtain ⟨y, ⟨hy0, hy1⟩, hy_eq⟩ := hu'
        have hz1 : ((1 - x) * (σ * ε) + x * 0, (1 - x) * 0 + x * (-τ * ε)) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε :=
          (pm_one_diag_mem hε hσ hτ hx0 hx1).1
        have hz2 : ((1 - y) * 0 + y * (-σ * ε), (1 - y) * (τ * ε) + y * 0) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε :=
          (pm_one_diag_mem hε hσ hτ hy0 hy1).2
        have hpair := chart.symm.injOn (hsq_tgt hz2) (hsq_tgt hz1) hy_eq
        have h1 := congrArg Prod.fst hpair
        have h2 := congrArg Prod.snd hpair
        have hsq1 : σ * σ = 1 := pm_one_sq hσ
        have hsq2 : τ * τ = 1 := pm_one_sq hτ
        have hlin : σ * ((1 - x) * (σ * ε) + x * 0) - τ * ((1 - x) * 0 + x * (-τ * ε)) =
            σ * ((1 - y) * 0 + y * (-σ * ε)) - τ * ((1 - y) * (τ * ε) + y * 0) := by
          dsimp at h1 h2; rw [h1, h2]
        have hlhs : σ * ((1 - x) * (σ * ε) + x * 0) - τ * ((1 - x) * 0 + x * (-τ * ε)) = ε := by
          calc _ = (1 - x) * (σ * σ) * ε + x * (τ * τ) * ε := by ring
            _ = ε := by rw [hsq1, hsq2]; ring
        have hrhs : σ * ((1 - y) * 0 + y * (-σ * ε)) - τ * ((1 - y) * (τ * ε) + y * 0) = -ε := by
          calc _ = -y * (σ * σ) * ε - (1 - y) * (τ * τ) * ε := by ring
            _ = -ε := by rw [hsq1, hsq2]; ring
        linarith
      have hp_not_w : p ∉ γ_w '' Ioo (0 : unitInterval) 1 := by
        intro hpw
        have hw' : p ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ K := ⟨hpw, hpK⟩
        rw [hγw_K] at hw'
        obtain ⟨x, ⟨hx0, hx1⟩, hx_eq⟩ := hw'
        have hz1 : ((1 - x) * (σ * ε) + x * 0, (1 - x) * 0 + x * (-τ * ε)) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε :=
          (pm_one_diag_mem hε hσ hτ hx0 hx1).1
        have hch := congrArg chart hx_eq
        rw [chart.right_inv (hsq_tgt hz1), hp0] at hch
        have h1 := congrArg Prod.fst hch
        have h2 := congrArg Prod.snd hch
        have hsq1 : σ * σ = 1 := pm_one_sq hσ
        have hsq2 : τ * τ = 1 := pm_one_sq hτ
        have : (1 - x) * (σ * σ) * ε + x * (τ * τ) * ε = 0 := by
          have : σ * ((1 - x) * (σ * ε) + x * 0) - τ * ((1 - x) * 0 + x * (-τ * ε)) = 0 := by
            dsimp at h1 h2; rw [h1, h2]; ring
          linarith
        rw [hsq1, hsq2] at this; linarith
      have hp_not_u : p ∉ γ_u '' Ioo (0 : unitInterval) 1 := by
        intro hpu
        have hu' : p ∈ γ_u '' Ioo (0 : unitInterval) 1 ∩ K := ⟨hpu, hpK⟩
        rw [hγu_K] at hu'
        obtain ⟨y, ⟨hy0, hy1⟩, hy_eq⟩ := hu'
        have hz2 : ((1 - y) * 0 + y * (-σ * ε), (1 - y) * (τ * ε) + y * 0) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε :=
          (pm_one_diag_mem hε hσ hτ hy0 hy1).2
        have hch := congrArg chart hy_eq
        rw [chart.right_inv (hsq_tgt hz2), hp0] at hch
        have h1 := congrArg Prod.fst hch
        have h2 := congrArg Prod.snd hch
        have hsq1 : σ * σ = 1 := pm_one_sq hσ
        have hsq2 : τ * τ = 1 := pm_one_sq hτ
        have : -y * (σ * σ) * ε - (1 - y) * (τ * τ) * ε = 0 := by
          have : σ * ((1 - y) * 0 + y * (-σ * ε)) - τ * ((1 - y) * (τ * ε) + y * 0) = 0 := by
            dsimp at h1 h2; rw [h1, h2]; ring
          linarith
        rw [hsq1, hsq2] at this; linarith
      exact ⟨γ_w, γ_u, K, s1m, t1p, t1m, s1p,
        hs1m0, hs1m_lt, ht1p_gt, ht1p1,
        ht1m0, by rw [← ht12]; exact ht1m_lt, by rw [← hs12]; exact hs1p_gt, hs1p1,
        hKcomp, hγw_inj, hγu_inj, hK_avoid, hK_disj, hp_not_w, hp_not_u, hγw_Kc, hγu_Kc⟩
    · -- Case 2: p ≠ q, so s₁ < s₂ and t₂ < t₁
      have hs1_lt_s2 : (s₁ : ℝ) < (s₂ : ℝ) :=
        lt_of_le_of_ne hs1_le_s2 (fun h => hpq (congrArg γ₁ (Subtype.ext h)))
      have ht2_lt_t1 : (t₂ : ℝ) < (t₁ : ℝ) :=
        lt_of_le_of_ne ht2_le_t1 (fun h => hpq (hst1.2.2.trans ((congrArg γ₂ (Subtype.ext h.symm)).trans hst2.2.2.symm)))
      obtain ⟨Vp, Vq, hVp_open, hVq_open, hpVp, hqVq, hV_disj⟩ := t2_separation hpq
      -- Compact sets to avoid: for p, avoid γ₁[s₂, 1] and γ₂[0, t₂]; for q, avoid γ₁[0, s₁] and γ₂[t₁, 1]
      let C1_hi : Set Plane := γ₁ '' {s : unitInterval | (s₂ : ℝ) ≤ (s : ℝ)}
      let C2_lo : Set Plane := γ₂ '' {t : unitInterval | (t : ℝ) ≤ (t₂ : ℝ)}
      let C1_lo : Set Plane := γ₁ '' {s : unitInterval | (s : ℝ) ≤ (s₁ : ℝ)}
      let C2_hi : Set Plane := γ₂ '' {t : unitInterval | (t₁ : ℝ) ≤ (t : ℝ)}
      have hC1_hi_cl : IsClosed C1_hi :=
        ((isClosed_le continuous_const continuous_subtype_val).isCompact.image γ₁.continuous).isClosed
      have hC2_lo_cl : IsClosed C2_lo :=
        ((isClosed_le continuous_subtype_val continuous_const).isCompact.image γ₂.continuous).isClosed
      have hC1_lo_cl : IsClosed C1_lo :=
        ((isClosed_le continuous_subtype_val continuous_const).isCompact.image γ₁.continuous).isClosed
      have hC2_hi_cl : IsClosed C2_hi :=
        ((isClosed_le continuous_const continuous_subtype_val).isCompact.image γ₂.continuous).isClosed
      have hp_not_C1hi : p ∉ C1_hi := by
        rintro ⟨s, hs, hse⟩; have := congrArg Subtype.val (hγ₁_inj hse); linarith [show (s₂ : ℝ) ≤ (s : ℝ) from hs]
      have hp_not_C2lo : p ∉ C2_lo := by
        rintro ⟨t, ht, hte⟩; have := congrArg Subtype.val (hγ₂_inj (hte.trans hst1.2.2)); linarith [show (t : ℝ) ≤ (t₂ : ℝ) from ht]
      have hq_not_C1lo : q ∉ C1_lo := by
        rintro ⟨s, hs, hse⟩; have := congrArg Subtype.val (hγ₁_inj hse); linarith [show (s : ℝ) ≤ (s₁ : ℝ) from hs]
      have hq_not_C2hi : q ∉ C2_hi := by
        rintro ⟨t, ht, hte⟩; have := congrArg Subtype.val (hγ₂_inj (hte.trans hst2.2.2)); linarith [show (t₁ : ℝ) ≤ (t : ℝ) from ht]
      let Up : Set Plane := avoidSet p ∩ Vp ∩ C1_hiᶜ ∩ C2_loᶜ
      let Uq : Set Plane := avoidSet q ∩ Vq ∩ C1_loᶜ ∩ C2_hiᶜ
      have hUp_open : IsOpen Up :=
        (((havoid_open p).inter hVp_open).inter hC1_hi_cl.isOpen_compl).inter hC2_lo_cl.isOpen_compl
      have hUq_open : IsOpen Uq :=
        (((havoid_open q).inter hVq_open).inter hC1_lo_cl.isOpen_compl).inter hC2_hi_cl.isOpen_compl
      obtain ⟨chart_p, εp, s1m, s1p, t1m, t1p, σp, τp, hεp, hs1m0, hs1m_lt, hs1p_gt, hs1p1,
        ht1m0, ht1m_lt, ht1p_gt, ht1p1, hσp, hτp, hsqp_tgt, hKpU, hKpsrc, hKpcomp,
        hcp_s1m, _, _, hcp_t1p, hdiagp_disj,
        houtp_s1m, _, _, houtp_t1p, hpKp, hp0⟩ :=
        exists_crossing_box γ₁ γ₂ hγ₁_inj hγ₂_inj hst1.1 hst1.2.1 hst1.2.2 hp_cross
          hUp_open ⟨⟨⟨havoid_pt s₁ t₁ hst1.1 hst1.2.1 hst1.2.2, hpVp⟩, hp_not_C1hi⟩, hp_not_C2lo⟩
      obtain ⟨chart_q, εq, s2m, s2p, t2m, t2p, σq, τq, hεq, hs2m0, hs2m_lt, hs2p_gt, hs2p1,
        ht2m0, ht2m_lt, ht2p_gt, ht2p1, hσq, hτq, hsqq_tgt, hKqU, hKqsrc, hKqcomp,
        _, hcq_s2p, hcq_t2m, _, hdiagq_disj,
        _, houtq_s2p, houtq_t2m, _, hqKq, hq0⟩ :=
        exists_crossing_box γ₁ γ₂ hγ₁_inj hγ₂_inj hst2.1 hst2.2.1 hst2.2.2 hq_cross
          hUq_open ⟨⟨⟨havoid_pt s₂ t₂ hst2.1 hst2.2.1 hst2.2.2, hqVq⟩, hq_not_C1lo⟩, hq_not_C2hi⟩
      set Kp : Set Plane := chart_p.symm '' (Icc (-εp) εp ×ˢ Icc (-εp) εp)
      set Kq : Set Plane := chart_q.symm '' (Icc (-εq) εq ×ˢ Icc (-εq) εq)
      have hKpKq_disj : Disjoint Kp Kq := by
        rw [Set.disjoint_left]; intro z hzp hzq
        exact Set.disjoint_left.mp hV_disj (hKpU hzp).1.1.2 (hKqU hzq).1.1.2
      have hσp_ne : σp ≠ 0 := pm_one_ne_zero hσp
      have hτp_ne : τp ≠ 0 := pm_one_ne_zero hτp
      have hσq_ne : σq ≠ 0 := pm_one_ne_zero hσq
      have hτq_ne : τq ≠ 0 := pm_one_ne_zero hτq
      have hzA1_mem : (σp * εp, (0 : ℝ)) ∈ Icc (-εp) εp ×ˢ Icc (-εp) εp := (pm_one_box_mem hεp hσp).1
      have hzB1_mem : ((0 : ℝ), -τp * εp) ∈ Icc (-εp) εp ×ˢ Icc (-εp) εp := (pm_one_box_mem hεp hτp).2.2.2
      have hzA2_mem : ((0 : ℝ), τq * εq) ∈ Icc (-εq) εq ×ˢ Icc (-εq) εq := (pm_one_box_mem hεq hτq).2.2.1
      have hzB2_mem : (-σq * εq, (0 : ℝ)) ∈ Icc (-εq) εq ×ˢ Icc (-εq) εq := (pm_one_box_mem hεq hσq).2.1
      obtain ⟨γ_w, hγw_inj, hseg1_sub, hγw_int, hγw_Kp, hγw_Kpc⟩ :=
        build_corner_path γ₁ γ₂ hγ₁_inj hγ₂_inj chart_p hεp hs1m0 (lt_trans hs1m_lt hst1.1.2)
          (lt_trans hst1.2.1.1 ht1p_gt) ht1p1 hzA1_mem hzB1_mem (hcp_s1m _) (hcp_t1p _) hsqp_tgt
          (fun x ⟨hx0, hx1⟩ => (pm_one_diag_ne hεp hσp hτp hx0 hx1).1)
          hdiagp_disj (hdisj_pref1 s1m t1p hs1m_lt (lt_trans hst1.2.1.1 ht1p_gt))
          houtp_s1m houtp_t1p (fun h => by have := congrArg Prod.fst h; dsimp at this; exact mul_ne_zero hσp_ne hεp.ne' this)
      obtain ⟨γ_u, hγu_inj, hseg2_sub, hγu_int, hγu_Kq, hγu_Kqc⟩ :=
        build_corner_path γ₂ γ₁ hγ₂_inj hγ₁_inj chart_q hεq ht2m0 (lt_trans ht2m_lt hst2.2.1.2)
          (lt_trans hst2.1.1 hs2p_gt) hs2p1 hzA2_mem hzB2_mem (hcq_t2m _) (hcq_s2p _) hsqq_tgt
          (fun x ⟨hx0, hx1⟩ => (pm_one_diag_ne hεq hσq hτq hx0 hx1).2)
          (fun z hz h1 h2 => (hdiagq_disj z hz h1 h2).symm)
          (hdisj_pref2 t2m s2p ht2m_lt (lt_trans hst2.1.1 hs2p_gt))
          houtq_t2m houtq_s2p (fun h => by have := congrArg Prod.snd h; dsimp at this; exact mul_ne_zero hτq_ne hεq.ne' this)
      have hγw_disj_Kq : Disjoint (γ_w '' Ioo (0 : unitInterval) 1) Kq := by
        rw [hγw_int, Set.disjoint_left]
        rintro z ((⟨s, ⟨_, hsa⟩, rfl⟩ | hzseg) | ⟨t, ⟨hbt, _⟩, rfl⟩) hzKq
        · exact (hKqU hzKq).1.2 ⟨s, le_trans hsa hs1m_lt.le, rfl⟩
        · exact Set.disjoint_left.mp hKpKq_disj (hseg1_sub hzseg) hzKq
        · exact (hKqU hzKq).2 ⟨t, le_trans ht1p_gt.le hbt, rfl⟩
      have hγu_disj_Kp : Disjoint (γ_u '' Ioo (0 : unitInterval) 1) Kp := by
        rw [hγu_int, Set.disjoint_left]
        rintro z ((⟨t, ⟨_, hta⟩, rfl⟩ | hzseg) | ⟨s, ⟨hbs, _⟩, rfl⟩) hzKp
        · exact (hKpU hzKp).2 ⟨t, le_trans hta ht2m_lt.le, rfl⟩
        · exact Set.disjoint_left.mp hKpKq_disj hzKp (hseg2_sub hzseg)
        · exact (hKpU hzKp).1.2 ⟨s, le_trans hs2p_gt.le hbs, rfl⟩
      let M : Set Plane := Kp ∪ Kq
      have hM_avoid : ∀ z ∈ M, (∀ v' : Fin m, z ≠ D.pos v') ∧
          (∀ g : EdgeK m, g ≠ e₀ → g ≠ f₀ → z ∉ D.arc g '' Icc (0 : unitInterval) 1) := by
        rintro z (hz | hz)
        · have hzU := (hKpU hz).1.1.1
          exact ⟨fun v' hv' => hzU (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨v', hv'⟩))),
            fun g hg1 hg2 hzg => hzU (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨g, hg1, hg2⟩, hzg⟩)))⟩
        · have hzU := (hKqU hz).1.1.1
          exact ⟨fun v' hv' => hzU (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨v', hv'⟩))),
            fun g hg1 hg2 hzg => hzU (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨g, hg1, hg2⟩, hzg⟩)))⟩
      have hM_disj : γ_w '' Ioo (0 : unitInterval) 1 ∩ γ_u '' Ioo (0 : unitInterval) 1 ∩ M = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hzw, hzu⟩, hzKp | hzKq⟩
        · exact Set.disjoint_left.mp hγu_disj_Kp hzu hzKp
        · exact Set.disjoint_left.mp hγw_disj_Kq hzw hzKq
      have hp_not_w : p ∉ γ_w '' Ioo (0 : unitInterval) 1 := by
        intro hpw
        have hw' : p ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ Kp := ⟨hpw, hpKp⟩
        rw [hγw_Kp] at hw'
        obtain ⟨x, ⟨hx0, hx1⟩, hx_eq⟩ := hw'
        have hz1 : ((1 - x) * (σp * εp) + x * 0, (1 - x) * 0 + x * (-τp * εp)) ∈ Icc (-εp) εp ×ˢ Icc (-εp) εp :=
          (pm_one_diag_mem hεp hσp hτp hx0 hx1).1
        have hch := congrArg chart_p hx_eq
        rw [chart_p.right_inv (hsqp_tgt hz1), hp0] at hch
        have h1 := congrArg Prod.fst hch
        have h2 := congrArg Prod.snd hch
        have hsq1 : σp * σp = 1 := pm_one_sq hσp
        have hsq2 : τp * τp = 1 := pm_one_sq hτp
        have : (1 - x) * (σp * σp) * εp + x * (τp * τp) * εp = 0 := by
          have : σp * ((1 - x) * (σp * εp) + x * 0) - τp * ((1 - x) * 0 + x * (-τp * εp)) = 0 := by
            dsimp at h1 h2; rw [h1, h2]; ring
          linarith
        rw [hsq1, hsq2] at this; linarith
      have hp_not_u : p ∉ γ_u '' Ioo (0 : unitInterval) 1 :=
        fun hpu => Set.disjoint_left.mp hγu_disj_Kp hpu hpKp
      have hγw_Mc : γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ =
          (γ₁ '' {s : unitInterval | (0 : ℝ) < (s : ℝ) ∧ (s : ℝ) < s1m}) ∪
          (γ₂ '' {t : unitInterval | t1p < (t : ℝ) ∧ (t : ℝ) < 1}) := by
        rw [← hγw_Kpc]; ext z; constructor
        · rintro ⟨hzw, hznotM⟩; exact ⟨hzw, fun h => hznotM (Or.inl h)⟩
        · rintro ⟨hzw, hznotKp⟩; exact ⟨hzw, fun h => h.elim hznotKp (Set.disjoint_left.mp hγw_disj_Kq hzw)⟩
      have hγu_Mc : γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ =
          (γ₂ '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < t2m}) ∪
          (γ₁ '' {s : unitInterval | s2p < (s : ℝ) ∧ (s : ℝ) < 1}) := by
        rw [← hγu_Kqc]; ext z; constructor
        · rintro ⟨hzu, hznotM⟩; exact ⟨hzu, fun h => hznotM (Or.inr h)⟩
        · rintro ⟨hzu, hznotKq⟩; exact ⟨hzu, fun h => h.elim (Set.disjoint_left.mp hγu_disj_Kp hzu) hznotKq⟩
      exact ⟨γ_w, γ_u, M, s1m, t1p, t2m, s2p,
        hs1m0, hs1m_lt, ht1p_gt, ht1p1, ht2m0, ht2m_lt, hs2p_gt, hs2p1,
        hKpcomp.union hKqcomp, hγw_inj, hγu_inj, hM_avoid, hM_disj, hp_not_w, hp_not_u, hγw_Mc, hγu_Mc⟩
  -- Unpack hbuild and construct the new drawing D'
  obtain ⟨γ_w, γ_u, M, a1, b1, a2, b2, ha1_0, ha1_lt, hb1_gt, hb1_1, ha2_0, ha2_lt, hb2_gt, hb2_1,
    hMcomp, hγw_inj, hγu_inj, hM_avoid, hM_disj, hp_not_w, hp_not_u, hγw_Mc, hγu_Mc⟩ := hbuild
  -- Re-orient γ_u back to e₀ and γ_w back to f₀
  let arc_e₀ : Path (D.pos e₀.1.1) (D.pos e₀.1.2) :=
    if h : v = e₀.1.1 then
      γ_u.cast (by rw [h]) (by dsimp [u]; rw [if_pos h])
    else
      γ_u.symm.cast (by dsimp [u]; rw [if_neg h]) (by rw [hv_e.resolve_left h])
  let arc_f₀ : Path (D.pos f₀.1.1) (D.pos f₀.1.2) :=
    if h : v = f₀.1.1 then
      γ_w.cast (by rw [h]) (by dsimp [w]; rw [if_pos h])
    else
      γ_w.symm.cast (by dsimp [w]; rw [if_neg h]) (by rw [hv_f.resolve_left h])
  have harc_e₀_inj : Function.Injective arc_e₀ := by
    dsimp [arc_e₀]; split_ifs
    · exact hγu_inj
    · exact path_symm_injective hγu_inj
  have harc_f₀_inj : Function.Injective arc_f₀ := by
    dsimp [arc_f₀]; split_ifs
    · exact hγw_inj
    · exact path_symm_injective hγw_inj
  have harc_e₀_int : arc_e₀ '' Ioo (0 : unitInterval) 1 = γ_u '' Ioo (0 : unitInterval) 1 := by
    dsimp [arc_e₀]; split_ifs
    · rfl
    · exact path_symm_interior γ_u
  have harc_f₀_int : arc_f₀ '' Ioo (0 : unitInterval) 1 = γ_w '' Ioo (0 : unitInterval) 1 := by
    dsimp [arc_f₀]; split_ifs
    · rfl
    · exact path_symm_interior γ_w
  let arc' : (e : EdgeK m) → Path (D.pos e.1.1) (D.pos e.1.2) := fun e =>
    if he : e = e₀ then he ▸ arc_e₀
    else if hf : e = f₀ then hf ▸ arc_f₀
    else D.arc e
  have hint' : ∀ e : EdgeK m, arc' e '' Ioo (0 : unitInterval) 1 =
      if e = e₀ then γ_u '' Ioo (0 : unitInterval) 1
      else if e = f₀ then γ_w '' Ioo (0 : unitInterval) 1
      else D.interior e := by
    intro e
    by_cases he : e = e₀
    · subst he; simp [arc', harc_e₀_int]
    · by_cases hf : e = f₀
      · subst hf; simp [arc', he, harc_f₀_int]
      · simp [arc', he, hf, AdmissibleK.interior]
  have hs1_lt1 : (s₁ : ℝ) < 1 := hst1.1.2
  have ht1_gt0 : (0 : ℝ) < (t₁ : ℝ) := hst1.2.1.1
  have ht2_lt1 : (t₂ : ℝ) < 1 := hst2.2.1.2
  have hs2_gt0 : (0 : ℝ) < (s₂ : ℝ) := hst2.1.1
  have hγw_Mc_sub : γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ ⊆ D.interior e₀ ∪ D.interior f₀ := by
    rw [hγw_Mc, ← hγ₁_int, ← hγ₂_int]
    rintro z (⟨s, ⟨hs0, hsa⟩, rfl⟩ | ⟨t, ⟨hbt, ht1⟩, rfl⟩)
    · exact Or.inl ⟨s, ⟨hs0, show (s : ℝ) < 1 from lt_trans hsa (lt_trans ha1_lt hs1_lt1)⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨show (0 : ℝ) < (t : ℝ) from lt_trans ht1_gt0 (lt_trans hb1_gt hbt), ht1⟩, rfl⟩
  have hγu_Mc_sub : γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ ⊆ D.interior e₀ ∪ D.interior f₀ := by
    rw [hγu_Mc, ← hγ₁_int, ← hγ₂_int]
    rintro z (⟨t, ⟨ht0, hta⟩, rfl⟩ | ⟨s, ⟨hbs, hs1⟩, rfl⟩)
    · exact Or.inr ⟨t, ⟨ht0, show (t : ℝ) < 1 from lt_trans hta (lt_trans ha2_lt ht2_lt1)⟩, rfl⟩
    · exact Or.inl ⟨s, ⟨show (0 : ℝ) < (s : ℝ) from lt_trans hs2_gt0 (lt_trans hb2_gt hbs), hs1⟩, rfl⟩
  -- Local neighborhood equality for γ_w and γ_u outside M
  have hnhds_w : ∀ r ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ,
      ∃ W : Set Plane, IsOpen W ∧ r ∈ W ∧ W ⊆ Mᶜ ∧
        ((r ∈ D.interior e₀ ∧ W ∩ γ_w '' Ioo (0 : unitInterval) 1 = W ∩ D.interior e₀) ∨
         (r ∈ D.interior f₀ ∧ W ∩ γ_w '' Ioo (0 : unitInterval) 1 = W ∩ D.interior f₀)) := by
    intro r hr
    have hr' := hr; rw [hγw_Mc] at hr'
    rcases hr' with ⟨s, ⟨hs0, hsa⟩, rfl⟩ | ⟨t, ⟨hbt, ht1⟩, rfl⟩
    · let B1 : Set Plane := γ₁ '' {x : unitInterval | a1 ≤ (x : ℝ)}
      let B2 : Set Plane := γ₂ '' {y : unitInterval | b1 ≤ (y : ℝ)}
      have hB1 : IsClosed B1 :=
        ((isClosed_le continuous_const continuous_subtype_val).isCompact.image γ₁.continuous).isClosed
      have hB2 : IsClosed B2 :=
        ((isClosed_le continuous_const continuous_subtype_val).isCompact.image γ₂.continuous).isClosed
      let W : Set Plane := Mᶜ ∩ B1ᶜ ∩ B2ᶜ
      have hW_open : IsOpen W :=
        (hMcomp.isClosed.isOpen_compl.inter hB1.isOpen_compl).inter hB2.isOpen_compl
      have hrW : γ₁ s ∈ W := by
        refine ⟨⟨hr.2, ?_⟩, ?_⟩
        · rintro ⟨x, hx, hxe⟩; have := congrArg Subtype.val (hγ₁_inj hxe); linarith [show a1 ≤ (x : ℝ) from hx]
        · exact Set.disjoint_left.mp (hdisj_pref1 a1 b1 ha1_lt (lt_trans hst1.2.1.1 hb1_gt))
            ⟨s, hsa.le, rfl⟩
      refine ⟨W, hW_open, hrW, fun _ h => h.1.1, Or.inl ⟨?_, ?_⟩⟩
      · rw [← hγ₁_int]; exact ⟨s, ⟨hs0, show (s : ℝ) < 1 from lt_trans hsa (lt_trans ha1_lt hs1_lt1)⟩, rfl⟩
      · ext z; constructor
        · rintro ⟨hzW, hzw⟩
          have hzMc : z ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := ⟨hzw, hzW.1.1⟩
          rw [hγw_Mc] at hzMc
          rcases hzMc with ⟨x, ⟨hx0, hxa⟩, rfl⟩ | ⟨y, ⟨hby, hy1⟩, rfl⟩
          · exact ⟨hzW, by rw [← hγ₁_int]; exact ⟨x, ⟨hx0, show (x : ℝ) < 1 from lt_trans hxa (lt_trans ha1_lt hs1_lt1)⟩, rfl⟩⟩
          · exact (hzW.2 ⟨y, hby.le, rfl⟩).elim
        · rintro ⟨hzW, hze⟩
          rw [← hγ₁_int] at hze
          obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hze
          have hxa : (x : ℝ) < a1 := lt_of_not_ge (fun h => hzW.1.2 ⟨x, h, rfl⟩)
          have hmem : γ₁ x ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := by
            rw [hγw_Mc]; exact Or.inl ⟨x, ⟨hx0, hxa⟩, rfl⟩
          exact ⟨hzW, hmem.1⟩
    · let B1 : Set Plane := γ₁ '' {x : unitInterval | (x : ℝ) ≤ a1}
      let B2 : Set Plane := γ₂ '' {y : unitInterval | (y : ℝ) ≤ b1}
      have hB1 : IsClosed B1 :=
        ((isClosed_le continuous_subtype_val continuous_const).isCompact.image γ₁.continuous).isClosed
      have hB2 : IsClosed B2 :=
        ((isClosed_le continuous_subtype_val continuous_const).isCompact.image γ₂.continuous).isClosed
      let W : Set Plane := Mᶜ ∩ B1ᶜ ∩ B2ᶜ
      have hW_open : IsOpen W :=
        (hMcomp.isClosed.isOpen_compl.inter hB1.isOpen_compl).inter hB2.isOpen_compl
      have hrW : γ₂ t ∈ W := by
        refine ⟨⟨hr.2, ?_⟩, ?_⟩
        · exact Set.disjoint_right.mp (hdisj_pref1 a1 b1 ha1_lt (lt_trans hst1.2.1.1 hb1_gt))
            ⟨t, hbt.le, rfl⟩
        · rintro ⟨y, hy, hye⟩; have := congrArg Subtype.val (hγ₂_inj hye); linarith [show (y : ℝ) ≤ b1 from hy]
      refine ⟨W, hW_open, hrW, fun _ h => h.1.1, Or.inr ⟨?_, ?_⟩⟩
      · rw [← hγ₂_int]; exact ⟨t, ⟨show (0 : ℝ) < (t : ℝ) from lt_trans ht1_gt0 (lt_trans hb1_gt hbt), ht1⟩, rfl⟩
      · ext z; constructor
        · rintro ⟨hzW, hzw⟩
          have hzMc : z ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := ⟨hzw, hzW.1.1⟩
          rw [hγw_Mc] at hzMc
          rcases hzMc with ⟨x, ⟨hx0, hxa⟩, rfl⟩ | ⟨y, ⟨hby, hy1⟩, rfl⟩
          · exact (hzW.1.2 ⟨x, hxa.le, rfl⟩).elim
          · exact ⟨hzW, by rw [← hγ₂_int]; exact ⟨y, ⟨show (0 : ℝ) < (y : ℝ) from lt_trans ht1_gt0 (lt_trans hb1_gt hby), hy1⟩, rfl⟩⟩
        · rintro ⟨hzW, hzf⟩
          rw [← hγ₂_int] at hzf
          obtain ⟨y, ⟨hy0, hy1⟩, rfl⟩ := hzf
          have hby : b1 < (y : ℝ) := lt_of_not_ge (fun h => hzW.2 ⟨y, h, rfl⟩)
          have hmem : γ₂ y ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := by
            rw [hγw_Mc]; exact Or.inr ⟨y, ⟨hby, hy1⟩, rfl⟩
          exact ⟨hzW, hmem.1⟩
  have hnhds_u : ∀ r ∈ γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ,
      ∃ W : Set Plane, IsOpen W ∧ r ∈ W ∧ W ⊆ Mᶜ ∧
        ((r ∈ D.interior f₀ ∧ W ∩ γ_u '' Ioo (0 : unitInterval) 1 = W ∩ D.interior f₀) ∨
         (r ∈ D.interior e₀ ∧ W ∩ γ_u '' Ioo (0 : unitInterval) 1 = W ∩ D.interior e₀)) := by
    intro r hr
    have hr' := hr; rw [hγu_Mc] at hr'
    rcases hr' with ⟨t, ⟨ht0, hta⟩, rfl⟩ | ⟨s, ⟨hbs, hs1⟩, rfl⟩
    · let B1 : Set Plane := γ₂ '' {y : unitInterval | a2 ≤ (y : ℝ)}
      let B2 : Set Plane := γ₁ '' {x : unitInterval | b2 ≤ (x : ℝ)}
      have hB1 : IsClosed B1 :=
        ((isClosed_le continuous_const continuous_subtype_val).isCompact.image γ₂.continuous).isClosed
      have hB2 : IsClosed B2 :=
        ((isClosed_le continuous_const continuous_subtype_val).isCompact.image γ₁.continuous).isClosed
      let W : Set Plane := Mᶜ ∩ B1ᶜ ∩ B2ᶜ
      have hW_open : IsOpen W :=
        (hMcomp.isClosed.isOpen_compl.inter hB1.isOpen_compl).inter hB2.isOpen_compl
      have hrW : γ₂ t ∈ W := by
        refine ⟨⟨hr.2, ?_⟩, ?_⟩
        · rintro ⟨y, hy, hye⟩; have := congrArg Subtype.val (hγ₂_inj hye); linarith [show a2 ≤ (y : ℝ) from hy]
        · exact Set.disjoint_left.mp (hdisj_pref2 a2 b2 ha2_lt (lt_trans hst2.1.1 hb2_gt))
            ⟨t, hta.le, rfl⟩
      refine ⟨W, hW_open, hrW, fun _ h => h.1.1, Or.inl ⟨?_, ?_⟩⟩
      · rw [← hγ₂_int]; exact ⟨t, ⟨ht0, show (t : ℝ) < 1 from lt_trans hta (lt_trans ha2_lt ht2_lt1)⟩, rfl⟩
      · ext z; constructor
        · rintro ⟨hzW, hzu⟩
          have hzMc : z ∈ γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := ⟨hzu, hzW.1.1⟩
          rw [hγu_Mc] at hzMc
          rcases hzMc with ⟨y, ⟨hy0, hya⟩, rfl⟩ | ⟨x, ⟨hbx, hx1⟩, rfl⟩
          · exact ⟨hzW, by rw [← hγ₂_int]; exact ⟨y, ⟨hy0, show (y : ℝ) < 1 from lt_trans hya (lt_trans ha2_lt ht2_lt1)⟩, rfl⟩⟩
          · exact (hzW.2 ⟨x, hbx.le, rfl⟩).elim
        · rintro ⟨hzW, hzf⟩
          rw [← hγ₂_int] at hzf
          obtain ⟨y, ⟨hy0, hy1⟩, rfl⟩ := hzf
          have hya : (y : ℝ) < a2 := lt_of_not_ge (fun h => hzW.1.2 ⟨y, h, rfl⟩)
          have hmem : γ₂ y ∈ γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := by
            rw [hγu_Mc]; exact Or.inl ⟨y, ⟨hy0, hya⟩, rfl⟩
          exact ⟨hzW, hmem.1⟩
    · let B1 : Set Plane := γ₂ '' {y : unitInterval | (y : ℝ) ≤ a2}
      let B2 : Set Plane := γ₁ '' {x : unitInterval | (x : ℝ) ≤ b2}
      have hB1 : IsClosed B1 :=
        ((isClosed_le continuous_subtype_val continuous_const).isCompact.image γ₂.continuous).isClosed
      have hB2 : IsClosed B2 :=
        ((isClosed_le continuous_subtype_val continuous_const).isCompact.image γ₁.continuous).isClosed
      let W : Set Plane := Mᶜ ∩ B1ᶜ ∩ B2ᶜ
      have hW_open : IsOpen W :=
        (hMcomp.isClosed.isOpen_compl.inter hB1.isOpen_compl).inter hB2.isOpen_compl
      have hrW : γ₁ s ∈ W := by
        refine ⟨⟨hr.2, ?_⟩, ?_⟩
        · exact Set.disjoint_right.mp (hdisj_pref2 a2 b2 ha2_lt (lt_trans hst2.1.1 hb2_gt))
            ⟨s, hbs.le, rfl⟩
        · rintro ⟨x, hx, hxe⟩; have := congrArg Subtype.val (hγ₁_inj hxe); linarith [show (x : ℝ) ≤ b2 from hx]
      refine ⟨W, hW_open, hrW, fun _ h => h.1.1, Or.inr ⟨?_, ?_⟩⟩
      · rw [← hγ₁_int]; exact ⟨s, ⟨show (0 : ℝ) < (s : ℝ) from lt_trans hs2_gt0 (lt_trans hb2_gt hbs), hs1⟩, rfl⟩
      · ext z; constructor
        · rintro ⟨hzW, hzu⟩
          have hzMc : z ∈ γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := ⟨hzu, hzW.1.1⟩
          rw [hγu_Mc] at hzMc
          rcases hzMc with ⟨y, ⟨hy0, hya⟩, rfl⟩ | ⟨x, ⟨hbx, hx1⟩, rfl⟩
          · exact (hzW.1.2 ⟨y, hya.le, rfl⟩).elim
          · exact ⟨hzW, by rw [← hγ₁_int]; exact ⟨x, ⟨show (0 : ℝ) < (x : ℝ) from lt_trans hs2_gt0 (lt_trans hb2_gt hbx), hx1⟩, rfl⟩⟩
        · rintro ⟨hzW, hze⟩
          rw [← hγ₁_int] at hze
          obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hze
          have hbx : b2 < (x : ℝ) := lt_of_not_ge (fun h => hzW.2 ⟨x, h, rfl⟩)
          have hmem : γ₁ x ∈ γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := by
            rw [hγu_Mc]; exact Or.inr ⟨x, ⟨hbx, hx1⟩, rfl⟩
          exact ⟨hzW, hmem.1⟩
  -- Key intersection property: γ_w ∩ γ_u ⊆ D.interior e₀ ∩ D.interior f₀ (and outside M!)
  have hwu_int : ∀ r, r ∈ γ_w '' Ioo (0 : unitInterval) 1 → r ∈ γ_u '' Ioo (0 : unitInterval) 1 →
      r ∉ M ∧ r ∈ D.interior e₀ ∧ r ∈ D.interior f₀ := by
    intro r hrw hru
    have hnotM : r ∉ M := fun hrM => Set.notMem_empty r (hM_disj ▸ ⟨⟨hrw, hru⟩, hrM⟩)
    have hrw' : r ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := ⟨hrw, hnotM⟩
    have hru' : r ∈ γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := ⟨hru, hnotM⟩
    rw [hγw_Mc] at hrw'; rw [hγu_Mc] at hru'
    rcases hrw' with ⟨s, ⟨hs0, hsa⟩, rfl⟩ | ⟨t, ⟨hbt, ht1⟩, rfl⟩
    · rcases hru' with ⟨t', ⟨ht0', hta'⟩, hEq⟩ | ⟨s', ⟨hbs', hs1'⟩, hEq⟩
      · exfalso
        have hle := hs1_min s t' ⟨hs0, show (s : ℝ) < 1 from lt_trans hsa (lt_trans ha1_lt hs1_lt1)⟩
          ⟨ht0', show (t' : ℝ) < 1 from lt_trans hta' (lt_trans ha2_lt ht2_lt1)⟩ hEq.symm
        linarith
      · exfalso; have := congrArg Subtype.val (hγ₁_inj hEq); linarith
    · rcases hru' with ⟨t', ⟨ht0', hta'⟩, hEq⟩ | ⟨s', ⟨hbs', hs1'⟩, hEq⟩
      · exfalso; have := congrArg Subtype.val (hγ₂_inj hEq); linarith
      · refine ⟨hnotM, ?_, ?_⟩
        · rw [← hγ₁_int]; exact ⟨s', ⟨show (0 : ℝ) < (s' : ℝ) from lt_trans hs2_gt0 (lt_trans hb2_gt hbs'), hs1'⟩, hEq⟩
        · rw [← hγ₂_int]; exact ⟨t, ⟨show (0 : ℝ) < (t : ℝ) from lt_trans ht1_gt0 (lt_trans hb1_gt hbt), ht1⟩, rfl⟩
  -- Every crossing of arc' is a crossing of D (and ≠ p, and ∉ M!)
  have hcr_sub : {r | ∃ e f : EdgeK m, e ≠ f ∧
      r ∈ arc' e '' Ioo (0 : unitInterval) 1 ∧ r ∈ arc' f '' Ioo (0 : unitInterval) 1} ⊆
      D.crossings \ {p} := by
    rintro r ⟨e, f, hne, hre, hrf⟩
    rw [hint' e] at hre; rw [hint' f] at hrf
    have hnot_p : r ≠ p := by
      rintro rfl
      by_cases he1 : e = e₀
      · rw [if_pos he1] at hre; exact hp_not_u hre
      · by_cases he2 : e = f₀
        · rw [if_neg he1, if_pos he2] at hre; exact hp_not_w hre
        · rw [if_neg he1, if_neg he2] at hre
          have hp_e0 : p ∈ D.interior e₀ := by rw [← hγ₁_int]; exact ⟨s₁, hst1.1, rfl⟩
          have hp_f0 : p ∈ D.interior f₀ := by rw [← hγ₂_int]; exact ⟨t₁, hst1.2.1, hst1.2.2.symm⟩
          exact Set.notMem_empty p (D.no_triple e₀ f₀ e hef (Ne.symm he2) (Ne.symm he1) ▸ ⟨⟨hp_e0, hp_f0⟩, hre⟩)
    refine ⟨?_, hnot_p⟩
    by_cases he1 : e = e₀
    · rw [if_pos he1] at hre
      by_cases hf2 : f = f₀
      · rw [if_neg (by rw [hf2]; exact Ne.symm hef), if_pos hf2] at hrf
        obtain ⟨_, hr1, hr2⟩ := hwu_int r hrf hre
        exact ⟨e₀, f₀, hef, hr1, hr2⟩
      · have hf1 : f ≠ e₀ := fun h => hne (he1.trans h.symm)
        rw [if_neg hf1, if_neg hf2] at hrf
        have hnotM : r ∉ M := fun hrM => (hM_avoid r hrM).2 f hf1 hf2 (by
          obtain ⟨t, ht, rfl⟩ := hrf; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
        rcases hγu_Mc_sub ⟨hre, hnotM⟩ with hr1 | hr2
        · exact ⟨e₀, f, Ne.symm hf1, hr1, hrf⟩
        · exact ⟨f₀, f, Ne.symm hf2, hr2, hrf⟩
    · by_cases he2 : e = f₀
      · rw [if_neg he1, if_pos he2] at hre
        by_cases hf1 : f = e₀
        · rw [if_pos hf1] at hrf
          obtain ⟨_, hr1, hr2⟩ := hwu_int r hre hrf
          exact ⟨e₀, f₀, hef, hr1, hr2⟩
        · have hf2 : f ≠ f₀ := fun h => hne (he2.trans h.symm)
          rw [if_neg hf1, if_neg hf2] at hrf
          have hnotM : r ∉ M := fun hrM => (hM_avoid r hrM).2 f hf1 hf2 (by
            obtain ⟨t, ht, rfl⟩ := hrf; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
          rcases hγw_Mc_sub ⟨hre, hnotM⟩ with hr1 | hr2
          · exact ⟨e₀, f, Ne.symm hf1, hr1, hrf⟩
          · exact ⟨f₀, f, Ne.symm hf2, hr2, hrf⟩
      · rw [if_neg he1, if_neg he2] at hre
        have hnotM : r ∉ M := fun hrM => (hM_avoid r hrM).2 e he1 he2 (by
          obtain ⟨t, ht, rfl⟩ := hre; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
        by_cases hf1 : f = e₀
        · rw [if_pos hf1] at hrf
          rcases hγu_Mc_sub ⟨hrf, hnotM⟩ with hr1 | hr2
          · exact ⟨e, e₀, he1, hre, hr1⟩
          · exact ⟨e, f₀, he2, hre, hr2⟩
        · by_cases hf2 : f = f₀
          · rw [if_neg hf1, if_pos hf2] at hrf
            rcases hγw_Mc_sub ⟨hrf, hnotM⟩ with hr1 | hr2
            · exact ⟨e, e₀, he1, hre, hr1⟩
            · exact ⟨e, f₀, he2, hre, hr2⟩
          · rw [if_neg hf1, if_neg hf2] at hrf
            exact ⟨e, f, hne, hre, hrf⟩
  -- Build the new AdmissibleK m
  let D' : AdmissibleK m :=
    { pos := D.pos
      arc := arc'
      pos_inj := D.pos_inj
      arc_inj := fun e => by
        dsimp [arc']; split_ifs with he hf
        · subst he; exact harc_e₀_inj
        · subst hf; exact harc_f₀_inj
        · exact D.arc_inj e
      avoids := fun e r hr v' => by
        rw [hint' e] at hr
        by_cases he1 : e = e₀
        · rw [if_pos he1] at hr
          by_cases hrM : r ∈ M
          · exact (hM_avoid r hrM).1 v'
          · rcases hγu_Mc_sub ⟨hr, hrM⟩ with h1 | h2
            · exact D.avoids e₀ r h1 v'
            · exact D.avoids f₀ r h2 v'
        · by_cases he2 : e = f₀
          · rw [if_neg he1, if_pos he2] at hr
            by_cases hrM : r ∈ M
            · exact (hM_avoid r hrM).1 v'
            · rcases hγw_Mc_sub ⟨hr, hrM⟩ with h1 | h2
              · exact D.avoids e₀ r h1 v'
              · exact D.avoids f₀ r h2 v'
          · rw [if_neg he1, if_neg he2] at hr
            exact D.avoids e r hr v'
      cr_fin := (D.cr_fin.diff).subset hcr_sub
      proper := fun e f hne r ⟨hre, hrf⟩ => by
        have hloc : ∀ g : EdgeK m, r ∈ arc' g '' Ioo (0 : unitInterval) 1 → r ∉ M →
            ∃ (W : Set Plane) (g₀ : EdgeK m), IsOpen W ∧ r ∈ W ∧
              (g ≠ e₀ → g ≠ f₀ → g₀ = g) ∧
              (g = e₀ ∨ g = f₀ → g₀ = e₀ ∨ g₀ = f₀) ∧
              r ∈ D.interior g₀ ∧ W ∩ arc' g '' Ioo (0 : unitInterval) 1 = W ∩ D.interior g₀ := by
          intro g hrg hrnotM
          rw [hint' g] at hrg ⊢
          by_cases hg1 : g = e₀
          · rw [if_pos hg1] at hrg ⊢
            obtain ⟨W, hWo, hrW, _, ⟨hrf0, hWeq⟩ | ⟨hre0, hWeq⟩⟩ := hnhds_u r ⟨hrg, hrnotM⟩
            · exact ⟨W, f₀, hWo, hrW, fun h _ => (h hg1).elim, fun _ => Or.inr rfl, hrf0, hWeq⟩
            · exact ⟨W, e₀, hWo, hrW, fun h _ => (h hg1).elim, fun _ => Or.inl rfl, hre0, hWeq⟩
          · by_cases hg2 : g = f₀
            · rw [if_neg hg1, if_pos hg2] at hrg ⊢
              obtain ⟨W, hWo, hrW, _, ⟨hre0, hWeq⟩ | ⟨hrf0, hWeq⟩⟩ := hnhds_w r ⟨hrg, hrnotM⟩
              · exact ⟨W, e₀, hWo, hrW, fun _ h => (h hg2).elim, fun _ => Or.inl rfl, hre0, hWeq⟩
              · exact ⟨W, f₀, hWo, hrW, fun _ h => (h hg2).elim, fun _ => Or.inr rfl, hrf0, hWeq⟩
            · rw [if_neg hg1, if_neg hg2] at hrg ⊢
              exact ⟨Set.univ, g, isOpen_univ, trivial, fun _ _ => rfl,
                fun h => h.elim (fun h' => (hg1 h').elim) (fun h' => (hg2 h').elim), hrg, rfl⟩
        have hrnotM : r ∉ M := by
          intro hrM
          rw [hint' e] at hre; rw [hint' f] at hrf
          by_cases he1 : e = e₀
          · rw [if_pos he1] at hre
            by_cases hf2 : f = f₀
            · rw [if_neg (by rw [hf2]; exact Ne.symm hef), if_pos hf2] at hrf
              exact Set.notMem_empty r (hM_disj ▸ ⟨⟨hrf, hre⟩, hrM⟩)
            · have hf1 : f ≠ e₀ := fun h => hne (he1.trans h.symm)
              rw [if_neg hf1, if_neg hf2] at hrf
              obtain ⟨t, ht, rfl⟩ := hrf
              exact (hM_avoid _ hrM).2 f hf1 hf2 ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
          · by_cases he2 : e = f₀
            · rw [if_neg he1, if_pos he2] at hre
              by_cases hf1 : f = e₀
              · rw [if_pos hf1] at hrf
                exact Set.notMem_empty r (hM_disj ▸ ⟨⟨hre, hrf⟩, hrM⟩)
              · have hf2 : f ≠ f₀ := fun h => hne (he2.trans h.symm)
                rw [if_neg hf1, if_neg hf2] at hrf
                obtain ⟨t, ht, rfl⟩ := hrf
                exact (hM_avoid _ hrM).2 f hf1 hf2 ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
            · rw [if_neg he1, if_neg he2] at hre
              obtain ⟨t, ht, rfl⟩ := hre
              exact (hM_avoid _ hrM).2 e he1 he2 ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
        obtain ⟨We, e', hWe_o, hrWe, he_out, he_in, hre', hWe_eq⟩ := hloc e hre hrnotM
        obtain ⟨Wf, f', hWf_o, hrWf, hf_out, hf_in, hrf', hWf_eq⟩ := hloc f hrf hrnotM
        have he'f' : e' ≠ f' := by
          intro heq
          by_cases he_ef : e = e₀ ∨ e = f₀
          · by_cases hf_ef : f = e₀ ∨ f = f₀
            · -- {e, f} = {e₀, f₀}; show e' ≠ f' using disjointness of pieces of γ_w and γ_u
              rw [hint' e] at hre; rw [hint' f] at hrf
              have hr_wu : r ∈ γ_w '' Ioo (0 : unitInterval) 1 ∧ r ∈ γ_u '' Ioo (0 : unitInterval) 1 := by
                rcases he_ef with rfl | rfl <;> rcases hf_ef with rfl | rfl
                · exact (hne rfl).elim
                · rw [if_pos rfl] at hre; rw [if_neg (Ne.symm hef), if_pos rfl] at hrf; exact ⟨hrf, hre⟩
                · rw [if_neg (Ne.symm hef), if_pos rfl] at hre; rw [if_pos rfl] at hrf; exact ⟨hre, hrf⟩
                · exact (hne rfl).elim
              -- In fact on γ_w ∩ γ_u, γ_w comes ONLY from f₀ (γ₂(b1, 1)) and γ_u comes ONLY from e₀ (γ₁(b2, 1))!
              have hwe : r ∈ γ_w '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := ⟨hr_wu.1, hrnotM⟩
              have hue : r ∈ γ_u '' Ioo (0 : unitInterval) 1 ∩ Mᶜ := ⟨hr_wu.2, hrnotM⟩
              rw [hγw_Mc] at hwe; rw [hγu_Mc] at hue
              -- Show that if e = e₀ and f = f₀, then W_e ∩ γ_u cannot equal W_e ∩ D.interior f₀ if r ∈ γ₁(b2, 1)...
              -- Wait: r ∈ D.interior e₀ ∩ D.interior f₀, and at r ∈ γ₂(b1, 1) ∩ γ₁(b2, 1), γ_w matches f₀ and γ_u matches e₀!
              -- If e' = f', then W = We ∩ Wf has W ∩ γ_w = W ∩ D.interior e' = W ∩ γ_u, impossible because
              -- r ∈ γ_w ∩ γ_u is an isolated crossing (D.crossings is finite!), wait — even simpler:
              -- Since W ∩ γ_w = W ∩ D.interior e' and W ∩ γ_u = W ∩ D.interior e', every point of W ∩ D.interior e'
              -- would be in γ_w ∩ γ_u ⊆ D.interior e₀ ∩ D.interior f₀ ⊆ D.crossings (FINITE!),
              -- whereas D.interior e' contains infinitely many points in W (since γ_e' is continuous injective)!
              let W : Set Plane := We ∩ Wf
              have hWo : IsOpen W := hWe_o.inter hWf_o
              have hrW : r ∈ W := ⟨hrWe, hrWf⟩
              have hsub_cr : W ∩ D.interior e' ⊆ D.crossings := by
                intro z ⟨hzW, hze'⟩
                have hz_e : z ∈ arc' e '' Ioo (0 : unitInterval) 1 := by
                  have : z ∈ We ∩ arc' e '' Ioo (0 : unitInterval) 1 := by rw [hWe_eq]; exact ⟨hzW.1, hze'⟩
                  exact this.2
                have hz_f : z ∈ arc' f '' Ioo (0 : unitInterval) 1 := by
                  have : z ∈ Wf ∩ arc' f '' Ioo (0 : unitInterval) 1 := by rw [hWf_eq, ← heq]; exact ⟨hzW.2, hze'⟩
                  exact this.2
                exact (hcr_sub ⟨e, f, hne, hz_e, hz_f⟩).1
              obtain ⟨t0, ht0, ht0eq⟩ := hre'
              have hnhds_t : ∀ᶠ t in 𝓝 t0, D.arc e' t ∈ W ∧ t ∈ Ioo (0 : unitInterval) 1 :=
                ((D.arc e').continuous.continuousAt.eventually (by rw [ht0eq]; exact hWo.mem_nhds hrW)).and
                  (isOpen_Ioo.mem_nhds ht0)
              obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hnhds_t
              have hinf_Ioo : (Ioo (t0 : ℝ) (min 1 ((t0 : ℝ) + η))).Infinite :=
                Set.Ioo_infinite (lt_min ht0.2 (by linarith))
              have hsub_fin : (fun x : ℝ => D.arc e' (Set.projIcc 0 1 zero_le_one x)) ''
                  Ioo (t0 : ℝ) (min 1 ((t0 : ℝ) + η)) ⊆ D.crossings := by
                rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
                have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht0.1.le hx1.le, le_trans hx2.le (min_le_left _ _)⟩
                have hd : dist (Set.projIcc 0 1 zero_le_one x) t0 < η := by
                  change |((Set.projIcc 0 1 zero_le_one x : unitInterval) : ℝ) - (t0 : ℝ)| < η
                  rw [Set.projIcc_of_mem zero_le_one hx01, abs_of_pos (sub_pos.mpr hx1)]
                  linarith [lt_of_lt_of_le hx2 (min_le_right _ _)]
                have hp' := hη hd
                exact hsub_cr ⟨hp'.1, ⟨_, hp'.2, rfl⟩⟩
              have hinj_x : Set.InjOn (fun x : ℝ => D.arc e' (Set.projIcc 0 1 zero_le_one x))
                  (Ioo (t0 : ℝ) (min 1 ((t0 : ℝ) + η))) := by
                intro x hx y hy hEq
                have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht0.1.le hx.1.le, le_trans hx.2.le (min_le_left _ _)⟩
                have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht0.1.le hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩
                have h1 := D.arc_inj e' hEq
                rw [Set.projIcc_of_mem zero_le_one hx01, Set.projIcc_of_mem zero_le_one hy01] at h1
                exact congrArg Subtype.val h1
              exact (hinf_Ioo.image hinj_x) (D.cr_fin.subset hsub_fin)
            · push Not at hf_ef
              have hf'_eq : f' = f := hf_out hf_ef.1 hf_ef.2
              rcases he_in he_ef with h1 | h1
              · exact hf_ef.1 (hf'_eq.symm.trans (heq.symm.trans h1))
              · exact hf_ef.2 (hf'_eq.symm.trans (heq.symm.trans h1))
          · push Not at he_ef
            have he'_eq : e' = e := he_out he_ef.1 he_ef.2
            by_cases hf_ef : f = e₀ ∨ f = f₀
            · rcases hf_in hf_ef with h1 | h1
              · exact he_ef.1 (he'_eq.symm.trans (heq.trans h1))
              · exact he_ef.2 (he'_eq.symm.trans (heq.trans h1))
            · push Not at hf_ef
              exact hne (he'_eq.symm.trans (heq.trans (hf_out hf_ef.1 hf_ef.2)))
        let W : Set Plane := We ∩ Wf
        have hWe' : W ∩ arc' e '' Ioo (0 : unitInterval) 1 = W ∩ D.interior e' := by
          ext z; constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have : z ∈ We ∩ D.interior e' := by rw [← hWe_eq]; exact ⟨h1, h3⟩
            exact ⟨⟨h1, h2⟩, this.2⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have : z ∈ We ∩ arc' e '' Ioo (0 : unitInterval) 1 := by rw [hWe_eq]; exact ⟨h1, h3⟩
            exact ⟨⟨h1, h2⟩, this.2⟩
        have hWf' : W ∩ arc' f '' Ioo (0 : unitInterval) 1 = W ∩ D.interior f' := by
          ext z; constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have : z ∈ Wf ∩ D.interior f' := by rw [← hWf_eq]; exact ⟨h2, h3⟩
            exact ⟨⟨h1, h2⟩, this.2⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have : z ∈ Wf ∩ arc' f '' Ioo (0 : unitInterval) 1 := by rw [hWf_eq]; exact ⟨h2, h3⟩
            exact ⟨⟨h1, h2⟩, this.2⟩
        exact crossesAt_of_eq_on_nhds (D.proper e' f' he'f' r ⟨hre', hrf'⟩)
          (hWe_o.inter hWf_o) ⟨hrWe, hrWf⟩ hWe' hWf'
      no_triple := fun e f g hef' hfg heg => by
        ext r; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hre, hrf⟩, hrg⟩
        -- At least one of e, f, g is neither e₀ nor f₀, so r ∉ M!
        have hex_third : ∃ x ∈ ({e, f, g} : Finset (EdgeK m)), x ≠ e₀ ∧ x ≠ f₀ := by
          by_contra h
          push Not at h
          have he : e = e₀ ∨ e = f₀ := by
            by_cases h1 : e = e₀; exact Or.inl h1; exact Or.inr (h e (by simp) h1)
          have hf : f = e₀ ∨ f = f₀ := by
            by_cases h1 : f = e₀; exact Or.inl h1; exact Or.inr (h f (by simp) h1)
          have hg : g = e₀ ∨ g = f₀ := by
            by_cases h1 : g = e₀; exact Or.inl h1; exact Or.inr (h g (by simp) h1)
          rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;>
            tauto
        have hrnotM : r ∉ M := by
          intro hrM
          obtain ⟨x, hxmem, hx1, hx2⟩ := hex_third
          have hrx : r ∈ D.interior x := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
            rcases hxmem with rfl | rfl | rfl
            · rw [hint' x, if_neg hx1, if_neg hx2] at hre; exact hre
            · rw [hint' x, if_neg hx1, if_neg hx2] at hrf; exact hrf
            · rw [hint' x, if_neg hx1, if_neg hx2] at hrg; exact hrg
          obtain ⟨t, ht, rfl⟩ := hrx
          exact (hM_avoid _ hrM).2 x hx1 hx2 ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
        -- Count how many of {e, f, g} are in {e₀, f₀}: 0, 1, or 2
        have hmap : ∀ x : EdgeK m, r ∈ arc' x '' Ioo (0 : unitInterval) 1 →
            (x ≠ e₀ ∧ x ≠ f₀ ∧ r ∈ D.interior x) ∨
            (x = e₀ ∧ r ∈ γ_u '' Ioo (0 : unitInterval) 1) ∨
            (x = f₀ ∧ r ∈ γ_w '' Ioo (0 : unitInterval) 1) := by
          intro x hrx
          rw [hint' x] at hrx
          by_cases hx1 : x = e₀
          · rw [if_pos hx1] at hrx; exact Or.inr (Or.inl ⟨hx1, hrx⟩)
          · by_cases hx2 : x = f₀
            · rw [if_neg hx1, if_pos hx2] at hrx; exact Or.inr (Or.inr ⟨hx2, hrx⟩)
            · rw [if_neg hx1, if_neg hx2] at hrx; exact Or.inl ⟨hx1, hx2, hrx⟩
        have h3 : ∀ a b c : EdgeK m, a ≠ b → b ≠ c → a ≠ c →
            r ∈ arc' a '' Ioo (0 : unitInterval) 1 →
            r ∈ arc' b '' Ioo (0 : unitInterval) 1 →
            r ∈ arc' c '' Ioo (0 : unitInterval) 1 → False := by
          intro a b c hab hbc hac hra hrb hrc
          rcases hmap a hra with ⟨ha1, ha2, hai⟩ | ⟨ha_eq, hau⟩ | ⟨ha_eq, haw⟩ <;>
          rcases hmap b hrb with ⟨hb1, hb2, hbi⟩ | ⟨hb_eq, hbu⟩ | ⟨hb_eq, hbw⟩ <;>
          rcases hmap c hrc with ⟨hc1, hc2, hci⟩ | ⟨hc_eq, hcu⟩ | ⟨hc_eq, hcw⟩
          · exact Set.notMem_empty r (D.no_triple a b c hab hbc hac ▸ ⟨⟨hai, hbi⟩, hci⟩)
          · rcases hγu_Mc_sub ⟨hcu, hrnotM⟩ with h0 | h0
            · exact Set.notMem_empty r (D.no_triple a b e₀ hab hb1 ha1 ▸ ⟨⟨hai, hbi⟩, h0⟩)
            · exact Set.notMem_empty r (D.no_triple a b f₀ hab hb2 ha2 ▸ ⟨⟨hai, hbi⟩, h0⟩)
          · rcases hγw_Mc_sub ⟨hcw, hrnotM⟩ with h0 | h0
            · exact Set.notMem_empty r (D.no_triple a b e₀ hab hb1 ha1 ▸ ⟨⟨hai, hbi⟩, h0⟩)
            · exact Set.notMem_empty r (D.no_triple a b f₀ hab hb2 ha2 ▸ ⟨⟨hai, hbi⟩, h0⟩)
          · rcases hγu_Mc_sub ⟨hbu, hrnotM⟩ with h0 | h0
            · exact Set.notMem_empty r (D.no_triple a c e₀ hac hc1 ha1 ▸ ⟨⟨hai, hci⟩, h0⟩)
            · exact Set.notMem_empty r (D.no_triple a c f₀ hac hc2 ha2 ▸ ⟨⟨hai, hci⟩, h0⟩)
          · exact hbc (hb_eq.trans hc_eq.symm)
          · obtain ⟨_, hr1, hr2⟩ := hwu_int r hcw hbu
            exact Set.notMem_empty r (D.no_triple e₀ f₀ a hef (Ne.symm ha2) (Ne.symm ha1) ▸ ⟨⟨hr1, hr2⟩, hai⟩)
          · rcases hγw_Mc_sub ⟨hbw, hrnotM⟩ with h0 | h0
            · exact Set.notMem_empty r (D.no_triple a c e₀ hac hc1 ha1 ▸ ⟨⟨hai, hci⟩, h0⟩)
            · exact Set.notMem_empty r (D.no_triple a c f₀ hac hc2 ha2 ▸ ⟨⟨hai, hci⟩, h0⟩)
          · obtain ⟨_, hr1, hr2⟩ := hwu_int r hbw hcu
            exact Set.notMem_empty r (D.no_triple e₀ f₀ a hef (Ne.symm ha2) (Ne.symm ha1) ▸ ⟨⟨hr1, hr2⟩, hai⟩)
          · exact hbc (hb_eq.trans hc_eq.symm)
          · rcases hγu_Mc_sub ⟨hau, hrnotM⟩ with h0 | h0
            · exact Set.notMem_empty r (D.no_triple b c e₀ hbc hc1 hb1 ▸ ⟨⟨hbi, hci⟩, h0⟩)
            · exact Set.notMem_empty r (D.no_triple b c f₀ hbc hc2 hb2 ▸ ⟨⟨hbi, hci⟩, h0⟩)
          · exact hac (ha_eq.trans hc_eq.symm)
          · obtain ⟨_, hr1, hr2⟩ := hwu_int r hcw hau
            exact Set.notMem_empty r (D.no_triple e₀ f₀ b hef (Ne.symm hb2) (Ne.symm hb1) ▸ ⟨⟨hr1, hr2⟩, hbi⟩)
          · exact hab (ha_eq.trans hb_eq.symm)
          · exact hab (ha_eq.trans hb_eq.symm)
          · exact hab (ha_eq.trans hb_eq.symm)
          · obtain ⟨_, hr1, hr2⟩ := hwu_int r hbw hau
            exact Set.notMem_empty r (D.no_triple e₀ f₀ c hef (Ne.symm hc2) (Ne.symm hc1) ▸ ⟨⟨hr1, hr2⟩, hci⟩)
          · exact hac (ha_eq.trans hc_eq.symm)
          · exact hbc (hb_eq.trans hc_eq.symm)
          · rcases hγw_Mc_sub ⟨haw, hrnotM⟩ with h0 | h0
            · exact Set.notMem_empty r (D.no_triple b c e₀ hbc hc1 hb1 ▸ ⟨⟨hbi, hci⟩, h0⟩)
            · exact Set.notMem_empty r (D.no_triple b c f₀ hbc hc2 hb2 ▸ ⟨⟨hbi, hci⟩, h0⟩)
          · obtain ⟨_, hr1, hr2⟩ := hwu_int r haw hcu
            exact Set.notMem_empty r (D.no_triple e₀ f₀ b hef (Ne.symm hb2) (Ne.symm hb1) ▸ ⟨⟨hr1, hr2⟩, hbi⟩)
          · exact hac (ha_eq.trans hc_eq.symm)
          · obtain ⟨_, hr1, hr2⟩ := hwu_int r haw hbu
            exact Set.notMem_empty r (D.no_triple e₀ f₀ c hef (Ne.symm hc2) (Ne.symm hc1) ▸ ⟨⟨hr1, hr2⟩, hci⟩)
          · exact hbc (hb_eq.trans hc_eq.symm)
          · exact hac (ha_eq.trans hc_eq.symm)
          · exact hab (ha_eq.trans hb_eq.symm)
          · exact hab (ha_eq.trans hb_eq.symm)
          · exact hab (ha_eq.trans hb_eq.symm)
        exact h3 e f g hef' hfg heg hre hrf hrg }
  refine ⟨D', rfl, ?_⟩
  have hsub : D'.crossings ⊆ D.crossings \ {p} := hcr_sub
  have hssub : D'.crossings ⊂ D.crossings :=
    Set.ssubset_iff_subset_ne.mpr ⟨hsub.trans Set.diff_subset,
      fun hEq => (hsub (hEq.symm ▸ hp_in_cr)).2 rfl⟩
  exact Set.ncard_lt_ncard hssub D.cr_fin

lemma exists_semisimple_admissible {m : ℕ} (D : AdmissibleK m) :
    ∃ D' : AdmissibleK m, D'.Semisimple ∧ D'.crossings.ncard ≤ D.crossings.ncard := by
  have hind : ∀ N : ℕ, ∀ D : AdmissibleK m, D.crossings.ncard = N →
      ∃ D' : AdmissibleK m, D'.Semisimple ∧ D'.crossings.ncard ≤ D.crossings.ncard := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro D hN
      by_cases hss : D.Semisimple
      · exact ⟨D, hss, le_rfl⟩
      · obtain ⟨D1, _, hlt⟩ := surgery_step D hss
        obtain ⟨D', hss', hle'⟩ := ih D1.crossings.ncard (by omega) D1 rfl
        exact ⟨D', hss', le_trans hle' hlt.le⟩
  exact hind D.crossings.ncard D rfl

/-! ### Part 3: Radial Straightening Near Every Vertex -/

noncomputable def orientedPath {m : ℕ} (D : AdmissibleK m) (v u : Fin m) (hvu : v ≠ u) :
    Path (D.pos v) (D.pos u) :=
  if h : v < u then D.arc ⟨(v, u), h⟩
  else (D.arc ⟨(u, v), lt_of_le_of_ne (not_lt.mp h) hvu.symm⟩).symm

lemma orientedPath_symm {m : ℕ} (D : AdmissibleK m) {v u : Fin m} (hvu : v ≠ u) :
    (orientedPath D v u hvu).symm = orientedPath D u v hvu.symm := by
  unfold orientedPath
  by_cases h : v < u
  · rw [dif_pos h, dif_neg (not_lt_of_gt h)]
  · have h' : u < v := lt_of_le_of_ne (not_lt.mp h) hvu.symm
    rw [dif_neg h, dif_pos h', Path.symm_symm]

lemma orientedPath_injective {m : ℕ} (D : AdmissibleK m) {v u : Fin m} (hvu : v ≠ u) :
    Function.Injective (orientedPath D v u hvu) := by
  unfold orientedPath; split_ifs
  · exact D.arc_inj _
  · exact path_symm_injective (D.arc_inj _)

lemma orientedPath_interior {m : ℕ} (D : AdmissibleK m) {v u : Fin m} (hvu : v ≠ u) :
    orientedPath D v u hvu '' Ioo (0 : unitInterval) 1 =
      if h : v < u then D.interior ⟨(v, u), h⟩
      else D.interior ⟨(u, v), lt_of_le_of_ne (not_lt.mp h) hvu.symm⟩ := by
  unfold orientedPath AdmissibleK.interior; split_ifs
  · rfl
  · exact path_symm_interior _

lemma straighten_one_path {a b : Plane} (γ : Path a b) (hγ : Function.Injective γ)
    {r : ℝ} (hr : 0 < r) (hb : r < ‖toC b - toC a‖) :
    ∃ (t_e : ℝ) (γ' : Path a b),
      0 < t_e ∧ t_e < 1 ∧
      ‖toC (γ (Set.projIcc 0 1 zero_le_one t_e)) - toC a‖ = r ∧
      (∀ t : unitInterval, t_e < (t : ℝ) → r < ‖toC (γ t) - toC a‖) ∧
      Function.Injective γ' ∧
      (∀ t : unitInterval, (t : ℝ) ≤ t_e →
        toC (γ' t) - toC a = (((t : ℝ) / t_e : ℝ) : ℂ) * (toC (γ (Set.projIcc 0 1 zero_le_one t_e)) - toC a)) ∧
      (∀ t : unitInterval, t_e ≤ (t : ℝ) → γ' t = γ t) := by
  let S : Set ℝ := {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ‖toC (γ (Set.projIcc 0 1 zero_le_one x)) - toC a‖ ≤ r}
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun x : ℝ => ‖toC (γ (Set.projIcc 0 1 zero_le_one x)) - toC a‖) :=
      continuous_norm.comp ((continuous_toC.comp (γ.continuous.comp continuous_projIcc)).sub continuous_const)
    exact isClosed_Icc.inter (isClosed_le hcont continuous_const)
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
    rw [h0, γ.source, sub_self, norm_zero]; exact hr.le⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hx => hx.1.2⟩
  set t_e := sSup S
  have ht_e_mem : t_e ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht_e_01 : t_e ∈ Icc (0 : ℝ) 1 := ht_e_mem.1
  have hcont_d : Continuous (fun x : ℝ => ‖toC (γ (Set.projIcc 0 1 zero_le_one x)) - toC a‖) :=
    continuous_norm.comp ((continuous_toC.comp (γ.continuous.comp continuous_projIcc)).sub continuous_const)
  have ht_e_pos : 0 < t_e := by
    have h0 : ‖toC (γ (Set.projIcc 0 1 zero_le_one 0)) - toC a‖ < r := by
      have h0' : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
      rw [h0', γ.source, sub_self, norm_zero]; exact hr
    have hnhds := hcont_d.continuousAt.eventually (gt_mem_nhds h0)
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp hnhds
    let x₀ := min (1 / 2 : ℝ) (δ / 2)
    have hx₀_pos : 0 < x₀ := by positivity
    have hx₀_mem : x₀ ∈ S := by
      refine ⟨⟨hx₀_pos.le, le_trans (min_le_left _ _) (by norm_num)⟩, le_of_lt (hδp ?_)⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
      linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
    exact lt_of_lt_of_le hx₀_pos (le_csSup hS_bdd hx₀_mem)
  have ht_e_lt1 : t_e < 1 := by
    refine lt_of_le_of_ne ht_e_01.2 ?_
    intro h1
    have := ht_e_mem.2
    have h1' : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
    rw [h1, h1', γ.target] at this
    linarith
  have hgt_r : ∀ t : unitInterval, t_e < (t : ℝ) → r < ‖toC (γ t) - toC a‖ := by
    intro t ht
    by_contra hle; push Not at hle
    have hmem : (t : ℝ) ∈ S := ⟨t.2, by rwa [Set.projIcc_of_mem zero_le_one t.2]⟩
    linarith [le_csSup hS_bdd hmem]
  have hte_eq_r : ‖toC (γ ⟨t_e, ht_e_01⟩) - toC a‖ = r := by
    have hle : ‖toC (γ ⟨t_e, ht_e_01⟩) - toC a‖ ≤ r := by
      have := ht_e_mem.2; rwa [Set.projIcc_of_mem zero_le_one ht_e_01] at this
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have hlt' : (fun x : ℝ => ‖toC (γ (Set.projIcc 0 1 zero_le_one x)) - toC a‖) t_e < r := by
      dsimp only; rwa [Set.projIcc_of_mem zero_le_one ht_e_01]
    have hnhds := hcont_d.continuousAt (x := t_e) |>.eventually (gt_mem_nhds hlt')
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp hnhds
    let x₁ := t_e + min ((1 - t_e) / 2) (δ / 2)
    have hx₁_gt : t_e < x₁ := by
      have : 0 < min ((1 - t_e) / 2) (δ / 2) := lt_min (by linarith) (by positivity)
      linarith
    have hx₁_le1 : x₁ ≤ 1 := by linarith [min_le_left ((1 - t_e) / 2) (δ / 2)]
    have hx₁_d : dist x₁ t_e < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₁_gt)]
      linarith [min_le_right ((1 - t_e) / 2) (δ / 2)]
    have hx₁_lt := hδp hx₁_d
    have hx₁_gt_r := hgt_r ⟨x₁, ⟨by linarith, hx₁_le1⟩⟩ hx₁_gt
    rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, hx₁_le1⟩] at hx₁_lt
    linarith
  set q := γ ⟨t_e, ht_e_01⟩
  let γ' : Path a b :=
    { toFun := fun t =>
        if (t : ℝ) ≤ t_e then
          fromC (toC a + (((t : ℝ) / t_e : ℝ) : ℂ) * (toC q - toC a))
        else γ t
      continuous_toFun := by
        let g : ℝ → Plane := fun x =>
          if x ≤ t_e then fromC (toC a + ((x / t_e : ℝ) : ℂ) * (toC q - toC a))
          else γ (Set.projIcc 0 1 zero_le_one x)
        have hg1_cont : Continuous (fun x : ℝ => fromC (toC a + ((x / t_e : ℝ) : ℂ) * (toC q - toC a))) :=
          continuous_fromC.comp (by fun_prop)
        have hg1 : ContinuousOn g (Icc (0 : ℝ) t_e) :=
          hg1_cont.continuousOn.congr (fun x hx => by simp [g, hx.2])
        have hg2 : ContinuousOn g (Icc t_e 1) :=
          (γ.continuous.comp continuous_projIcc).continuousOn.congr (fun x hx => by
            by_cases h : x ≤ t_e
            · have heq : x = t_e := le_antisymm h hx.1
              subst heq; simp only [g, le_refl, ↓reduceIte, div_self ht_e_pos.ne', Complex.ofReal_one,
                one_mul, add_sub_cancel, fromC_toC]
              dsimp [q]; congr 1; exact (Set.projIcc_of_mem zero_le_one ht_e_01).symm
            · simp [g, h])
        have hg12 : ContinuousOn g (Icc (0 : ℝ) 1) := by
          rw [← Icc_union_Icc_eq_Icc ht_e_pos.le ht_e_lt1.le]
          exact hg1.union_of_isClosed hg2 isClosed_Icc isClosed_Icc
        have hcomp := hg12.comp_continuous continuous_subtype_val (fun t => t.2)
        refine hcomp.congr fun t => ?_
        dsimp [g]; split_ifs
        · rfl
        · congr 1; exact Set.projIcc_of_mem zero_le_one t.2
      source' := by
        change (if (0 : ℝ) ≤ t_e then fromC (toC a + (((0 : ℝ) / t_e : ℝ) : ℂ) * (toC q - toC a)) else _) = a
        rw [if_pos ht_e_pos.le, zero_div, Complex.ofReal_zero, zero_mul, add_zero, fromC_toC]
      target' := by
        change (if (1 : ℝ) ≤ t_e then _ else γ 1) = b
        rw [if_neg (not_le_of_gt ht_e_lt1), γ.target] }
  have hγ'_inj : Function.Injective γ' := by
    intro s t hst
    have hnorm_le : ∀ x : unitInterval, (x : ℝ) ≤ t_e →
        ‖toC (γ' x) - toC a‖ = ((x : ℝ) / t_e) * r := by
      intro x hx
      have h1 : γ' x = fromC (toC a + (((x : ℝ) / t_e : ℝ) : ℂ) * (toC q - toC a)) := by
        dsimp [γ']; rw [if_pos hx]
      rw [h1, toC_fromC, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg x.2.1 ht_e_pos.le), hte_eq_r]
    by_cases hs : (s : ℝ) ≤ t_e <;> by_cases ht : (t : ℝ) ≤ t_e
    · have hns := hnorm_le s hs
      have hnt := hnorm_le t ht
      rw [hst] at hns
      have hdiv : (s : ℝ) / t_e = (t : ℝ) / t_e := mul_right_cancel₀ hr.ne' (hns.symm.trans hnt)
      exact Subtype.ext (div_left_inj' ht_e_pos.ne' |>.mp hdiv)
    · exfalso
      have hns := hnorm_le s hs
      have hle_r : ‖toC (γ' s) - toC a‖ ≤ r := by
        rw [hns]; exact mul_le_of_le_one_left hr.le ((div_le_one ht_e_pos).mpr hs)
      have hgt : r < ‖toC (γ' t) - toC a‖ := by
        have h1 : γ' t = γ t := by dsimp [γ']; rw [if_neg ht]
        rw [h1]; exact hgt_r t (lt_of_not_ge ht)
      rw [hst] at hle_r; linarith
    · exfalso
      have hnt := hnorm_le t ht
      have hle_r : ‖toC (γ' t) - toC a‖ ≤ r := by
        rw [hnt]; exact mul_le_of_le_one_left hr.le ((div_le_one ht_e_pos).mpr ht)
      have hgt : r < ‖toC (γ' s) - toC a‖ := by
        have h1 : γ' s = γ s := by dsimp [γ']; rw [if_neg hs]
        rw [h1]; exact hgt_r s (lt_of_not_ge hs)
      rw [← hst] at hle_r; linarith
    · have h1 : γ' s = γ s := by dsimp [γ']; rw [if_neg hs]
      have h2 : γ' t = γ t := by dsimp [γ']; rw [if_neg ht]
      rw [h1, h2] at hst; exact hγ hst
  have hproj_te : Set.projIcc (0 : ℝ) 1 zero_le_one t_e = ⟨t_e, ht_e_01⟩ :=
    Set.projIcc_of_mem zero_le_one ht_e_01
  refine ⟨t_e, γ', ht_e_pos, ht_e_lt1, by rwa [hproj_te], hgt_r, hγ'_inj, ?_, ?_⟩
  · intro t ht
    have h1 : γ' t = fromC (toC a + (((t : ℝ) / t_e : ℝ) : ℂ) * (toC q - toC a)) := by
      dsimp [γ']; rw [if_pos ht]
    rw [h1, toC_fromC, add_sub_cancel_left, hproj_te]
  · intro t ht
    by_cases heq : (t : ℝ) = t_e
    · have ht_eq : t = ⟨t_e, ht_e_01⟩ := Subtype.ext heq
      subst ht_eq
      change (if t_e ≤ t_e then fromC (toC a + ((t_e / t_e : ℝ) : ℂ) * (toC q - toC a)) else _) = q
      rw [if_pos le_rfl, div_self ht_e_pos.ne', Complex.ofReal_one, one_mul, add_sub_cancel, fromC_toC]
    · dsimp [γ']; rw [if_neg (not_le_of_gt (lt_of_le_of_ne ht (Ne.symm heq)))]

lemma exists_radially_straight_semisimple {m : ℕ} (D : AdmissibleK m) (hss : D.Semisimple) :
    ∃ (D' : AdmissibleK m) (ε : ℝ) (α : Fin m → Fin m → ℝ) (ρ : Fin m → Fin m → ℝ → ℝ),
      D'.pos = D.pos ∧ D'.Semisimple ∧ D'.crossings ⊆ D.crossings ∧
      0 < ε ∧ ε < 1 / 4 ∧
      (∀ v : Fin m, Set.InjOn (α v) ((Finset.univ.erase v : Finset (Fin m)) : Set (Fin m))) ∧
      (∀ v u : Fin m, -Real.pi < α v u ∧ α v u ≤ Real.pi) ∧
      (∀ v u : Fin m, ∀ hvu : v ≠ u,
        ContinuousOn (ρ v u) (Icc 0 ε) ∧ ρ v u 0 = 0 ∧
        (∀ s ∈ Ioc (0 : ℝ) ε, 0 < ρ v u s) ∧
        ∀ s : unitInterval, (s : ℝ) ≤ ε →
          toC (orientedPath D' v u hvu s) - toC (D'.pos v) =
            ((ρ v u (s : ℝ) : ℝ) : ℂ) * Complex.exp ((α v u : ℂ) * Complex.I)) := by
  classical
  -- Induction on k ≤ m: straighten all vertices v with v.val < k
  have hind : ∀ k ≤ m,
      ∃ (Dk : AdmissibleK m) (r : Fin m → ℝ) (t_ex : Fin m → Fin m → ℝ),
        Dk.pos = D.pos ∧ Dk.Semisimple ∧ Dk.crossings ⊆ D.crossings ∧
        (∀ w : Fin m, w.val < k →
          0 < r w ∧
          (∀ v : Fin m, v ≠ w → r w < ‖toC (D.pos v) - toC (D.pos w)‖ / 2) ∧
          (∀ u : Fin m, ∀ hwu : w ≠ u,
            0 < t_ex w u ∧ t_ex w u < 1 ∧
            ‖toC (orientedPath Dk w u hwu (Set.projIcc 0 1 zero_le_one (t_ex w u))) - toC (D.pos w)‖ = r w ∧
            ∀ s : unitInterval, (s : ℝ) ≤ t_ex w u →
              toC (orientedPath Dk w u hwu s) - toC (D.pos w) =
                (((s : ℝ) / t_ex w u : ℝ) : ℂ) *
                  (toC (orientedPath Dk w u hwu (Set.projIcc 0 1 zero_le_one (t_ex w u))) - toC (D.pos w)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨D, fun _ => 1, fun _ _ => 1 / 2, rfl, hss, Subset.rfl, fun w hw => (Nat.not_lt_zero _ hw).elim⟩
    | succ k ih =>
      intro hkm
      obtain ⟨Dk, r, t_ex, hpos_k, hss_k, hcr_k, hinv_k⟩ := ih (Nat.le_of_succ_le hkm)
      let v : Fin m := ⟨k, hkm⟩
      -- Choose r_v > 0 avoiding all other vertices, all non-incident edges, and all crossings
      let badSet : Set Plane :=
        (⋃ w : {w : Fin m // w ≠ v}, {D.pos w.1}) ∪
        (⋃ e : {e : EdgeK m // e.1.1 ≠ v ∧ e.1.2 ≠ v}, Dk.arc e.1 '' Icc (0 : unitInterval) 1) ∪
        Dk.crossings
      have hbad_closed : IsClosed badSet := by
        refine (IsClosed.union ?_ ?_).union Dk.cr_fin.isClosed
        · exact isClosed_iUnion_of_finite (fun _ => isClosed_singleton)
        · exact isClosed_iUnion_of_finite (fun e => (isCompact_Icc.image (Dk.arc e.1).continuous).isClosed)
      have hv_not_bad : D.pos v ∉ badSet := by
        rintro ((h1 | h2) | h3)
        · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at h1
          obtain ⟨⟨w, hwv⟩, hEq⟩ := h1; exact hwv (D.pos_inj hEq.symm)
        · simp only [Set.mem_iUnion, Set.mem_image] at h2
          obtain ⟨⟨e, he1, he2⟩, t, ht, hte⟩ := h2
          by_cases ht0 : t = 0
          · rw [ht0, Path.source, hpos_k] at hte; exact he1 (D.pos_inj hte)
          · by_cases ht1 : t = 1
            · rw [ht1, Path.target, hpos_k] at hte; exact he2 (D.pos_inj hte)
            · exact Dk.avoids e (D.pos v) ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
                lt_of_le_of_ne ht.2 ht1⟩, hte⟩ v (by rw [hpos_k])
        · obtain ⟨e, f, _, hre, _⟩ := h3
          exact Dk.avoids e (D.pos v) hre v (by rw [hpos_k])
      have hopenC : IsOpen (toC '' badSetᶜ) := by
        have : toC '' badSetᶜ = fromC ⁻¹' badSetᶜ := by
          ext z; constructor
          · rintro ⟨q, hq, rfl⟩; simpa [fromC_toC] using hq
          · intro hz; exact ⟨fromC z, hz, toC_fromC z⟩
        rw [this]; exact hbad_closed.isOpen_compl.preimage continuous_fromC
      obtain ⟨r0, hr0_pos, hr0⟩ := Metric.isOpen_iff.mp hopenC (toC (D.pos v)) ⟨D.pos v, hv_not_bad, rfl⟩
      -- Also ensure r_v < ‖toC (D.pos w) - toC (D.pos v)‖ / 2 for all w ≠ v
      let distFin : Finset ℝ :=
        (Finset.univ.erase v).image (fun w => ‖toC (D.pos w) - toC (D.pos v)‖ / 2)
      let rv : ℝ := min (r0 / 2) (if h : distFin.Nonempty then distFin.min' h / 2 else 1)
      have hrv_pos : 0 < rv := by
        dsimp [rv]; apply lt_min (by positivity)
        split_ifs with hne
        · have hm := Finset.min'_mem distFin hne
          obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hm
          have hne_w : w ≠ v := (Finset.mem_erase.mp hw).1
          have hpos_d : 0 < ‖toC (D.pos w) - toC (D.pos v)‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne_w (D.pos_inj (toC_injective h))))
          linarith
        · exact one_pos
      have hrv_half : ∀ w : Fin m, w ≠ v → rv < ‖toC (D.pos w) - toC (D.pos v)‖ / 2 := by
        intro w hw
        have hmem : ‖toC (D.pos w) - toC (D.pos v)‖ / 2 ∈ distFin :=
          Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩, rfl⟩
        have hne : distFin.Nonempty := ⟨_, hmem⟩
        have hle1 : rv ≤ distFin.min' hne / 2 := by
          dsimp [rv]; rw [dif_pos hne]; exact min_le_right _ _
        have hle2 : distFin.min' hne ≤ ‖toC (D.pos w) - toC (D.pos v)‖ / 2 := Finset.min'_le _ _ hmem
        have hpos_d : 0 < ‖toC (D.pos w) - toC (D.pos v)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hw (D.pos_inj (toC_injective h))))
        linarith
      have hball_avoid : ∀ q : Plane, ‖toC q - toC (D.pos v)‖ ≤ rv → q ∉ badSet := by
        intro q hq
        have hlt : ‖toC q - toC (D.pos v)‖ < r0 := by
          have : rv ≤ r0 / 2 := min_le_left _ _; linarith
        have hmem : toC q ∈ Metric.ball (toC (D.pos v)) r0 := by
          rw [Metric.mem_ball, dist_eq_norm]; exact hlt
        obtain ⟨q', hq', hqeq⟩ := hr0 hmem
        rwa [← toC_injective hqeq]
      -- Straighten every edge incident to v using straighten_one_path!
      have hstr : ∀ u : Fin m, ∀ hvu : v ≠ u,
          ∃ (t_u : ℝ) (γ' : Path (Dk.pos v) (Dk.pos u)),
            0 < t_u ∧ t_u < 1 ∧
            ‖toC (orientedPath Dk v u hvu (Set.projIcc 0 1 zero_le_one t_u)) - toC (D.pos v)‖ = rv ∧
            (∀ t : unitInterval, t_u < (t : ℝ) → rv < ‖toC (orientedPath Dk v u hvu t) - toC (D.pos v)‖) ∧
            Function.Injective γ' ∧
            (∀ t : unitInterval, (t : ℝ) ≤ t_u →
              toC (γ' t) - toC (D.pos v) = (((t : ℝ) / t_u : ℝ) : ℂ) *
                (toC (orientedPath Dk v u hvu (Set.projIcc 0 1 zero_le_one t_u)) - toC (D.pos v))) ∧
            (∀ t : unitInterval, t_u ≤ (t : ℝ) → γ' t = orientedPath Dk v u hvu t) := by
        intro u hvu
        have hdu : rv < ‖toC (Dk.pos u) - toC (Dk.pos v)‖ := by
          rw [hpos_k]; have := hrv_half u hvu.symm
          have hpos : 0 < ‖toC (D.pos u) - toC (D.pos v)‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hvu.symm (D.pos_inj (toC_injective h))))
          linarith
        obtain ⟨t_u, γ', h1, h2, h3, h4, h5, h6, h7⟩ :=
          straighten_one_path (orientedPath Dk v u hvu) (orientedPath_injective Dk hvu) hrv_pos hdu
        have htoC_k : toC (Dk.pos v) = toC (D.pos v) := congrArg toC (congrFun hpos_k v)
        rw [htoC_k] at h3 h4 h6
        exact ⟨t_u, γ', h1, h2, h3, h4, h5, h6, h7⟩
      let t_v : (u : Fin m) → v ≠ u → ℝ := fun u hvu => Classical.choose (hstr u hvu)
      let γ_v : (u : Fin m) → (hvu : v ≠ u) → Path (Dk.pos v) (Dk.pos u) :=
        fun u hvu => Classical.choose (Classical.choose_spec (hstr u hvu))
      have hspec_v : ∀ (u : Fin m) (hvu : v ≠ u),
          0 < t_v u hvu ∧ t_v u hvu < 1 ∧
          ‖toC (orientedPath Dk v u hvu (Set.projIcc 0 1 zero_le_one (t_v u hvu))) - toC (D.pos v)‖ = rv ∧
          (∀ t : unitInterval, t_v u hvu < (t : ℝ) → rv < ‖toC (orientedPath Dk v u hvu t) - toC (D.pos v)‖) ∧
          Function.Injective (γ_v u hvu) ∧
          (∀ t : unitInterval, (t : ℝ) ≤ t_v u hvu →
            toC (γ_v u hvu t) - toC (D.pos v) = (((t : ℝ) / t_v u hvu : ℝ) : ℂ) *
              (toC (orientedPath Dk v u hvu (Set.projIcc 0 1 zero_le_one (t_v u hvu))) - toC (D.pos v))) ∧
          (∀ t : unitInterval, t_v u hvu ≤ (t : ℝ) → γ_v u hvu t = orientedPath Dk v u hvu t) :=
        fun u hvu => Classical.choose_spec (Classical.choose_spec (hstr u hvu))
      -- Define new arcs
      let arc' : (e : EdgeK m) → Path (Dk.pos e.1.1) (Dk.pos e.1.2) := fun e =>
        if h1 : e.1.1 = v then
          (γ_v e.1.2 (h1 ▸ ne_of_lt e.2)).cast (by rw [h1]) rfl
        else if h2 : e.1.2 = v then
          (γ_v e.1.1 (h2 ▸ ne_of_gt e.2)).symm.cast rfl (by rw [h2])
        else Dk.arc e
      let Bv : Set Plane := {q | ‖toC q - toC (D.pos v)‖ ≤ rv}
      have hBv_closed : IsClosed Bv :=
        isClosed_le (continuous_norm.comp (continuous_toC.sub continuous_const)) continuous_const
      let int' : EdgeK m → Set Plane := fun e => arc' e '' Ioo (0 : unitInterval) 1
      have harc'_inj : ∀ e : EdgeK m, Function.Injective (arc' e) := by
        intro e
        dsimp only [arc']
        split_ifs with h1 h2
        · intro s t hst; exact (hspec_v e.1.2 (h1 ▸ ne_of_lt e.2)).2.2.2.2.1 hst
        · intro s t hst; exact path_symm_injective (hspec_v e.1.1 (h2 ▸ ne_of_gt e.2)).2.2.2.2.1 hst
        · exact Dk.arc_inj e
      have hγv_mem_Bv : ∀ (u : Fin m) (hvu : v ≠ u) (t : unitInterval),
          (t : ℝ) ≤ t_v u hvu → γ_v u hvu t ∈ Bv := by
        intro u hvu t ht
        obtain ⟨ht0, _, hnr, _, _, hlin, _⟩ := hspec_v u hvu
        change ‖toC (γ_v u hvu t) - toC (D.pos v)‖ ≤ rv
        rw [hlin t ht, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg t.2.1 ht0.le), hnr]
        exact mul_le_of_le_one_left hrv_pos.le ((div_le_one ht0).mpr ht)
      have hγv_out_gt : ∀ (u : Fin m) (hvu : v ≠ u) (t : unitInterval),
          γ_v u hvu t ∉ Bv → t_v u hvu < (t : ℝ) := by
        intro u hvu t hnotB
        by_contra hle; push Not at hle
        exact hnotB (hγv_mem_Bv u hvu t hle)
      have hγv_in_le : ∀ (u : Fin m) (hvu : v ≠ u) (t : unitInterval),
          γ_v u hvu t ∈ Bv → (t : ℝ) ≤ t_v u hvu := by
        intro u hvu t hB
        by_contra hgt; push Not at hgt
        obtain ⟨_, _, _, hgt_r, _, _, hag⟩ := hspec_v u hvu
        have h1 : γ_v u hvu t = orientedPath Dk v u hvu t := hag t hgt.le
        have h2 : rv < ‖toC (orientedPath Dk v u hvu t) - toC (D.pos v)‖ := hgt_r t hgt
        change ‖toC (γ_v u hvu t) - toC (D.pos v)‖ ≤ rv at hB
        rw [h1] at hB; linarith
      have hγv_out_sub : ∀ (u : Fin m) (hvu : v ≠ u),
          γ_v u hvu '' Ioo (0 : unitInterval) 1 ∩ Bvᶜ ⊆
          orientedPath Dk v u hvu '' Ioo (0 : unitInterval) 1 := by
        rintro u hvu _ ⟨⟨t, ht, rfl⟩, hnotB⟩
        have hgt := hγv_out_gt u hvu t hnotB
        exact ⟨t, ht, ((hspec_v u hvu).2.2.2.2.2.2 t hgt.le).symm⟩
      have hint'_eq_1 : ∀ (e : EdgeK m) (h1 : e.1.1 = v),
          int' e = γ_v e.1.2 (h1 ▸ ne_of_lt e.2) '' Ioo (0 : unitInterval) 1 := by
        intro e h1
        dsimp only [int', arc']
        rw [dif_pos h1]; rfl
      have hint'_eq_2 : ∀ (e : EdgeK m) (h1 : e.1.1 ≠ v) (h2 : e.1.2 = v),
          int' e = γ_v e.1.1 (h2 ▸ ne_of_gt e.2) '' Ioo (0 : unitInterval) 1 := by
        intro e h1 h2
        dsimp only [int', arc']
        rw [dif_neg h1, dif_pos h2]
        exact path_symm_interior (γ_v e.1.1 (h2 ▸ ne_of_gt e.2))
      have hint'_eq_3 : ∀ (e : EdgeK m), e.1.1 ≠ v → e.1.2 ≠ v →
          int' e = Dk.interior e := by
        intro e h1 h2
        dsimp only [int', arc', AdmissibleK.interior]
        rw [dif_neg h1, dif_neg h2]
      have hDk_int_1 : ∀ (e : EdgeK m) (h1 : e.1.1 = v),
          orientedPath Dk v e.1.2 (h1 ▸ ne_of_lt e.2) '' Ioo (0 : unitInterval) 1 = Dk.interior e := by
        intro e h1
        rw [orientedPath_interior Dk (h1 ▸ ne_of_lt e.2)]
        have hlt : v < e.1.2 := h1 ▸ e.2
        rw [dif_pos hlt]
        congr 1; exact Subtype.ext (Prod.ext h1.symm rfl)
      have hDk_int_2 : ∀ (e : EdgeK m) (h2 : e.1.2 = v),
          orientedPath Dk v e.1.1 (h2 ▸ ne_of_gt e.2) '' Ioo (0 : unitInterval) 1 = Dk.interior e := by
        intro e h2
        rw [orientedPath_interior Dk (h2 ▸ ne_of_gt e.2)]
        have hgt : e.1.1 < v := h2 ▸ e.2
        rw [dif_neg (not_lt_of_gt hgt)]
        congr 1; exact Subtype.ext (Prod.ext rfl h2.symm)
      have hint'_out_sub : ∀ e : EdgeK m, int' e ∩ Bvᶜ ⊆ Dk.interior e := by
        intro e
        by_cases h1 : e.1.1 = v
        · rw [hint'_eq_1 e h1, ← hDk_int_1 e h1]
          exact hγv_out_sub e.1.2 (h1 ▸ ne_of_lt e.2)
        · by_cases h2 : e.1.2 = v
          · rw [hint'_eq_2 e h1 h2, ← hDk_int_2 e h2]
            exact hγv_out_sub e.1.1 (h2 ▸ ne_of_gt e.2)
          · rw [hint'_eq_3 e h1 h2]; exact Set.inter_subset_left
      have hnoninc_disj_Bv : ∀ e : EdgeK m, e.1.1 ≠ v → e.1.2 ≠ v → int' e ∩ Bv = ∅ := by
        intro e h1 h2
        rw [Set.eq_empty_iff_forall_notMem]
        rintro q ⟨hqe, hqB⟩
        rw [hint'_eq_3 e h1 h2] at hqe
        obtain ⟨t, ht, rfl⟩ := hqe
        apply hball_avoid _ hqB
        left; right
        simp only [Set.mem_iUnion, Set.mem_image]
        exact ⟨⟨e, h1, h2⟩, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      have hinc_disj_Bv : ∀ (u₁ u₂ : Fin m) (h1 : v ≠ u₁) (h2 : v ≠ u₂), u₁ ≠ u₂ →
          (γ_v u₁ h1 '' Ioo (0 : unitInterval) 1) ∩ (γ_v u₂ h2 '' Ioo (0 : unitInterval) 1) ∩ Bv = ∅ := by
        intro u₁ u₂ h1 h2 hu12
        rw [Set.eq_empty_iff_forall_notMem]
        rintro q ⟨⟨⟨s, hs, hsq⟩, ⟨t, ht, htq⟩⟩, hqB⟩
        have hs_le : (s : ℝ) ≤ t_v u₁ h1 := hγv_in_le u₁ h1 s (hsq.symm ▸ hqB)
        have ht_le : (t : ℝ) ≤ t_v u₂ h2 := hγv_in_le u₂ h2 t (htq.symm ▸ hqB)
        obtain ⟨ht1_0, ht1_1, hnr1, _, _, hlin1, _⟩ := hspec_v u₁ h1
        obtain ⟨ht2_0, ht2_1, hnr2, _, _, hlin2, _⟩ := hspec_v u₂ h2
        set p1 := orientedPath Dk v u₁ h1 (Set.projIcc 0 1 zero_le_one (t_v u₁ h1))
        set p2 := orientedPath Dk v u₂ h2 (Set.projIcc 0 1 zero_le_one (t_v u₂ h2))
        have heq_vec : (((s : ℝ) / t_v u₁ h1 : ℝ) : ℂ) * (toC p1 - toC (D.pos v)) =
            (((t : ℝ) / t_v u₂ h2 : ℝ) : ℂ) * (toC p2 - toC (D.pos v)) := by
          rw [← hlin1 s hs_le, ← hlin2 t ht_le, hsq, htq]
        have hnorm_eq : ((s : ℝ) / t_v u₁ h1) * rv = ((t : ℝ) / t_v u₂ h2) * rv := by
          have h1n := congrArg norm heq_vec
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg s.2.1 ht1_0.le),
              Real.norm_of_nonneg (div_nonneg t.2.1 ht2_0.le), hnr1, hnr2] at h1n
          exact h1n
        have hsc_eq : (s : ℝ) / t_v u₁ h1 = (t : ℝ) / t_v u₂ h2 :=
          mul_right_cancel₀ hrv_pos.ne' hnorm_eq
        have hs_pos : (0 : ℝ) < (s : ℝ) := hs.1
        have hsc_ne : (((s : ℝ) / t_v u₁ h1 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (div_pos hs_pos ht1_0).ne'
        rw [← hsc_eq] at heq_vec
        have hz_eq : toC p1 - toC (D.pos v) = toC p2 - toC (D.pos v) :=
          mul_left_cancel₀ hsc_ne heq_vec
        have hp_eq : p1 = p2 := toC_injective (sub_left_inj.mp hz_eq)
        let e1 : EdgeK m := if h : v < u₁ then ⟨(v, u₁), h⟩ else ⟨(u₁, v), lt_of_le_of_ne (not_lt.mp h) h1.symm⟩
        let e2 : EdgeK m := if h : v < u₂ then ⟨(v, u₂), h⟩ else ⟨(u₂, v), lt_of_le_of_ne (not_lt.mp h) h2.symm⟩
        have hp1_int : p1 ∈ Dk.interior e1 := by
          have hmem : p1 ∈ orientedPath Dk v u₁ h1 '' Ioo (0 : unitInterval) 1 :=
            ⟨⟨t_v u₁ h1, ht1_0.le, ht1_1.le⟩, ⟨ht1_0, ht1_1⟩, by dsimp [p1]; rw [Set.projIcc_of_mem zero_le_one ⟨ht1_0.le, ht1_1.le⟩]⟩
          rw [orientedPath_interior Dk h1] at hmem
          dsimp only [e1]; split_ifs at hmem ⊢ <;> exact hmem
        have hp2_int : p2 ∈ Dk.interior e2 := by
          have hmem : p2 ∈ orientedPath Dk v u₂ h2 '' Ioo (0 : unitInterval) 1 :=
            ⟨⟨t_v u₂ h2, ht2_0.le, ht2_1.le⟩, ⟨ht2_0, ht2_1⟩, by dsimp [p2]; rw [Set.projIcc_of_mem zero_le_one ⟨ht2_0.le, ht2_1.le⟩]⟩
          rw [orientedPath_interior Dk h2] at hmem
          dsimp only [e2]; split_ifs at hmem ⊢ <;> exact hmem
        have he12_ne : e1 ≠ e2 := by
          intro heq
          have hpair : e1.1 = e2.1 := congrArg Subtype.val heq
          dsimp only [e1, e2] at hpair
          split_ifs at hpair with ha hb hb
          · exact hu12 (congrArg Prod.snd hpair)
          · exact h2 (congrArg Prod.fst hpair)
          · exact h1 (congrArg Prod.fst hpair).symm
          · exact hu12 (congrArg Prod.fst hpair)
        have hsh : sharesVertex e1 e2 := by
          dsimp only [sharesVertex, e1, e2]
          split_ifs <;> simp
        exact Set.notMem_empty p1 (hss_k e1 e2 he12_ne hsh ▸ ⟨hp1_int, hp_eq ▸ hp2_int⟩)
      have hint'_inter_outBv : ∀ e f : EdgeK m, e ≠ f → int' e ∩ int' f ⊆ Bvᶜ := by
        intro e f hef q ⟨hqe, hqf⟩ hqB
        by_cases he1 : e.1.1 = v
        · by_cases hf1 : f.1.1 = v
          · have hu : e.1.2 ≠ f.1.2 := fun h => hef (Subtype.ext (Prod.ext (he1.trans hf1.symm) h))
            rw [hint'_eq_1 e he1] at hqe; rw [hint'_eq_1 f hf1] at hqf
            exact Set.notMem_empty q (hinc_disj_Bv e.1.2 f.1.2 (he1 ▸ ne_of_lt e.2) (hf1 ▸ ne_of_lt f.2) hu ▸ ⟨⟨hqe, hqf⟩, hqB⟩)
          · by_cases hf2 : f.1.2 = v
            · have hu : e.1.2 ≠ f.1.1 := by
                have hlt1 : v < e.1.2 := he1 ▸ e.2
                have hlt2 : f.1.1 < v := hf2 ▸ f.2
                exact (lt_trans hlt2 hlt1).ne'
              rw [hint'_eq_1 e he1] at hqe; rw [hint'_eq_2 f hf1 hf2] at hqf
              exact Set.notMem_empty q (hinc_disj_Bv e.1.2 f.1.1 (he1 ▸ ne_of_lt e.2) (hf2 ▸ ne_of_gt f.2) hu ▸ ⟨⟨hqe, hqf⟩, hqB⟩)
            · exact Set.notMem_empty q (hnoninc_disj_Bv f hf1 hf2 ▸ ⟨hqf, hqB⟩)
        · by_cases he2 : e.1.2 = v
          · by_cases hf1 : f.1.1 = v
            · have hu : e.1.1 ≠ f.1.2 := by
                have hlt1 : e.1.1 < v := he2 ▸ e.2
                have hlt2 : v < f.1.2 := hf1 ▸ f.2
                exact (lt_trans hlt1 hlt2).ne
              rw [hint'_eq_2 e he1 he2] at hqe; rw [hint'_eq_1 f hf1] at hqf
              exact Set.notMem_empty q (hinc_disj_Bv e.1.1 f.1.2 (he2 ▸ ne_of_gt e.2) (hf1 ▸ ne_of_lt f.2) hu ▸ ⟨⟨hqe, hqf⟩, hqB⟩)
            · by_cases hf2 : f.1.2 = v
              · have hu : e.1.1 ≠ f.1.1 := fun h => hef (Subtype.ext (Prod.ext h (he2.trans hf2.symm)))
                rw [hint'_eq_2 e he1 he2] at hqe; rw [hint'_eq_2 f hf1 hf2] at hqf
                exact Set.notMem_empty q (hinc_disj_Bv e.1.1 f.1.1 (he2 ▸ ne_of_gt e.2) (hf2 ▸ ne_of_gt f.2) hu ▸ ⟨⟨hqe, hqf⟩, hqB⟩)
              · exact Set.notMem_empty q (hnoninc_disj_Bv f hf1 hf2 ▸ ⟨hqf, hqB⟩)
          · exact Set.notMem_empty q (hnoninc_disj_Bv e he1 he2 ▸ ⟨hqe, hqB⟩)
      have hint'_inter_sub : ∀ e f : EdgeK m, e ≠ f → int' e ∩ int' f ⊆ Dk.interior e ∩ Dk.interior f := by
        intro e f hef q hq
        have hnotB : q ∉ Bv := hint'_inter_outBv e f hef hq
        exact ⟨hint'_out_sub e ⟨hq.1, hnotB⟩, hint'_out_sub f ⟨hq.2, hnotB⟩⟩
      have havoids' : ∀ e : EdgeK m, ∀ q ∈ int' e, ∀ w : Fin m, q ≠ Dk.pos w := by
        intro e q hqe w hqw
        by_cases hqB : q ∈ Bv
        · by_cases hwv : w = v
          · subst hwv
            by_cases he1 : e.1.1 = v
            · rw [hint'_eq_1 e he1] at hqe
              obtain ⟨t, ht, htq⟩ := hqe
              have h0 : γ_v e.1.2 (he1 ▸ ne_of_lt e.2) 0 = Dk.pos v := Path.source _
              have hteq : t = 0 := (hspec_v e.1.2 (he1 ▸ ne_of_lt e.2)).2.2.2.2.1 (htq.trans (hqw.trans h0.symm))
              exact (ne_of_gt ht.1) hteq
            · by_cases he2 : e.1.2 = v
              · rw [hint'_eq_2 e he1 he2] at hqe
                obtain ⟨t, ht, htq⟩ := hqe
                have h0 : γ_v e.1.1 (he2 ▸ ne_of_gt e.2) 0 = Dk.pos v := Path.source _
                have hteq : t = 0 := (hspec_v e.1.1 (he2 ▸ ne_of_gt e.2)).2.2.2.2.1 (htq.trans (hqw.trans h0.symm))
                exact (ne_of_gt ht.1) hteq
              · exact Set.notMem_empty q (hnoninc_disj_Bv e he1 he2 ▸ ⟨hqe, hqB⟩)
          · apply hball_avoid q hqB
            left; left
            simp only [Set.mem_iUnion, Set.mem_singleton_iff]
            exact ⟨⟨w, hwv⟩, hqw.trans (by rw [hpos_k])⟩
        · exact Dk.avoids e q (hint'_out_sub e ⟨hqe, hqB⟩) w hqw
      have hcr'_sub : {p | ∃ e f : EdgeK m, e ≠ f ∧ p ∈ int' e ∧ p ∈ int' f} ⊆ Dk.crossings := by
        rintro p ⟨e, f, hef, hpe, hpf⟩
        have hsub := hint'_inter_sub e f hef ⟨hpe, hpf⟩
        exact ⟨e, f, hef, hsub.1, hsub.2⟩
      -- Local open neighborhood agreement for every edge outside Bv
      have hlocal_open : ∀ (e : EdgeK m) (r : Plane), r ∈ int' e → r ∉ Bv →
          ∃ W : Set Plane, IsOpen W ∧ r ∈ W ∧ W ∩ int' e = W ∩ Dk.interior e := by
        intro e r hre hrnotB
        by_cases he1 : e.1.1 = v
        · let u := e.1.2
          have hvu : v ≠ u := he1 ▸ ne_of_lt e.2
          let γ := orientedPath Dk v u hvu
          let K : Set Plane := γ '' {t : unitInterval | (t : ℝ) ≤ t_v u hvu}
          have hK_closed : IsClosed K := by
            have hsub_cl : IsClosed {t : unitInterval | (t : ℝ) ≤ t_v u hvu} :=
              isClosed_le continuous_subtype_val continuous_const
            exact (isCompact_univ.of_isClosed_subset hsub_cl (Set.subset_univ _)).image γ.continuous |>.isClosed
          refine ⟨Bvᶜ ∩ Kᶜ, hBv_closed.isOpen_compl.inter hK_closed.isOpen_compl, ⟨hrnotB, ?_⟩, ?_⟩
          · intro hrK
            rw [hint'_eq_1 e he1] at hre
            obtain ⟨t, ht, htq⟩ := hre
            have ht_gt : t_v u hvu < (t : ℝ) := hγv_out_gt u hvu t (htq.symm ▸ hrnotB)
            have ht_eq : γ t = r := ((hspec_v u hvu).2.2.2.2.2.2 t ht_gt.le).symm.trans htq
            obtain ⟨s, hs, hsq⟩ := hrK
            have hst : s = t := orientedPath_injective Dk hvu (hsq.trans ht_eq.symm)
            rw [hst] at hs; change (t : ℝ) ≤ t_v u hvu at hs; linarith
          · ext q; constructor
            · rintro ⟨hqW, hqe⟩
              exact ⟨hqW, hint'_out_sub e ⟨hqe, hqW.1⟩⟩
            · rintro ⟨hqW, hqk⟩
              refine ⟨hqW, ?_⟩
              rw [hint'_eq_1 e he1]; rw [← hDk_int_1 e he1] at hqk
              obtain ⟨t, ht, rfl⟩ := hqk
              have ht_gt : t_v u hvu < (t : ℝ) := by
                by_contra hle; push Not at hle
                exact hqW.2 ⟨t, hle, rfl⟩
              exact ⟨t, ht, (hspec_v u hvu).2.2.2.2.2.2 t ht_gt.le⟩
        · by_cases he2 : e.1.2 = v
          · let u := e.1.1
            have hvu : v ≠ u := he2 ▸ ne_of_gt e.2
            let γ := orientedPath Dk v u hvu
            let K : Set Plane := γ '' {t : unitInterval | (t : ℝ) ≤ t_v u hvu}
            have hK_closed : IsClosed K := by
              have hsub_cl : IsClosed {t : unitInterval | (t : ℝ) ≤ t_v u hvu} :=
                isClosed_le continuous_subtype_val continuous_const
              exact (isCompact_univ.of_isClosed_subset hsub_cl (Set.subset_univ _)).image γ.continuous |>.isClosed
            refine ⟨Bvᶜ ∩ Kᶜ, hBv_closed.isOpen_compl.inter hK_closed.isOpen_compl, ⟨hrnotB, ?_⟩, ?_⟩
            · intro hrK
              rw [hint'_eq_2 e he1 he2] at hre
              obtain ⟨t, ht, htq⟩ := hre
              have ht_gt : t_v u hvu < (t : ℝ) := hγv_out_gt u hvu t (htq.symm ▸ hrnotB)
              have ht_eq : γ t = r := ((hspec_v u hvu).2.2.2.2.2.2 t ht_gt.le).symm.trans htq
              obtain ⟨s, hs, hsq⟩ := hrK
              have hst : s = t := orientedPath_injective Dk hvu (hsq.trans ht_eq.symm)
              rw [hst] at hs; change (t : ℝ) ≤ t_v u hvu at hs; linarith
            · ext q; constructor
              · rintro ⟨hqW, hqe⟩
                exact ⟨hqW, hint'_out_sub e ⟨hqe, hqW.1⟩⟩
              · rintro ⟨hqW, hqk⟩
                refine ⟨hqW, ?_⟩
                rw [hint'_eq_2 e he1 he2]; rw [← hDk_int_2 e he2] at hqk
                obtain ⟨t, ht, rfl⟩ := hqk
                have ht_gt : t_v u hvu < (t : ℝ) := by
                  by_contra hle; push Not at hle
                  exact hqW.2 ⟨t, hle, rfl⟩
                exact ⟨t, ht, (hspec_v u hvu).2.2.2.2.2.2 t ht_gt.le⟩
          · exact ⟨Set.univ, isOpen_univ, trivial, by rw [hint'_eq_3 e he1 he2]⟩
      let D' : AdmissibleK m :=
        { pos := Dk.pos
          arc := arc'
          pos_inj := Dk.pos_inj
          arc_inj := harc'_inj
          avoids := havoids'
          cr_fin := Dk.cr_fin.subset hcr'_sub
          proper := by
            intro e f hef p ⟨hpe, hpf⟩
            have hpnotB : p ∉ Bv := hint'_inter_outBv e f hef ⟨hpe, hpf⟩
            have hp_k := hint'_inter_sub e f hef ⟨hpe, hpf⟩
            obtain ⟨We, hWe_open, hpWe, hWe_eq⟩ := hlocal_open e p hpe hpnotB
            obtain ⟨Wf, hWf_open, hpWf, hWf_eq⟩ := hlocal_open f p hpf hpnotB
            have hA : (We ∩ Wf) ∩ int' e = (We ∩ Wf) ∩ Dk.interior e := by
              ext q; constructor
              · rintro ⟨⟨hqe1, hqf1⟩, hqi⟩
                have h := (Set.ext_iff.mp hWe_eq q).mp ⟨hqe1, hqi⟩
                exact ⟨⟨hqe1, hqf1⟩, h.2⟩
              · rintro ⟨⟨hqe1, hqf1⟩, hqi⟩
                have h := (Set.ext_iff.mp hWe_eq q).mpr ⟨hqe1, hqi⟩
                exact ⟨⟨hqe1, hqf1⟩, h.2⟩
            have hB : (We ∩ Wf) ∩ int' f = (We ∩ Wf) ∩ Dk.interior f := by
              ext q; constructor
              · rintro ⟨⟨hqe1, hqf1⟩, hqi⟩
                have h := (Set.ext_iff.mp hWf_eq q).mp ⟨hqf1, hqi⟩
                exact ⟨⟨hqe1, hqf1⟩, h.2⟩
              · rintro ⟨⟨hqe1, hqf1⟩, hqi⟩
                have h := (Set.ext_iff.mp hWf_eq q).mpr ⟨hqf1, hqi⟩
                exact ⟨⟨hqe1, hqf1⟩, h.2⟩
            exact crossesAt_of_eq_on_nhds (Dk.proper e f hef p hp_k)
              (hWe_open.inter hWf_open) ⟨hpWe, hpWf⟩ hA hB
          no_triple := by
            intro e f g hef hfg heg
            rw [Set.eq_empty_iff_forall_notMem]
            rintro p ⟨⟨hpe, hpf⟩, hpg⟩
            have hp1 := hint'_inter_sub e f hef ⟨hpe, hpf⟩
            have hp2 := hint'_inter_sub e g heg ⟨hpe, hpg⟩
            exact Set.notMem_empty p (Dk.no_triple e f g hef hfg heg ▸ ⟨⟨hp1.1, hp1.2⟩, hp2.2⟩) }
      have hD'_ss : D'.Semisimple := by
        intro e f hef hsh
        rw [Set.eq_empty_iff_forall_notMem]
        rintro p ⟨hpe, hpf⟩
        have hp_k := hint'_inter_sub e f hef ⟨hpe, hpf⟩
        exact Set.notMem_empty p (hss_k e f hef hsh ▸ hp_k)
      have hD'_or_v : ∀ (u : Fin m) (hvu : v ≠ u), orientedPath D' v u hvu = γ_v u hvu := by
        intro u hvu
        apply Path.ext; funext t
        unfold orientedPath
        by_cases hlt : v < u
        · rw [dif_pos hlt]
          change (arc' ⟨(v, u), hlt⟩) t = γ_v u hvu t
          dsimp only [arc']; rw [dif_pos rfl]; rfl
        · have hgt : u < v := lt_of_le_of_ne (not_lt.mp hlt) hvu.symm
          rw [dif_neg hlt]
          change (arc' ⟨(u, v), hgt⟩).symm t = γ_v u hvu t
          dsimp only [arc']; rw [dif_neg (ne_of_lt hgt), dif_pos rfl]
          exact congrFun (congrArg DFunLike.coe (Path.symm_symm (γ_v u hvu))) t
      let r' : Fin m → ℝ := fun w => if w = v then rv else r w
      let t_ex' : Fin m → Fin m → ℝ := fun w u =>
        if _ : w = v then (if hvu : v ≠ u then t_v u hvu else 1 / 2) else t_ex w u
      refine ⟨D', r', t_ex', hpos_k, hD'_ss, hcr'_sub.trans hcr_k, ?_⟩
      intro w hw_lt
      by_cases hwv : w = v
      · subst hwv
        refine ⟨by simp [r', hrv_pos], by simpa [r'] using hrv_half, ?_⟩
        intro u hvu
        simp only [r', t_ex', ↓reduceIte, dif_pos rfl, dif_pos hvu]
        obtain ⟨ht0, ht1, hnr, _, _, hlin, hag⟩ := hspec_v u hvu
        have hproj_tv : Set.projIcc (0 : ℝ) 1 zero_le_one (t_v u hvu) = ⟨t_v u hvu, ht0.le, ht1.le⟩ :=
          Set.projIcc_of_mem zero_le_one ⟨ht0.le, ht1.le⟩
        have hq_eq : orientedPath D' v u hvu (Set.projIcc 0 1 zero_le_one (t_v u hvu)) =
            orientedPath Dk v u hvu (Set.projIcc 0 1 zero_le_one (t_v u hvu)) := by
          rw [hD'_or_v u hvu, hproj_tv]; exact hag ⟨t_v u hvu, ht0.le, ht1.le⟩ le_rfl
        refine ⟨ht0, ht1, by rw [hq_eq]; exact hnr, ?_⟩
        intro s hs
        rw [hq_eq, hD'_or_v u hvu]
        exact hlin s hs
      · have hw_k : w.val < k := by
          have : w.val ≠ k := fun h => hwv (Fin.ext h)
          omega
        obtain ⟨hrw_pos, hrw_half, hwu_inv⟩ := hinv_k w hw_k
        have hr'_w : r' w = r w := if_neg hwv
        have ht'_w : ∀ u, t_ex' w u = t_ex w u := fun u => by simp [t_ex', hwv]
        refine ⟨by rw [hr'_w]; exact hrw_pos, by rw [hr'_w]; exact hrw_half, ?_⟩
        intro u hwu
        rw [hr'_w, ht'_w u]
        obtain ⟨ht0, ht1, hnr, hlin⟩ := hwu_inv u hwu
        have hagree : ∀ s : unitInterval, (s : ℝ) ≤ t_ex w u →
            orientedPath D' w u hwu s = orientedPath Dk w u hwu s := by
          intro s hs
          by_cases huv : u = v
          · subst huv
            -- Prove t_v w hwv.symm ≤ 1 - t_ex w v via triangle inequality!
            obtain ⟨htv0, htv1, htv_nr, _, _, _, htv_ag⟩ := hspec_v w (Ne.symm hwv)
            have htv_le : t_v w (Ne.symm hwv) ≤ 1 - t_ex w v := by
              by_contra hgt; push Not at hgt
              let t0 : unitInterval := ⟨t_v w (Ne.symm hwv), htv0.le, htv1.le⟩
              let s0 : unitInterval := unitInterval.symm t0
              have hs0_le : (s0 : ℝ) ≤ t_ex w v := by
                change 1 - t_v w (Ne.symm hwv) ≤ t_ex w v; linarith
              have hq_rev : orientedPath Dk w v hwu s0 = orientedPath Dk v w (Ne.symm hwv) t0 := by
                rw [← orientedPath_symm Dk (Ne.symm hwv)]
                simp [Path.symm_apply, s0]
              have hnw : ‖toC (orientedPath Dk v w (Ne.symm hwv) t0) - toC (D.pos w)‖ ≤ r w := by
                rw [← hq_rev, hlin s0 hs0_le, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (div_nonneg s0.2.1 ht0.le), hnr]
                exact mul_le_of_le_one_left hrw_pos.le ((div_le_one ht0).mpr hs0_le)
              have hnv : ‖toC (D.pos v) - toC (orientedPath Dk v w (Ne.symm hwv) t0)‖ = rv := by
                rw [norm_sub_rev]
                simpa [t0, Set.projIcc_of_mem zero_le_one ⟨htv0.le, htv1.le⟩] using htv_nr
              have htri : ‖toC (D.pos v) - toC (D.pos w)‖ ≤
                  ‖toC (D.pos v) - toC (orientedPath Dk v w (Ne.symm hwv) t0)‖ +
                  ‖toC (orientedPath Dk v w (Ne.symm hwv) t0) - toC (D.pos w)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
              have h1 := hrw_half v (Ne.symm hwv)
              have h2 := hrv_half w hwv
              rw [norm_sub_rev] at h2
              linarith
            have hsymm_ge : t_v w (Ne.symm hwv) ≤ (unitInterval.symm s : ℝ) := by
              change t_v w (Ne.symm hwv) ≤ 1 - (s : ℝ); linarith
            calc orientedPath D' w v hwu s
                = (orientedPath D' v w (Ne.symm hwv)).symm s := by rw [orientedPath_symm]
              _ = orientedPath D' v w (Ne.symm hwv) (unitInterval.symm s) := rfl
              _ = γ_v w (Ne.symm hwv) (unitInterval.symm s) := by rw [hD'_or_v]
              _ = orientedPath Dk v w (Ne.symm hwv) (unitInterval.symm s) := htv_ag _ hsymm_ge
              _ = (orientedPath Dk v w (Ne.symm hwv)).symm s := rfl
              _ = orientedPath Dk w v hwu s := by rw [orientedPath_symm]
          · unfold orientedPath
            by_cases hlt : w < u
            · simp only [hlt, ↓reduceDIte, D', arc', hwv, huv]
            · simp only [hlt, ↓reduceDIte, D', arc', hwv, huv]
        have hproj_tex : Set.projIcc (0 : ℝ) 1 zero_le_one (t_ex w u) = ⟨t_ex w u, ht0.le, ht1.le⟩ :=
          Set.projIcc_of_mem zero_le_one ⟨ht0.le, ht1.le⟩
        refine ⟨ht0, ht1, ?_, ?_⟩
        · rw [hproj_tex, hagree ⟨t_ex w u, ht0.le, ht1.le⟩ le_rfl, ← hproj_tex]; exact hnr
        · intro s hs
          rw [hagree s hs, hproj_tex, hagree ⟨t_ex w u, ht0.le, ht1.le⟩ le_rfl, ← hproj_tex]
          exact hlin s hs
  obtain ⟨Dm, r, t_ex, hpos_m, hss_m, hcr_m, hinv_m⟩ := hind m le_rfl
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let tFin : Finset ℝ := pairs.image (fun p => t_ex p.1 p.2)
  let ε : ℝ := min (1 / 8) (if h : tFin.Nonempty then tFin.min' h / 2 else 1 / 8)
  have hε_pos : 0 < ε := by
    dsimp [ε]; apply lt_min (by norm_num)
    split_ifs with hne
    · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem tFin hne)
      have hne_p : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hpos_t : 0 < t_ex p.1 p.2 := ((hinv_m p.1 p.1.isLt).2.2 p.2 hne_p).1
      linarith
    · norm_num
  have hε_lt : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le_t : ∀ v u : Fin m, v ≠ u → ε ≤ t_ex v u := by
    intro v u hvu
    have hmem : t_ex v u ∈ tFin :=
      Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩, rfl⟩
    have hne : tFin.Nonempty := ⟨_, hmem⟩
    have h1 : ε ≤ tFin.min' hne / 2 := by dsimp [ε]; rw [dif_pos hne]; exact min_le_right _ _
    have h2 : tFin.min' hne ≤ t_ex v u := Finset.min'_le _ _ hmem
    have hpos_t : 0 < t_ex v u := ((hinv_m v v.isLt).2.2 u hvu).1
    linarith
  let α : Fin m → Fin m → ℝ := fun v u =>
    if h : v ≠ u then
      Complex.arg (toC (orientedPath Dm v u h (Set.projIcc 0 1 zero_le_one (t_ex v u))) - toC (Dm.pos v))
    else 0
  let ρ : Fin m → Fin m → ℝ → ℝ := fun v u s => (s / t_ex v u) * r v
  refine ⟨Dm, ε, α, ρ, hpos_m, hss_m, hcr_m, hε_pos, hε_lt, ?_, ?_, ?_⟩
  · intro v u₁ hu₁ u₂ hu₂ hαeq
    have hv1 : v ≠ u₁ := (Finset.mem_erase.mp hu₁).1.symm
    have hv2 : v ≠ u₂ := (Finset.mem_erase.mp hu₂).1.symm
    obtain ⟨hrv_pos, _, hinv_v⟩ := hinv_m v v.isLt
    obtain ⟨ht1_0, ht1_1, hnr1, _⟩ := hinv_v u₁ hv1
    obtain ⟨ht2_0, ht2_1, hnr2, _⟩ := hinv_v u₂ hv2
    have hp1_proj : Set.projIcc (0 : ℝ) 1 zero_le_one (t_ex v u₁) = ⟨t_ex v u₁, ht1_0.le, ht1_1.le⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨ht1_0.le, ht1_1.le⟩
    have hp2_proj : Set.projIcc (0 : ℝ) 1 zero_le_one (t_ex v u₂) = ⟨t_ex v u₂, ht2_0.le, ht2_1.le⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨ht2_0.le, ht2_1.le⟩
    set z₁ := toC (orientedPath Dm v u₁ hv1 ⟨t_ex v u₁, ht1_0.le, ht1_1.le⟩) - toC (Dm.pos v)
    set z₂ := toC (orientedPath Dm v u₂ hv2 ⟨t_ex v u₂, ht2_0.le, ht2_1.le⟩) - toC (Dm.pos v)
    have harg_eq : Complex.arg z₁ = Complex.arg z₂ := by
      simpa only [α, dif_pos hv1, dif_pos hv2, hp1_proj, hp2_proj] using hαeq
    have hnorm_eq : ‖z₁‖ = ‖z₂‖ := by
      dsimp only [z₁, z₂]
      have htoC_v : toC (Dm.pos v) = toC (D.pos v) := congrArg toC (congrFun hpos_m v)
      rw [htoC_v, ← hp1_proj, ← hp2_proj, hnr1, hnr2]
    have hz_eq : z₁ = z₂ := by
      rw [← Complex.norm_mul_exp_arg_mul_I z₁, ← Complex.norm_mul_exp_arg_mul_I z₂, hnorm_eq, harg_eq]
    have hp_eq : orientedPath Dm v u₁ hv1 ⟨t_ex v u₁, ht1_0.le, ht1_1.le⟩ =
        orientedPath Dm v u₂ hv2 ⟨t_ex v u₂, ht2_0.le, ht2_1.le⟩ :=
      toC_injective (sub_left_inj.mp hz_eq)
    by_contra hu12
    let e1 : EdgeK m := if h : v < u₁ then ⟨(v, u₁), h⟩ else ⟨(u₁, v), lt_of_le_of_ne (not_lt.mp h) hv1.symm⟩
    let e2 : EdgeK m := if h : v < u₂ then ⟨(v, u₂), h⟩ else ⟨(u₂, v), lt_of_le_of_ne (not_lt.mp h) hv2.symm⟩
    have hp1_int : orientedPath Dm v u₁ hv1 ⟨t_ex v u₁, ht1_0.le, ht1_1.le⟩ ∈ Dm.interior e1 := by
      have hmem : orientedPath Dm v u₁ hv1 ⟨t_ex v u₁, ht1_0.le, ht1_1.le⟩ ∈
          orientedPath Dm v u₁ hv1 '' Ioo (0 : unitInterval) 1 :=
        ⟨⟨t_ex v u₁, ht1_0.le, ht1_1.le⟩, ⟨ht1_0, ht1_1⟩, rfl⟩
      rw [orientedPath_interior Dm hv1] at hmem
      dsimp only [e1]; split_ifs at hmem ⊢ <;> exact hmem
    have hp2_int : orientedPath Dm v u₂ hv2 ⟨t_ex v u₂, ht2_0.le, ht2_1.le⟩ ∈ Dm.interior e2 := by
      have hmem : orientedPath Dm v u₂ hv2 ⟨t_ex v u₂, ht2_0.le, ht2_1.le⟩ ∈
          orientedPath Dm v u₂ hv2 '' Ioo (0 : unitInterval) 1 :=
        ⟨⟨t_ex v u₂, ht2_0.le, ht2_1.le⟩, ⟨ht2_0, ht2_1⟩, rfl⟩
      rw [orientedPath_interior Dm hv2] at hmem
      dsimp only [e2]; split_ifs at hmem ⊢ <;> exact hmem
    have he12_ne : e1 ≠ e2 := by
      intro heq
      have hpair : e1.1 = e2.1 := congrArg Subtype.val heq
      dsimp only [e1, e2] at hpair
      split_ifs at hpair with ha hb hb
      · exact hu12 (congrArg Prod.snd hpair)
      · exact hv2 (congrArg Prod.fst hpair)
      · exact hv1 (congrArg Prod.fst hpair).symm
      · exact hu12 (congrArg Prod.fst hpair)
    have hsh : sharesVertex e1 e2 := by
      dsimp only [sharesVertex, e1, e2]
      split_ifs <;> simp
    have hmem_e : orientedPath Dm v u₁ hv1 ⟨t_ex v u₁, ht1_0.le, ht1_1.le⟩ ∈ Dm.interior e1 ∩ Dm.interior e2 :=
      ⟨hp1_int, hp_eq ▸ hp2_int⟩
    rw [hss_m e1 e2 he12_ne hsh] at hmem_e
    exact hmem_e
  · intro v u
    dsimp only [α]
    split_ifs
    · exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    · exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  · intro v u hvu
    obtain ⟨hrv_pos, _, hinv_v⟩ := hinv_m v v.isLt
    obtain ⟨ht0, ht1, hnr, hlin⟩ := hinv_v u hvu
    refine ⟨by dsimp only [ρ]; fun_prop, by simp [ρ], ?_, ?_⟩
    · intro s hs; dsimp only [ρ]; exact mul_pos (div_pos hs.1 ht0) hrv_pos
    · intro s hs
      have hs_le : (s : ℝ) ≤ t_ex v u := le_trans hs (hε_le_t v u hvu)
      have hp_proj : Set.projIcc (0 : ℝ) 1 zero_le_one (t_ex v u) = ⟨t_ex v u, ht0.le, ht1.le⟩ :=
        Set.projIcc_of_mem zero_le_one ⟨ht0.le, ht1.le⟩
      set z := toC (orientedPath Dm v u hvu ⟨t_ex v u, ht0.le, ht1.le⟩) - toC (Dm.pos v)
      have hα_eq : α v u = Complex.arg z := by
        simp only [α, dif_pos hvu, hp_proj, z]
      have htoC_v : toC (Dm.pos v) = toC (D.pos v) := congrArg toC (congrFun hpos_m v)
      have hnorm_z : ‖z‖ = r v := by dsimp only [z]; rw [htoC_v, ← hp_proj, hnr]
      have hz_polar : z = (r v : ℂ) * Complex.exp ((α v u : ℂ) * Complex.I) := by
        rw [hα_eq, ← hnorm_z]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [htoC_v, hlin s hs_le, hp_proj, ← htoC_v]
      change (((s : ℝ) / t_ex v u : ℝ) : ℂ) * z =
        (((s : ℝ) / t_ex v u * r v : ℝ) : ℂ) * Complex.exp ((α v u : ℂ) * Complex.I)
      rw [hz_polar]
      push_cast; ring

end SurgeryAndStraightening

section Algebra

open Polynomial MvPolynomial Finset

/- ### Lemma 3.1: Lagrange interpolation weight cancellation -/

private noncomputable def lagrangeWeight {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∏ j ∈ univ.erase i, (t i - t j))⁻¹

private lemma lagrangeWeight_ne_zero {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t)
    (i : Fin n) : lagrangeWeight t i ≠ 0 := by
  unfold lagrangeWeight
  apply inv_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (ht h).symm)

private lemma lagrange_sum_pow_eq_zero {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t)
    {a : ℕ} (ha : a + 1 < n) :
    ∑ i : Fin n, lagrangeWeight t i * (t i) ^ a = 0 := by
  have hnodup : Set.InjOn t (univ : Finset (Fin n)) := fun x _ y _ h => ht h
  let P : Polynomial ℝ := Polynomial.X ^ a
  have hdegP : P.degree < (univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hlt : a < n := by omega
    calc P.degree = (a : WithBot ℕ) := Polynomial.degree_X_pow a
      _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt
  have hinterp : Lagrange.interpolate (univ : Finset (Fin n)) t (fun i => P.eval (t i)) = P :=
    (Lagrange.eq_interpolate hnodup hdegP).symm
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (n - 1)) hinterp
  have hPcoeff : P.coeff (n - 1) = 0 := by
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  rw [hPcoeff] at hcoeff
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ i ∈ (univ : Finset (Fin n)),
      (Polynomial.C (P.eval (t i)) * Lagrange.basis (univ : Finset (Fin n)) t i).coeff (n - 1) =
        lagrangeWeight t i * (t i) ^ a := by
    intro i _
    rw [Polynomial.coeff_C_mul]
    unfold Lagrange.basis Lagrange.basisDivisor
    have hprod_eq : ∏ j ∈ univ.erase i, Polynomial.C (t i - t j)⁻¹ * (Polynomial.X - Polynomial.C (t j)) =
        Polynomial.C (lagrangeWeight t i) * ∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (t j)) := by
      rw [Finset.prod_mul_distrib, ← map_prod, lagrangeWeight, Finset.prod_inv_distrib]
    rw [hprod_eq, Polynomial.coeff_C_mul]
    have hmonic : (∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (t j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (t j))
    have hndeg : (∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (t j))).natDegree = n - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (t j))]
      simp [Finset.card_erase_of_mem]
    have hlead : (∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (t j))).coeff (n - 1) = 1 := by
      rw [← hndeg, ← Polynomial.leadingCoeff, hmonic.leadingCoeff]
    rw [hlead, mul_one]
    simp [P, mul_comm]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  exact hcoeff

private lemma lagrange_sum_poly_eq_zero {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t)
    (P : Polynomial ℝ) (hdeg : P.natDegree + 1 < n) :
    ∑ i : Fin n, lagrangeWeight t i * P.eval (t i) = 0 := by
  have h1 : ∀ i : Fin n, P.eval (t i) = ∑ a ∈ range (P.natDegree + 1), P.coeff a * (t i) ^ a := by
    intro i
    rw [Polynomial.eval_eq_sum_range]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  have ha' : a + 1 < n := by
    have := Finset.mem_range.mp ha
    omega
  have hmul : ∀ i : Fin n, lagrangeWeight t i * (P.coeff a * (t i) ^ a) =
      P.coeff a * (lagrangeWeight t i * (t i) ^ a) := fun i => by ring
  simp_rw [hmul, ← Finset.mul_sum]
  rw [lagrange_sum_pow_eq_zero ht ha', mul_zero]

/- ### Lemma 3.2: Bivariate interpolation on the two triangular sets L_s -/

private def Lset (s : ℕ) : Finset (Fin (2 * s) × Fin (2 * s)) :=
  univ.filter fun p =>
    (p.2.val < p.1.val ∧ p.1.val < s) ∨ (s ≤ p.1.val ∧ p.1.val < p.2.val)

private lemma card_Lset (s : ℕ) : (Lset s).card = s * (s - 1) := by
  let A : Finset (Fin (2 * s) × Fin (2 * s)) :=
    univ.filter fun p => p.2.val < p.1.val ∧ p.1.val < s
  let B : Finset (Fin (2 * s) × Fin (2 * s)) :=
    univ.filter fun p => s ≤ p.1.val ∧ p.1.val < p.2.val
  have hU : Lset s = A ∪ B := by
    ext p; simp [Lset, A, B]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB
    omega
  have hA : A.card = s.choose 2 := by
    let f : {ab : Fin s × Fin s // ab.2 < ab.1} ↪ Fin (2 * s) × Fin (2 * s) :=
      { toFun := fun x => (⟨x.1.1.val, by omega⟩, ⟨x.1.2.val, by omega⟩)
        inj' := by
          rintro ⟨⟨a1, b1⟩, _⟩ ⟨⟨a2, b2⟩, _⟩ h
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2)) }
    have himg : A = univ.map f := by
      ext ⟨i, j⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro ⟨hji, his⟩
        exact ⟨⟨(⟨i.val, his⟩, ⟨j.val, by omega⟩), hji⟩, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      · rintro ⟨⟨⟨a, b⟩, hab⟩, heq⟩
        have heq1 : (⟨a.val, by omega⟩ : Fin (2 * s)) = i := congrArg Prod.fst heq
        have heq2 : (⟨b.val, by omega⟩ : Fin (2 * s)) = j := congrArg Prod.snd heq
        have h1 : i.val = a.val := congrArg Fin.val heq1.symm
        have h2 : j.val = b.val := congrArg Fin.val heq2.symm
        have ha := a.isLt
        change b.val < a.val at hab
        omega
    rw [himg, Finset.card_map, Finset.card_univ]
    have hcard : Fintype.card {ab : Fin s × Fin s // ab.2 < ab.1} =
        ((univ : Finset (Fin s)).powersetCard 2).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun x => ⟨{x.1.1, x.1.2}, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Finset.card_pair (ne_of_gt x.2)⟩⟩
          invFun := fun S =>
            ⟨(S.1.max' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.2).2]; decide)),
              S.1.min' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.2).2]; decide))),
              by
                have hne : S.1.Nonempty :=
                  Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.2).2]; decide)
                have hcard2 : S.1.card = 2 := (Finset.mem_powersetCard.mp S.2).2
                obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hcard2
                have hle := Finset.min'_le S.1 (S.1.max' hne) (Finset.max'_mem S.1 hne)
                refine lt_of_le_of_ne hle ?_
                intro heq
                have hxle : x ≤ S.1.max' hne := Finset.le_max' S.1 x (by rw [hS]; simp)
                have hyle : y ≤ S.1.max' hne := Finset.le_max' S.1 y (by rw [hS]; simp)
                have hxge : S.1.min' hne ≤ x := Finset.min'_le S.1 x (by rw [hS]; simp)
                have hyge : S.1.min' hne ≤ y := Finset.min'_le S.1 y (by rw [hS]; simp)
                exact hxy (le_antisymm (hxle.trans (heq.symm.trans_le hyge))
                  (hyle.trans (heq.symm.trans_le hxge)))⟩
          left_inv := by
            rintro ⟨⟨a, b⟩, hab⟩
            apply Subtype.ext
            ext1
            · simp [Finset.max'_insert, max_eq_left (le_of_lt hab)]
            · simp [Finset.min'_insert, min_eq_right (le_of_lt hab)]
          right_inv := by
            rintro ⟨S, hS⟩
            apply Subtype.ext
            have hcard2 : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
            obtain ⟨x, y, hxy, hSeq⟩ := Finset.card_eq_two.mp hcard2
            subst hSeq
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · ext z
              simp [Finset.max'_insert, Finset.min'_insert, max_eq_right (le_of_lt hlt),
                min_eq_left (le_of_lt hlt), or_comm]
            · ext z
              simp [Finset.max'_insert, Finset.min'_insert, max_eq_left (le_of_lt hgt),
                min_eq_right (le_of_lt hgt)] }
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hB : B.card = A.card := by
    let swapBlk : Fin (2 * s) × Fin (2 * s) → Fin (2 * s) × Fin (2 * s) := fun p =>
      (⟨(p.2.val + s) % (2 * s), Nat.mod_lt _ (by have := p.2.isLt; omega)⟩,
       ⟨(p.1.val + s) % (2 * s), Nat.mod_lt _ (by have := p.1.isLt; omega)⟩)
    refine Finset.card_bij (fun p _ => swapBlk p) ?_ ?_ ?_
    · intro p hp
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, swapBlk] at hp ⊢
      have hp1 := p.1.isLt
      have hp2 := p.2.isLt
      have h1 : (p.2.val + s) % (2 * s) = p.2.val - s := by
        rw [show p.2.val + s = (p.2.val - s) + 2 * s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (p.1.val + s) % (2 * s) = p.1.val - s := by
        rw [show p.1.val + s = (p.1.val - s) + 2 * s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · intro p hp q hq heq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      simp only [swapBlk, Prod.mk.injEq, Fin.mk.injEq] at heq
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      have hq1 := q.1.isLt; have hq2 := q.2.isLt
      have e1 : (p.2.val + s) % (2 * s) = p.2.val - s := by
        rw [show p.2.val + s = (p.2.val - s) + 2 * s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have e2 : (q.2.val + s) % (2 * s) = q.2.val - s := by
        rw [show q.2.val + s = (q.2.val - s) + 2 * s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have e3 : (p.1.val + s) % (2 * s) = p.1.val - s := by
        rw [show p.1.val + s = (p.1.val - s) + 2 * s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have e4 : (q.1.val + s) % (2 * s) = q.1.val - s := by
        rw [show q.1.val + s = (q.1.val - s) + 2 * s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨(⟨q.2.val + s, by omega⟩, ⟨q.1.val + s, by omega⟩), ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      simp only [swapBlk]
      have h1 : (q.1.val + s + s) % (2 * s) = q.1.val := by
        rw [show q.1.val + s + s = q.1.val + 2 * s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (q.2.val + s + s) % (2 * s) = q.2.val := by
        rw [show q.2.val + s + s = q.2.val + 2 * s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  rw [hU, Finset.card_union_of_disjoint hdisj, hB, hA]
  have h2c := Nat.choose_two_right s
  have hmul : s.choose 2 * 2 = s * (s - 1) := by
    rw [h2c]
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
      omega
    · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
        rw [Nat.add_sub_cancel]; ring
      omega
  omega

private abbrev BivPoly (a b : ℕ) := Fin (a + 1) → Fin (b + 1) → ℝ

private def evalBiv {a b : ℕ} (P : BivPoly a b) (x y : ℝ) : ℝ :=
  ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), P i j * x ^ i.val * y ^ j.val

private lemma evalBiv_as_poly_y {a b : ℕ} (P : BivPoly a b) (x y : ℝ) :
    evalBiv P x y =
      (∑ j : Fin (b + 1), Polynomial.C (∑ i : Fin (a + 1), P i j * x ^ i.val) *
        Polynomial.X ^ j.val).eval y := by
  simp only [evalBiv, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma coeff_sum_fin_pow {m : ℕ} (c : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    (∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ j.val).coeff k.val = c k := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
    simp [this]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma poly_eq_zero_of_roots {m : ℕ} (c : Fin (m + 1) → ℝ) {r : Fin (m + 1) → ℝ}
    (hr : Function.Injective r)
    (hzero : ∀ k : Fin (m + 1), (∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ j.val).eval (r k) = 0) :
    ∀ j : Fin (m + 1), c j = 0 := by
  let Q : Polynomial ℝ := ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  have hQ0 : Q = 0 := by
    by_contra hne
    have hdeg : Q.natDegree ≤ m := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.isLt)
    have hroots : (univ.image r).val ⊆ Q.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact (Polynomial.mem_roots hne).mpr (hzero k)
    have hcard := Multiset.card_le_card ((Multiset.le_iff_subset (univ.image r).nodup).mpr hroots)
    have hcard_img : (univ.image r).val.card = m + 1 := by
      change (univ.image r).card = m + 1
      rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
    have hcard_roots := Polynomial.card_roots' Q
    omega
  intro j
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff j.val) hQ0
  rw [Polynomial.coeff_zero, coeff_sum_fin_pow] at hc
  exact hc

private lemma factor_two_roots {a b : ℕ} (ha : 2 ≤ a) (P : BivPoly a b) {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂)
    (h1 : ∀ j : Fin (b + 1), ∑ i : Fin (a + 1), P i j * r₁ ^ i.val = 0)
    (h2 : ∀ j : Fin (b + 1), ∑ i : Fin (a + 1), P i j * r₂ ^ i.val = 0) :
    ∃ R : BivPoly (a - 2) b, ∀ x y, evalBiv P x y = (x - r₁) * (x - r₂) * evalBiv R x y := by
  have hfac : ∀ j : Fin (b + 1), ∃ q : Polynomial ℝ,
      q.natDegree ≤ a - 2 ∧
      (∑ i : Fin (a + 1), Polynomial.C (P i j) * Polynomial.X ^ i.val) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) * q := by
    intro j
    let pj : Polynomial ℝ := ∑ i : Fin (a + 1), Polynomial.C (P i j) * Polynomial.X ^ i.val
    have hp1 : pj.IsRoot r₁ := by
      simp only [Polynomial.IsRoot, pj, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact h1 j
    obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hp1
    have hq1_root : q1.IsRoot r₂ := by
      have hp2 : pj.eval r₂ = 0 := by
        simp only [pj, Polynomial.eval_finset_sum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact h2 j
      rw [hq1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp2
      exact (mul_eq_zero.mp hp2).resolve_left (sub_ne_zero.mpr hr.symm)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hq1_root
    have hpj_eq : pj = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) * q := by
      rw [hq1, hq, mul_assoc]
    have hdeg_pj : pj.natDegree ≤ a := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)
    have hdeg_q : q.natDegree ≤ a - 2 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hmon : ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)).Monic :=
          (Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)
        have hmul_deg := hmon.natDegree_mul' hq0
        have hd2 : ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)).natDegree = 2 := by
          rw [(Polynomial.monic_X_sub_C r₁).natDegree_mul (Polynomial.monic_X_sub_C r₂),
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
        rw [← hpj_eq, hd2] at hmul_deg
        omega
    exact ⟨q, hdeg_q, hpj_eq⟩
  choose q hqdeg hqeq using hfac
  refine ⟨fun i j => (q j).coeff i.val, fun x y => ?_⟩
  rw [evalBiv_as_poly_y P x y, evalBiv_as_poly_y _ x y]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hev := congrArg (Polynomial.eval x) (hqeq j)
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hev
  have hqj : (q j).eval x = ∑ i : Fin (a - 2 + 1), (q j).coeff i.val * x ^ i.val := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hqdeg j) (Nat.lt_succ_self (a - 2)))]
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hev, hqj]
  ring

private lemma biv_zero_of_Lset : ∀ s : ℕ, 2 ≤ s →
    ∀ (t : Fin (2 * s) → ℝ), Function.Injective t →
      (∀ P : BivPoly (s - 1) (s - 2), (∀ p ∈ Lset s, evalBiv P (t p.1) (t p.2) = 0) → P = 0) ∧
      (∀ P : BivPoly (s - 2) (s - 1), (∀ p ∈ Lset s, evalBiv P (t p.1) (t p.2) = 0) → P = 0) := by
  intro s
  induction s with
  | zero => intro hs; omega
  | succ s' ih =>
    intro hs t ht
    have hfirst : ∀ (t' : Fin (2 * (s' + 1)) → ℝ), Function.Injective t' →
        ∀ P : BivPoly s' (s' - 1),
          (∀ p ∈ Lset (s' + 1), evalBiv P (t' p.1) (t' p.2) = 0) → P = 0 := by
      intro t' ht' P hP
      by_cases hs1 : s' = 1
      · subst hs1
        have h10 : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ Lset 2 := by simp [Lset]
        have h23 : (⟨2, by omega⟩, ⟨3, by omega⟩) ∈ Lset 2 := by simp [Lset]
        have e1 := hP _ h10
        have e2 := hP _ h23
        dsimp only [evalBiv] at e1 e2
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one] at e1 e2
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at e1 e2
        have hne : t' ⟨1, by omega⟩ ≠ t' ⟨2, by omega⟩ := fun h => by
          have := ht' h; simp at this
        have hc1 : P 1 0 = 0 := by
          have : P 1 0 * (t' ⟨1, by omega⟩ - t' ⟨2, by omega⟩) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
        have hc0 : P 0 0 = 0 := by rw [hc1, zero_mul, add_zero] at e1; exact e1
        funext i j
        fin_cases i <;> fin_cases j <;> assumption
      · have hs2 : 2 ≤ s' := by omega
        let rA : Fin s' → ℝ := fun j => t' ⟨j.val, by omega⟩
        have hrA : Function.Injective rA := fun a b h => by
          have := congrArg Fin.val (ht' h); exact Fin.ext this
        have hrootA : ∀ j : Fin (s' - 1 + 1),
            ∑ i : Fin (s' + 1), P i j * (t' ⟨s', by omega⟩) ^ i.val = 0 := by
          have h := poly_eq_zero_of_roots (m := s' - 1)
            (fun j => ∑ i : Fin (s' + 1), P i j * (t' ⟨s', by omega⟩) ^ i.val)
            (r := fun k => rA ⟨k.val, by omega⟩)
            (fun a b hab => by
              have := congrArg Fin.val (hrA hab); exact Fin.ext this)
            (fun k => by
              have hmem : (⟨s', by omega⟩, ⟨k.val, by omega⟩) ∈ Lset (s' + 1) := by
                simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and]
                left; have := k.isLt; omega
              have hz := hP _ hmem
              rwa [evalBiv_as_poly_y] at hz)
          exact h
        let rB : Fin s' → ℝ := fun j => t' ⟨s' + 2 + j.val, by omega⟩
        have hrB : Function.Injective rB := fun a b h => by
          have := congrArg Fin.val (ht' h); dsimp at this; exact Fin.ext (by omega)
        have hrootB : ∀ j : Fin (s' - 1 + 1),
            ∑ i : Fin (s' + 1), P i j * (t' ⟨s' + 1, by omega⟩) ^ i.val = 0 := by
          have h := poly_eq_zero_of_roots (m := s' - 1)
            (fun j => ∑ i : Fin (s' + 1), P i j * (t' ⟨s' + 1, by omega⟩) ^ i.val)
            (r := fun k => rB ⟨k.val, by omega⟩)
            (fun a b hab => by
              have := congrArg Fin.val (hrB hab); exact Fin.ext this)
            (fun k => by
              have hmem : (⟨s' + 1, by omega⟩, ⟨s' + 2 + k.val, by omega⟩) ∈ Lset (s' + 1) := by
                simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and]
                right; have := k.isLt; omega
              have hz := hP _ hmem
              rwa [evalBiv_as_poly_y] at hz)
          exact h
        have hne_st : t' ⟨s', by omega⟩ ≠ t' ⟨s' + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (ht' h); dsimp at this; omega
        obtain ⟨R, hR⟩ := factor_two_roots hs2 P hne_st hrootA hrootB
        let emb : Fin (2 * s') → Fin (2 * (s' + 1)) := fun k =>
          if k.val < s' then ⟨k.val, by omega⟩ else ⟨k.val + 2, by omega⟩
        have hemb_inj : Function.Injective emb := by
          intro a b h
          simp only [emb] at h
          split_ifs at h with h1 h2 h3
          · exact Fin.ext (by have hv := congrArg Fin.val h; exact hv)
          · have hv := congrArg Fin.val h; dsimp at hv; omega
          · have hv := congrArg Fin.val h; dsimp at hv; omega
          · exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
        have hRzero : ∀ p ∈ Lset s', evalBiv R (t' (emb p.1)) (t' (emb p.2)) = 0 := by
          intro p hp
          simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hmem : (emb p.1, emb p.2) ∈ Lset (s' + 1) := by
            simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, emb]
            rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; simp only [h2, ↓reduceIte, show p.2.val < s' by omega]; omega
            · right; simp only [show ¬ p.1.val < s' by omega, ↓reduceIte,
                show ¬ p.2.val < s' by omega]; omega
          have hz := hP _ hmem
          rw [hR] at hz
          have hne1 : t' (emb p.1) - t' ⟨s', by omega⟩ ≠ 0 := by
            apply sub_ne_zero.mpr
            intro h
            have hv := congrArg Fin.val (ht' h)
            simp only [emb] at hv
            split_ifs at hv <;> dsimp at hv <;> omega
          have hne2 : t' (emb p.1) - t' ⟨s' + 1, by omega⟩ ≠ 0 := by
            apply sub_ne_zero.mpr
            intro h
            have hv := congrArg Fin.val (ht' h)
            simp only [emb] at hv
            split_ifs at hv <;> dsimp at hv <;> omega
          exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hne1 hne2)
        have hR0 : R = 0 := (ih hs2 (t' ∘ emb) (ht'.comp hemb_inj)).2 R hRzero
        have hP_eval0 : ∀ x y, evalBiv P x y = 0 := by
          intro x y; rw [hR, hR0]; simp [evalBiv]
        funext i j
        have hcoeff_y : ∀ x : ℝ, ∀ j' : Fin (s' - 1 + 1),
            ∑ i' : Fin (s' + 1), P i' j' * x ^ i'.val = 0 := fun x =>
          poly_eq_zero_of_roots (m := s' - 1) _ (r := fun k => (k.val : ℝ))
            (fun a b h => Fin.ext (Nat.cast_injective h))
            (fun k => by rw [← evalBiv_as_poly_y]; exact hP_eval0 x k.val)
        exact poly_eq_zero_of_roots (m := s') (fun i' => P i' j)
          (r := fun k => (k.val : ℝ)) (fun a b h => Fin.ext (Nat.cast_injective h))
          (fun k => by
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
            exact hcoeff_y k.val j) i
    constructor
    · exact hfirst t ht
    · intro P hP
      let blkSwap : Fin (2 * (s' + 1)) → Fin (2 * (s' + 1)) := fun k =>
        if hk : k.val < s' + 1 then ⟨k.val + (s' + 1), by omega⟩ else ⟨k.val - (s' + 1), by have := k.isLt; omega⟩
      have hblk_inj : Function.Injective blkSwap := by
        intro a b h
        simp only [blkSwap] at h
        have ha := a.isLt; have hb := b.isLt
        split_ifs at h <;> (have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      let P' : BivPoly s' (s' - 1) := fun i j => P j i
      have hP'0 : ∀ p ∈ Lset (s' + 1), evalBiv P' (t (blkSwap p.1)) (t (blkSwap p.2)) = 0 := by
        intro p hp
        simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hmem : (blkSwap p.2, blkSwap p.1) ∈ Lset (s' + 1) := by
          simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, blkSwap]
          have hp1 := p.1.isLt; have hp2 := p.2.isLt
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; simp only [h2, ↓reduceDIte, show p.2.val < s' + 1 by omega]; omega
          · left; simp only [show ¬ p.1.val < s' + 1 by omega, ↓reduceDIte,
              show ¬ p.2.val < s' + 1 by omega]; omega
        have hz := hP _ hmem
        have heq : evalBiv P' (t (blkSwap p.1)) (t (blkSwap p.2)) =
            evalBiv P (t (blkSwap p.2)) (t (blkSwap p.1)) := by
          unfold evalBiv P'
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [heq]; exact hz
      have hP'zero := hfirst (t ∘ blkSwap) (ht.comp hblk_inj) P' hP'0
      funext i j
      exact congrFun (congrFun hP'zero j) i

private lemma biv_interp_Lset {s : ℕ} (hs : 2 ≤ s) {t : Fin (2 * s) → ℝ}
    (ht : Function.Injective t) (c : Lset s → ℝ) :
    ∃ Q : BivPoly (s - 2) (s - 1), ∀ p : Lset s, evalBiv Q (t p.1.1) (t p.1.2) = c p := by
  let ev : BivPoly (s - 2) (s - 1) →ₗ[ℝ] (Lset s → ℝ) :=
    { toFun := fun Q p => evalBiv Q (t p.1.1) (t p.1.2)
      map_add' := fun Q1 Q2 => by
        funext p; simp only [evalBiv, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r Q => by
        funext p
        simp only [evalBiv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    exact (biv_zero_of_Lset s hs t ht).2 Q fun p hp => congrFun hQ ⟨p, hp⟩
  have hfin : Module.finrank ℝ (BivPoly (s - 2) (s - 1)) = Module.finrank ℝ (Lset s → ℝ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Fintype.card_coe, card_Lset]
    have h1 : s - 2 + 1 = s - 1 := by omega
    have h2 : s - 1 + 1 = s := by omega
    rw [h1, h2, Nat.mul_comm]
  have hsurj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨Q, hQ⟩ := hsurj c
  exact ⟨Q, fun p => congrFun hQ p⟩

/- ### Lemma 3.3: Nondegeneracy of the order pairing M(P, Q) -/

private lemma order_pairing_nondeg {s : ℕ} (hs : 2 ≤ s)
    {t : Fin (2 * s) → ℝ} (ht : Function.Injective t)
    {α : Fin (2 * s) → ℝ} (hα : Function.Injective α)
    (P : BivPoly (s - 2) (s - 2))
    (hM : ∀ Q : BivPoly (s - 1) (s - 1),
      ∑ i : Fin (2 * s), ∑ j : Fin (2 * s),
        (if α i < α j then (1 / 2 : ℝ) else if α j < α i then -(1 / 2 : ℝ) else 0) *
          (t i - t j) * lagrangeWeight t i * lagrangeWeight t j *
          evalBiv P (t i) (t j) * evalBiv Q (t i) (t j) = 0) :
    P = 0 := by
  have hcard_α : (univ.image α).card = 2 * s := by
    rw [Finset.card_image_of_injective _ hα, card_univ, Fintype.card_fin]
  let ordIso := Finset.orderIsoOfFin (univ.image α) hcard_α
  let embα : Fin (2 * s) ≃ univ.image α :=
    Equiv.ofBijective (fun i => (⟨α i, Finset.mem_image_of_mem _ (mem_univ i)⟩ : univ.image α))
      ⟨fun a b h => hα (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => let ⟨i, _, hi⟩ := Finset.mem_image.mp hy; ⟨i, Subtype.ext hi⟩⟩
  let σ : Fin (2 * s) ≃ Fin (2 * s) := ordIso.toEquiv.trans embα.symm
  have hσ_mono : ∀ i j : Fin (2 * s), α (σ i) < α (σ j) ↔ i < j := by
    intro i j
    have hval : ∀ k : Fin (2 * s), α (σ k) = (ordIso k).val := fun k =>
      congrArg Subtype.val (embα.apply_symm_apply (ordIso k))
    rw [hval i, hval j]
    exact ordIso.lt_iff_lt
  let t' : Fin (2 * s) → ℝ := t ∘ σ
  have ht' : Function.Injective t' := ht.comp σ.injective
  have hw_eq : ∀ i : Fin (2 * s), lagrangeWeight t (σ i) = lagrangeWeight t' i := by
    intro i
    unfold lagrangeWeight
    congr 1
    refine Finset.prod_bij (fun j _ => σ.symm j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h => hj.1 (by rw [← h, σ.apply_symm_apply]), mem_univ _⟩
    · intro j1 _ j2 _ h; exact σ.symm.injective h
    · intro k hk
      rw [Finset.mem_erase] at hk
      exact ⟨σ k, Finset.mem_erase.mpr ⟨fun h => hk.1 (σ.injective h), mem_univ _⟩,
        σ.symm_apply_apply k⟩
    · intro j _; simp [t']
  let liftQ : BivPoly (s - 2) (s - 1) → BivPoly (s - 1) (s - 1) := fun Q i j =>
    if hi : i.val < s - 1 then Q ⟨i.val, by omega⟩ j else 0
  have hliftQ : ∀ (Q : BivPoly (s - 2) (s - 1)) (x y : ℝ), evalBiv (liftQ Q) x y = evalBiv Q x y := by
    intro Q x y
    unfold evalBiv liftQ
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j : Fin (s - 1 + 1),
        (if hi : (Fin.last (s - 1)).val < s - 1 then Q ⟨(Fin.last (s - 1)).val, by omega⟩ j else 0) *
          x ^ (Fin.last (s - 1)).val * y ^ j.val = 0 := by
      apply Finset.sum_eq_zero; intro j _; simp
    rw [hlast, add_zero]
    refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (s - 2 + 1))) (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
      (fun b _ => ⟨⟨b.val, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
    have hi : i.val < s - 1 := by have := i.isLt; omega
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_castSucc, dif_pos hi]
  have hM' : ∀ Q : BivPoly (s - 2) (s - 1),
      ∑ i : Fin (2 * s), ∑ j : Fin (2 * s),
        ((if i < j then (1 / 2 : ℝ) else if j < i then -(1 / 2 : ℝ) else 0) +
          (if i.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ))) *
          (t' i - t' j) * lagrangeWeight t' i * lagrangeWeight t' j *
          evalBiv P (t' i) (t' j) * evalBiv Q (t' i) (t' j) = 0 := by
    intro Q
    have h0 : ∑ i : Fin (2 * s), ∑ j : Fin (2 * s),
        (if i < j then (1 / 2 : ℝ) else if j < i then -(1 / 2 : ℝ) else 0) *
          (t' i - t' j) * lagrangeWeight t' i * lagrangeWeight t' j *
          evalBiv P (t' i) (t' j) * evalBiv Q (t' i) (t' j) = 0 := by
      have h := hM (liftQ Q)
      rw [← Equiv.sum_comp σ] at h
      have hinner : ∀ i : Fin (2 * s),
          ∑ j : Fin (2 * s),
            (if α (σ i) < α j then (1 / 2 : ℝ) else if α j < α (σ i) then -(1 / 2 : ℝ) else 0) *
              (t (σ i) - t j) * lagrangeWeight t (σ i) * lagrangeWeight t j *
              evalBiv P (t (σ i)) (t j) * evalBiv (liftQ Q) (t (σ i)) (t j) =
          ∑ j : Fin (2 * s),
            (if α (σ i) < α (σ j) then (1 / 2 : ℝ) else if α (σ j) < α (σ i) then -(1 / 2 : ℝ) else 0) *
              (t (σ i) - t (σ j)) * lagrangeWeight t (σ i) * lagrangeWeight t (σ j) *
              evalBiv P (t (σ i)) (t (σ j)) * evalBiv (liftQ Q) (t (σ i)) (t (σ j)) :=
        fun i => (Equiv.sum_comp σ _).symm
      rw [Finset.sum_congr rfl fun i _ => hinner i] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [hσ_mono, hw_eq, hliftQ]
      rfl
    have hshift : ∑ i : Fin (2 * s), ∑ j : Fin (2 * s),
        (if i.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
          (t' i - t' j) * lagrangeWeight t' i * lagrangeWeight t' j *
          evalBiv P (t' i) (t' j) * evalBiv Q (t' i) (t' j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      let Py : Polynomial ℝ :=
        ∑ b : Fin (s - 2 + 1), Polynomial.C (∑ a : Fin (s - 2 + 1), P a b * (t' i) ^ a.val) *
          Polynomial.X ^ b.val
      let Qy : Polynomial ℝ :=
        ∑ b : Fin (s - 1 + 1), Polynomial.C (∑ a : Fin (s - 2 + 1), Q a b * (t' i) ^ a.val) *
          Polynomial.X ^ b.val
      let R : Polynomial ℝ := (Polynomial.C (t' i) - Polynomial.X) * Py * Qy
      have hdegPy : Py.natDegree ≤ s - 2 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ b.isLt)
      have hdegQy : Qy.natDegree ≤ s - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ b.isLt)
      have hdegL : (Polynomial.C (t' i) - Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp
        · simp
      have hdegR : R.natDegree + 1 < 2 * s := by
        have h1 : R.natDegree ≤ ((Polynomial.C (t' i) - Polynomial.X) * Py).natDegree + Qy.natDegree :=
          Polynomial.natDegree_mul_le
        have h2 : ((Polynomial.C (t' i) - Polynomial.X) * Py).natDegree ≤
            (Polynomial.C (t' i) - Polynomial.X).natDegree + Py.natDegree :=
          Polynomial.natDegree_mul_le
        omega
      have hlag := lagrange_sum_poly_eq_zero ht' R hdegR
      have hfactor : ∑ j : Fin (2 * s),
          (if i.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
            (t' i - t' j) * lagrangeWeight t' i * lagrangeWeight t' j *
            evalBiv P (t' i) (t' j) * evalBiv Q (t' i) (t' j) =
          ((if i.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) * lagrangeWeight t' i) *
            ∑ j : Fin (2 * s), lagrangeWeight t' j * R.eval (t' j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hRe : R.eval (t' j) = (t' i - t' j) * evalBiv P (t' i) (t' j) * evalBiv Q (t' i) (t' j) := by
          simp only [R, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
          rw [← evalBiv_as_poly_y P (t' i) (t' j), ← evalBiv_as_poly_y Q (t' i) (t' j)]
        rw [hRe]
        ring
      rw [hfactor, hlag, mul_zero]
    have hcomb : ∀ i j : Fin (2 * s),
        ((if i < j then (1 / 2 : ℝ) else if j < i then -(1 / 2 : ℝ) else 0) +
          (if i.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ))) *
          (t' i - t' j) * lagrangeWeight t' i * lagrangeWeight t' j *
          evalBiv P (t' i) (t' j) * evalBiv Q (t' i) (t' j) =
        (if i < j then (1 / 2 : ℝ) else if j < i then -(1 / 2 : ℝ) else 0) *
          (t' i - t' j) * lagrangeWeight t' i * lagrangeWeight t' j *
          evalBiv P (t' i) (t' j) * evalBiv Q (t' i) (t' j) +
        (if i.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
          (t' i - t' j) * lagrangeWeight t' i * lagrangeWeight t' j *
          evalBiv P (t' i) (t' j) * evalBiv Q (t' i) (t' j) := fun i j => by ring
    simp_rw [hcomb, Finset.sum_add_distrib]
    rw [h0, hshift, add_zero]
  have hPL : ∀ p ∈ Lset s, evalBiv P (t' p.1) (t' p.2) = 0 := by
    intro p₀ hp₀
    let c : Lset s → ℝ := fun p => if p.1 = p₀ then 1 else 0
    obtain ⟨Q, hQ⟩ := biv_interp_Lset hs ht' c
    have hsum := hM' Q
    rw [← Finset.sum_product', Finset.univ_product_univ] at hsum
    have hsingle : ∀ p ∈ (univ : Finset (Fin (2 * s) × Fin (2 * s))), p ≠ p₀ →
        ((if p.1 < p.2 then (1 / 2 : ℝ) else if p.2 < p.1 then -(1 / 2 : ℝ) else 0) +
          (if p.1.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ))) *
          (t' p.1 - t' p.2) * lagrangeWeight t' p.1 * lagrangeWeight t' p.2 *
          evalBiv P (t' p.1) (t' p.2) * evalBiv Q (t' p.1) (t' p.2) = 0 := by
      intro p _ hne
      by_cases hpL : p ∈ Lset s
      · have hQp : evalBiv Q (t' p.1) (t' p.2) = 0 := by
          simpa [c, hne] using hQ ⟨p, hpL⟩
        rw [hQp, mul_zero]
      · by_cases heq : p.1 = p.2
        · rw [heq, sub_self]; ring
        · simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and,
            not_lt] at hpL
          have hcoeff0 : (if p.1 < p.2 then (1 / 2 : ℝ) else if p.2 < p.1 then -(1 / 2 : ℝ) else 0) +
              (if p.1.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) = 0 := by
            by_cases h1 : p.1.val < s
            · have hlt : p.1 < p.2 := by
                rcases lt_or_gt_of_ne heq with h | h
                · exact h
                · exact absurd (hpL.1 h) (not_le_of_gt h1)
              simp [h1, hlt]
            · have hgt : p.2 < p.1 := by
                rcases lt_or_gt_of_ne heq with h | h
                · exact absurd h (not_lt_of_ge (hpL.2 (not_lt.mp h1)))
                · exact h
              have hnlt : ¬ p.1 < p.2 := not_lt_of_gt hgt
              simp [h1, hnlt, hgt]
          rw [hcoeff0]; ring
    rw [Finset.sum_eq_single p₀ hsingle (fun h => (h (mem_univ p₀)).elim)] at hsum
    have hQp0 : evalBiv Q (t' p₀.1) (t' p₀.2) = 1 := by simpa [c] using hQ ⟨p₀, hp₀⟩
    rw [hQp0, mul_one] at hsum
    simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hp₀
    have hne : p₀.1 ≠ p₀.2 := by
      rcases hp₀ with ⟨h1, _⟩ | ⟨_, h2⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> omega
    have hcoeff_ne : (if p₀.1 < p₀.2 then (1 / 2 : ℝ) else if p₀.2 < p₀.1 then -(1 / 2 : ℝ) else 0) +
        (if p₀.1.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) ≠ 0 := by
      rcases hp₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hgt : p₀.2 < p₀.1 := h1
        have hnlt : ¬ p₀.1 < p₀.2 := not_lt_of_gt hgt
        simp [h2, hnlt, hgt]
      · have hlt : p₀.1 < p₀.2 := h2
        have hns : ¬ p₀.1.val < s := not_lt_of_ge h1
        simp [hns, hlt]
    have hdt : t' p₀.1 - t' p₀.2 ≠ 0 := sub_ne_zero.mpr (fun h => hne (ht' h))
    have hw1 := lagrangeWeight_ne_zero ht' p₀.1
    have hw2 := lagrangeWeight_ne_zero ht' p₀.2
    have hprod_ne : (((if p₀.1 < p₀.2 then (1 / 2 : ℝ) else if p₀.2 < p₀.1 then -(1 / 2 : ℝ) else 0) +
        (if p₀.1.val < s then -(1 / 2 : ℝ) else (1 / 2 : ℝ))) *
        (t' p₀.1 - t' p₀.2) * lagrangeWeight t' p₀.1 * lagrangeWeight t' p₀.2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hcoeff_ne hdt) hw1) hw2
    exact (mul_eq_zero.mp hsum).resolve_left hprod_ne
  let Plift : BivPoly (s - 1) (s - 2) := fun i j =>
    if hi : i.val < s - 1 then P ⟨i.val, by omega⟩ j else 0
  have hPlift : ∀ x y, evalBiv Plift x y = evalBiv P x y := by
    intro x y
    unfold evalBiv Plift
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j : Fin (s - 2 + 1),
        (if hi : (Fin.last (s - 1)).val < s - 1 then P ⟨(Fin.last (s - 1)).val, by omega⟩ j else 0) *
          x ^ (Fin.last (s - 1)).val * y ^ j.val = 0 := by
      apply Finset.sum_eq_zero; intro j _; simp
    rw [hlast, add_zero]
    refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (s - 2 + 1))) (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
      (fun b _ => ⟨⟨b.val, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
    have hi : i.val < s - 1 := by have := i.isLt; omega
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_castSucc, dif_pos hi]
  have hP0 := (biv_zero_of_Lset s hs t' ht').1 Plift fun p hp => by rw [hPlift]; exact hPL p hp
  funext i j
  have hi : i.val < s - 1 := by have := i.isLt; omega
  have h := congrFun (congrFun hP0 ⟨i.val, by omega⟩) j
  have hPl : Plift ⟨i.val, by omega⟩ j = P i j := by
    simp only [Plift, dif_pos hi]
  rw [hPl] at h
  exact h

/- ### Lemma 4.1: Weighted 4-tuple sum identity from coboundary property of J_D -/

private lemma mvPoly_eval_lagrange_zero {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t)
    (H : MvPolynomial (Fin 4) ℝ) (k : Fin 4) (hdeg : H.degreeOf k + 1 < n)
    (v : Fin 4 → ℝ) :
    ∑ i : Fin n, lagrangeWeight t i * MvPolynomial.eval (Function.update v k (t i)) H = 0 := by
  let f : MvPolynomial (Fin 4) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun m : Fin 4 => if m = k then Polynomial.X else Polynomial.C (v m))
  let P : Polynomial ℝ := f H
  have hPeval : ∀ x : ℝ, P.eval x = MvPolynomial.eval (Function.update v k x) H := by
    intro x
    dsimp only [P, f]
    rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply]
    have hcomp : (Polynomial.evalRingHom x).comp (MvPolynomial.eval₂Hom Polynomial.C
        (fun m : Fin 4 => if m = k then Polynomial.X else Polynomial.C (v m))) =
        MvPolynomial.eval (Function.update v k x) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro m
        by_cases hm : m = k
        · subst hm; simp
        · simp [hm]
    exact congrFun (congrArg DFunLike.coe hcomp) H
  have hPdeg : P.natDegree ≤ H.degreeOf k := by
    rw [Polynomial.natDegree_le_iff_degree_le]
    dsimp only [P]
    rw [H.as_sum, map_sum]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun d hd => ?_)
    have hdle : d k ≤ H.degreeOf k := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s k) hd
    dsimp only [f]
    rw [MvPolynomial.eval₂Hom_monomial]
    have hC : (Polynomial.C (MvPolynomial.coeff d H)).degree ≤ 0 := Polynomial.degree_C_le
    have hprod : (d.prod fun m e => (if m = k then Polynomial.X else Polynomial.C (v m)) ^ e).degree ≤
        (d k : WithBot ℕ) := by
      rw [Finsupp.prod]
      calc (∏ m ∈ d.support, (if m = k then Polynomial.X else Polynomial.C (v m)) ^ d m).degree
        _ ≤ ∑ m ∈ d.support, ((if m = k then Polynomial.X else Polynomial.C (v m)) ^ d m).degree :=
            Polynomial.degree_prod_le _ _
        _ ≤ ∑ m ∈ d.support, (if m = k then (d k : WithBot ℕ) else 0) := by
            refine Finset.sum_le_sum fun m _ => ?_
            by_cases hm : m = k
            · subst hm; simp [Polynomial.degree_X_pow]
            · simp only [hm, ↓reduceIte, ← map_pow]; exact Polynomial.degree_C_le
        _ ≤ (d k : WithBot ℕ) := by
            by_cases hk : k ∈ d.support
            · rw [Finset.sum_ite_eq' d.support k, if_pos hk]
            · rw [Finset.sum_ite_eq' d.support k, if_neg hk]
              exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    exact (Polynomial.degree_mul_le _ _).trans
      ((add_le_add hC hprod).trans (by simpa using WithBot.coe_le_coe.mpr hdle))
  simp_rw [← hPeval]
  exact lagrange_sum_poly_eq_zero ht P (by omega)

private lemma four_tuple_sum_zero {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t)
    (A : Fin n → Fin n → Fin n → ℝ) (J : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hJ : ∀ i j k l, J i j k l = (A i j k - A i j l) + (A k l j - A k l i))
    (H : MvPolynomial (Fin 4) ℝ) (hdeg : ∀ m : Fin 4, H.degreeOf m + 1 < n) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      lagrangeWeight t i * lagrangeWeight t j * lagrangeWeight t k * lagrangeWeight t l *
        J i j k l * MvPolynomial.eval ![t i, t j, t k, t l] H = 0 := by
  have hsplit : ∀ i j k l : Fin n,
      lagrangeWeight t i * lagrangeWeight t j * lagrangeWeight t k * lagrangeWeight t l *
        J i j k l * MvPolynomial.eval ![t i, t j, t k, t l] H =
      lagrangeWeight t i * lagrangeWeight t j * lagrangeWeight t k * A i j k *
        (lagrangeWeight t l * MvPolynomial.eval ![t i, t j, t k, t l] H) -
      lagrangeWeight t i * lagrangeWeight t j * lagrangeWeight t l * A i j l *
        (lagrangeWeight t k * MvPolynomial.eval ![t i, t j, t k, t l] H) +
      lagrangeWeight t k * lagrangeWeight t l * lagrangeWeight t j * A k l j *
        (lagrangeWeight t i * MvPolynomial.eval ![t i, t j, t k, t l] H) -
      lagrangeWeight t k * lagrangeWeight t l * lagrangeWeight t i * A k l i *
        (lagrangeWeight t j * MvPolynomial.eval ![t i, t j, t k, t l] H) := by
    intro i j k l; rw [hJ]; ring
  simp_rw [hsplit]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      lagrangeWeight t i * lagrangeWeight t j * lagrangeWeight t k * A i j k *
        (lagrangeWeight t l * MvPolynomial.eval ![t i, t j, t k, t l] H) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro k _
    rw [← Finset.mul_sum]
    have h0 := mvPoly_eval_lagrange_zero ht H 3 (hdeg 3) ![t i, t j, t k, 0]
    have heq : (∑ l : Fin n, lagrangeWeight t l * MvPolynomial.eval ![t i, t j, t k, t l] H) =
        ∑ l : Fin n, lagrangeWeight t l * MvPolynomial.eval (Function.update ![t i, t j, t k, 0] 3 (t l)) H := by
      refine Finset.sum_congr rfl fun l _ => congrArg (lagrangeWeight t l * ·)
        (congrArg (fun v => MvPolynomial.eval v H) (by ext m; fin_cases m <;> rfl))
    rw [heq, h0, mul_zero]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      lagrangeWeight t i * lagrangeWeight t j * lagrangeWeight t l * A i j l *
        (lagrangeWeight t k * MvPolynomial.eval ![t i, t j, t k, t l] H) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro l _
    rw [← Finset.mul_sum]
    have h0 := mvPoly_eval_lagrange_zero ht H 2 (hdeg 2) ![t i, t j, 0, t l]
    have heq : (∑ k : Fin n, lagrangeWeight t k * MvPolynomial.eval ![t i, t j, t k, t l] H) =
        ∑ k : Fin n, lagrangeWeight t k * MvPolynomial.eval (Function.update ![t i, t j, 0, t l] 2 (t k)) H := by
      refine Finset.sum_congr rfl fun k _ => congrArg (lagrangeWeight t k * ·)
        (congrArg (fun v => MvPolynomial.eval v H) (by ext m; fin_cases m <;> rfl))
    rw [heq, h0, mul_zero]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      lagrangeWeight t k * lagrangeWeight t l * lagrangeWeight t j * A k l j *
        (lagrangeWeight t i * MvPolynomial.eval ![t i, t j, t k, t l] H) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro l _
    rw [← Finset.mul_sum]
    have h0 := mvPoly_eval_lagrange_zero ht H 0 (hdeg 0) ![0, t j, t k, t l]
    have heq : (∑ i : Fin n, lagrangeWeight t i * MvPolynomial.eval ![t i, t j, t k, t l] H) =
        ∑ i : Fin n, lagrangeWeight t i * MvPolynomial.eval (Function.update ![0, t j, t k, t l] 0 (t i)) H := by
      refine Finset.sum_congr rfl fun i _ => congrArg (lagrangeWeight t i * ·)
        (congrArg (fun v => MvPolynomial.eval v H) (by ext m; fin_cases m <;> rfl))
    rw [heq, h0, mul_zero]
  have h4 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      lagrangeWeight t k * lagrangeWeight t l * lagrangeWeight t i * A k l i *
        (lagrangeWeight t j * MvPolynomial.eval ![t i, t j, t k, t l] H) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro l _
    rw [← Finset.mul_sum]
    have h0 := mvPoly_eval_lagrange_zero ht H 1 (hdeg 1) ![t i, 0, t k, t l]
    have heq : (∑ j : Fin n, lagrangeWeight t j * MvPolynomial.eval ![t i, t j, t k, t l] H) =
        ∑ j : Fin n, lagrangeWeight t j * MvPolynomial.eval (Function.update ![t i, 0, t k, t l] 1 (t j)) H := by
      refine Finset.sum_congr rfl fun j _ => congrArg (lagrangeWeight t j * ·)
        (congrArg (fun v => MvPolynomial.eval v H) (by ext m; fin_cases m <;> rfl))
    rw [heq, h0, mul_zero]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/- ### Polynomial helpers for MvPolynomial (Fin 4) ℝ -/

private lemma degreeOf_X_le {σ : Type*} [DecidableEq σ] (i j : σ) :
    (MvPolynomial.X j : MvPolynomial σ ℝ).degreeOf i ≤ if i = j then 1 else 0 := by
  rw [MvPolynomial.degreeOf_X]

private lemma degreeOf_mul_le' {σ : Type*} [DecidableEq σ] (k : σ) (p q : MvPolynomial σ ℝ) :
    (p * q).degreeOf k ≤ p.degreeOf k + q.degreeOf k :=
  MvPolynomial.degreeOf_mul_le k p q

private lemma degreeOf_sub_le' {σ : Type*} [DecidableEq σ] (k : σ) (p q : MvPolynomial σ ℝ) :
    (p - q).degreeOf k ≤ max (p.degreeOf k) (q.degreeOf k) := by
  rw [sub_eq_add_neg]
  calc (p + -q).degreeOf k ≤ max (p.degreeOf k) ((-q).degreeOf k) := MvPolynomial.degreeOf_add_le k p (-q)
    _ = max (p.degreeOf k) (q.degreeOf k) := by rw [MvPolynomial.degreeOf_neg]

private lemma mvPoly_rename_eval {σ : Type*} (e : σ ≃ σ) (P : MvPolynomial σ ℝ) (v : σ → ℝ) :
    MvPolynomial.eval v (MvPolynomial.rename e P) = MvPolynomial.eval (v ∘ e) P := by
  rw [MvPolynomial.eval_rename]

private def swap01 : Fin 4 ≃ Fin 4 := Equiv.swap 0 1
private def swap23 : Fin 4 ≃ Fin 4 := Equiv.swap 2 3

private noncomputable def factorC : MvPolynomial (Fin 4) ℝ :=
  (MvPolynomial.X 0 - MvPolynomial.X 2) * (MvPolynomial.X 0 - MvPolynomial.X 3) *
  (MvPolynomial.X 1 - MvPolynomial.X 2) * (MvPolynomial.X 1 - MvPolynomial.X 3)

private lemma factorC_eval (u v x y : ℝ) :
    MvPolynomial.eval ![u, v, x, y] factorC = (u - x) * (u - y) * (v - x) * (v - y) := by
  simp [factorC]

private lemma factorC_symm01 : MvPolynomial.rename swap01 factorC = factorC := by
  simp only [factorC, map_mul, map_sub, MvPolynomial.rename_X, swap01]
  have h0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := Equiv.swap_apply_left 0 1
  have h1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := Equiv.swap_apply_right 0 1
  have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  rw [h0, h1, h2, h3]
  ring

private lemma factorC_symm23 : MvPolynomial.rename swap23 factorC = factorC := by
  simp only [factorC, map_mul, map_sub, MvPolynomial.rename_X, swap23]
  have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := Equiv.swap_apply_left 2 3
  have h3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := Equiv.swap_apply_right 2 3
  rw [h0, h1, h2, h3]
  ring

private lemma factorC_ne_zero : factorC ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![0, 1, 2, 3]) h
  rw [factorC_eval, map_zero] at this
  norm_num at this

private lemma rename_swap_involutive {a b : Fin 4} (P : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.rename (Equiv.swap a b) (MvPolynomial.rename (Equiv.swap a b) P) = P := by
  rw [MvPolynomial.rename_rename]
  have hcomp : (Equiv.swap a b : Fin 4 → Fin 4) ∘ Equiv.swap a b = id := by
    funext x; exact Equiv.swap_apply_self a b x
  rw [hcomp, MvPolynomial.rename_id]; rfl

private lemma degreeOf_as_finSucc (k : Fin 4) (P : MvPolynomial (Fin 4) ℝ) :
    P.degreeOf k = (MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.rename (Equiv.swap 0 k) P)).natDegree := by
  have h1 : (MvPolynomial.rename (Equiv.swap 0 k) P).degreeOf 0 = P.degreeOf k := by
    have h0 := MvPolynomial.degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 4) k).injective k
    rwa [Equiv.swap_apply_right] at h0
  rw [← h1, MvPolynomial.natDegree_finSuccEquiv]

private lemma factorC_degreeOf_mul (k : Fin 4) {R : MvPolynomial (Fin 4) ℝ} (hR : R ≠ 0) :
    (factorC * R).degreeOf k = 2 + R.degreeOf k := by
  rw [degreeOf_as_finSucc k (factorC * R), degreeOf_as_finSucc k R, map_mul, map_mul]
  set p := MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.rename (Equiv.swap 0 k) factorC)
  set q := MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.rename (Equiv.swap 0 k) R)
  have hp0 : p ≠ 0 := by
    intro h
    apply factorC_ne_zero
    have h1 := (MvPolynomial.finSuccEquiv ℝ 3).injective (h.trans (map_zero _).symm)
    have h2 := congrArg (MvPolynomial.rename (Equiv.swap 0 k)) h1
    rw [rename_swap_involutive, map_zero] at h2
    exact h2
  have hq0 : q ≠ 0 := by
    intro h
    apply hR
    have h1 := (MvPolynomial.finSuccEquiv ℝ 3).injective (h.trans (map_zero _).symm)
    have h2 := congrArg (MvPolynomial.rename (Equiv.swap 0 k)) h1
    rw [rename_swap_involutive, map_zero] at h2
    exact h2
  rw [Polynomial.natDegree_mul hp0 hq0]
  congr 1
  dsimp only [p]
  have hX : ∀ a b : Fin 3, a ≠ b →
      (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
    intro a b hab h
    have := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = a then (1 : ℝ) else 0)) h
    simp [hab.symm] at this
  have hX_succ1 : MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.X (1 : Fin 4)) = Polynomial.C (MvPolynomial.X (0 : Fin 3)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have hX_succ2 : MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.X (2 : Fin 4)) = Polynomial.C (MvPolynomial.X (1 : Fin 3)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 1)
  have hX_succ3 : MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.X (3 : Fin 4)) = Polynomial.C (MvPolynomial.X (2 : Fin 3)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 2)
  fin_cases k
  · change (MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 0) factorC)).natDegree = 2
    have hren : MvPolynomial.rename (Equiv.swap (0 : Fin 4) 0) factorC = factorC := by
      have : (Equiv.swap (0 : Fin 4) 0 : Fin 4 → Fin 4) = id := by funext x; simp
      rw [this, MvPolynomial.rename_id]; rfl
    rw [hren]
    simp only [factorC, map_mul, map_sub,
      MvPolynomial.finSuccEquiv_X_zero, hX_succ1, hX_succ2, hX_succ3]
    have h1 : (Polynomial.X - Polynomial.C (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ)) ≠ 0 :=
      (Polynomial.monic_X_sub_C _).ne_zero
    have h2 : (Polynomial.X - Polynomial.C (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ)) ≠ 0 :=
      (Polynomial.monic_X_sub_C _).ne_zero
    have h3 : Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) -
        Polynomial.C (MvPolynomial.X (1 : Fin 3)) ≠ 0 := by
      rw [← map_sub]; exact Polynomial.C_ne_zero.mpr (hX 0 1 (by decide))
    have h4 : Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) -
        Polynomial.C (MvPolynomial.X (2 : Fin 3)) ≠ 0 := by
      rw [← map_sub]; exact Polynomial.C_ne_zero.mpr (hX 0 2 (by decide))
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) h4,
      Polynomial.natDegree_mul (mul_ne_zero h1 h2) h3,
      Polynomial.natDegree_mul h1 h2,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
      ← map_sub, ← map_sub, Polynomial.natDegree_C, Polynomial.natDegree_C]
  · change (MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 1) factorC)).natDegree = 2
    have h0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := Equiv.swap_apply_left 0 1
    have h1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := Equiv.swap_apply_right 0 1
    have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp only [factorC, map_mul, map_sub, MvPolynomial.rename_X, h0, h1, h2, h3,
      MvPolynomial.finSuccEquiv_X_zero, hX_succ1, hX_succ2, hX_succ3]
    have ha : Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) -
        Polynomial.C (MvPolynomial.X (1 : Fin 3)) ≠ 0 := by
      rw [← map_sub]; exact Polynomial.C_ne_zero.mpr (hX 0 1 (by decide))
    have hb : Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) -
        Polynomial.C (MvPolynomial.X (2 : Fin 3)) ≠ 0 := by
      rw [← map_sub]; exact Polynomial.C_ne_zero.mpr (hX 0 2 (by decide))
    have hc : (Polynomial.X - Polynomial.C (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ)) ≠ 0 :=
      (Polynomial.monic_X_sub_C _).ne_zero
    have hd : (Polynomial.X - Polynomial.C (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ)) ≠ 0 :=
      (Polynomial.monic_X_sub_C _).ne_zero
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero ha hb) hc) hd,
      Polynomial.natDegree_mul (mul_ne_zero ha hb) hc,
      Polynomial.natDegree_mul ha hb,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
      ← map_sub, ← map_sub, Polynomial.natDegree_C, Polynomial.natDegree_C]
  · change (MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 2) factorC)).natDegree = 2
    have h0 : Equiv.swap (0 : Fin 4) 2 0 = 2 := Equiv.swap_apply_left 0 2
    have h1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := Equiv.swap_apply_right 0 2
    have h3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp only [factorC, map_mul, map_sub, MvPolynomial.rename_X, h0, h1, h2, h3,
      MvPolynomial.finSuccEquiv_X_zero, hX_succ1, hX_succ2, hX_succ3]
    have ha : Polynomial.C (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X ≠ 0 := by
      rw [show Polynomial.C (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X =
        -(Polynomial.X - Polynomial.C (MvPolynomial.X 1)) by ring]
      exact neg_ne_zero.mpr (Polynomial.monic_X_sub_C _).ne_zero
    have hb : Polynomial.C (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) -
        Polynomial.C (MvPolynomial.X (2 : Fin 3)) ≠ 0 := by
      rw [← map_sub]; exact Polynomial.C_ne_zero.mpr (hX 1 2 (by decide))
    have hc : Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X ≠ 0 := by
      rw [show Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X =
        -(Polynomial.X - Polynomial.C (MvPolynomial.X 0)) by ring]
      exact neg_ne_zero.mpr (Polynomial.monic_X_sub_C _).ne_zero
    have hd : Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) -
        Polynomial.C (MvPolynomial.X (2 : Fin 3)) ≠ 0 := by
      rw [← map_sub]; exact Polynomial.C_ne_zero.mpr (hX 0 2 (by decide))
    have hna : (Polynomial.C (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X).natDegree = 1 := by
      rw [show Polynomial.C (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X =
        -(Polynomial.X - Polynomial.C (MvPolynomial.X 1)) by ring, Polynomial.natDegree_neg,
        Polynomial.natDegree_X_sub_C]
    have hnc : (Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X).natDegree = 1 := by
      rw [show Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X =
        -(Polynomial.X - Polynomial.C (MvPolynomial.X 0)) by ring, Polynomial.natDegree_neg,
        Polynomial.natDegree_X_sub_C]
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero ha hb) hc) hd,
      Polynomial.natDegree_mul (mul_ne_zero ha hb) hc,
      Polynomial.natDegree_mul ha hb, hna, hnc,
      ← map_sub, ← map_sub, Polynomial.natDegree_C, Polynomial.natDegree_C]
  · change (MvPolynomial.finSuccEquiv ℝ 3 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 3) factorC)).natDegree = 2
    have h0 : Equiv.swap (0 : Fin 4) 3 0 = 3 := Equiv.swap_apply_left 0 3
    have h1 : Equiv.swap (0 : Fin 4) 3 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h2 : Equiv.swap (0 : Fin 4) 3 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h3 : Equiv.swap (0 : Fin 4) 3 3 = 0 := Equiv.swap_apply_right 0 3
    simp only [factorC, map_mul, map_sub, MvPolynomial.rename_X, h0, h1, h2, h3,
      MvPolynomial.finSuccEquiv_X_zero, hX_succ1, hX_succ2, hX_succ3]
    have ha : Polynomial.C (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) -
        Polynomial.C (MvPolynomial.X (1 : Fin 3)) ≠ 0 := by
      rw [← map_sub]; exact Polynomial.C_ne_zero.mpr (hX 2 1 (by decide))
    have hb : Polynomial.C (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X ≠ 0 := by
      rw [show Polynomial.C (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X =
        -(Polynomial.X - Polynomial.C (MvPolynomial.X 2)) by ring]
      exact neg_ne_zero.mpr (Polynomial.monic_X_sub_C _).ne_zero
    have hc : Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) -
        Polynomial.C (MvPolynomial.X (1 : Fin 3)) ≠ 0 := by
      rw [← map_sub]; exact Polynomial.C_ne_zero.mpr (hX 0 1 (by decide))
    have hd : Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X ≠ 0 := by
      rw [show Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X =
        -(Polynomial.X - Polynomial.C (MvPolynomial.X 0)) by ring]
      exact neg_ne_zero.mpr (Polynomial.monic_X_sub_C _).ne_zero
    have hnb : (Polynomial.C (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X).natDegree = 1 := by
      rw [show Polynomial.C (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X =
        -(Polynomial.X - Polynomial.C (MvPolynomial.X 2)) by ring, Polynomial.natDegree_neg,
        Polynomial.natDegree_X_sub_C]
    have hnd : (Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X).natDegree = 1 := by
      rw [show Polynomial.C (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) - Polynomial.X =
        -(Polynomial.X - Polynomial.C (MvPolynomial.X 0)) by ring, Polynomial.natDegree_neg,
        Polynomial.natDegree_X_sub_C]
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero ha hb) hc) hd,
      Polynomial.natDegree_mul (mul_ne_zero ha hb) hc,
      Polynomial.natDegree_mul ha hb, hnb, hnd,
      ← map_sub, ← map_sub, Polynomial.natDegree_C, Polynomial.natDegree_C]

private lemma mvPoly_zero_of_eval_zero {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (h : ∀ v : Fin m → ℝ, MvPolynomial.eval v P = 0) : P = 0 := by
  induction m with
  | zero =>
    have h1 := h Fin.elim0
    rw [MvPolynomial.eq_C_of_isEmpty P] at h1 ⊢
    simp at h1
    rw [h1, map_zero]
  | succ m ih =>
    apply (MvPolynomial.finSuccEquiv ℝ m).injective
    rw [map_zero]
    set Q : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m P
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply ih
    intro w
    let q : Polynomial ℝ := Q.map (MvPolynomial.eval w)
    have hq_zero : ∀ x : ℝ, q.eval x = 0 := by
      intro x
      dsimp only [q, Q]
      have h1 := MvPolynomial.eval_polynomial_eval_finSuccEquiv (x := w) P (MvPolynomial.C x)
      rw [MvPolynomial.eval_C] at h1
      have hev : (Polynomial.map (MvPolynomial.eval w) (MvPolynomial.finSuccEquiv ℝ m P)).eval x =
          MvPolynomial.eval w (Polynomial.eval (MvPolynomial.C x) (MvPolynomial.finSuccEquiv ℝ m P)) := by
        rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hev, h1]
      exact h (Fin.cases (motive := fun _ => ℝ) x w)
    have hq : q = 0 := by
      by_contra hne
      have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
      have hsub : Set.univ ⊆ (q.roots.toFinset : Set ℝ) := by
        intro x _
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hq_zero x
      exact hinf ((q.roots.toFinset.finite_toSet).subset hsub)
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) hq
    simpa [q] using hc

private lemma mvPoly_eval_zero_of_cofinite_coord (P : MvPolynomial (Fin 4) ℝ) (k : Fin 4)
    (v : Fin 4 → ℝ) (S : Finset ℝ)
    (h : ∀ x : ℝ, x ∉ S → MvPolynomial.eval (Function.update v k x) P = 0) :
    MvPolynomial.eval v P = 0 := by
  let p : Polynomial ℝ := (MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 4 => if i = k then Polynomial.X else Polynomial.C (v i))) P
  have hp_eval : ∀ x : ℝ, p.eval x = MvPolynomial.eval (Function.update v k x) P := by
    intro x; dsimp only [p]
    rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply]
    have hc : (Polynomial.evalRingHom x).comp (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 4 => if i = k then Polynomial.X else Polynomial.C (v i))) =
        MvPolynomial.eval (Function.update v k x) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro m; by_cases hm : m = k <;> simp [hm]
    exact congrFun (congrArg DFunLike.coe hc) P
  have hp0 : p = 0 := by
    by_contra hpn
    have hsub : (S : Set ℝ)ᶜ ⊆ (p.roots.toFinset : Set ℝ) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpn, Polynomial.IsRoot, hp_eval]
      exact h x hx
    have hinf : (S : Set ℝ)ᶜ.Infinite := Set.infinite_univ.sdiff S.finite_toSet |>.mono (fun x hx => hx.2)
    exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
  have he := hp_eval (v k)
  rw [hp0, Polynomial.eval_zero, Function.update_eq_self] at he
  exact he.symm

private lemma mvPoly_dvd_X_sub_X {a b : Fin 4} (hab : a ≠ b) (P : MvPolynomial (Fin 4) ℝ)
    (hroot : ∀ v : Fin 4 → ℝ, v a = v b → MvPolynomial.eval v P = 0) :
    (MvPolynomial.X a - MvPolynomial.X b) ∣ P := by
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap 0 a
  let P' : MvPolynomial (Fin 4) ℝ := MvPolynomial.rename σ P
  let b' : Fin 4 := σ b
  have hb'0 : b' ≠ 0 := by
    intro h
    have := σ.injective (h.trans (Equiv.swap_apply_right 0 a).symm)
    exact hab this.symm
  obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hb'0
  let Q : Polynomial (MvPolynomial (Fin 3) ℝ) := MvPolynomial.finSuccEquiv ℝ 3 P'
  have hQroot : Q.IsRoot (MvPolynomial.X j) := by
    rw [Polynomial.IsRoot]
    apply mvPoly_zero_of_eval_zero
    intro w
    have hev : MvPolynomial.eval w (Q.eval (MvPolynomial.X j)) =
        MvPolynomial.eval (Fin.cases (w j) w) P' := by
      simpa [Q] using MvPolynomial.eval_polynomial_eval_finSuccEquiv (x := w) P' (MvPolynomial.X j)
    rw [hev]
    dsimp only [P']
    rw [MvPolynomial.eval_rename]
    apply hroot
    change Fin.cases (motive := fun _ => ℝ) (w j) w (σ a) = Fin.cases (motive := fun _ => ℝ) (w j) w (σ b)
    have hsa : σ a = 0 := Equiv.swap_apply_right 0 a
    rw [hsa, show σ b = j.succ from hj]
    simp
  obtain ⟨R', hR'⟩ := Polynomial.dvd_iff_isRoot.mpr hQroot
  let R : MvPolynomial (Fin 4) ℝ := MvPolynomial.rename σ ((MvPolynomial.finSuccEquiv ℝ 3).symm R')
  refine ⟨R, ?_⟩
  have hsymmX : (MvPolynomial.finSuccEquiv ℝ 3).symm Polynomial.X = MvPolynomial.X (0 : Fin 4) :=
    (MvPolynomial.finSuccEquiv ℝ 3).symm_apply_eq.mpr (MvPolynomial.finSuccEquiv_X_zero).symm
  have hsymmC : (MvPolynomial.finSuccEquiv ℝ 3).symm (Polynomial.C (MvPolynomial.X j)) =
      MvPolynomial.X j.succ :=
    (MvPolynomial.finSuccEquiv ℝ 3).symm_apply_eq.mpr (MvPolynomial.finSuccEquiv_X_succ).symm
  have h1 := congrArg (MvPolynomial.finSuccEquiv ℝ 3).symm hR'
  simp only [Q, AlgEquiv.symm_apply_apply, map_mul, map_sub, hsymmX, hsymmC] at h1
  have h2 := congrArg (MvPolynomial.rename σ) h1
  rw [show MvPolynomial.rename σ P' = P from rename_swap_involutive P,
    map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X] at h2
  have hσ0 : σ 0 = a := Equiv.swap_apply_left 0 a
  have hσj : σ j.succ = b := by
    rw [← hj]
    exact Equiv.swap_apply_self 0 a b
  rw [hσ0, hσj] at h2
  exact h2

private lemma factorC_dvd_of_diag_zero (P : MvPolynomial (Fin 4) ℝ)
    (hsym01 : MvPolynomial.rename swap01 P = P)
    (hsym23 : MvPolynomial.rename swap23 P = P)
    (hdiag : ∀ u v y : ℝ, MvPolynomial.eval ![u, v, u, y] P = 0) :
    factorC ∣ P := by
  have hev01 : ∀ u v x y : ℝ, MvPolynomial.eval ![v, u, x, y] P = MvPolynomial.eval ![u, v, x, y] P := by
    intro u v x y
    conv_rhs => rw [← hsym01]
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun f => MvPolynomial.eval f P) (by ext i; fin_cases i <;> simp [swap01, Equiv.swap_apply_def])
  have hev23 : ∀ u v x y : ℝ, MvPolynomial.eval ![u, v, y, x] P = MvPolynomial.eval ![u, v, x, y] P := by
    intro u v x y
    conv_rhs => rw [← hsym23]
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun f => MvPolynomial.eval f P) (by ext i; fin_cases i <;> simp [swap23, Equiv.swap_apply_def])
  have hd1 : (MvPolynomial.X 0 - MvPolynomial.X 2) ∣ P := by
    apply mvPoly_dvd_X_sub_X (by decide)
    intro v hv
    have hvec : v = ![v 0, v 1, v 0, v 3] := by ext i; fin_cases i <;> simp [hv]
    rw [hvec]; exact hdiag (v 0) (v 1) (v 3)
  obtain ⟨Q1, hQ1⟩ := hd1
  have hd2 : (MvPolynomial.X 0 - MvPolynomial.X 3) ∣ Q1 := by
    apply mvPoly_dvd_X_sub_X (by decide)
    intro v hv
    refine mvPoly_eval_zero_of_cofinite_coord Q1 2 v {v 0} fun x hx => ?_
    simp only [Finset.mem_singleton] at hx
    let w := Function.update v 2 x
    have hP0 : MvPolynomial.eval w P = 0 := by
      have hvec : w = ![v 0, v 1, x, v 0] := by ext i; fin_cases i <;> simp [w, hv]
      rw [hvec, hev23]; exact hdiag (v 0) (v 1) x
    rw [hQ1, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X] at hP0
    have hne : w 0 - w 2 ≠ 0 := by simp [w, sub_ne_zero.mpr (Ne.symm hx)]
    exact (mul_eq_zero.mp hP0).resolve_left hne
  obtain ⟨Q2, hQ2⟩ := hd2
  have hP2 : P = (MvPolynomial.X 0 - MvPolynomial.X 2) * (MvPolynomial.X 0 - MvPolynomial.X 3) * Q2 := by
    rw [hQ1, hQ2, mul_assoc]
  have hd3 : (MvPolynomial.X 1 - MvPolynomial.X 2) ∣ Q2 := by
    apply mvPoly_dvd_X_sub_X (by decide)
    intro v hv
    refine mvPoly_eval_zero_of_cofinite_coord Q2 0 v {v 2, v 3} fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    let w := Function.update v 0 x
    have hP0 : MvPolynomial.eval w P = 0 := by
      have hvec : w = ![x, v 1, v 1, v 3] := by ext i; fin_cases i <;> simp [w, hv]
      rw [hvec, hev01]; exact hdiag (v 1) x (v 3)
    rw [hP2, map_mul, map_mul, map_sub, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X,
      MvPolynomial.eval_X] at hP0
    have hne : (w 0 - w 2) * (w 0 - w 3) ≠ 0 := by
      simp [w, sub_ne_zero.mpr hx.1, sub_ne_zero.mpr hx.2]
    exact (mul_eq_zero.mp hP0).resolve_left hne
  obtain ⟨Q3, hQ3⟩ := hd3
  have hP3 : P = (MvPolynomial.X 0 - MvPolynomial.X 2) * (MvPolynomial.X 0 - MvPolynomial.X 3) *
      (MvPolynomial.X 1 - MvPolynomial.X 2) * Q3 := by
    rw [hP2, hQ3]; ring
  have hd4 : (MvPolynomial.X 1 - MvPolynomial.X 3) ∣ Q3 := by
    apply mvPoly_dvd_X_sub_X (by decide)
    intro v hv
    refine mvPoly_eval_zero_of_cofinite_coord Q3 2 v {v 1} fun y hy => ?_
    simp only [Finset.mem_singleton] at hy
    let v' := Function.update v 2 y
    refine mvPoly_eval_zero_of_cofinite_coord Q3 0 v' {y, v 3} fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    let w := Function.update v' 0 x
    have hP0 : MvPolynomial.eval w P = 0 := by
      have hvec : w = ![x, v 1, y, v 1] := by ext i; fin_cases i <;> simp [w, v', hv]
      rw [hvec, hev01, hev23]; exact hdiag (v 1) x y
    rw [hP3, map_mul, map_mul, map_mul, map_sub, map_sub, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X] at hP0
    have hne : (w 0 - w 2) * (w 0 - w 3) * (w 1 - w 2) ≠ 0 := by
      simp [w, v', sub_ne_zero.mpr hx.1, sub_ne_zero.mpr hx.2, sub_ne_zero.mpr (Ne.symm hy)]
    exact (mul_eq_zero.mp hP0).resolve_left hne
  obtain ⟨R, hR⟩ := hd4
  exact ⟨R, by rw [hP3, hR]; unfold factorC; ring⟩

private lemma balko_vertex_zero {s : ℕ} (hs : 2 ≤ s)
    (I : Fin (2 * s + 1) → Fin (2 * s + 1) → Fin (2 * s + 1) → Fin (2 * s + 1) → ℝ)
    (T : Fin (2 * s + 1) → Fin (2 * s + 1) → Fin (2 * s + 1) → ℝ)
    (hI_adj_zero : ∀ i j k l, (i = k ∨ i = l ∨ j = k ∨ j = l) → I i j k l = 0)
    (hT_order : ∀ v : Fin (2 * s + 1), ∃ α : Fin (2 * s + 1) → ℝ,
      Set.InjOn α (univ.erase v : Set _) ∧
      ∀ u w, u ≠ v → w ≠ v →
        T v u w = if α u < α w then 1 else if α w < α u then -1 else 0)
    (A : Fin (2 * s + 1) → Fin (2 * s + 1) → Fin (2 * s + 1) → ℝ)
    (hJ_coboundary : ∀ i j k l,
      let J := I i j k l + (1 / 2 : ℝ) * (
        (if i = k then T i j l else 0) -
        (if i = l then T i j k else 0) -
        (if j = k then T j i l else 0) +
        (if j = l then T j i k else 0))
      J = (A i j k - A i j l) + (A k l j - A k l i))
    (P : MvPolynomial (Fin 4) ℝ)
    (hPdeg : ∀ m : Fin 4, P.degreeOf m ≤ s - 2)
    (hP_allX : ∀ i j k l : Fin (2 * s + 1), I i j k l ≠ 0 →
      MvPolynomial.eval ![(i.val : ℝ), (j.val : ℝ), (k.val : ℝ), (l.val : ℝ)] P = 0) :
    ∀ r : Fin (2 * s + 1), ∀ v y : ℝ,
      MvPolynomial.eval ![(r.val : ℝ), v, (r.val : ℝ), y] P = 0 := by
  classical
  let n := 2 * s + 1
  let t : Fin n → ℝ := fun i => (i.val : ℝ)
  have ht : Function.Injective t := fun a b h => Fin.ext (Nat.cast_injective h)
  let w : Fin n → ℝ := lagrangeWeight t
  have hw_ne : ∀ i : Fin n, w i ≠ 0 := lagrangeWeight_ne_zero ht
  let J : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
    I i j k l + (1 / 2 : ℝ) * (
      (if i = k then T i j l else 0) -
      (if i = l then T i j k else 0) -
      (if j = k then T j i l else 0) +
      (if j = l then T j i k else 0))
  intro r
  let e_r : Fin (2 * s) ≃ { j : Fin n // j ≠ r } :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega)).symm
  let tr : Fin (2 * s) → ℝ := fun a => t (e_r a).1
  have htr : Function.Injective tr := fun a b h => e_r.injective (Subtype.ext (ht h))
  -- Express P(t r, v, t r, y) as a BivPoly (s - 2) (s - 2)
  let Pr : BivPoly (s - 2) (s - 2) := fun a b =>
    ∑ d ∈ P.support.filter (fun d => d 1 = a.val ∧ d 3 = b.val),
      MvPolynomial.coeff d P * (t r) ^ (d 0 + d 2)
  have hPr_eval : ∀ v y : ℝ, evalBiv Pr v y = MvPolynomial.eval ![t r, v, t r, y] P := by
    intro v y
    unfold evalBiv Pr
    conv_rhs => rw [P.as_sum]
    rw [map_sum]
    have hsum_d : ∑ d ∈ P.support, MvPolynomial.eval ![t r, v, t r, y] (MvPolynomial.monomial d (MvPolynomial.coeff d P)) =
        ∑ d ∈ P.support, MvPolynomial.coeff d P * (t r) ^ (d 0 + d 2) * v ^ (d 1) * y ^ (d 3) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [pow_add]; ring
    rw [hsum_d]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Fin (s - 2 + 1) × Fin (s - 2 + 1))))
      (g := fun d : Fin 4 →₀ ℕ =>
        ((⟨min (d 1) (s - 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (s - 2 + 1)),
         (⟨min (d 3) (s - 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (s - 2 + 1))))
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun ab _ => ?_
    have hdeg_le : ∀ (m : Fin 4) (d : Fin 4 →₀ ℕ), d ∈ P.support → d m ≤ s - 2 := by
      intro m d hd
      have hle : d m ≤ P.support.sup (fun f : Fin 4 →₀ ℕ => f m) :=
        Finset.le_sup (f := fun f : Fin 4 →₀ ℕ => f m) hd
      rw [← MvPolynomial.degreeOf_eq_sup] at hle
      exact hle.trans (hPdeg m)
    have hfilt : P.support.filter (fun d =>
        ((⟨min (d 1) (s - 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (s - 2 + 1)),
         (⟨min (d 3) (s - 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (s - 2 + 1))) = ab) =
        P.support.filter (fun d => d 1 = ab.1.val ∧ d 3 = ab.2.val) := by
      ext d
      simp only [mem_filter, Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨hd, h1, h3⟩
        rw [Nat.min_eq_left (hdeg_le 1 d hd)] at h1
        rw [Nat.min_eq_left (hdeg_le 3 d hd)] at h3
        exact ⟨hd, h1, h3⟩
      · rintro ⟨hd, h1, h3⟩
        exact ⟨hd, by rw [Nat.min_eq_left (hdeg_le 1 d hd)]; exact h1,
                   by rw [Nat.min_eq_left (hdeg_le 3 d hd)]; exact h3⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨_, h1, h3⟩ := mem_filter.mp hd
    rw [h1, h3]
  obtain ⟨α_raw, hα_inj, hα_T⟩ := hT_order r
  let αr : Fin (2 * s) → ℝ := fun a => α_raw (e_r a).1
  have hαr : Function.Injective αr := fun a b h =>
    e_r.injective (Subtype.ext (hα_inj (mem_erase.mpr ⟨(e_r a).2, mem_univ _⟩)
      (mem_erase.mpr ⟨(e_r b).2, mem_univ _⟩) h))
  -- Factor F_r(x) = U(x) * V(x) in MvPolynomial (Fin 4) ℝ
  let U4 : MvPolynomial (Fin 4) ℝ :=
    ∏ a ∈ univ.filter (fun a : Fin (2 * s) => a.val < s), (MvPolynomial.X 0 - MvPolynomial.C (tr a))
  let V4 : MvPolynomial (Fin 4) ℝ :=
    ∏ a ∈ univ.filter (fun a : Fin (2 * s) => s ≤ a.val), (MvPolynomial.X 2 - MvPolynomial.C (tr a))
  have hU4_deg : ∀ m : Fin 4, U4.degreeOf m ≤ if m = 0 then s else 0 := by
    intro m
    have hcard : (univ.filter (fun a : Fin (2 * s) => a.val < s)).card = s := by
      trans (univ : Finset (Fin s)).card
      · refine Finset.card_bij (fun a ha => (⟨a.val, (mem_filter.mp ha).2⟩ : Fin s))
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
          (fun b _ => ⟨⟨b.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
      · simp
    have hprod_deg : ∀ (S : Finset (Fin (2 * s))),
        (∏ a ∈ S, (MvPolynomial.X 0 - MvPolynomial.C (tr a) : MvPolynomial (Fin 4) ℝ)).degreeOf m ≤
          S.card * (if m = 0 then 1 else 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        refine (degreeOf_mul_le' m _ _).trans ?_
        have h1 : (MvPolynomial.X 0 - MvPolynomial.C (tr a) : MvPolynomial (Fin 4) ℝ).degreeOf m ≤
            if m = 0 then 1 else 0 := by
          refine (degreeOf_sub_le' m _ _).trans (max_le (MvPolynomial.degreeOf_X m 0).le ?_)
          rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le _
        have := Nat.add_le_add h1 ih
        rw [Nat.add_mul, Nat.one_mul]; omega
    have h := hprod_deg (univ.filter (fun a : Fin (2 * s) => a.val < s))
    rw [hcard] at h
    dsimp only [U4]
    split_ifs at h ⊢ <;> simp at h <;> omega
  have hV4_deg : ∀ m : Fin 4, V4.degreeOf m ≤ if m = 2 then s else 0 := by
    intro m
    have hcard : (univ.filter (fun a : Fin (2 * s) => s ≤ a.val)).card = s := by
      trans (univ : Finset (Fin s)).card
      · refine Finset.card_bij (fun a ha => (⟨a.val - s, by have := a.isLt; omega⟩ : Fin s))
          (fun _ _ => mem_univ _)
          (fun a ha b hb h => Fin.ext (by
            have h1 := (mem_filter.mp ha).2; have h2 := (mem_filter.mp hb).2
            have h3 := congrArg Fin.val h; dsimp at h3; omega))
          (fun b _ => ⟨⟨b.val + s, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
      · simp
    have hprod_deg : ∀ (S : Finset (Fin (2 * s))),
        (∏ a ∈ S, (MvPolynomial.X 2 - MvPolynomial.C (tr a) : MvPolynomial (Fin 4) ℝ)).degreeOf m ≤
          S.card * (if m = 2 then 1 else 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        refine (degreeOf_mul_le' m _ _).trans ?_
        have h1 : (MvPolynomial.X 2 - MvPolynomial.C (tr a) : MvPolynomial (Fin 4) ℝ).degreeOf m ≤
            if m = 2 then 1 else 0 := by
          refine (degreeOf_sub_le' m _ _).trans (max_le (MvPolynomial.degreeOf_X m 2).le ?_)
          rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le _
        have := Nat.add_le_add h1 ih
        rw [Nat.add_mul, Nat.one_mul]; omega
    have h := hprod_deg (univ.filter (fun a : Fin (2 * s) => s ≤ a.val))
    rw [hcard] at h
    dsimp only [V4]
    split_ifs at h ⊢ <;> simp at h <;> omega
  have hUV4_prod : ∀ x : ℝ,
      (∏ a ∈ univ.filter (fun a : Fin (2 * s) => a.val < s), (x - tr a)) *
      (∏ a ∈ univ.filter (fun a : Fin (2 * s) => s ≤ a.val), (x - tr a)) =
      ∏ j ∈ univ.erase r, (x - t j) := by
    intro x
    have hdis : Disjoint (univ.filter fun a : Fin (2 * s) => a.val < s)
        (univ.filter fun a : Fin (2 * s) => s ≤ a.val) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [mem_filter] at h1 h2; omega
    have hunion : (univ.filter fun a : Fin (2 * s) => a.val < s) ∪
        (univ.filter fun a : Fin (2 * s) => s ≤ a.val) = univ := by
      ext a; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
    rw [← Finset.prod_union hdis, hunion]
    refine Finset.prod_bij (fun a _ => (e_r a).1) ?_ ?_ ?_ ?_
    · intro a _; exact mem_erase.mpr ⟨(e_r a).2, mem_univ _⟩
    · intro a _ b _ h; exact e_r.injective (Subtype.ext h)
    · intro j hj; exact ⟨e_r.symm ⟨j, (mem_erase.mp hj).1⟩, mem_univ _,
        congrArg Subtype.val (e_r.apply_symm_apply _)⟩
    · intro a _; rfl
  have hPr_zero : Pr = 0 := by
    apply order_pairing_nondeg hs htr hαr Pr
    intro Q
    let Q4 : MvPolynomial (Fin 4) ℝ :=
      ∑ a : Fin (s - 1 + 1), ∑ b : Fin (s - 1 + 1),
        MvPolynomial.C (Q a b) * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 3 ^ b.val
    have hQ4_eval : ∀ u v x y : ℝ, MvPolynomial.eval ![u, v, x, y] Q4 = evalBiv Q v y := by
      intro u v x y
      simp [Q4, evalBiv]
    have hQ4_deg : ∀ m : Fin 4, Q4.degreeOf m ≤ if m = 1 ∨ m = 3 then s - 1 else 0 := by
      intro m
      refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
      have ha : a.val ≤ s - 1 := Nat.le_of_lt_succ a.isLt
      have hb : b.val ≤ s - 1 := Nat.le_of_lt_succ b.isLt
      have h1 := degreeOf_mul_le' m (MvPolynomial.C (Q a b) * MvPolynomial.X 1 ^ a.val) (MvPolynomial.X 3 ^ b.val)
      have h2 := degreeOf_mul_le' m (MvPolynomial.C (Q a b)) (MvPolynomial.X 1 ^ a.val)
      have h3 := MvPolynomial.degreeOf_pow_le m (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℝ) a.val
      have h4 := MvPolynomial.degreeOf_pow_le m (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ) b.val
      rw [MvPolynomial.degreeOf_C, zero_add] at h2
      rw [MvPolynomial.degreeOf_X] at h3 h4
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl <;>
        simp at h1 h2 h3 h4 ⊢ <;> omega
    let Hbar : MvPolynomial (Fin 4) ℝ :=
      P * (MvPolynomial.X 1 - MvPolynomial.X 3) * (MvPolynomial.X 1 - MvPolynomial.X 2) *
        (MvPolynomial.X 3 - MvPolynomial.X 0) * U4 * V4 * Q4
    have hHbar_deg : ∀ m : Fin 4, Hbar.degreeOf m + 1 < n := by
      intro m
      have hX : ∀ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℝ).degreeOf m ≤ if m = k then 1 else 0 :=
        fun k => (MvPolynomial.degreeOf_X m k).le
      have hsub : ∀ a b : Fin 4, (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin 4) ℝ).degreeOf m ≤
          max (if m = a then 1 else 0) (if m = b then 1 else 0) := fun a b =>
        (degreeOf_sub_le' m _ _).trans (max_le_max (hX a) (hX b))
      have d1 := degreeOf_mul_le' m (P * (MvPolynomial.X 1 - MvPolynomial.X 3) *
        (MvPolynomial.X 1 - MvPolynomial.X 2) * (MvPolynomial.X 3 - MvPolynomial.X 0) * U4 * V4) Q4
      have d2 := degreeOf_mul_le' m (P * (MvPolynomial.X 1 - MvPolynomial.X 3) *
        (MvPolynomial.X 1 - MvPolynomial.X 2) * (MvPolynomial.X 3 - MvPolynomial.X 0) * U4) V4
      have d3 := degreeOf_mul_le' m (P * (MvPolynomial.X 1 - MvPolynomial.X 3) *
        (MvPolynomial.X 1 - MvPolynomial.X 2) * (MvPolynomial.X 3 - MvPolynomial.X 0)) U4
      have d4 := degreeOf_mul_le' m (P * (MvPolynomial.X 1 - MvPolynomial.X 3) *
        (MvPolynomial.X 1 - MvPolynomial.X 2)) (MvPolynomial.X 3 - MvPolynomial.X 0)
      have d5 := degreeOf_mul_le' m (P * (MvPolynomial.X 1 - MvPolynomial.X 3)) (MvPolynomial.X 1 - MvPolynomial.X 2)
      have d6 := degreeOf_mul_le' m P (MvPolynomial.X 1 - MvPolynomial.X 3)
      have hP := hPdeg m; have hU := hU4_deg m; have hV := hV4_deg m; have hQ := hQ4_deg m
      have s13 := hsub 1 3; have s12 := hsub 1 2; have s30 := hsub 3 0
      dsimp only [Hbar, n] at d1 ⊢
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl <;>
        simp at hP hU hV hQ s13 s12 s30 <;> omega
    have hsum0 := four_tuple_sum_zero ht A J hJ_coboundary Hbar hHbar_deg
    -- Every term with (i, k) ≠ (r, r) vanishes!
    have hvanish : ∀ i j k l : Fin n, ¬ (i = r ∧ k = r ∧ j ≠ r ∧ l ≠ r) →
        w i * w j * w k * w l * J i j k l * MvPolynomial.eval ![t i, t j, t k, t l] Hbar = 0 := by
      intro i j k l hnot
      have hHev : MvPolynomial.eval ![t i, t j, t k, t l] Hbar =
          MvPolynomial.eval ![t i, t j, t k, t l] P *
          (t j - t l) * (t j - t k) * (t l - t i) *
          (∏ a ∈ univ.filter (fun a : Fin (2 * s) => a.val < s), (t i - tr a)) *
          (∏ a ∈ univ.filter (fun a : Fin (2 * s) => s ≤ a.val), (t k - tr a)) *
          evalBiv Q (t j) (t l) := by
        simp [Hbar, U4, V4, hQ4_eval]
      rw [hHev]
      by_cases hjk : j = k
      · rw [hjk, sub_self]; ring
      by_cases hli : l = i
      · rw [hli, sub_self]; ring
      by_cases hjl : j = l
      · rw [hjl, sub_self]; ring
      by_cases hik : i = k
      · subst hik
        by_cases hir : i = r
        · subst hir
          exfalso; exact hnot ⟨rfl, rfl, hjk, hli⟩
        · have hprod0 : (∏ a ∈ univ.filter (fun a : Fin (2 * s) => a.val < s), (t i - tr a)) *
              (∏ a ∈ univ.filter (fun a : Fin (2 * s) => s ≤ a.val), (t i - tr a)) = 0 := by
            rw [hUV4_prod (t i)]
            exact Finset.prod_eq_zero (mem_erase.mpr ⟨hir, mem_univ _⟩) (sub_self _)
          have hassoc : w i * w j * w i * w l * J i j i l *
              (MvPolynomial.eval ![t i, t j, t i, t l] P * (t j - t l) * (t j - t i) * (t l - t i) *
                (∏ a ∈ univ.filter (fun a : Fin (2 * s) => a.val < s), (t i - tr a)) *
                (∏ a ∈ univ.filter (fun a : Fin (2 * s) => s ≤ a.val), (t i - tr a)) *
                evalBiv Q (t j) (t l)) =
              ((∏ a ∈ univ.filter (fun a : Fin (2 * s) => a.val < s), (t i - tr a)) *
                (∏ a ∈ univ.filter (fun a : Fin (2 * s) => s ≤ a.val), (t i - tr a))) *
              (w i * w j * w i * w l * J i j i l * MvPolynomial.eval ![t i, t j, t i, t l] P *
                (t j - t l) * (t j - t i) * (t l - t i) * evalBiv Q (t j) (t l)) := by ring
          rw [hassoc, hprod0, zero_mul]
      · -- Disjoint edges: i ≠ k, j ≠ k, l ≠ i, j ≠ l
        have hJ_eq_I : J i j k l = I i j k l := by
          simp [J, hik, Ne.symm hli, hjk, hjl]
        by_cases hI0 : I i j k l = 0
        · rw [hJ_eq_I, hI0]; ring
        · rw [hP_allX i j k l hI0]; ring
    -- Collapse outer sums to i = r, k = r and reindex j, l via e_r
    have hcollapse : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        w i * w j * w k * w l * J i j k l * MvPolynomial.eval ![t i, t j, t k, t l] Hbar =
        w r * ∑ a : Fin (2 * s), ∑ b : Fin (2 * s),
          (if αr a < αr b then (1 / 2 : ℝ) else if αr b < αr a then -(1 / 2 : ℝ) else 0) *
            (tr a - tr b) * lagrangeWeight tr a * lagrangeWeight tr b *
            evalBiv Pr (tr a) (tr b) * evalBiv Q (tr a) (tr b) := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_comm]
        rw [Finset.sum_eq_single r]
        · -- Now sum over j, l ∈ Fin n; terms with j = r or l = r vanish
          have hsum_jl : ∑ j : Fin n, ∑ l : Fin n,
              w r * w j * w r * w l * J r j r l * MvPolynomial.eval ![t r, t j, t r, t l] Hbar =
              ∑ a : Fin (2 * s), ∑ b : Fin (2 * s),
                w r * w (e_r a).1 * w r * w (e_r b).1 * J r (e_r a).1 r (e_r b).1 *
                  MvPolynomial.eval ![t r, t (e_r a).1, t r, t (e_r b).1] Hbar := by
            have hdrop : ∀ g : Fin n → ℝ, g r = 0 →
                ∑ j : Fin n, g j = ∑ a : Fin (2 * s), g (e_r a).1 := by
              intro g hgr
              rw [← Finset.sum_erase_add _ _ (mem_univ r), hgr, add_zero]
              symm
              refine Finset.sum_bij (fun a _ => (e_r a).1)
                (fun a _ => mem_erase.mpr ⟨(e_r a).2, mem_univ _⟩)
                (fun a _ b _ h => e_r.injective (Subtype.ext h))
                (fun j hj => ⟨e_r.symm ⟨j, (mem_erase.mp hj).1⟩, mem_univ _,
                  congrArg Subtype.val (e_r.apply_symm_apply _)⟩)
                (fun _ _ => rfl)
            rw [hdrop _ (by apply Finset.sum_eq_zero; intro l _; exact hvanish r r r l (by simp))]
            refine Finset.sum_congr rfl fun a _ => ?_
            exact hdrop _ (hvanish r (e_r a).1 r r (by simp))
          rw [hsum_jl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have ha_ne : (e_r a).1 ≠ r := (e_r a).2
          have hb_ne : (e_r b).1 ≠ r := (e_r b).2
          -- Simplify J r (e_r a).1 r (e_r b).1
          have hJ_val : J r (e_r a).1 r (e_r b).1 =
              if αr a < αr b then (1 / 2 : ℝ) else if αr b < αr a then -(1 / 2 : ℝ) else 0 := by
            have hI0 : I r (e_r a).1 r (e_r b).1 = 0 := hI_adj_zero _ _ _ _ (Or.inl rfl)
            have hTval : T r (e_r a).1 (e_r b).1 =
                if αr a < αr b then 1 else if αr b < αr a then -1 else 0 := hα_T _ _ ha_ne hb_ne
            by_cases hab : (e_r a).1 = (e_r b).1
            · have heq : a = b := e_r.injective (Subtype.ext hab)
              subst heq
              have hT0 : T r (e_r a).1 (e_r a).1 = 0 := by rw [hTval]; simp
              have hTself : T (e_r a).1 r r = 0 := by
                obtain ⟨α', _, hα'⟩ := hT_order (e_r a).1
                rw [hα' r r ha_ne.symm ha_ne.symm]; simp
              simp [J, hI0, ha_ne, ha_ne.symm, hT0, hTself]
            · simp [J, hI0, ha_ne, hb_ne, ha_ne.symm, hb_ne.symm, hab, hTval]
          have hwr_UV : w r *
              ((∏ c ∈ univ.filter (fun c : Fin (2 * s) => c.val < s), (t r - tr c)) *
               (∏ c ∈ univ.filter (fun c : Fin (2 * s) => s ≤ c.val), (t r - tr c))) = 1 := by
            rw [hUV4_prod (t r)]
            exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j hj =>
              sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (ht h).symm))
          have hw_sub : ∀ c : Fin (2 * s), (tr c - t r) * w (e_r c).1 = lagrangeWeight tr c := by
            intro c
            have hc_ne : (e_r c).1 ≠ r := (e_r c).2
            have hprod : ∏ j ∈ univ.erase (e_r c).1, (t (e_r c).1 - t j) =
                (tr c - t r) * ∏ d ∈ univ.erase c, (tr c - tr d) := by
              have hrmem : r ∈ univ.erase (e_r c).1 := mem_erase.mpr ⟨hc_ne.symm, mem_univ _⟩
              rw [← Finset.mul_prod_erase _ _ hrmem]
              congr 1
              refine Finset.prod_bij (fun j hj => e_r.symm ⟨j, (mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
              · intro j hj
                have h1 := mem_erase.mp hj
                have h2 := mem_erase.mp h1.2
                refine mem_erase.mpr ⟨fun h => h2.1 ?_, mem_univ _⟩
                have h3 := congrArg (fun x => (e_r x).1) h
                rw [e_r.apply_symm_apply] at h3
                exact h3
              · intro j1 hj1 j2 hj2 h
                have h3 := congrArg (fun x => (e_r x).1) h
                rw [e_r.apply_symm_apply, e_r.apply_symm_apply] at h3
                exact h3
              · intro d hd
                have hdne : d ≠ c := (mem_erase.mp hd).1
                refine ⟨(e_r d).1, mem_erase.mpr ⟨(e_r d).2, mem_erase.mpr
                  ⟨fun h => hdne (e_r.injective (Subtype.ext h)), mem_univ _⟩⟩, ?_⟩
                exact e_r.symm_apply_apply d
              · intro j hj
                dsimp only [tr]
                rw [e_r.apply_symm_apply]
            dsimp only [w, lagrangeWeight]
            rw [hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀
              (sub_ne_zero.mpr (fun h => hc_ne (ht h))), one_mul]
          have hwa := hw_sub a
          have hwb := hw_sub b
          have hHev : MvPolynomial.eval ![t r, t (e_r a).1, t r, t (e_r b).1] Hbar =
              evalBiv Pr (tr a) (tr b) *
              (tr a - tr b) * (tr a - t r) * (tr b - t r) *
              (∏ c ∈ univ.filter (fun c : Fin (2 * s) => c.val < s), (t r - tr c)) *
              (∏ c ∈ univ.filter (fun c : Fin (2 * s) => s ≤ c.val), (t r - tr c)) *
              evalBiv Q (tr a) (tr b) := by
            simp only [Hbar, U4, V4, map_mul, map_sub, map_prod, MvPolynomial.eval_X,
              MvPolynomial.eval_C, hQ4_eval, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, ← hPr_eval]
            rfl
          rw [hJ_val, hHev]
          calc w r * w (e_r a).1 * w r * w (e_r b).1 *
                (if αr a < αr b then (1 / 2 : ℝ) else if αr b < αr a then -(1 / 2 : ℝ) else 0) *
                (evalBiv Pr (tr a) (tr b) * (tr a - tr b) * (tr a - t r) * (tr b - t r) *
                  (∏ c ∈ univ.filter (fun c : Fin (2 * s) => c.val < s), (t r - tr c)) *
                  (∏ c ∈ univ.filter (fun c : Fin (2 * s) => s ≤ c.val), (t r - tr c)) *
                  evalBiv Q (tr a) (tr b))
            _ = w r *
                (w r * ((∏ c ∈ univ.filter (fun c : Fin (2 * s) => c.val < s), (t r - tr c)) *
                  (∏ c ∈ univ.filter (fun c : Fin (2 * s) => s ≤ c.val), (t r - tr c)))) *
                ((tr a - t r) * w (e_r a).1) * ((tr b - t r) * w (e_r b).1) *
                (if αr a < αr b then (1 / 2 : ℝ) else if αr b < αr a then -(1 / 2 : ℝ) else 0) *
                (tr a - tr b) * evalBiv Pr (tr a) (tr b) * evalBiv Q (tr a) (tr b) := by ring
            _ = w r *
                ((if αr a < αr b then (1 / 2 : ℝ) else if αr b < αr a then -(1 / 2 : ℝ) else 0) *
                  (tr a - tr b) * lagrangeWeight tr a * lagrangeWeight tr b *
                  evalBiv Pr (tr a) (tr b) * evalBiv Q (tr a) (tr b)) := by
                rw [hwr_UV, hwa, hwb]; ring
        · intro k _ hkr
          apply Finset.sum_eq_zero; intro j _
          apply Finset.sum_eq_zero; intro l _
          exact hvanish r j k l (fun h => hkr h.2.1)
        · intro h; exact (h (mem_univ r)).elim
      · intro i _ hir
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro k _
        apply Finset.sum_eq_zero; intro l _
        exact hvanish i j k l (fun h => hir h.1)
      · intro h; exact (h (mem_univ r)).elim
    rw [hcollapse] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left (hw_ne r)
  intro v y
  rw [← hPr_eval, hPr_zero]
  simp [evalBiv]

private lemma balko_diag_zero {s : ℕ}
    (P : MvPolynomial (Fin 4) ℝ)
    (hPdeg : ∀ m : Fin 4, P.degreeOf m ≤ s - 2)
    (hP_vertex : ∀ r : Fin (2 * s + 1), ∀ v y : ℝ,
      MvPolynomial.eval ![(r.val : ℝ), v, (r.val : ℝ), y] P = 0) :
    ∀ u v y : ℝ, MvPolynomial.eval ![u, v, u, y] P = 0 := by
  let n := 2 * s + 1
  let t : Fin n → ℝ := fun i => (i.val : ℝ)
  have ht : Function.Injective t := fun a b h => Fin.ext (Nat.cast_injective h)
  intro u v y
  let p : Polynomial ℝ := (MvPolynomial.eval₂Hom Polynomial.C
    ![Polynomial.X, Polynomial.C v, Polynomial.X, Polynomial.C y]) P
  have hp_eval : ∀ x : ℝ, p.eval x = MvPolynomial.eval ![x, v, x, y] P := by
    intro x; dsimp only [p]
    rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply]
    have hc : (Polynomial.evalRingHom x).comp (MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.X, Polynomial.C v, Polynomial.X, Polynomial.C y]) =
        MvPolynomial.eval ![x, v, x, y] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro m; fin_cases m <;> simp
    exact congrFun (congrArg DFunLike.coe hc) P
  have hp_deg : p.natDegree < n := by
    have hnd : p.natDegree ≤ 2 * (s - 2) := by
      dsimp only [p]
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
      have hd0 : d 0 ≤ s - 2 := by
        have hle : d 0 ≤ P.support.sup (fun f : Fin 4 →₀ ℕ => f 0) :=
          Finset.le_sup (f := fun f : Fin 4 →₀ ℕ => f 0) hd
        rw [← MvPolynomial.degreeOf_eq_sup] at hle
        exact hle.trans (hPdeg 0)
      have hd2 : d 2 ≤ s - 2 := by
        have hle : d 2 ≤ P.support.sup (fun f : Fin 4 →₀ ℕ => f 2) :=
          Finset.le_sup (f := fun f : Fin 4 →₀ ℕ => f 2) hd
        rw [← MvPolynomial.degreeOf_eq_sup] at hle
        exact hle.trans (hPdeg 2)
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hrew : Polynomial.C (MvPolynomial.coeff d P) *
          (Polynomial.X ^ d 0 * Polynomial.C v ^ d 1 * Polynomial.X ^ d 2 * Polynomial.C y ^ d 3) =
          Polynomial.C (MvPolynomial.coeff d P * v ^ d 1 * y ^ d 3) * Polynomial.X ^ (d 0 + d 2) := by
        simp only [map_mul, map_pow, pow_add]; ring
      rw [hrew]
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    dsimp only [n]; omega
  have hp0 : p = 0 := by
    by_contra hne
    have hroots : (univ.image t).val ⊆ p.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨r, _, rfl⟩ := hx
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, hp_eval]
      exact hP_vertex r v y
    have hc1 := Multiset.card_le_card ((Multiset.le_iff_subset (univ.image t).nodup).mpr hroots)
    have hc2 : (univ.image t).val.card = n := by
      change (univ.image t).card = n
      rw [Finset.card_image_of_injective _ ht, card_univ, Fintype.card_fin]
    have hc3 := Polynomial.card_roots' p
    omega
  rw [← hp_eval, hp0, Polynomial.eval_zero]

private lemma balko_exists_vanishing_poly {s : ℕ} (hs : 2 ≤ s)
    (Xpos : Finset ({e : Fin (2 * s + 1) × Fin (2 * s + 1) // e.1 < e.2} ×
                    {e : Fin (2 * s + 1) × Fin (2 * s + 1) // e.1 < e.2}))
    (hlt_card : Xpos.card < (s.choose 2) ^ 2) :
    ∃ P : MvPolynomial (Fin 4) ℝ,
      ((∀ m : Fin 4, P.degreeOf m ≤ s - 2) ∧
        MvPolynomial.rename swap01 P = P ∧ MvPolynomial.rename swap23 P = P) ∧
      P ≠ 0 ∧
      ∀ p ∈ Xpos, MvPolynomial.eval ![(p.1.1.1.val : ℝ), (p.1.1.2.val : ℝ),
        (p.2.1.1.val : ℝ), (p.2.1.2.val : ℝ)] P = 0 := by
  classical
  let n := 2 * s + 1
  let t : Fin n → ℝ := fun i => (i.val : ℝ)
  let S_pred : MvPolynomial (Fin 4) ℝ → Prop := fun P =>
    (∀ m : Fin 4, P.degreeOf m ≤ s - 2) ∧
    MvPolynomial.rename swap01 P = P ∧ MvPolynomial.rename swap23 P = P
  let PairIdx := { ab : Fin (s - 1) × Fin (s - 1) // ab.1 ≤ ab.2 }
  let Idx := PairIdx × PairIdx
  have hcard_PairIdx : Fintype.card PairIdx = s.choose 2 := by
    have h1 : Fintype.card PairIdx = Fintype.card { ab : Fin s × Fin s // ab.1 < ab.2 } := by
      refine Fintype.card_congr ?_
      refine
        { toFun := fun x => ⟨(⟨x.1.1.val, by omega⟩, ⟨x.1.2.val + 1, by omega⟩), by
            change x.1.1.val < x.1.2.val + 1; have : x.1.1.val ≤ x.1.2.val := x.2; omega⟩
          invFun := fun y => ⟨(⟨y.1.1.val, by have : y.1.1.val < y.1.2.val := y.2; have := y.1.2.isLt; omega⟩,
            ⟨y.1.2.val - 1, by have : y.1.1.val < y.1.2.val := y.2; have := y.1.2.isLt; omega⟩), by
            change y.1.1.val ≤ y.1.2.val - 1; have : y.1.1.val < y.1.2.val := y.2; omega⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ => by ext <;> simp
          right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            have hlt : a.val < b.val := hab
            ext <;> simp [Nat.sub_add_cancel (by omega : 1 ≤ b.val)] }
    rw [h1]
    have h2 : Fintype.card { ab : Fin s × Fin s // ab.1 < ab.2 } =
        ((univ : Finset (Fin s)).powersetCard 2).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun x => ⟨{x.1.1, x.1.2}, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt x.2)⟩⟩
          invFun := fun S =>
            ⟨(S.1.min' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.2).2]; decide)),
              S.1.max' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.2).2]; decide))),
              by
                have hne : S.1.Nonempty :=
                  Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.2).2]; decide)
                have hcard2 : S.1.card = 2 := (Finset.mem_powersetCard.mp S.2).2
                obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hcard2
                have hle := Finset.min'_le S.1 (S.1.max' hne) (Finset.max'_mem S.1 hne)
                refine lt_of_le_of_ne hle ?_
                intro heq
                have hxle : x ≤ S.1.max' hne := Finset.le_max' S.1 x (by rw [hS]; simp)
                have hyle : y ≤ S.1.max' hne := Finset.le_max' S.1 y (by rw [hS]; simp)
                have hxge : S.1.min' hne ≤ x := Finset.min'_le S.1 x (by rw [hS]; simp)
                have hyge : S.1.min' hne ≤ y := Finset.min'_le S.1 y (by rw [hS]; simp)
                exact hxy (le_antisymm (hxle.trans (heq.symm.trans_le hyge))
                  (hyle.trans (heq.symm.trans_le hxge)))⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            apply Subtype.ext; ext1
            · simp [Finset.min'_insert, min_eq_left (le_of_lt hab)]
            · simp [Finset.max'_insert, max_eq_right (le_of_lt hab)]
          right_inv := fun ⟨S, hS⟩ => by
            apply Subtype.ext
            have hcard2 : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
            obtain ⟨x, y, hxy, hSeq⟩ := Finset.card_eq_two.mp hcard2
            subst hSeq
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · ext z
              simp [Finset.max'_insert, Finset.min'_insert, max_eq_right (le_of_lt hlt),
                min_eq_left (le_of_lt hlt)]
            · ext z
              simp [Finset.max'_insert, Finset.min'_insert, max_eq_left (le_of_lt hgt),
                min_eq_right (le_of_lt hgt), or_comm] }
    rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcard_Idx : Fintype.card Idx = (s.choose 2) ^ 2 := by
    rw [Fintype.card_prod, hcard_PairIdx, sq]
  let basisPoly : Idx → MvPolynomial (Fin 4) ℝ := fun idx =>
    (MvPolynomial.X 0 ^ idx.1.1.1.val * MvPolynomial.X 1 ^ idx.1.1.2.val +
     MvPolynomial.X 0 ^ idx.1.1.2.val * MvPolynomial.X 1 ^ idx.1.1.1.val) *
    (MvPolynomial.X 2 ^ idx.2.1.1.val * MvPolynomial.X 3 ^ idx.2.1.2.val +
     MvPolynomial.X 2 ^ idx.2.1.2.val * MvPolynomial.X 3 ^ idx.2.1.1.val)
  have hbasis_S : ∀ idx : Idx, S_pred (basisPoly idx) := by
    intro idx
    refine ⟨?_, ?_, ?_⟩
    · intro m
      have ha1 : idx.1.1.1.val ≤ s - 2 := by have := idx.1.1.1.isLt; omega
      have hb1 : idx.1.1.2.val ≤ s - 2 := by have := idx.1.1.2.isLt; omega
      have ha2 : idx.2.1.1.val ≤ s - 2 := by have := idx.2.1.1.isLt; omega
      have hb2 : idx.2.1.2.val ≤ s - 2 := by have := idx.2.1.2.isLt; omega
      have hleft : ∀ m' : Fin 4,
          (MvPolynomial.X 0 ^ idx.1.1.1.val * MvPolynomial.X 1 ^ idx.1.1.2.val +
           MvPolynomial.X 0 ^ idx.1.1.2.val * MvPolynomial.X 1 ^ idx.1.1.1.val : MvPolynomial (Fin 4) ℝ).degreeOf m' ≤
          if m' = 0 ∨ m' = 1 then s - 2 else 0 := by
        intro m'
        refine (MvPolynomial.degreeOf_add_le m' _ _).trans (max_le ?_ ?_)
        all_goals
          refine (degreeOf_mul_le' m' _ _).trans
            ((Nat.add_le_add (MvPolynomial.degreeOf_pow_le _ _ _) (MvPolynomial.degreeOf_pow_le _ _ _)).trans ?_)
          rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_X]
          fin_cases m' <;> simp <;> omega
      have hright : ∀ m' : Fin 4,
          (MvPolynomial.X 2 ^ idx.2.1.1.val * MvPolynomial.X 3 ^ idx.2.1.2.val +
           MvPolynomial.X 2 ^ idx.2.1.2.val * MvPolynomial.X 3 ^ idx.2.1.1.val : MvPolynomial (Fin 4) ℝ).degreeOf m' ≤
          if m' = 2 ∨ m' = 3 then s - 2 else 0 := by
        intro m'
        refine (MvPolynomial.degreeOf_add_le m' _ _).trans (max_le ?_ ?_)
        all_goals
          refine (degreeOf_mul_le' m' _ _).trans
            ((Nat.add_le_add (MvPolynomial.degreeOf_pow_le _ _ _) (MvPolynomial.degreeOf_pow_le _ _ _)).trans ?_)
          rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_X]
          fin_cases m' <;> simp <;> omega
      refine (degreeOf_mul_le' m _ _).trans ((Nat.add_le_add (hleft m) (hright m)).trans ?_)
      fin_cases m <;> simp
    · simp only [basisPoly, map_mul, map_add, map_pow, MvPolynomial.rename_X, swap01]
      have h0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := Equiv.swap_apply_left 0 1
      have h1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := Equiv.swap_apply_right 0 1
      have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      rw [h0, h1, h2, h3]; ring
    · simp only [basisPoly, map_mul, map_add, map_pow, MvPolynomial.rename_X, swap23]
      have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have h2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := Equiv.swap_apply_left 2 3
      have h3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := Equiv.swap_apply_right 2 3
      rw [h0, h1, h2, h3]; ring
  have hbasis_indep : ∀ c : Idx → ℝ, (∑ idx : Idx, MvPolynomial.C (c idx) * basisPoly idx) = 0 → c = 0 := by
    intro c hsum
    funext idx₀
    let d₀ : Fin 4 →₀ ℕ :=
      Finsupp.single 0 idx₀.1.1.1.val + Finsupp.single 1 idx₀.1.1.2.val +
      Finsupp.single 2 idx₀.2.1.1.val + Finsupp.single 3 idx₀.2.1.2.val
    have hcoeff := congrArg (MvPolynomial.coeff d₀) hsum
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ idx : Idx, MvPolynomial.coeff d₀ (MvPolynomial.C (c idx) * basisPoly idx) =
        if idx = idx₀ then c idx₀ * (if idx₀.1.1.1 = idx₀.1.1.2 then 2 else 1) *
          (if idx₀.2.1.1 = idx₀.2.1.2 then 2 else 1) else 0 := by
      intro idx
      rw [MvPolynomial.coeff_C_mul]
      have hexp : basisPoly idx =
          MvPolynomial.monomial (Finsupp.single 0 idx.1.1.1.val + Finsupp.single 1 idx.1.1.2.val +
            Finsupp.single 2 idx.2.1.1.val + Finsupp.single 3 idx.2.1.2.val) (1 : ℝ) +
          MvPolynomial.monomial (Finsupp.single 0 idx.1.1.1.val + Finsupp.single 1 idx.1.1.2.val +
            Finsupp.single 2 idx.2.1.2.val + Finsupp.single 3 idx.2.1.1.val) (1 : ℝ) +
          MvPolynomial.monomial (Finsupp.single 0 idx.1.1.2.val + Finsupp.single 1 idx.1.1.1.val +
            Finsupp.single 2 idx.2.1.1.val + Finsupp.single 3 idx.2.1.2.val) (1 : ℝ) +
          MvPolynomial.monomial (Finsupp.single 0 idx.1.1.2.val + Finsupp.single 1 idx.1.1.1.val +
            Finsupp.single 2 idx.2.1.2.val + Finsupp.single 3 idx.2.1.1.val) (1 : ℝ) := by
        simp only [basisPoly, MvPolynomial.X_pow_eq_monomial, mul_add, add_mul,
          MvPolynomial.monomial_mul, one_mul, add_assoc]
        abel
      rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hcheck : ∀ (a b p q : Fin (s - 1)),
          (Finsupp.single (0 : Fin 4) a.val + Finsupp.single 1 b.val +
           Finsupp.single 2 p.val + Finsupp.single 3 q.val = d₀) ↔
          (a = idx₀.1.1.1 ∧ b = idx₀.1.1.2 ∧ p = idx₀.2.1.1 ∧ q = idx₀.2.1.2) := by
        intro a b p q
        constructor
        · intro h
          have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
          have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
          have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
          have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h
          simp [d₀] at h0 h1 h2 h3
          exact ⟨Fin.ext h0, Fin.ext h1, Fin.ext h2, Fin.ext h3⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
      simp only [hcheck]
      by_cases hidx : idx = idx₀
      · subst hidx
        rw [if_pos rfl]
        by_cases ha : idx.1.1.1 = idx.1.1.2 <;> by_cases hb : idx.2.1.1 = idx.2.1.2
        · simp only [ha, hb, and_self, ↓reduceIte]; ring
        · have hb' : idx.2.1.2 ≠ idx.2.1.1 := Ne.symm hb
          simp only [ha, hb, hb', and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add]; ring
        · have ha' : idx.1.1.2 ≠ idx.1.1.1 := Ne.symm ha
          simp only [ha, ha', hb, and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add]; ring
        · have ha' : idx.1.1.2 ≠ idx.1.1.1 := Ne.symm ha
          have hb' : idx.2.1.2 ≠ idx.2.1.1 := Ne.symm hb
          simp only [ha, ha', hb, hb', and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add, mul_one]
      · rw [if_neg hidx]
        have hle1 : idx.1.1.1 ≤ idx.1.1.2 := idx.1.2
        have hle2 : idx.2.1.1 ≤ idx.2.1.2 := idx.2.2
        have hle01 : idx₀.1.1.1 ≤ idx₀.1.1.2 := idx₀.1.2
        have hle02 : idx₀.2.1.1 ≤ idx₀.2.1.2 := idx₀.2.2
        have hn1 : ¬ (idx.1.1.1 = idx₀.1.1.1 ∧ idx.1.1.2 = idx₀.1.1.2 ∧
            idx.2.1.1 = idx₀.2.1.1 ∧ idx.2.1.2 = idx₀.2.1.2) := by
          rintro ⟨e1, e2, e3, e4⟩
          exact hidx (Prod.ext (Subtype.ext (Prod.ext e1 e2)) (Subtype.ext (Prod.ext e3 e4)))
        have hn2 : ¬ (idx.1.1.1 = idx₀.1.1.1 ∧ idx.1.1.2 = idx₀.1.1.2 ∧
            idx.2.1.2 = idx₀.2.1.1 ∧ idx.2.1.1 = idx₀.2.1.2) := by
          rintro ⟨e1, e2, e3, e4⟩
          have eq34 : idx.2.1.1 = idx.2.1.2 := le_antisymm hle2 (by rw [e3, e4]; exact hle02)
          exact hn1 ⟨e1, e2, eq34.trans e3, eq34.symm.trans e4⟩
        have hn3 : ¬ (idx.1.1.2 = idx₀.1.1.1 ∧ idx.1.1.1 = idx₀.1.1.2 ∧
            idx.2.1.1 = idx₀.2.1.1 ∧ idx.2.1.2 = idx₀.2.1.2) := by
          rintro ⟨e1, e2, e3, e4⟩
          have eq12 : idx.1.1.1 = idx.1.1.2 := le_antisymm hle1 (by rw [e1, e2]; exact hle01)
          exact hn1 ⟨eq12.trans e1, eq12.symm.trans e2, e3, e4⟩
        have hn4 : ¬ (idx.1.1.2 = idx₀.1.1.1 ∧ idx.1.1.1 = idx₀.1.1.2 ∧
            idx.2.1.2 = idx₀.2.1.1 ∧ idx.2.1.1 = idx₀.2.1.2) := by
          rintro ⟨e1, e2, e3, e4⟩
          have eq12 : idx.1.1.1 = idx.1.1.2 := le_antisymm hle1 (by rw [e1, e2]; exact hle01)
          have eq34 : idx.2.1.1 = idx.2.1.2 := le_antisymm hle2 (by rw [e3, e4]; exact hle02)
          exact hn1 ⟨eq12.trans e1, eq12.symm.trans e2, eq34.trans e3, eq34.symm.trans e4⟩
        simp [hn1, hn2, hn3, hn4]
    simp_rw [hterm] at hcoeff
    rw [Finset.sum_ite_eq' univ idx₀, if_pos (mem_univ idx₀)] at hcoeff
    have hmul_ne : ((if idx₀.1.1.1 = idx₀.1.1.2 then (2 : ℝ) else 1) *
        (if idx₀.2.1.1 = idx₀.2.1.2 then (2 : ℝ) else 1)) ≠ 0 := by
      split_ifs <;> norm_num
    have hcoeff' : c idx₀ * ((if idx₀.1.1.1 = idx₀.1.1.2 then (2 : ℝ) else 1) *
        (if idx₀.2.1.1 = idx₀.2.1.2 then (2 : ℝ) else 1)) = 0 := by linarith
    exact (mul_eq_zero.mp hcoeff').resolve_right hmul_ne
  have hex_P : ∃ P : MvPolynomial (Fin 4) ℝ, S_pred P ∧ P ≠ 0 ∧
      ∀ p ∈ Xpos, MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] P = 0 := by
    let evMap : (Idx → ℝ) →ₗ[ℝ] (Xpos → ℝ) :=
      { toFun := fun c p => MvPolynomial.eval ![t p.1.1.1.1, t p.1.1.1.2, t p.1.2.1.1, t p.1.2.1.2]
          (∑ idx : Idx, MvPolynomial.C (c idx) * basisPoly idx)
        map_add' := fun c1 c2 => by
          funext p; simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          funext p
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
            ← Finset.mul_sum, MvPolynomial.eval_C] }
    have hfin_lt : Module.finrank ℝ (Xpos → ℝ) < Module.finrank ℝ (Idx → ℝ) := by
      rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        Fintype.card_coe, hcard_Idx]
      exact hlt_card
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker evMap) := by
      have hrg := LinearMap.finrank_range_add_finrank_ker evMap
      have hrg_le : Module.finrank ℝ (LinearMap.range evMap) ≤ Module.finrank ℝ (Xpos → ℝ) :=
        Submodule.finrank_le _
      omega
    have hker_ne_bot : LinearMap.ker evMap ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    let P := ∑ idx : Idx, MvPolynomial.C (c idx) * basisPoly idx
    refine ⟨P, ?_, fun h0 => hc_ne (hbasis_indep c h0), fun p hp => congrFun hc_ker ⟨p, hp⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro m
      dsimp only [P]
      refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun idx _ => ?_)
      refine (degreeOf_mul_le' m _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      exact (hbasis_S idx).1 m
    · dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [map_mul, MvPolynomial.rename_C, (hbasis_S idx).2.1]
    · dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [map_mul, MvPolynomial.rename_C, (hbasis_S idx).2.2]
  exact hex_P

/- ### Main Balko Algebraic Theorem -/

theorem balko_lower_bound {s : ℕ} (hs : 2 ≤ s)
    (I : Fin (2 * s + 1) → Fin (2 * s + 1) → Fin (2 * s + 1) → Fin (2 * s + 1) → ℝ)
    (T : Fin (2 * s + 1) → Fin (2 * s + 1) → Fin (2 * s + 1) → ℝ)
    (hI_swap_pair : ∀ i j k l, I k l i j = - I i j k l)
    (hI_rev_left : ∀ i j k l, I j i k l = - I i j k l)
    (hI_adj_zero : ∀ i j k l, (i = k ∨ i = l ∨ j = k ∨ j = l) → I i j k l = 0)
    (hT_order : ∀ v : Fin (2 * s + 1), ∃ α : Fin (2 * s + 1) → ℝ,
      Set.InjOn α (univ.erase v : Set _) ∧
      ∀ u w, u ≠ v → w ≠ v →
        T v u w = if α u < α w then 1 else if α w < α u then -1 else 0)
    (A : Fin (2 * s + 1) → Fin (2 * s + 1) → Fin (2 * s + 1) → ℝ)
    (hJ_coboundary : ∀ i j k l,
      let J := I i j k l + (1 / 2 : ℝ) * (
        (if i = k then T i j l else 0) -
        (if i = l then T i j k else 0) -
        (if j = k then T j i l else 0) +
        (if j = l then T j i k else 0))
      J = (A i j k - A i j l) + (A k l j - A k l i)) :
    (s.choose 2) ^ 2 ≤
      ({ p : ({e : Fin (2 * s + 1) × Fin (2 * s + 1) // e.1 < e.2} ×
              {e : Fin (2 * s + 1) × Fin (2 * s + 1) // e.1 < e.2}) |
         (p.1.1.1 < p.2.1.1 ∨ (p.1.1.1 = p.2.1.1 ∧ p.1.1.2 < p.2.1.2)) ∧
         I p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 ≠ 0 }).ncard := by
  classical
  let n := 2 * s + 1
  let E := {e : Fin n × Fin n // e.1 < e.2}
  let edgeLt : E → E → Prop := fun e f => e.1.1 < f.1.1 ∨ (e.1.1 = f.1.1 ∧ e.1.2 < f.1.2)
  have hedgeLt_asymm : ∀ e f : E, edgeLt e f → ¬ edgeLt f e := by
    rintro e f (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
    · exact lt_asymm h h'
    · rw [h1'] at h; exact lt_irrefl _ h
    · rw [h1] at h'; exact lt_irrefl _ h'
    · exact lt_asymm h2 h2'
  have hedgeLt_total : ∀ e f : E, e ≠ f → edgeLt e f ∨ edgeLt f e := by
    intro e f hne
    rcases lt_trichotomy e.1.1 f.1.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy e.1.2 f.1.2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact absurd (Subtype.ext (Prod.ext h h2)) hne
      · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
    · exact Or.inr (Or.inl h)
  let t : Fin n → ℝ := fun i => (i.val : ℝ)
  have ht : Function.Injective t := fun a b h => Fin.ext (Nat.cast_injective h)
  let w : Fin n → ℝ := lagrangeWeight t
  have hw_ne : ∀ i : Fin n, w i ≠ 0 := lagrangeWeight_ne_zero ht
  have hI_rev_right : ∀ i j k l, I i j l k = - I i j k l := fun i j k l => by
    calc I i j l k = - I l k i j := by rw [hI_swap_pair]
      _ = - (- I k l i j) := by rw [hI_rev_left]
      _ = - I i j k l := by rw [hI_swap_pair]; ring
  let J : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
    I i j k l + (1 / 2 : ℝ) * (
      (if i = k then T i j l else 0) -
      (if i = l then T i j k else 0) -
      (if j = k then T j i l else 0) +
      (if j = l then T j i k else 0))
  let Delta : MvPolynomial (Fin 4) ℝ :=
    (MvPolynomial.X 0 - MvPolynomial.X 1) * (MvPolynomial.X 2 - MvPolynomial.X 3) * factorC
  have hDelta_eval : ∀ u v x y : ℝ,
      MvPolynomial.eval ![u, v, x, y] Delta =
        (u - v) * (x - y) * ((u - x) * (u - y) * (v - x) * (v - y)) := by
    intro u v x y; simp [Delta, factorC_eval]
  have hDelta_deg : ∀ m : Fin 4, Delta.degreeOf m ≤ 3 := by
    intro m
    have hX : ∀ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℝ).degreeOf m ≤ if m = k then 1 else 0 :=
      fun k => (MvPolynomial.degreeOf_X m k).le
    have hsub : ∀ a b : Fin 4, (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin 4) ℝ).degreeOf m ≤
        max (if m = a then 1 else 0) (if m = b then 1 else 0) := fun a b =>
      (degreeOf_sub_le' m _ _).trans (max_le_max (hX a) (hX b))
    have h1 := degreeOf_mul_le' m ((MvPolynomial.X 0 - MvPolynomial.X 1) * (MvPolynomial.X 2 - MvPolynomial.X 3)) factorC
    dsimp only [Delta, factorC] at h1 ⊢
    have h2 := degreeOf_mul_le' m (MvPolynomial.X 0 - MvPolynomial.X 1) (MvPolynomial.X 2 - MvPolynomial.X 3)
    have h3 := degreeOf_mul_le' m
      ((MvPolynomial.X 0 - MvPolynomial.X 2) * (MvPolynomial.X 0 - MvPolynomial.X 3) *
       (MvPolynomial.X 1 - MvPolynomial.X 2)) (MvPolynomial.X 1 - MvPolynomial.X 3)
    have h4 := degreeOf_mul_le' m
      ((MvPolynomial.X 0 - MvPolynomial.X 2) * (MvPolynomial.X 0 - MvPolynomial.X 3))
      (MvPolynomial.X 1 - MvPolynomial.X 2)
    have h5 := degreeOf_mul_le' m (MvPolynomial.X 0 - MvPolynomial.X 2) (MvPolynomial.X 0 - MvPolynomial.X 3)
    have s01 := hsub 0 1; have s23 := hsub 2 3; have s02 := hsub 0 2
    have s03 := hsub 0 3; have s12 := hsub 1 2; have s13 := hsub 1 3
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl <;>
      simp at s01 s23 s02 s03 s12 s13 <;> omega
  let aCoeff : E × E → ℝ := fun p =>
    w p.1.1.1 * w p.1.1.2 * w p.2.1.1 * w p.2.1.2 *
      I p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 *
      MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] Delta
  have ha_skew : ∀ e f : E, aCoeff (f, e) = - aCoeff (e, f) := by
    intro e f
    dsimp only [aCoeff]
    rw [hI_swap_pair, hDelta_eval, hDelta_eval]
    ring
  have ha_ne_zero : ∀ e f : E, I e.1.1 e.1.2 f.1.1 f.1.2 ≠ 0 → aCoeff (e, f) ≠ 0 := by
    intro e f hI
    have hdisj : e.1.1 ≠ f.1.1 ∧ e.1.1 ≠ f.1.2 ∧ e.1.2 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 :=
      ⟨fun h => hI (hI_adj_zero _ _ _ _ (Or.inl h)),
       fun h => hI (hI_adj_zero _ _ _ _ (Or.inr (Or.inl h))),
       fun h => hI (hI_adj_zero _ _ _ _ (Or.inr (Or.inr (Or.inl h)))),
       fun h => hI (hI_adj_zero _ _ _ _ (Or.inr (Or.inr (Or.inr h))))⟩
    have hene : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    have hfne : f.1.1 ≠ f.1.2 := ne_of_lt f.2
    dsimp only [aCoeff]
    rw [hDelta_eval]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw_ne _) (hw_ne _)) (hw_ne _)) (hw_ne _)) hI)
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h => hene (ht h))) (sub_ne_zero.mpr (fun h => hfne (ht h))))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h => hdisj.1 (ht h)))
          (sub_ne_zero.mpr (fun h => hdisj.2.1 (ht h))))
          (sub_ne_zero.mpr (fun h => hdisj.2.2.1 (ht h))))
          (sub_ne_zero.mpr (fun h => hdisj.2.2.2 (ht h)))))
  let Xpos : Finset (E × E) := univ.filter fun p => 0 < aCoeff p
  let Ufin : Finset (E × E) := univ.filter fun p => edgeLt p.1 p.2 ∧ I p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 ≠ 0
  have hXpos_card : Xpos.card = Ufin.card := by
    refine Finset.card_bij (fun p _ => if edgeLt p.1 p.2 then p else (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Xpos, Ufin, mem_filter, mem_univ, true_and] at hp ⊢
      have hI : I p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 ≠ 0 := by
        intro h0; simp [aCoeff, h0] at hp
      have hne : p.1 ≠ p.2 := by
        intro heq; rw [heq] at hI; exact hI (hI_adj_zero _ _ _ _ (Or.inl rfl))
      by_cases hlt : edgeLt p.1 p.2
      · rw [if_pos hlt]; exact ⟨hlt, hI⟩
      · rw [if_neg hlt]
        have hgt : edgeLt p.2 p.1 := (hedgeLt_total p.1 p.2 hne).resolve_left hlt
        exact ⟨hgt, by rw [hI_swap_pair]; exact neg_ne_zero.mpr hI⟩
    · intro p hp q hq heq
      simp only [Xpos, mem_filter, mem_univ, true_and] at hp hq
      by_cases h1 : edgeLt p.1 p.2 <;> by_cases h2 : edgeLt q.1 q.2
      · rwa [if_pos h1, if_pos h2] at heq
      · rw [if_pos h1, if_neg h2] at heq
        have hswap : q = (p.2, p.1) := Prod.ext (congrArg Prod.snd heq).symm (congrArg Prod.fst heq).symm
        rw [hswap, ha_skew] at hq; linarith
      · rw [if_neg h1, if_pos h2] at heq
        have hswap : q = (p.2, p.1) := Prod.ext (congrArg Prod.fst heq).symm (congrArg Prod.snd heq).symm
        rw [hswap, ha_skew] at hq; linarith
      · rw [if_neg h1, if_neg h2] at heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro u hu
      simp only [Ufin, Xpos, mem_filter, mem_univ, true_and] at hu ⊢
      have hne0 := ha_ne_zero u.1 u.2 hu.2
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · refine ⟨(u.2, u.1), ?_, ?_⟩
        · rw [ha_skew]; linarith
        · rw [if_neg (hedgeLt_asymm u.1 u.2 hu.1)]
      · refine ⟨u, hgt, by rw [if_pos hu.1]⟩
  have hncard_eq : ({ p : E × E | edgeLt p.1 p.2 ∧ I p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 ≠ 0 }).ncard = Ufin.card := by
    have hset : ({ p : E × E | edgeLt p.1 p.2 ∧ I p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 ≠ 0 } : Set (E × E)) = (Ufin : Set (E × E)) := by
      ext p; simp [Ufin]
    rw [hset, Set.ncard_coe_finset]
  rw [hncard_eq, ← hXpos_card]
  by_contra hlt_card
  push Not at hlt_card
  let S_pred : MvPolynomial (Fin 4) ℝ → Prop := fun P =>
    (∀ m : Fin 4, P.degreeOf m ≤ s - 2) ∧
    MvPolynomial.rename swap01 P = P ∧ MvPolynomial.rename swap23 P = P
  have hex_P : ∃ P : MvPolynomial (Fin 4) ℝ, S_pred P ∧ P ≠ 0 ∧
      ∀ p ∈ Xpos, MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] P = 0 :=
    balko_exists_vanishing_poly hs Xpos hlt_card
  have hex_deg : ∃ d : ℕ, ∃ P : MvPolynomial (Fin 4) ℝ, S_pred P ∧ P ≠ 0 ∧
      (∀ p ∈ Xpos, MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] P = 0) ∧
      P.degreeOf 0 = d := by
    obtain ⟨P, hS, hne, hz⟩ := hex_P
    exact ⟨P.degreeOf 0, P, hS, hne, hz, rfl⟩
  let dmin := Nat.find hex_deg
  obtain ⟨P, hPS, hPne, hPXpos, hPdeg0⟩ := Nat.find_spec hex_deg
  have hmin : ∀ Q : MvPolynomial (Fin 4) ℝ, S_pred Q → Q ≠ 0 →
      (∀ p ∈ Xpos, MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] Q = 0) →
      dmin ≤ Q.degreeOf 0 := fun Q hQS hQne hQZ =>
    Nat.find_min' hex_deg ⟨Q, hQS, hQne, hQZ, rfl⟩
  have hP_sym01 : ∀ u v x y : ℝ, MvPolynomial.eval ![v, u, x, y] P = MvPolynomial.eval ![u, v, x, y] P := by
    intro u v x y
    conv_rhs => rw [← hPS.2.1]
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun f => MvPolynomial.eval f P) (by ext i; fin_cases i <;> simp [swap01, Equiv.swap_apply_def])
  have hP_sym23 : ∀ u v x y : ℝ, MvPolynomial.eval ![u, v, y, x] P = MvPolynomial.eval ![u, v, x, y] P := by
    intro u v x y
    conv_rhs => rw [← hPS.2.2]
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun f => MvPolynomial.eval f P) (by ext i; fin_cases i <;> simp [swap23, Equiv.swap_apply_def])
  have hP_allX : ∀ i j k l : Fin n, I i j k l ≠ 0 → MvPolynomial.eval ![t i, t j, t k, t l] P = 0 := by
    let H : MvPolynomial (Fin 4) ℝ := P ^ 2 * Delta
    have hHdeg : ∀ m : Fin 4, H.degreeOf m + 1 < n := by
      intro m
      have h1 := degreeOf_mul_le' m (P ^ 2) Delta
      have h2 := MvPolynomial.degreeOf_pow_le m P 2
      have h3 := hPS.1 m
      have h4 := hDelta_deg m
      dsimp only [H, n]
      omega
    have hsum0 := four_tuple_sum_zero ht A J hJ_coboundary H hHdeg
    have hsumE : ∑ p : E × E, aCoeff p *
        (MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] P) ^ 2 = 0 := by
      have h4 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          w i * w j * w k * w l * J i j k l * MvPolynomial.eval ![t i, t j, t k, t l] H =
          4 * ∑ p : E × E, aCoeff p *
            (MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] P) ^ 2 := by
        have hterm_eq : ∀ i j k l : Fin n,
            w i * w j * w k * w l * J i j k l * MvPolynomial.eval ![t i, t j, t k, t l] H =
            w i * w j * w k * w l * I i j k l *
              MvPolynomial.eval ![t i, t j, t k, t l] Delta *
              (MvPolynomial.eval ![t i, t j, t k, t l] P) ^ 2 := by
          intro i j k l
          by_cases hdisj : i = k ∨ i = l ∨ j = k ∨ j = l
          · have hD0 : MvPolynomial.eval ![t i, t j, t k, t l] Delta = 0 := by
              rw [hDelta_eval]
              rcases hdisj with rfl | rfl | rfl | rfl <;> ring
            simp [H, hD0]
          · push Not at hdisj
            have hJI : J i j k l = I i j k l := by
              simp [J, hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2]
            simp only [H, map_mul, map_pow, hJI]
            ring
        simp_rw [hterm_eq]
        have hpair : ∀ (g : Fin n → Fin n → ℝ), (∀ i, g i i = 0) → (∀ i j, g j i = g i j) →
            ∑ i : Fin n, ∑ j : Fin n, g i j = 2 * ∑ e : E, g e.1.1 e.1.2 := by
          intro g hg0 hgsym
          rw [← Finset.sum_product']
          let Slt : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2
          let Sgt : Finset (Fin n × Fin n) := univ.filter fun p => p.2 < p.1
          rw [Finset.univ_product_univ]
          have hsum_split : ∑ p : Fin n × Fin n, g p.1 p.2 =
              (∑ p ∈ Slt, g p.1 p.2) + (∑ p ∈ Sgt, g p.1 p.2) := by
            have hsub : Slt ∪ Sgt ⊆ univ := Finset.subset_univ _
            have hdis : Disjoint Slt Sgt := by
              rw [Finset.disjoint_left]; intro p h1 h2
              simp only [Slt, Sgt, mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
            rw [← Finset.sum_union hdis]
            symm
            apply Finset.sum_subset hsub
            intro p _ hp
            simp only [Slt, Sgt, mem_union, mem_filter, mem_univ, true_and, not_or] at hp
            have heq : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
            rw [heq]; exact hg0 p.2
          have hSgt_eq : ∑ p ∈ Sgt, g p.1 p.2 = ∑ p ∈ Slt, g p.1 p.2 := by
            refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
            · intro p hp; simp only [Sgt, Slt, mem_filter, mem_univ, true_and] at hp ⊢; exact hp
            · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            · intro q hq; exact ⟨(q.2, q.1), by simp only [Sgt, Slt, mem_filter, mem_univ, true_and] at hq ⊢; exact hq, rfl⟩
            · intro p _; exact hgsym p.2 p.1
          have hSlt_eq : ∑ p ∈ Slt, g p.1 p.2 = ∑ e : E, g e.1.1 e.1.2 := by
            refine Finset.sum_bij (fun p hp => ⟨p, (mem_filter.mp hp).2⟩)
              (fun _ _ => mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun e _ => ⟨e.1, mem_filter.mpr ⟨mem_univ _, e.2⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [hsum_split, hSgt_eq, hSlt_eq]; ring
        have hinner : ∀ i j : Fin n,
            ∑ k : Fin n, ∑ l : Fin n,
              w i * w j * w k * w l * I i j k l * MvPolynomial.eval ![t i, t j, t k, t l] Delta *
                (MvPolynomial.eval ![t i, t j, t k, t l] P) ^ 2 =
            2 * ∑ f : E, w i * w j * w f.1.1 * w f.1.2 * I i j f.1.1 f.1.2 *
              MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] Delta *
                (MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] P) ^ 2 := by
          intro i j
          apply hpair
          · intro k; simp [hDelta_eval]
          · intro k l
            rw [hI_rev_right, hP_sym23, hDelta_eval, hDelta_eval]; ring
        simp_rw [hinner, ← Finset.mul_sum]
        have houter : ∑ f : E, ∑ i : Fin n, ∑ j : Fin n,
            w i * w j * w f.1.1 * w f.1.2 * I i j f.1.1 f.1.2 *
              MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] Delta *
                (MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] P) ^ 2 =
            2 * ∑ f : E, ∑ e : E, aCoeff (e, f) *
              (MvPolynomial.eval ![t e.1.1, t e.1.2, t f.1.1, t f.1.2] P) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          apply hpair
          · intro i; simp [hDelta_eval]
          · intro i j
            rw [hI_rev_left, hP_sym01, hDelta_eval, hDelta_eval]; ring
        calc 2 * ∑ i : Fin n, ∑ j : Fin n, ∑ f : E,
              w i * w j * w f.1.1 * w f.1.2 * I i j f.1.1 f.1.2 *
                MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] Delta *
                  (MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] P) ^ 2
          _ = 2 * ∑ f : E, ∑ i : Fin n, ∑ j : Fin n,
                w i * w j * w f.1.1 * w f.1.2 * I i j f.1.1 f.1.2 *
                  MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] Delta *
                    (MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] P) ^ 2 := by
                congr 1
                trans ∑ i : Fin n, ∑ f : E, ∑ j : Fin n,
                  w i * w j * w f.1.1 * w f.1.2 * I i j f.1.1 f.1.2 *
                    MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] Delta *
                      (MvPolynomial.eval ![t i, t j, t f.1.1, t f.1.2] P) ^ 2
                · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                · exact Finset.sum_comm
          _ = 2 * (2 * ∑ f : E, ∑ e : E, aCoeff (e, f) *
                (MvPolynomial.eval ![t e.1.1, t e.1.2, t f.1.1, t f.1.2] P) ^ 2) := by rw [houter]
          _ = 4 * ∑ p : E × E, aCoeff p *
                (MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] P) ^ 2 := by
                rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]; ring
      linarith
    have hnonpos : ∀ p ∈ (univ : Finset (E × E)),
        aCoeff p * (MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] P) ^ 2 ≤ 0 := by
      intro p _
      by_cases hp : 0 < aCoeff p
      · have hpX : p ∈ Xpos := mem_filter.mpr ⟨mem_univ _, hp⟩
        rw [hPXpos p hpX]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (sq_nonneg _)
    have hall0 : ∀ p ∈ (univ : Finset (E × E)),
        aCoeff p * (MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] P) ^ 2 = 0 := by
      intro p hp
      by_contra hne
      have hlt : aCoeff p * (MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] P) ^ 2 < 0 :=
        lt_of_le_of_ne (hnonpos p hp) hne
      have hlt_sum : ∑ q : E × E, aCoeff q *
          (MvPolynomial.eval ![t q.1.1.1, t q.1.1.2, t q.2.1.1, t q.2.1.2] P) ^ 2 < 0 := by
        calc ∑ q : E × E, aCoeff q *
              (MvPolynomial.eval ![t q.1.1.1, t q.1.1.2, t q.2.1.1, t q.2.1.2] P) ^ 2
            < ∑ _q : E × E, (0 : ℝ) := Finset.sum_lt_sum hnonpos ⟨p, hp, hlt⟩
          _ = 0 := by simp
      linarith
    intro i j k l hI
    have hij' : i ≠ j := by intro h; subst h; have := hI_rev_left i i k l; exact hI (by linarith)
    have hkl' : k ≠ l := by intro h; subst h; have := hI_rev_right i j k k; exact hI (by linarith)
    let e : E := if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij'.symm⟩
    let f : E := if h : k < l then ⟨(k, l), h⟩ else ⟨(l, k), lt_of_le_of_ne (not_lt.mp h) hkl'.symm⟩
    have hIe : I e.1.1 e.1.2 f.1.1 f.1.2 ≠ 0 := by
      dsimp only [e, f]
      split_ifs
      · exact hI
      · rw [hI_rev_right]; exact neg_ne_zero.mpr hI
      · rw [hI_rev_left]; exact neg_ne_zero.mpr hI
      · rw [hI_rev_left, hI_rev_right, neg_neg]; exact hI
    have hPe : MvPolynomial.eval ![t e.1.1, t e.1.2, t f.1.1, t f.1.2] P = 0 := by
      have h0 := hall0 (e, f) (mem_univ _)
      have hsq := (mul_eq_zero.mp h0).resolve_left (ha_ne_zero e f hIe)
      exact sq_eq_zero_iff.mp hsq
    dsimp only [e, f] at hPe
    split_ifs at hPe
    · exact hPe
    · rwa [hP_sym23] at hPe
    · rwa [hP_sym01] at hPe
    · rwa [hP_sym01, hP_sym23] at hPe
  -- Step 2: For every vertex r : Fin n, P(t r, v, t r, y) ≡ 0
  have hP_vertex : ∀ r : Fin n, ∀ v y : ℝ, MvPolynomial.eval ![t r, v, t r, y] P = 0 :=
    balko_vertex_zero hs I T hI_adj_zero hT_order A hJ_coboundary P hPS.1 hP_allX
  -- Step 3: P(u, v, u, y) ≡ 0
  have hP_diag : ∀ u v y : ℝ, MvPolynomial.eval ![u, v, u, y] P = 0 :=
    balko_diag_zero P hPS.1 hP_vertex
  -- Step 4: Divide P by factorC to get R ∈ S with R ≠ 0, R = 0 on Xpos, and R.degreeOf 0 < P.degreeOf 0
  obtain ⟨R, hPR⟩ := factorC_dvd_of_diag_zero P hPS.2.1 hPS.2.2 hP_diag
  have hRne : R ≠ 0 := fun h0 => hPne (by rw [hPR, h0, mul_zero])
  have hRS : S_pred R := by
    refine ⟨?_, ?_, ?_⟩
    · intro m
      have hdeg := factorC_degreeOf_mul m hRne
      rw [← hPR] at hdeg
      have hPm := hPS.1 m
      omega
    · have h1 := congrArg (MvPolynomial.rename swap01) hPR
      rw [hPS.2.1, map_mul, factorC_symm01, hPR] at h1
      exact mul_left_cancel₀ factorC_ne_zero h1.symm
    · have h1 := congrArg (MvPolynomial.rename swap23) hPR
      rw [hPS.2.2, map_mul, factorC_symm23, hPR] at h1
      exact mul_left_cancel₀ factorC_ne_zero h1.symm
  have hRXpos : ∀ p ∈ Xpos, MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] R = 0 := by
    intro p hp
    have hP0 := hPXpos p hp
    rw [hPR, map_mul] at hP0
    have hI : I p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 ≠ 0 := by
      simp only [Xpos, mem_filter, mem_univ, true_and] at hp
      intro h0; simp [aCoeff, h0] at hp
    have hdisj : p.1.1.1 ≠ p.2.1.1 ∧ p.1.1.1 ≠ p.2.1.2 ∧ p.1.1.2 ≠ p.2.1.1 ∧ p.1.1.2 ≠ p.2.1.2 :=
      ⟨fun h => hI (hI_adj_zero _ _ _ _ (Or.inl h)),
       fun h => hI (hI_adj_zero _ _ _ _ (Or.inr (Or.inl h))),
       fun h => hI (hI_adj_zero _ _ _ _ (Or.inr (Or.inr (Or.inl h)))),
       fun h => hI (hI_adj_zero _ _ _ _ (Or.inr (Or.inr (Or.inr h))))⟩
    have hCne : MvPolynomial.eval ![t p.1.1.1, t p.1.1.2, t p.2.1.1, t p.2.1.2] factorC ≠ 0 := by
      rw [factorC_eval]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (sub_ne_zero.mpr (fun h => hdisj.1 (ht h)))
        (sub_ne_zero.mpr (fun h => hdisj.2.1 (ht h))))
        (sub_ne_zero.mpr (fun h => hdisj.2.2.1 (ht h))))
        (sub_ne_zero.mpr (fun h => hdisj.2.2.2 (ht h)))
    exact (mul_eq_zero.mp hP0).resolve_left hCne
  have hRdeg0 := factorC_degreeOf_mul 0 hRne
  rw [← hPR, hPdeg0] at hRdeg0
  have hge := hmin R hRS hRne hRXpos
  omega

end Algebra

section BridgeToAlgebra

open Set Filter Topology

private lemma exp_mul_I_mem_slitPlane {r θ : ℝ} (hr : 0 < r) (h1 : -Real.pi < θ) (h2 : θ < Real.pi) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rw [Complex.exp_mul_I]
  by_cases hsin : Real.sin θ = 0
  · left
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hk0 : k = 0 := by
      have hpi := Real.pi_pos
      have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hk2 : (k : ℝ) < 1 := by nlinarith
      have hi1 : (-1 : ℤ) < k := by exact_mod_cast hk1
      have hi2 : k < 1 := by exact_mod_cast hk2
      omega
    subst hk0
    have hθ0 : θ = 0 := by simp at hk; exact hk.symm
    subst hθ0
    simp [hr]
  · right
    have him : ((r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    rw [him]
    exact mul_ne_zero hr.ne' hsin

private lemma arg_mul_exp_mul_I {r θ : ℝ} (hr : 0 < r) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.arg_real_mul _ hr, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

private lemma slitPlane_cone {w : ℂ} (hw : w ∈ Complex.slitPlane) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (a : ℂ) + (b : ℂ) * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hw ⊢
  rcases hw with hre | him
  · left
    have h : ((a : ℂ) + (b : ℂ) * w).re = a + b * w.re := by simp
    rw [h]
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · linarith
    · nlinarith
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · left
      have h : ((a : ℂ) + (0 : ℂ) * w).re = a := by simp
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re]
      linarith
    · right
      have h : ((a : ℂ) + (b : ℂ) * w).im = b * w.im := by simp
      rw [h]
      exact mul_ne_zero hbpos.ne' him

private lemma corner_angle_diff {r₁ r₂ α₁ α₂ ε : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hε : 0 < ε) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hα₁ : -Real.pi < α₁ ∧ α₁ ≤ Real.pi) (hα₂ : -Real.pi < α₂ ∧ α₂ ≤ Real.pi) (hαne : α₁ ≠ α₂)
    (hρ₁c : ContinuousOn ρ₁ (Icc 0 ε)) (hρ₂c : ContinuousOn ρ₂ (Icc 0 ε))
    (hρ₁0 : ρ₁ 0 = 0) (hρ₂0 : ρ₂ 0 = 0) (hρ₁ε : ρ₁ ε = r₁) (hρ₂ε : ρ₂ ε = r₂)
    (hρ₁nn : ∀ s ∈ Icc 0 ε, 0 ≤ ρ₁ s) (hρ₂nn : ∀ t ∈ Icc 0 ε, 0 ≤ ρ₂ t) :
    angleChange (fun t => (r₁ : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) -
        (ρ₂ t : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)) 0 ε -
    angleChange (fun s => (ρ₁ s : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) -
        (r₂ : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)) 0 ε =
      (α₂ - α₁) / (2 * Real.pi) - (1 / 2 : ℝ) * (if α₁ < α₂ then 1 else -1) := by
  set z₁ : ℂ := (r₁ : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I)
  set z₂ : ℂ := - ((r₂ : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I))
  have hz₁_ne : z₁ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₁.ne') (Complex.exp_ne_zero _)
  set θ : ℝ := if α₁ < α₂ then α₂ - α₁ - Real.pi else α₂ - α₁ + Real.pi
  have hθ_lt : -Real.pi < θ ∧ θ < Real.pi := by
    dsimp [θ]; split_ifs with hlt
    · exact ⟨by linarith, by linarith⟩
    · have hgt : α₂ < α₁ := lt_of_le_of_ne (not_lt.mp hlt) hαne.symm
      exact ⟨by linarith, by linarith⟩
  have hw_eq : z₂ / z₁ = ((r₂ / r₁ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have hexp_neg : Complex.exp ((θ : ℂ) * Complex.I) =
        - Complex.exp (((α₂ - α₁ : ℝ) : ℂ) * Complex.I) := by
      dsimp [θ]; split_ifs
      · push_cast
        rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hexp_neg]
    dsimp only [z₁, z₂]
    have hr1c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hexp1 : Complex.exp ((α₁ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    rw [sub_mul, Complex.exp_sub]
    field_simp [hr1c, hexp1]
  have hw_slit : z₂ / z₁ ∈ Complex.slitPlane := by
    rw [hw_eq]
    exact exp_mul_I_mem_slitPlane (div_pos hr₂ hr₁) hθ_lt.1 hθ_lt.2
  have hw_arg : Complex.arg (z₂ / z₁) = θ := by
    rw [hw_eq]
    exact arg_mul_exp_mul_I (div_pos hr₂ hr₁) hθ_lt.1 hθ_lt.2.le
  let f : ℝ → ℂ := fun t => (r₁ : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) -
      (ρ₂ t : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)
  let g : ℝ → ℂ := fun s => (ρ₁ s : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) -
      (r₂ : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)
  have hf_div : ∀ t, f t / z₁ = (1 : ℂ) + ((ρ₂ t / r₂ : ℝ) : ℂ) * (z₂ / z₁) := by
    intro t
    dsimp only [f, z₁, z₂]
    have hr1c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hr2c : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
    have hexp1 : Complex.exp ((α₁ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp [hr1c, hr2c, hexp1]
    ring
  have hg_div : ∀ s, g s / z₁ = ((ρ₁ s / r₁ : ℝ) : ℂ) + (1 : ℂ) * (z₂ / z₁) := by
    intro s
    dsimp only [g, z₁, z₂]
    have hr1c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hexp1 : Complex.exp ((α₁ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp [hr1c, hexp1]
    ring
  have hf_slit : ∀ t ∈ Icc 0 ε, f t / z₁ ∈ Complex.slitPlane := by
    intro t ht
    rw [hf_div t]
    have := slitPlane_cone hw_slit (a := 1) (b := ρ₂ t / r₂) zero_le_one
      (div_nonneg (hρ₂nn t ht) hr₂.le) (by linarith [div_nonneg (hρ₂nn t ht) hr₂.le])
    simpa using this
  have hg_slit : ∀ s ∈ Icc 0 ε, g s / z₁ ∈ Complex.slitPlane := by
    intro s hs
    rw [hg_div s]
    have := slitPlane_cone hw_slit (a := ρ₁ s / r₁) (b := 1)
      (div_nonneg (hρ₁nn s hs) hr₁.le) zero_le_one (by linarith [div_nonneg (hρ₁nn s hs) hr₁.le])
    simpa using this
  have hf_cont : ContinuousOn f (Icc 0 ε) := by
    dsimp only [f]
    exact continuousOn_const.sub ((Complex.continuous_ofReal.comp_continuousOn hρ₂c).mul continuousOn_const)
  have hg_cont : ContinuousOn g (Icc 0 ε) := by
    dsimp only [g]
    exact ((Complex.continuous_ofReal.comp_continuousOn hρ₁c).mul continuousOn_const).sub continuousOn_const
  have hf_ne : ∀ t ∈ Icc 0 ε, f t ≠ 0 := by
    intro t ht h0
    have h1 := Complex.slitPlane_ne_zero (hf_slit t ht)
    rw [h0, zero_div] at h1; exact h1 rfl
  have hg_ne : ∀ s ∈ Icc 0 ε, g s ≠ 0 := by
    intro s hs h0
    have h1 := Complex.slitPlane_ne_zero (hg_slit s hs)
    rw [h0, zero_div] at h1; exact h1 rfl
  have hac_f : angleChange f 0 ε = (Complex.arg (1 + z₂ / z₁) - Complex.arg 1) / (2 * Real.pi) := by
    have hdiv := angleChange_div hε.le hf_cont hf_ne continuousOn_const (fun _ _ => hz₁_ne)
    rw [angleChange_const hz₁_ne hε.le, sub_zero] at hdiv
    have hfc : ContinuousOn (fun t => f t / z₁) (Icc 0 ε) := hf_cont.div continuousOn_const (fun _ _ => hz₁_ne)
    rw [← hdiv, angleChange_slitPlane hε.le hfc hf_slit]
    rw [hf_div ε, hf_div 0, hρ₂ε, hρ₂0, div_self hr₂.ne', zero_div]
    simp
  have hac_g : angleChange g 0 ε = (Complex.arg (1 + z₂ / z₁) - Complex.arg (z₂ / z₁)) / (2 * Real.pi) := by
    have hdiv := angleChange_div hε.le hg_cont hg_ne continuousOn_const (fun _ _ => hz₁_ne)
    rw [angleChange_const hz₁_ne hε.le, sub_zero] at hdiv
    have hgc : ContinuousOn (fun s => g s / z₁) (Icc 0 ε) := hg_cont.div continuousOn_const (fun _ _ => hz₁_ne)
    rw [← hdiv, angleChange_slitPlane hε.le hgc hg_slit]
    rw [hg_div ε, hg_div 0, hρ₁ε, hρ₁0, div_self hr₁.ne', zero_div]
    simp
  change angleChange f 0 ε - angleChange g 0 ε = _
  rw [hac_f, hac_g, Complex.arg_one, hw_arg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp [θ]; split_ifs <;> field_simp [hpi] <;> ring

lemma hh_lower_bound_of_admissible {s : ℕ} (hs : 2 ≤ s) (D₀ : AdmissibleK (2 * s + 1)) :
    (s.choose 2) ^ 2 ≤ D₀.crossings.ncard := by
  classical
  let n := 2 * s + 1
  obtain ⟨D₁, hss₁, hcard₁⟩ := exists_semisimple_admissible D₀
  obtain ⟨D, ε, α, ρ, _, hss, hcr_sub, hε0, hε_lt, hα_inj, hα_rng, hray⟩ :=
    exists_radially_straight_semisimple D₁ hss₁
  have hε1 : ε ≤ 1 := by linarith
  -- Parameterized paths γ i j : ℝ → ℂ
  let γ : Fin n → Fin n → ℝ → ℂ := fun i j t =>
    if h : i ≠ j then toC (orientedPath D i j h (Set.projIcc 0 1 zero_le_one t)) else toC (D.pos i)
  have hγ_cont : ∀ i j, Continuous (γ i j) := by
    intro i j; dsimp only [γ]; split_ifs with h
    · exact continuous_toC.comp ((orientedPath D i j h).continuous.comp continuous_projIcc)
    · exact continuous_const
  have hγ_zero : ∀ i j, γ i j 0 = toC (D.pos i) := by
    intro i j; dsimp only [γ]; split_ifs with h
    · have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
      rw [h0, Path.source]
    · rfl
  have hγ_one : ∀ i j, γ i j 1 = toC (D.pos j) := by
    intro i j; dsimp only [γ]; split_ifs with h
    · have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
      rw [h1, Path.target]
    · push Not at h; rw [h]
  have hγ_rev : ∀ i j t, t ∈ Icc (0 : ℝ) 1 → γ j i t = γ i j (1 - t) := by
    intro i j t ht
    by_cases hij : i = j
    · subst hij; dsimp only [γ]; simp
    · dsimp only [γ]
      rw [dif_pos (Ne.symm hij), dif_pos hij]
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
      have h2 : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - t) = unitInterval.symm ⟨t, ht⟩ :=
        Subtype.ext (by
          rw [Set.projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [ht.1]⟩]; rfl)
      rw [h1, h2, ← orientedPath_symm D hij]; rfl
  have hγ_ne_vert : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → ∀ t ∈ Icc (0 : ℝ) 1,
      γ i j t - toC (D.pos k) ≠ 0 := by
    intro i j k hij hki hkj t ht h0
    have heq : γ i j t = toC (D.pos k) := sub_eq_zero.mp h0
    dsimp only [γ] at heq; rw [dif_pos hij] at heq
    have hpt : orientedPath D i j hij ⟨t, ht⟩ = D.pos k := by
      have hpr := Set.projIcc_of_mem zero_le_one ht
      rw [hpr] at heq; exact toC_injective heq
    by_cases ht0 : t = 0
    · subst ht0
      have hsrc : orientedPath D i j hij ⟨0, ht⟩ = D.pos i := Path.source _
      exact hki (D.pos_inj (hpt.symm.trans hsrc))
    · by_cases ht1 : t = 1
      · subst ht1
        have htgt : orientedPath D i j hij ⟨1, ht⟩ = D.pos j := Path.target _
        exact hkj (D.pos_inj (hpt.symm.trans htgt))
      · have hioo : (⟨t, ht⟩ : unitInterval) ∈ Ioo (0 : unitInterval) 1 :=
          ⟨show (0 : ℝ) < t from lt_of_le_of_ne ht.1 (Ne.symm ht0),
           show t < 1 from lt_of_le_of_ne ht.2 ht1⟩
        have hmem : D.pos k ∈ orientedPath D i j hij '' Ioo (0 : unitInterval) 1 :=
          ⟨⟨t, ht⟩, hioo, hpt⟩
        rw [orientedPath_interior D hij] at hmem
        split_ifs at hmem with hlt
        · exact D.avoids ⟨(i, j), hlt⟩ (D.pos k) hmem k rfl
        · exact D.avoids ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) hij.symm⟩ (D.pos k) hmem k rfl
  have hγ_ne_start : ∀ i j, i ≠ j → ∀ t ∈ Icc ε 1, γ i j t - toC (D.pos i) ≠ 0 := by
    intro i j hij t ht h0
    have heq : γ i j t = toC (D.pos i) := sub_eq_zero.mp h0
    dsimp only [γ] at heq; rw [dif_pos hij] at heq
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [Set.projIcc_of_mem zero_le_one ht01] at heq
    have hpt : orientedPath D i j hij ⟨t, ht01⟩ = orientedPath D i j hij 0 :=
      (toC_injective heq).trans (Path.source _).symm
    have ht0 := congrArg Subtype.val (orientedPath_injective D hij hpt)
    change t = 0 at ht0
    linarith [ht.1]
  have hγ_ray : ∀ i j (hij : i ≠ j) t, t ∈ Icc (0 : ℝ) ε →
      γ i j t - toC (D.pos i) = ((ρ i j t : ℝ) : ℂ) * Complex.exp ((α i j : ℂ) * Complex.I) := by
    intro i j hij t ht
    dsimp only [γ]; rw [dif_pos hij]
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hε1⟩
    rw [Set.projIcc_of_mem zero_le_one ht01]
    exact (hray i j hij).2.2.2 ⟨t, ht01⟩ ht.2
  -- Φ i j k l (s, t) = γ i j s - γ k l t
  let Φ : Fin n → Fin n → Fin n → Fin n → ℝ × ℝ → ℂ :=
    fun i j k l p => γ i j p.1 - γ k l p.2
  have hΦ_cont : ∀ i j k l, Continuous (Φ i j k l) := by
    intro i j k l
    exact ((hγ_cont i j).comp continuous_fst).sub ((hγ_cont k l).comp continuous_snd)
  have hΦ_disj_bdy_ne : ∀ i j k l,
      i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ∀ p ∈ rectBoundarySet 0 1 0 1, Φ i j k l p ≠ 0 := by
    rintro i j k l hij hkl hik hil hjk hjl ⟨x, y⟩ ⟨⟨hx, hy⟩, hbd⟩
    dsimp only [Φ]
    rcases hbd with rfl | rfl | rfl | rfl
    · rw [hγ_zero i j]
      intro h0; exact hγ_ne_vert k l i hkl hik hil y hy (by linear_combination -h0)
    · rw [hγ_one i j]
      intro h0; exact hγ_ne_vert k l j hkl hjk hjl y hy (by linear_combination -h0)
    · rw [hγ_zero k l]
      exact hγ_ne_vert i j k hij hik.symm hjk.symm x hx
    · rw [hγ_one k l]
      exact hγ_ne_vert i j l hij hil.symm hjl.symm x hx
  have hΦ_adj_ne : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p ≠ (0, 0) → Φ i j i l p ≠ 0 := by
    rintro i j l hij hil hjl ⟨x, y⟩ ⟨hx, hy⟩ hne0 h0
    have heq : γ i j x = γ i l y := sub_eq_zero.mp h0
    dsimp only [γ] at heq; rw [dif_pos hij, dif_pos hil] at heq
    rw [Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem zero_le_one hy] at heq
    have hpt : orientedPath D i j hij ⟨x, hx⟩ = orientedPath D i l hil ⟨y, hy⟩ := toC_injective heq
    by_cases hx0 : x = 0
    · subst hx0
      have hsrc : orientedPath D i j hij ⟨0, hx⟩ = D.pos i := Path.source _
      have hy0 : y = 0 := by
        have h1 : orientedPath D i l hil ⟨y, hy⟩ = orientedPath D i l hil 0 :=
          hpt.symm.trans (hsrc.trans (Path.source _).symm)
        exact congrArg Subtype.val (orientedPath_injective D hil h1)
      subst hy0; exact hne0 rfl
    · by_cases hy0 : y = 0
      · subst hy0
        have hsrc : orientedPath D i l hil ⟨0, hy⟩ = D.pos i := Path.source _
        have hx0' : x = 0 := by
          have h1 : orientedPath D i j hij ⟨x, hx⟩ = orientedPath D i j hij 0 :=
            hpt.trans (hsrc.trans (Path.source _).symm)
          exact congrArg Subtype.val (orientedPath_injective D hij h1)
        exact hx0 hx0'
      · by_cases hx1 : x = 1
        · subst hx1
          have htgt : orientedPath D i j hij ⟨1, hx⟩ = D.pos j := Path.target _
          have hyl : γ i l y - toC (D.pos j) = 0 := by
            dsimp only [γ]; rw [dif_pos hil, Set.projIcc_of_mem zero_le_one hy, ← hpt, htgt, sub_self]
          exact hγ_ne_vert i l j hil hij.symm hjl y hy hyl
        · by_cases hy1 : y = 1
          · subst hy1
            have htgt : orientedPath D i l hil ⟨1, hy⟩ = D.pos l := Path.target _
            have hxj : γ i j x - toC (D.pos l) = 0 := by
              dsimp only [γ]; rw [dif_pos hij, Set.projIcc_of_mem zero_le_one hx, hpt, htgt, sub_self]
            exact hγ_ne_vert i j l hij hil.symm hjl.symm x hx hxj
          · -- Both x, y ∈ (0, 1): contradicts Semisimple!
            have hx_ioo : (⟨x, hx⟩ : unitInterval) ∈ Ioo (0 : unitInterval) 1 :=
              ⟨show (0 : ℝ) < x from lt_of_le_of_ne hx.1 (Ne.symm hx0),
               show x < 1 from lt_of_le_of_ne hx.2 hx1⟩
            have hy_ioo : (⟨y, hy⟩ : unitInterval) ∈ Ioo (0 : unitInterval) 1 :=
              ⟨show (0 : ℝ) < y from lt_of_le_of_ne hy.1 (Ne.symm hy0),
               show y < 1 from lt_of_le_of_ne hy.2 hy1⟩
            let e1 : EdgeK n := if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩
            let e2 : EdgeK n := if h : i < l then ⟨(i, l), h⟩ else ⟨(l, i), lt_of_le_of_ne (not_lt.mp h) hil.symm⟩
            have hp1 : orientedPath D i j hij ⟨x, hx⟩ ∈ D.interior e1 := by
              have hmem : orientedPath D i j hij ⟨x, hx⟩ ∈ orientedPath D i j hij '' Ioo (0 : unitInterval) 1 :=
                ⟨⟨x, hx⟩, hx_ioo, rfl⟩
              rw [orientedPath_interior D hij] at hmem
              dsimp only [e1]; split_ifs at hmem ⊢ <;> exact hmem
            have hp2 : orientedPath D i j hij ⟨x, hx⟩ ∈ D.interior e2 := by
              have hmem : orientedPath D i j hij ⟨x, hx⟩ ∈ orientedPath D i l hil '' Ioo (0 : unitInterval) 1 :=
                ⟨⟨y, hy⟩, hy_ioo, hpt.symm⟩
              rw [orientedPath_interior D hil] at hmem
              dsimp only [e2]; split_ifs at hmem ⊢ <;> exact hmem
            have he12 : e1 ≠ e2 := by
              intro heq_e
              have hpair : e1.1 = e2.1 := congrArg Subtype.val heq_e
              dsimp only [e1, e2] at hpair
              split_ifs at hpair with h1 h2 h2
              · exact hjl (congrArg Prod.snd hpair)
              · exact hil (congrArg Prod.fst hpair)
              · exact hij (congrArg Prod.fst hpair).symm
              · exact hjl (congrArg Prod.fst hpair)
            have hsh : sharesVertex e1 e2 := by
              dsimp only [sharesVertex, e1, e2]; split_ifs <;> simp
            have hmem_inter : orientedPath D i j hij ⟨x, hx⟩ ∈ D.interior e1 ∩ D.interior e2 := ⟨hp1, hp2⟩
            rw [hss e1 e2 he12 hsh] at hmem_inter
            exact hmem_inter
  -- Define I, T, A
  let I : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
    if i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l then
      rectWind (Φ i j k l) 0 1 0 1
    else 0
  let β : Fin n → Fin n → ℝ := fun v u => - α v u
  let T : Fin n → Fin n → Fin n → ℝ := fun v u w =>
    if β v u < β v w then 1 else if β v w < β v u then -1 else 0
  let A : Fin n → Fin n → Fin n → ℝ := fun i j k =>
    if i = j then 0
    else if k = i then
      angleChange (fun s => γ i j s - toC (D.pos i)) ε 1 + α i j / (2 * Real.pi)
    else if k = j then
      - (angleChange (fun s => γ j i s - toC (D.pos j)) ε 1 + α j i / (2 * Real.pi))
    else
      angleChange (fun s => γ i j s - toC (D.pos k)) 0 1
  -- Symmetries of A
  have hA_rev : ∀ i j k, A j i k = - A i j k := by
    intro i j k
    by_cases hij : i = j
    · subst hij; simp [A]
    · by_cases hki : k = i
      · subst hki; simp [A, hij, Ne.symm hij]
      · by_cases hkj : k = j
        · subst hkj; simp [A, hij, Ne.symm hij]
        · simp only [A, hij, Ne.symm hij, hki, hkj, ↓reduceIte]
          have hcongr : angleChange (fun s => γ j i s - toC (D.pos k)) 0 1 =
              angleChange (fun s => γ i j (0 + 1 - s) - toC (D.pos k)) 0 1 := by
            apply angleChange_congr zero_le_one
            intro t ht; rw [zero_add, hγ_rev i j t ht]
          rw [hcongr]
          exact angleChange_rev zero_le_one
            (((hγ_cont i j).sub continuous_const).continuousOn)
            (hγ_ne_vert i j k hij hki hkj)
  -- Verify balko_lower_bound hypotheses
  have hI_adj_zero : ∀ i j k l, (i = k ∨ i = l ∨ j = k ∨ j = l) → I i j k l = 0 := by
    intro i j k l h; dsimp only [I]; rw [if_neg]; tauto
  have hI_swap_pair : ∀ i j k l, I k l i j = - I i j k l := by
    intro i j k l
    by_cases h : i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
    · obtain ⟨hij, hkl, hik, hil, hjk, hjl⟩ := h
      have h' : k ≠ l ∧ i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j :=
        ⟨hkl, hij, hik.symm, hjk.symm, hil.symm, hjl.symm⟩
      dsimp only [I]; rw [if_pos h', if_pos ⟨hij, hkl, hik, hil, hjk, hjl⟩]
      have hswap := rectWind_swap zero_le_one zero_le_one
        (hΦ_cont i j k l).continuousOn (hΦ_disj_bdy_ne i j k l hij hkl hik hil hjk hjl)
      have heqΦ : Φ k l i j = fun p => - Φ i j k l (p.2, p.1) := by
        ext ⟨x, y⟩; dsimp only [Φ]; ring
      rw [heqΦ]; exact hswap
    · have h' : ¬ (k ≠ l ∧ i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j) := by
        intro ⟨h1, h2, h3, h4, h5, h6⟩
        exact h ⟨h2, h1, h3.symm, h5.symm, h4.symm, h6.symm⟩
      dsimp only [I]; rw [if_neg h', if_neg h, neg_zero]
  have hI_rev_left : ∀ i j k l, I j i k l = - I i j k l := by
    intro i j k l
    by_cases h : i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
    · obtain ⟨hij, hkl, hik, hil, hjk, hjl⟩ := h
      have h' : j ≠ i ∧ k ≠ l ∧ j ≠ k ∧ j ≠ l ∧ i ≠ k ∧ i ≠ l :=
        ⟨hij.symm, hkl, hjk, hjl, hik, hil⟩
      dsimp only [I]; rw [if_pos h', if_pos ⟨hij, hkl, hik, hil, hjk, hjl⟩]
      unfold rectWind
      have hb : angleChange (fun s => Φ j i k l (s, 0)) 0 1 = - angleChange (fun s => Φ i j k l (s, 0)) 0 1 := by
        have h1 : angleChange (fun s => Φ j i k l (s, 0)) 0 1 =
            angleChange (fun s => Φ i j k l (0 + 1 - s, 0)) 0 1 :=
          angleChange_congr zero_le_one fun t ht => by
            dsimp only [Φ]; rw [zero_add, hγ_rev i j t ht]
        rw [h1]
        exact angleChange_rev zero_le_one
          ((hΦ_cont i j k l).comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun t ht => hΦ_disj_bdy_ne i j k l hij hkl hik hil hjk hjl (t, 0)
            ⟨⟨ht, left_mem_Icc.mpr zero_le_one⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
      have ht_top : angleChange (fun s => Φ j i k l (s, 1)) 0 1 = - angleChange (fun s => Φ i j k l (s, 1)) 0 1 := by
        have h1 : angleChange (fun s => Φ j i k l (s, 1)) 0 1 =
            angleChange (fun s => Φ i j k l (0 + 1 - s, 1)) 0 1 :=
          angleChange_congr zero_le_one fun t ht => by
            dsimp only [Φ]; rw [zero_add, hγ_rev i j t ht]
        rw [h1]
        exact angleChange_rev zero_le_one
          ((hΦ_cont i j k l).comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun t ht => hΦ_disj_bdy_ne i j k l hij hkl hik hil hjk hjl (t, 1)
            ⟨⟨ht, right_mem_Icc.mpr zero_le_one⟩, Or.inr (Or.inr (Or.inr rfl))⟩)
      have hr : angleChange (fun t => Φ j i k l (1, t)) 0 1 = angleChange (fun t => Φ i j k l (0, t)) 0 1 :=
        angleChange_congr zero_le_one fun t _ => by dsimp only [Φ]; rw [hγ_one j i, hγ_zero i j]
      have hl : angleChange (fun t => Φ j i k l (0, t)) 0 1 = angleChange (fun t => Φ i j k l (1, t)) 0 1 :=
        angleChange_congr zero_le_one fun t _ => by dsimp only [Φ]; rw [hγ_zero j i, hγ_one i j]
      rw [hb, ht_top, hr, hl]; ring
    · have h' : ¬ (j ≠ i ∧ k ≠ l ∧ j ≠ k ∧ j ≠ l ∧ i ≠ k ∧ i ≠ l) := by
        intro ⟨h1, h2, h3, h4, h5, h6⟩
        exact h ⟨h1.symm, h2, h5, h6, h3, h4⟩
      dsimp only [I]; rw [if_neg h', if_neg h, neg_zero]
  have hT_order : ∀ v : Fin n, ∃ α' : Fin n → ℝ,
      Set.InjOn α' (Finset.univ.erase v : Set (Fin n)) ∧
      ∀ u w, u ≠ v → w ≠ v →
        T v u w = if α' u < α' w then 1 else if α' w < α' u then -1 else 0 := by
    intro v
    refine ⟨β v, ?_, fun u w _ _ => rfl⟩
    intro u₁ hu₁ u₂ hu₂ hEq
    exact hα_inj v hu₁ hu₂ (neg_inj.mp hEq)
  -- Key adjacent coboundary case: i = k with i, j, l pairwise distinct
  have hcob_adj : ∀ i j l : Fin n, i ≠ j → i ≠ l → j ≠ l →
      (1 / 2 : ℝ) * T i j l = (A i j i - A i j l) + (A i l j - A i l i) := by
    intro i j l hij hil hjl
    have hR1 : rectWind (Φ i j i l) ε 1 0 1 = 0 := by
      apply rectWind_eq_zero_of_ne_zero hε1 zero_le_one (hΦ_cont i j i l).continuousOn
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact hΦ_adj_ne i j l hij hil hjl (x, y) ⟨⟨by linarith [hx.1], hx.2⟩, hy⟩
        (fun h => by have := congrArg Prod.fst h; dsimp at this; linarith [hx.1])
    have hR2 : rectWind (Φ i j i l) 0 ε ε 1 = 0 := by
      apply rectWind_eq_zero_of_ne_zero hε0.le hε1 (hΦ_cont i j i l).continuousOn
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact hΦ_adj_ne i j l hij hil hjl (x, y) ⟨⟨hx.1, le_trans hx.2 hε1⟩, ⟨by linarith [hy.1], hy.2⟩⟩
        (fun h => by have := congrArg Prod.snd h; dsimp at this; linarith [hy.1])
    have hadd_top : angleChange (fun s => Φ i j i l (s, 1)) 0 ε +
        angleChange (fun s => Φ i j i l (s, 1)) ε 1 =
        angleChange (fun s => Φ i j i l (s, 1)) 0 1 := by
      apply angleChange_add hε0.le hε1
        ((hΦ_cont i j i l).comp (continuous_id.prodMk continuous_const)).continuousOn
      intro x hx
      exact hΦ_adj_ne i j l hij hil hjl (x, 1) ⟨hx, right_mem_Icc.mpr zero_le_one⟩
        (fun h => by have := congrArg Prod.snd h; dsimp at this; norm_num at this)
    have hadd_mid : angleChange (fun t => Φ i j i l (ε, t)) 0 ε +
        angleChange (fun t => Φ i j i l (ε, t)) ε 1 =
        angleChange (fun t => Φ i j i l (ε, t)) 0 1 := by
      apply angleChange_add hε0.le hε1
        ((hΦ_cont i j i l).comp (continuous_const.prodMk continuous_id)).continuousOn
      intro y hy
      exact hΦ_adj_ne i j l hij hil hjl (ε, y) ⟨⟨hε0.le, hε1⟩, hy⟩
        (fun h => by have := congrArg Prod.fst h; dsimp at this; linarith)
    have htop_eq : angleChange (fun s => Φ i j i l (s, 1)) 0 1 = A i j l := by
      simp only [A, hij, hil.symm, hjl.symm, ↓reduceIte]
      exact angleChange_congr zero_le_one fun s _ => by dsimp only [Φ]; rw [hγ_one i l]
    have hright_eq : angleChange (fun t => Φ i j i l (1, t)) 0 1 = A i l j := by
      simp only [A, hil, hij.symm, hjl, ↓reduceIte]
      have h1 : angleChange (fun t => Φ i j i l (1, t)) 0 1 =
          angleChange (fun t => - (γ i l t - toC (D.pos j))) 0 1 :=
        angleChange_congr zero_le_one fun t _ => by dsimp only [Φ]; rw [hγ_one i j]; ring
      rw [h1]
      exact angleChange_neg zero_le_one
        ((hγ_cont i l).sub continuous_const).continuousOn (hγ_ne_vert i l j hil hij.symm hjl)
    have hbot_eq : angleChange (fun s => Φ i j i l (s, 0)) ε 1 =
        angleChange (fun s => γ i j s - toC (D.pos i)) ε 1 :=
      angleChange_congr hε1 fun s _ => by dsimp only [Φ]; rw [hγ_zero i l]
    have hleft_eq : angleChange (fun t => Φ i j i l (0, t)) ε 1 =
        angleChange (fun t => γ i l t - toC (D.pos i)) ε 1 := by
      have h1 : angleChange (fun t => Φ i j i l (0, t)) ε 1 =
          angleChange (fun t => - (γ i l t - toC (D.pos i))) ε 1 :=
        angleChange_congr hε1 fun t _ => by dsimp only [Φ]; rw [hγ_zero i j]; ring
      rw [h1]
      exact angleChange_neg hε1
        ((hγ_cont i l).sub continuous_const).continuousOn (hγ_ne_start i l hil)
    -- Evaluate corner difference using corner_angle_diff
    obtain ⟨hρ1c, hρ10, hρ1pos, _⟩ := hray i j hij
    obtain ⟨hρ2c, hρ20, hρ2pos, _⟩ := hray i l hil
    have hr1 : 0 < ρ i j ε := hρ1pos ε ⟨hε0, le_rfl⟩
    have hr2 : 0 < ρ i l ε := hρ2pos ε ⟨hε0, le_rfl⟩
    have hρ1nn : ∀ s ∈ Icc 0 ε, 0 ≤ ρ i j s := fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · rw [hρ10]
      · exact (hρ1pos s ⟨hpos, hs.2⟩).le
    have hρ2nn : ∀ t ∈ Icc 0 ε, 0 ≤ ρ i l t := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · rw [hρ20]
      · exact (hρ2pos t ⟨hpos, ht.2⟩).le
    have hαne : α i j ≠ α i l := fun h => hjl
      (hα_inj i (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
        (Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ _⟩) h)
    have hmid_congr : angleChange (fun t => Φ i j i l (ε, t)) 0 ε =
        angleChange (fun t => (ρ i j ε : ℂ) * Complex.exp ((α i j : ℂ) * Complex.I) -
          (ρ i l t : ℂ) * Complex.exp ((α i l : ℂ) * Complex.I)) 0 ε := by
      apply angleChange_congr hε0.le; intro t ht
      dsimp only [Φ]
      have h1 := hγ_ray i j hij ε ⟨hε0.le, le_rfl⟩
      have h2 := hγ_ray i l hil t ht
      linear_combination h1 - h2
    have htop2_congr : angleChange (fun s => Φ i j i l (s, ε)) 0 ε =
        angleChange (fun s => (ρ i j s : ℂ) * Complex.exp ((α i j : ℂ) * Complex.I) -
          (ρ i l ε : ℂ) * Complex.exp ((α i l : ℂ) * Complex.I)) 0 ε := by
      apply angleChange_congr hε0.le; intro s hs
      dsimp only [Φ]
      have h1 := hγ_ray i j hij s hs
      have h2 := hγ_ray i l hil ε ⟨hε0.le, le_rfl⟩
      linear_combination h1 - h2
    have hcorner := corner_angle_diff hε0 hr1 hr2 (hα_rng i j) (hα_rng i l) hαne
      hρ1c hρ2c hρ10 hρ20 rfl rfl hρ1nn hρ2nn
    rw [← hmid_congr, ← htop2_congr] at hcorner
    have hA_iji : A i j i = angleChange (fun s => γ i j s - toC (D.pos i)) ε 1 + α i j / (2 * Real.pi) := by
      simp [A, hij]
    have hA_ili : A i l i = angleChange (fun t => γ i l t - toC (D.pos i)) ε 1 + α i l / (2 * Real.pi) := by
      simp [A, hil]
    have hT_eq : T i j l = - (if α i j < α i l then 1 else -1) := by
      dsimp only [T, β]
      rcases lt_or_gt_of_ne hαne with hlt | hgt
      · rw [if_neg (by linarith), if_pos (by linarith), if_pos hlt]
      · rw [if_pos (by linarith), if_neg (not_lt_of_gt hgt)]; norm_num
    have hsum0 : rectWind (Φ i j i l) ε 1 0 1 + rectWind (Φ i j i l) 0 ε ε 1 = 0 := by linarith
    unfold rectWind at hsum0
    rw [hbot_eq, hright_eq, hleft_eq] at hsum0
    rw [sub_div] at hcorner
    rw [hT_eq, hA_iji, hA_ili]
    linarith
  -- Full coboundary identity for all i, j, k, l
  have hJ_coboundary : ∀ i j k l,
      let J := I i j k l + (1 / 2 : ℝ) * (
        (if i = k then T i j l else 0) -
        (if i = l then T i j k else 0) -
        (if j = k then T j i l else 0) +
        (if j = l then T j i k else 0))
      J = (A i j k - A i j l) + (A k l j - A k l i) := by
    let cob : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
      (I i j k l + (1 / 2 : ℝ) * (
        (if i = k then T i j l else 0) -
        (if i = l then T i j k else 0) -
        (if j = k then T j i l else 0) +
        (if j = l then T j i k else 0))) -
      ((A i j k - A i j l) + (A k l j - A k l i))
    suffices hcob0 : ∀ i j k l, cob i j k l = 0 by
      intro i j k l; exact sub_eq_zero.mp (hcob0 i j k l)
    have hcob_revL : ∀ i j k l, cob j i k l = - cob i j k l := by
      intro i j k l
      dsimp only [cob]
      rw [hI_rev_left i j k l, hA_rev i j k, hA_rev i j l]
      ring
    have hcob_revR : ∀ i j k l, cob i j l k = - cob i j k l := by
      intro i j k l
      dsimp only [cob]
      have hI_revR : I i j l k = - I i j k l := by
        have h1 := hI_swap_pair i j l k
        have h2 := hI_rev_left k l i j
        have h3 := hI_swap_pair i j k l
        linarith
      rw [hI_revR, hA_rev k l j, hA_rev k l i]
      ring
    have hT_self : ∀ v u, T v u u = 0 := by intro v u; simp [T]
    intro i j k l
    by_cases hij : i = j
    · subst hij
      have hAii : ∀ x, A i i x = 0 := fun x => by simp [A]
      have hI0 : I i i k l = 0 := by dsimp only [I]; rw [if_neg]; tauto
      dsimp only [cob]; rw [hI0, hAii k, hAii l]; ring
    by_cases hkl : k = l
    · subst hkl
      have hAkk : ∀ x, A k k x = 0 := fun x => by simp [A]
      have hI0 : I i j k k = 0 := by dsimp only [I]; rw [if_neg]; tauto
      dsimp only [cob]; rw [hI0, hAkk j, hAkk i]; ring
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        have hI0 := hI_adj_zero i j i j (Or.inl rfl)
        dsimp only [cob]; rw [hI0, if_pos rfl, if_neg hij, if_neg (Ne.symm hij), if_pos rfl,
          hT_self i j, hT_self j i]; ring
      · have hI0 := hI_adj_zero i j i l (Or.inl rfl)
        dsimp only [cob]
        rw [hI0, if_pos rfl, if_neg hkl, if_neg (Ne.symm hij), if_neg hjl]
        have h1 := hcob_adj i j l hij hkl hjl
        linarith
    by_cases hil : i = l
    · rw [← neg_eq_zero, ← hcob_revR]
      subst hil
      by_cases hjk : j = k
      · subst hjk
        have hI0 := hI_adj_zero i j i j (Or.inl rfl)
        dsimp only [cob]; rw [hI0, if_pos rfl, if_neg hij, if_neg (Ne.symm hij), if_pos rfl,
          hT_self i j, hT_self j i]; ring
      · have hI0 := hI_adj_zero i j i k (Or.inl rfl)
        dsimp only [cob]
        rw [hI0, if_pos rfl, if_neg (Ne.symm hkl), if_neg (Ne.symm hij), if_neg hjk]
        have h1 := hcob_adj i j k hij (Ne.symm hkl) hjk
        linarith
    by_cases hjk : j = k
    · rw [← neg_eq_zero, ← hcob_revL]
      subst hjk
      have hI0 := hI_adj_zero j i j l (Or.inl rfl)
      dsimp only [cob]
      rw [hI0, if_pos rfl, if_neg hkl, if_neg hij, if_neg hil]
      have h1 := hcob_adj j i l (Ne.symm hij) hkl hil
      linarith
    by_cases hjl : j = l
    · rw [← neg_eq_zero, ← hcob_revL, ← neg_eq_zero, ← hcob_revR]
      subst hjl
      have hI0 := hI_adj_zero j i j k (Or.inl rfl)
      dsimp only [cob]
      rw [hI0, if_pos rfl, if_neg (Ne.symm hkl), if_neg hij, if_neg hik]
      have h1 := hcob_adj j i k (Ne.symm hij) (Ne.symm hkl) hik
      linarith
    -- Disjoint case!
    dsimp only [cob, I]
    rw [if_pos ⟨hij, hkl, hik, hil, hjk, hjl⟩, if_neg hik, if_neg hil, if_neg hjk, if_neg hjl]
    unfold rectWind
    have hb : angleChange (fun s => Φ i j k l (s, 0)) 0 1 = A i j k := by
      simp only [A, hij, Ne.symm hik, Ne.symm hjk, ↓reduceIte]
      exact angleChange_congr zero_le_one fun s _ => by dsimp only [Φ]; rw [hγ_zero k l]
    have ht_top : angleChange (fun s => Φ i j k l (s, 1)) 0 1 = A i j l := by
      simp only [A, hij, Ne.symm hil, Ne.symm hjl, ↓reduceIte]
      exact angleChange_congr zero_le_one fun s _ => by dsimp only [Φ]; rw [hγ_one k l]
    have hr : angleChange (fun t => Φ i j k l (1, t)) 0 1 = A k l j := by
      simp only [A, hkl, hjk, hjl, ↓reduceIte]
      have h1 : angleChange (fun t => Φ i j k l (1, t)) 0 1 =
          angleChange (fun t => - (γ k l t - toC (D.pos j))) 0 1 :=
        angleChange_congr zero_le_one fun t _ => by dsimp only [Φ]; rw [hγ_one i j]; ring
      rw [h1]
      exact angleChange_neg zero_le_one
        ((hγ_cont k l).sub continuous_const).continuousOn (hγ_ne_vert k l j hkl hjk hjl)
    have hl : angleChange (fun t => Φ i j k l (0, t)) 0 1 = A k l i := by
      simp only [A, hkl, hik, hil, ↓reduceIte]
      have h1 : angleChange (fun t => Φ i j k l (0, t)) 0 1 =
          angleChange (fun t => - (γ k l t - toC (D.pos i))) 0 1 :=
        angleChange_congr zero_le_one fun t _ => by dsimp only [Φ]; rw [hγ_zero i j]; ring
      rw [h1]
      exact angleChange_neg zero_le_one
        ((hγ_cont k l).sub continuous_const).continuousOn (hγ_ne_vert k l i hkl hik hil)
    rw [hb, ht_top, hr, hl]; ring
  -- Apply balko_lower_bound!
  have hbalko := balko_lower_bound hs I T hI_swap_pair hI_rev_left hI_adj_zero hT_order A hJ_coboundary
  -- Map each non-zero pair (e, f) with edgeLt e f to a crossing point in D.crossings
  let S : Set (EdgeK n × EdgeK n) :=
    { p | (p.1.1.1 < p.2.1.1 ∨ (p.1.1.1 = p.2.1.1 ∧ p.1.1.2 < p.2.1.2)) ∧
          I p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 ≠ 0 }
  have hex_cr : ∀ p ∈ S, ∃ q : Plane, q ∈ D.interior p.1 ∧ q ∈ D.interior p.2 := by
    rintro ⟨e, f⟩ ⟨hlt, hIne⟩
    have hcond : e.1.1 ≠ e.1.2 ∧ f.1.1 ≠ f.1.2 ∧ e.1.1 ≠ f.1.1 ∧ e.1.1 ≠ f.1.2 ∧
        e.1.2 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 := by
      by_contra hc; apply hIne; dsimp only [I]; rw [if_neg hc]
    obtain ⟨hij, hkl, hik, hil, hjk, hjl⟩ := hcond
    have hrw_ne : rectWind (Φ e.1.1 e.1.2 f.1.1 f.1.2) 0 1 0 1 ≠ 0 := by
      dsimp only [I] at hIne; rwa [if_pos ⟨hij, hkl, hik, hil, hjk, hjl⟩] at hIne
    have hex0 : ∃ xy ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Φ e.1.1 e.1.2 f.1.1 f.1.2 xy = 0 := by
      by_contra hnone; push Not at hnone
      exact hrw_ne (rectWind_eq_zero_of_ne_zero zero_le_one zero_le_one
        (hΦ_cont e.1.1 e.1.2 f.1.1 f.1.2).continuousOn hnone)
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy0⟩ := hex0
    have hnot_bdy : (x, y) ∉ rectBoundarySet 0 1 0 1 := fun hb =>
      hΦ_disj_bdy_ne e.1.1 e.1.2 f.1.1 f.1.2 hij hkl hik hil hjk hjl (x, y) hb hxy0
    have hx_ioo : (⟨x, hx⟩ : unitInterval) ∈ Ioo (0 : unitInterval) 1 := by
      refine ⟨lt_of_le_of_ne hx.1 (fun h => hnot_bdy ⟨⟨hx, hy⟩, Or.inl (congrArg Subtype.val h.symm)⟩),
              lt_of_le_of_ne hx.2 (fun h => hnot_bdy ⟨⟨hx, hy⟩, Or.inr (Or.inl (congrArg Subtype.val h))⟩)⟩
    have hy_ioo : (⟨y, hy⟩ : unitInterval) ∈ Ioo (0 : unitInterval) 1 := by
      refine ⟨lt_of_le_of_ne hy.1 (fun h => hnot_bdy ⟨⟨hx, hy⟩, Or.inr (Or.inr (Or.inl (congrArg Subtype.val h.symm)))⟩),
              lt_of_le_of_ne hy.2 (fun h => hnot_bdy ⟨⟨hx, hy⟩, Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))⟩)⟩
    have heq : γ e.1.1 e.1.2 x = γ f.1.1 f.1.2 y := sub_eq_zero.mp hxy0
    dsimp only [γ] at heq
    rw [dif_pos hij, dif_pos hkl, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem zero_le_one hy] at heq
    have hpt : orientedPath D e.1.1 e.1.2 hij ⟨x, hx⟩ = orientedPath D f.1.1 f.1.2 hkl ⟨y, hy⟩ :=
      toC_injective heq
    have hor_e : orientedPath D e.1.1 e.1.2 hij = D.arc e := by
      unfold orientedPath; rw [dif_pos e.2]
    have hor_f : orientedPath D f.1.1 f.1.2 hkl = D.arc f := by
      unfold orientedPath; rw [dif_pos f.2]
    rw [hor_e, hor_f] at hpt
    exact ⟨D.arc e ⟨x, hx⟩, ⟨⟨x, hx⟩, hx_ioo, rfl⟩, ⟨⟨y, hy⟩, hy_ioo, hpt.symm⟩⟩
  let pick : S → D.crossings := fun p =>
    ⟨Classical.choose (hex_cr p.1 p.2), by
      have hspec := Classical.choose_spec (hex_cr p.1 p.2)
      have hne_ef : p.1.1 ≠ p.1.2 := by
        intro heq; rcases p.2.1 with h | ⟨_, h⟩
        · rw [heq] at h; exact lt_irrefl _ h
        · rw [heq] at h; exact lt_irrefl _ h
      exact ⟨p.1.1, p.1.2, hne_ef, hspec.1, hspec.2⟩⟩
  have hpick_inj : Function.Injective pick := by
    rintro ⟨⟨e₁, f₁⟩, h1⟩ ⟨⟨e₂, f₂⟩, h2⟩ hEq
    have hq_eq : Classical.choose (hex_cr (e₁, f₁) h1) = Classical.choose (hex_cr (e₂, f₂) h2) :=
      congrArg Subtype.val hEq
    set q := Classical.choose (hex_cr (e₁, f₁) h1)
    have hq1 := Classical.choose_spec (hex_cr (e₁, f₁) h1)
    have hq2 := Classical.choose_spec (hex_cr (e₂, f₂) h2)
    rw [← hq_eq] at hq2
    have hne1 : e₁ ≠ f₁ := by
      intro h; rcases h1.1 with hc | ⟨_, hc⟩ <;> (rw [h] at hc; exact lt_irrefl _ hc)
    have hne2 : e₂ ≠ f₂ := by
      intro h; rcases h2.1 with hc | ⟨_, hc⟩ <;> (rw [h] at hc; exact lt_irrefl _ hc)
    have hmem_e2 : e₂ = e₁ ∨ e₂ = f₁ := by
      by_contra hne; push Not at hne
      have hm : q ∈ D.arc e₁ '' Ioo (0 : unitInterval) 1 ∩ D.arc f₁ '' Ioo (0 : unitInterval) 1 ∩
          D.arc e₂ '' Ioo (0 : unitInterval) 1 := ⟨⟨hq1.1, hq1.2⟩, hq2.1⟩
      rw [D.no_triple e₁ f₁ e₂ hne1 hne.2.symm hne.1.symm] at hm
      exact hm
    have hmem_f2 : f₂ = e₁ ∨ f₂ = f₁ := by
      by_contra hne; push Not at hne
      have hm : q ∈ D.arc e₁ '' Ioo (0 : unitInterval) 1 ∩ D.arc f₁ '' Ioo (0 : unitInterval) 1 ∩
          D.arc f₂ '' Ioo (0 : unitInterval) 1 := ⟨⟨hq1.1, hq1.2⟩, hq2.2⟩
      rw [D.no_triple e₁ f₁ f₂ hne1 hne.2.symm hne.1.symm] at hm
      exact hm
    have hedge_asymm : ∀ a b : EdgeK n,
        (a.1.1 < b.1.1 ∨ (a.1.1 = b.1.1 ∧ a.1.2 < b.1.2)) →
        ¬ (b.1.1 < a.1.1 ∨ (b.1.1 = a.1.1 ∧ b.1.2 < a.1.2)) := by
      rintro a b (h | ⟨ha, hb⟩) (h' | ⟨ha', hb'⟩)
      · exact lt_asymm h h'
      · rw [ha'] at h; exact lt_irrefl _ h
      · rw [ha] at h'; exact lt_irrefl _ h'
      · exact lt_asymm hb hb'
    apply Subtype.ext
    rcases hmem_e2 with he2 | he2 <;> rcases hmem_f2 with hf2 | hf2
    · exact absurd (he2.trans hf2.symm) hne2
    · exact Prod.ext he2.symm hf2.symm
    · have h2' : f₁.1.1 < e₁.1.1 ∨ (f₁.1.1 = e₁.1.1 ∧ f₁.1.2 < e₁.1.2) := by
        rw [← he2, ← hf2]; exact h2.1
      exact absurd h2' (hedge_asymm e₁ f₁ h1.1)
    · exact absurd (he2.trans hf2.symm) hne2
  have hS_le_D : S.ncard ≤ D.crossings.ncard := by
    have : Finite D.crossings := D.cr_fin.to_subtype
    have h := Nat.card_le_card_of_injective pick hpick_inj
    simpa only [Nat.card_coe_set_eq] using h
  have hD_le_D1 : D.crossings.ncard ≤ D₁.crossings.ncard :=
    Set.ncard_le_ncard hcr_sub D₁.cr_fin
  exact le_trans hbalko (le_trans hS_le_D (le_trans hD_le_D1 hcard₁))

end BridgeToAlgebra

end HHProof

theorem OMA.solution : OMA.R_oeis_a033487_R1.H1 := by
  dsimp only [OMA.R_oeis_a033487_R1.H1]
  intro s hs pos arc hpos harc hav hfin hproper htriple
  let D : HHProof.AdmissibleK (2 * s + 1) :=
    { pos := pos
      arc := arc
      pos_inj := hpos
      arc_inj := harc
      avoids := hav
      cr_fin := hfin
      proper := hproper
      no_triple := htriple }
  exact HHProof.hh_lower_bound_of_admissible hs D
