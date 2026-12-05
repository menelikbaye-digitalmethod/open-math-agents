import OMAStatements.S_arxiv_2412_08399
import Mathlib

/-! The finite mex counting identities reduce convergence of the slopes to the frequency
of rows whose two adjacent gaps differ. -/

namespace OMA.R_arxiv_2412_08399_R1

open Filter Finset OMA.S_arxiv_2412_08399
open scoped Topology

/-- An eventual linear bound for a stream bounds its inverse count up to a constant. -/
private lemma count_bounds (f : ℕ → ℕ) {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
    (hf : ∀ᶠ i : ℕ in atTop, a * i ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ b * i) :
    ∃ C : ℝ, ∀ t : ℕ,
      (t : ℝ) / b - C ≤ (((Icc 1 t).filter fun i ↦ f i ≤ t).card : ℝ) ∧
      (((Icc 1 t).filter fun i ↦ f i ≤ t).card : ℝ) ≤ (t : ℝ) / a + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  refine ⟨(N : ℝ) + 1, fun t ↦ ?_⟩
  let A := (Icc 1 t).filter fun i ↦ f i ≤ t
  let L := ⌊(t : ℝ) / b⌋₊
  let U := ⌊(t : ℝ) / a⌋₊
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hLt : L ≤ t := Nat.floor_le_of_le (by
    apply (div_le_iff₀ hb').2
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sub_nonneg.mpr hb)])
  have hlo : Icc (max N 1) L ⊆ A := by
    intro i hi
    obtain ⟨himin, hiL⟩ := mem_Icc.mp hi
    have hiN : N ≤ i := (le_max_left N 1).trans himin
    have hi1 : 1 ≤ i := (le_max_right N 1).trans himin
    have hir : (i : ℝ) ≤ (t : ℝ) / b :=
      (Nat.cast_le.mpr hiL).trans (Nat.floor_le (by positivity))
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hi1, hiL.trans hLt⟩, ?_⟩
    have hp : (f i : ℝ) ≤ (t : ℝ) :=
      (hN i hiN).2.trans (by simpa [mul_comm] using (le_div_iff₀ hb').mp hir)
    exact_mod_cast hp
  have hhi : A ⊆ range N ∪ range (U + 1) := by
    intro i hi
    obtain ⟨_, hit⟩ := mem_filter.mp hi
    rcases lt_or_ge i N with h | h
    · exact mem_union_left _ (mem_range.mpr h)
    · have hp : (i : ℝ) ≤ (t : ℝ) / a := by
        rw [le_div_iff₀ ha, mul_comm]
        exact (hN i h).1.trans (Nat.cast_le.mpr hit)
      exact mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp)))
  have hcardlo := card_le_card hlo
  rw [Nat.card_Icc] at hcardlo
  have hL : L ≤ A.card + N := by omega
  have hU : A.card ≤ N + (U + 1) := by
    have hUnion := card_union_le (range N) (range (U + 1))
    rw [card_range, card_range] at hUnion
    exact (card_le_card hhi).trans hUnion
  have hLc : (L : ℝ) ≤ (A.card : ℝ) + N := by exact_mod_cast hL
  have hUc : (A.card : ℝ) ≤ (N : ℝ) + ((U : ℝ) + 1) := by exact_mod_cast hU
  constructor
  · change (t : ℝ) / b - ((N : ℝ) + 1) ≤ (A.card : ℝ)
    change (⌊(t : ℝ) / b⌋₊ : ℝ) ≤ (A.card : ℝ) + N at hLc
    linarith [Nat.lt_floor_add_one ((t : ℝ) / b)]
  · change (A.card : ℝ) ≤ (t : ℝ) / a + ((N : ℝ) + 1)
    change (A.card : ℝ) ≤ (N : ℝ) + ((⌊(t : ℝ) / a⌋₊ : ℝ) + 1) at hUc
    linarith [Nat.floor_le (show 0 ≤ (t : ℝ) / a by positivity)]

private lemma scaled_count_bounds (f g : ℕ → ℕ) {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
    (hf : ∀ᶠ i : ℕ in atTop, a * i ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ b * i) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (g n : ℝ) / n / b - C / n ≤ (((Icc 1 (g n)).filter fun i ↦ f i ≤ g n).card : ℝ) / n ∧
      (((Icc 1 (g n)).filter fun i ↦ f i ≤ g n).card : ℝ) / n ≤ (g n : ℝ) / n / a + C / n := by
  obtain ⟨C, hC⟩ := count_bounds f ha hb hf
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨h₁, h₂⟩ := hC (g n)
  constructor
  · simpa only [sub_div, div_right_comm (g n : ℝ) b (n : ℝ)] using
      div_le_div_of_nonneg_right h₁ hnr.le
  · simpa only [add_div, div_right_comm (g n : ℝ) a (n : ℝ)] using
      div_le_div_of_nonneg_right h₂ hnr.le

/-- Extract the two limiting slopes together with subsequences attaining them. -/
private lemma ratio_extremes (f : ℕ → ℕ) {L U : ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, L ≤ (f n : ℝ) / n ∧ (f n : ℝ) / n ≤ U) :
    ∃ a b : ℝ, L ≤ a ∧ a ≤ b ∧ b ≤ U ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
        (a - ε) * i ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ (b + ε) * i) ∧
      (∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
        Tendsto (fun n ↦ (f (s n) : ℝ) / s n) atTop (𝓝 a)) ∧
      (∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
        Tendsto (fun n ↦ (f (s n) : ℝ) / s n) atTop (𝓝 b)) ∧
      (a = b → Tendsto (fun n : ℕ ↦ (f n : ℝ) / n) atTop (𝓝 a)) := by
  let v : ℕ → ℝ := fun n ↦ (f n : ℝ) / n
  have hL : IsBoundedUnder (· ≥ ·) atTop v := ⟨L, hf.mono fun _ h ↦ h.1⟩
  have hU : IsBoundedUnder (· ≤ ·) atTop v := ⟨U, hf.mono fun _ h ↦ h.2⟩
  let a := liminf v atTop
  let b := limsup v atTop
  refine ⟨a, b, le_liminf_of_le hU.isCobounded_ge (hf.mono fun _ h ↦ h.1),
    liminf_le_limsup hU hL, limsup_le_of_le hL.isCobounded_le (hf.mono fun _ h ↦ h.2),
    ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have h₁ := eventually_lt_of_lt_liminf (u := v) (sub_lt_self a hε) hL
    have h₂ := eventually_lt_of_limsup_lt (u := v) (lt_add_of_pos_right b hε) hU
    filter_upwards [h₁, h₂, eventually_gt_atTop (0 : ℕ)] with n hn₁ hn₂ hn
    have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    exact ⟨((lt_div_iff₀ hnr).mp hn₁).le, ((div_lt_iff₀ hnr).mp hn₂).le⟩
  · obtain ⟨s, hs, hs'⟩ := exists_seq_tendsto_liminf hU.isCobounded_ge hL
    exact ⟨s, hs', hs⟩
  · obtain ⟨s, hs, hs'⟩ := exists_seq_tendsto_limsup hL.isCobounded_le hU
    exact ⟨s, hs', hs⟩
  · intro h
    exact tendsto_of_liminf_eq_limsup rfl h.symm hU hL

private lemma const_over_nat (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat C

private theorem div_then_div_self {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a / b) / a = 1 / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp

private theorem difference_extremes_eq {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ p)
    (hlo : 1 + p + a / (2 * b) ≤ a) (hhi : b ≤ 1 + p + b / (2 * a)) :
    a = b := by
  have hb : 0 < b := ha.trans_le hab
  have h₁ : (1 + p) / a + 1 / (2 * b) ≤ 1 := by
    rw [← div_le_div_iff_of_pos_right ha] at hlo
    simpa [add_div, div_then_div_self ha.ne', div_self ha.ne'] using hlo
  have h₂ : 1 ≤ (1 + p) / b + 1 / (2 * a) := by
    rw [← div_le_div_iff_of_pos_right hb] at hhi
    simpa [add_div, div_then_div_self hb.ne', div_self hb.ne'] using hhi
  by_contra hne
  have hgap : 0 < 1 / a - 1 / b := sub_pos.mpr
    (one_div_lt_one_div_of_lt ha (lt_of_le_of_ne hab hne))
  have hgap' : 0 < (p + 1 / 2) * (1 / a - 1 / b) :=
    mul_pos (by linarith) hgap
  have heq : (1 + p) / a + 1 / (2 * b) - ((1 + p) / b + 1 / (2 * a)) =
      (p + 1 / 2) * (1 / a - 1 / b) := by
    field_simp
    ring
  linarith

/-- Adding a positive offset reduces the difference between the reciprocal slopes. -/
private theorem shifted_gap_le {a b d r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hd : 0 ≤ d) (hra : a / (a + d) ≤ r) (hrb : b / (b + d) ≤ r) :
    1 / (a + d) - 1 / (b + d) ≤ r ^ 2 * (1 / a - 1 / b) := by
  have hb := ha.trans_le hab
  have had : 0 < a + d := by linarith
  have hbd : 0 < b + d := by linarith
  have hgap : 0 ≤ 1 / a - 1 / b := sub_nonneg.mpr (one_div_le_one_div_of_le ha hab)
  have hratio : (a / (a + d)) * (b / (b + d)) ≤ r ^ 2 := by
    simpa [pow_two] using mul_le_mul hra hrb (by positivity) (le_trans (by positivity) hra)
  calc
    _ = (a / (a + d)) * (b / (b + d)) * (1 / a - 1 / b) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hgap

private theorem coordinate_extremes_eq {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 3) (hd : 1 ≤ d)
    (hlo : 1 + a / (b + d) + a / (b + 2 * d) ≤ a)
    (hhi : b ≤ 1 + b / (a + d) + b / (a + 2 * d)) :
    a = b := by
  have hb₀ : 0 < b := ha.trans_le hab
  have h₁ : 1 / a + 1 / (b + d) + 1 / (b + 2 * d) ≤ 1 := by
    rw [← div_le_div_iff_of_pos_right ha] at hlo
    simpa [add_div, div_then_div_self ha.ne', div_self ha.ne'] using hlo
  have h₂ : 1 ≤ 1 / b + 1 / (a + d) + 1 / (a + 2 * d) := by
    rw [← div_le_div_iff_of_pos_right hb₀] at hhi
    simpa [add_div, div_then_div_self hb₀.ne', div_self hb₀.ne'] using hhi
  have hfirst (x : ℝ) (hx : 0 < x) (hx' : x ≤ 3) : x / (x + d) ≤ 3 / 4 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hsecond (x : ℝ) (hx : 0 < x) (hx' : x ≤ 3) : x / (x + 2 * d) ≤ 3 / 5 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h₃ := shifted_gap_le ha hab (show 0 ≤ d by linarith)
    (hfirst a ha (hab.trans hb)) (hfirst b hb₀ hb)
  have h₄ := shifted_gap_le ha hab (show 0 ≤ 2 * d by linarith)
    (hsecond a ha (hab.trans hb)) (hsecond b hb₀ hb)
  by_contra hne
  have hgap : 0 < 1 / a - 1 / b := sub_pos.mpr
    (one_div_lt_one_div_of_lt ha (lt_of_le_of_ne hab hne))
  linarith

private lemma ratio_bounds (f : ℕ → ℕ) {U : ℕ}
    (hf : ∀ᶠ n : ℕ in atTop, n ≤ f n ∧ f n ≤ U * n) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (f n : ℝ) / n ∧ (f n : ℝ) / n ≤ (U : ℝ) := by
  filter_upwards [hf, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  constructor
  · rw [le_div_iff₀ hnr, one_mul]
    exact_mod_cast hn.1
  · rw [div_le_iff₀ hnr]
    exact_mod_cast hn.2

private lemma scaled_sum (n A B : ℕ) (hn : 0 < n) :
    ((n + A + B : ℕ) : ℝ) / n = 1 + (A : ℝ) / n + (B : ℝ) / n := by
  have hnr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne'
  simp only [Nat.cast_add, add_div, div_self hnr]

private lemma limit_inequality_at_zero {F G : ℝ → ℝ}
    (hF : ContinuousAt F 0) (hG : ContinuousAt G 0)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → F ε ≤ G ε) :
    F 0 ≤ G 0 := by
  apply le_of_tendsto_of_tendsto
    (hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    (hG.tendsto.mono_left nhdsWithin_le_nhds)
  have he : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi 0] 0, ε < 1 / 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [self_mem_nhdsWithin, he] with ε hε hε'
  exact h ε hε hε'

/-- Apply the inverse-count bounds along both extreme subsequences of the gap ratio. -/
private lemma difference_limit (m Q : ℕ → ℕ) {p : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (Q n : ℝ) / n) atTop (𝓝 p))
    (hm : ∀ᶠ n : ℕ in atTop, n ≤ m n ∧ m n ≤ 4 * n)
    (hcount : ∀ᶠ n : ℕ in atTop,
      let B := ((Icc 1 (m n)).filter fun i ↦ 2 * m i ≤ m n).card
      m n ≤ n + Q n + B ∧ n + Q n + B ≤ m n + 3) :
    ∃ d : ℝ, 1 ≤ d ∧ Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 d) := by
  obtain ⟨a, b, ha, hab, _, hslopes, ⟨sa, hsa, hla⟩, ⟨sb, hsb, hlb⟩, hlim⟩ :=
    ratio_extremes m (ratio_bounds m hm)
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := ha₀.trans_le hab
  have hp₀ : 0 ≤ p := ge_of_tendsto hp (Eventually.of_forall fun _ ↦ by positivity)
  have hscaled : ∀ᶠ n : ℕ in atTop,
      let B := (((Icc 1 (m n)).filter fun i ↦ 2 * m i ≤ m n).card : ℝ) / n
      (m n : ℝ) / n ≤ 1 + (Q n : ℝ) / n + B ∧
        1 + (Q n : ℝ) / n + B ≤ (m n : ℝ) / n + 3 / n := by
    filter_upwards [hcount, eventually_gt_atTop (0 : ℕ)] with n hc hn
    let B := ((Icc 1 (m n)).filter fun i ↦ 2 * m i ≤ m n).card
    have hnr : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hl : (m n : ℝ) ≤ ((n + Q n + B : ℕ) : ℝ) := Nat.cast_le.mpr hc.1
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne'
    have hu : ((n + Q n + B : ℕ) : ℝ) ≤ ((m n + 3 : ℕ) : ℝ) := Nat.cast_le.mpr hc.2
    exact ⟨by simpa only [scaled_sum n (Q n) B hn] using
      div_le_div_of_nonneg_right hl hnr, by
      simpa only [scaled_sum n (Q n) B hn, Nat.cast_add, Nat.cast_ofNat, add_div, div_self hn']
        using div_le_div_of_nonneg_right hu hnr⟩
  have heps (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 4) :
      1 + p + a / (2 * (b + ε)) ≤ a ∧ b ≤ 1 + p + b / (2 * (a - ε)) := by
    have hs : ∀ᶠ i : ℕ in atTop, (2 * (a - ε)) * i ≤ ((2 * m i : ℕ) : ℝ) ∧
        ((2 * m i : ℕ) : ℝ) ≤ (2 * (b + ε)) * i := by
      filter_upwards [hslopes ε hε] with i hi
      push_cast
      constructor <;> linarith [hi.1, hi.2]
    obtain ⟨C, hC⟩ := scaled_count_bounds (fun i ↦ 2 * m i) m
      (show 0 < 2 * (a - ε) by linarith) (show 1 ≤ 2 * (b + ε) by linarith) hs
    have hCa := (const_over_nat C).comp hsa
    have hCb := (const_over_nat C).comp hsb
    have haLower := ((tendsto_const_nhds (x := (1 : ℝ))).add (hp.comp hsa)).add
      ((hla.div_const (2 * (b + ε))).sub hCa)
    have haUpper := hla.add ((const_over_nat 3).comp hsa)
    have hbUpper := ((tendsto_const_nhds (x := (1 : ℝ))).add (hp.comp hsb)).add
      ((hlb.div_const (2 * (a - ε))).add hCb)
    constructor
    · have h := le_of_tendsto_of_tendsto haLower haUpper (by
        filter_upwards [hsa.eventually hC, hsa.eventually hscaled] with n hc hn
        exact (add_le_add (le_refl _) hc.1).trans hn.2)
      simpa only [sub_zero, add_zero] using h
    · have h := le_of_tendsto_of_tendsto hlb hbUpper (by
        filter_upwards [hsb.eventually hC, hsb.eventually hscaled] with n hc hn
        exact hn.1.trans (add_le_add (le_refl _) hc.2))
      simpa only [add_zero] using h
  have hlowC : ContinuousAt (fun ε : ℝ ↦ 1 + p + a / (2 * (b + ε))) 0 :=
    continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) (by simp; positivity))
  have hhighC : ContinuousAt (fun ε : ℝ ↦ 1 + p + b / (2 * (a - ε))) 0 :=
    continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by simp; positivity))
  have hlo := limit_inequality_at_zero hlowC (continuousAt_const (y := a))
    (fun ε hε hε' ↦ (heps ε hε hε').1)
  have hhi := limit_inequality_at_zero (continuousAt_const (y := b)) hhighC
    (fun ε hε hε' ↦ (heps ε hε hε').2)
  exact ⟨a, ha, hlim (difference_extremes_eq ha₀ hab hp₀
    (by simpa only [add_zero] using hlo) (by simpa only [sub_zero] using hhi))⟩

private lemma shifted_slopes (x y : ℕ → ℕ) {a b d ε : ℝ} (hε : 0 < ε)
    (hx : ∀ᶠ i : ℕ in atTop, (a - ε) * i ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (b + ε) * i)
    (hy : Tendsto (fun n : ℕ ↦ (y n : ℝ) / n - (x n : ℝ) / n) atTop (𝓝 d)) :
    ∀ᶠ i : ℕ in atTop, (a + d - 2 * ε) * i ≤ (y i : ℝ) ∧
      (y i : ℝ) ≤ (b + d + 2 * ε) * i := by
  obtain ⟨hl, hu⟩ := tendsto_order.mp hy
  filter_upwards [hx, hl _ (sub_lt_self d hε), hu _ (lt_add_of_pos_right d hε),
    eventually_gt_atTop (0 : ℕ)] with n hn h₁ h₂ hn₀
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hx₁ := (le_div_iff₀ hnr).mpr hn.1
  have hx₂ := (div_le_iff₀ hnr).mpr hn.2
  exact ⟨(le_div_iff₀ hnr).mp (by linarith), (div_le_iff₀ hnr).mp (by linarith)⟩

/-- Apply the two coordinate-count bounds at the first-coordinate slope extremes. -/
private lemma coordinate_limit (x y z : ℕ → ℕ) {d : ℝ} (hd : 1 ≤ d)
    (hx : ∀ᶠ n : ℕ in atTop, n ≤ x n ∧ x n ≤ 3 * n)
    (hy : Tendsto (fun n : ℕ ↦ (y n : ℝ) / n - (x n : ℝ) / n) atTop (𝓝 d))
    (hz : Tendsto (fun n : ℕ ↦ (z n : ℝ) / n - (x n : ℝ) / n) atTop (𝓝 (2 * d)))
    (hcount : ∀ᶠ n : ℕ in atTop,
      x n = n + ((Icc 1 (x n)).filter fun i ↦ y i ≤ x n).card +
        ((Icc 1 (x n)).filter fun i ↦ z i ≤ x n).card) :
    ∃ a : ℝ, Tendsto (fun n : ℕ ↦ (x n : ℝ) / n) atTop (𝓝 a) := by
  obtain ⟨a, b, ha, hab, hb, hslopes, ⟨sa, hsa, hla⟩, ⟨sb, hsb, hlb⟩, hlim⟩ :=
    ratio_extremes x (ratio_bounds x hx)
  have heq : ∀ᶠ n : ℕ in atTop,
      (x n : ℝ) / n =
        1 + (((Icc 1 (x n)).filter fun i ↦ y i ≤ x n).card : ℝ) / n +
          (((Icc 1 (x n)).filter fun i ↦ z i ≤ x n).card : ℝ) / n := by
    filter_upwards [hcount, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
    exact (congrArg (fun k : ℕ ↦ (k : ℝ) / n) hn).trans (scaled_sum n _ _ hn₀)
  have heps (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 4) :
      1 + a / (b + d + 2 * ε) + a / (b + 2 * d + 2 * ε) ≤ a ∧
        b ≤ 1 + b / (a + d - 2 * ε) + b / (a + 2 * d - 2 * ε) := by
    obtain ⟨Cy, hCy⟩ := scaled_count_bounds y x
      (show 0 < a + d - 2 * ε by linarith) (show 1 ≤ b + d + 2 * ε by linarith)
      (shifted_slopes x y hε (hslopes ε hε) hy)
    obtain ⟨Cz, hCz⟩ := scaled_count_bounds z x
      (show 0 < a + 2 * d - 2 * ε by linarith) (show 1 ≤ b + 2 * d + 2 * ε by linarith)
      (shifted_slopes x z hε (hslopes ε hε) hz)
    have hyl := (hla.div_const (b + d + 2 * ε)).sub ((const_over_nat Cy).comp hsa)
    have hzl := (hla.div_const (b + 2 * d + 2 * ε)).sub ((const_over_nat Cz).comp hsa)
    have hyu := (hlb.div_const (a + d - 2 * ε)).add ((const_over_nat Cy).comp hsb)
    have hzu := (hlb.div_const (a + 2 * d - 2 * ε)).add ((const_over_nat Cz).comp hsb)
    have hlo := ((tendsto_const_nhds (x := (1 : ℝ))).add hyl).add hzl
    have hhi := ((tendsto_const_nhds (x := (1 : ℝ))).add hyu).add hzu
    constructor
    · have h := le_of_tendsto_of_tendsto hlo hla (by
        filter_upwards [hsa.eventually heq, hsa.eventually hCy, hsa.eventually hCz]
          with n hn hny hnz
        exact (add_le_add (add_le_add (le_refl _) hny.1) hnz.1).trans_eq hn.symm)
      simpa only [sub_zero] using h
    · have h := le_of_tendsto_of_tendsto hlb hhi (by
        filter_upwards [hsb.eventually heq, hsb.eventually hCy, hsb.eventually hCz]
          with n hn hny hnz
        exact hn.trans_le (add_le_add (add_le_add (le_refl _) hny.2) hnz.2))
      simpa only [add_zero] using h
  have hcAdd (s : ℝ) (hs : 0 < s) : ContinuousAt (fun ε : ℝ ↦ a / (s + 2 * ε)) 0 :=
    continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simp; positivity)
  have hcSub (s : ℝ) (hs : 0 < s) : ContinuousAt (fun ε : ℝ ↦ b / (s - 2 * ε)) 0 :=
    continuousAt_const.div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simp; positivity)
  have hlo := limit_inequality_at_zero
    ((continuousAt_const (y := (1 : ℝ))).add (hcAdd (b + d) (by linarith)) |>.add
      (hcAdd (b + 2 * d) (by linarith)))
    (continuousAt_const (y := a)) (fun ε hε hε' ↦ (heps ε hε hε').1)
  have hhi := limit_inequality_at_zero (continuousAt_const (y := b))
    ((continuousAt_const (y := (1 : ℝ))).add (hcSub (a + d) (by linarith)) |>.add
      (hcSub (a + 2 * d) (by linarith)))
    (fun ε hε hε' ↦ (heps ε hε hε').2)
  exact ⟨a, hlim (coordinate_extremes_eq (by linarith) hab hb hd
    (by simpa only [Pi.add_apply, mul_zero, add_zero] using hlo)
    (by simpa only [Pi.add_apply, mul_zero, sub_zero] using hhi))⟩

private lemma coordinate_offsets (x y z m : ℕ → ℕ) {d : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 d))
    (hyz : ∀ᶠ n : ℕ in atTop, x n + m n ≤ y n ∧ y n ≤ x n + m n + 2 ∧ z n = y n + m n) :
    Tendsto (fun n : ℕ ↦ (y n : ℝ) / n - (x n : ℝ) / n) atTop (𝓝 d) ∧
      Tendsto (fun n : ℕ ↦ (z n : ℝ) / n - (x n : ℝ) / n) atTop (𝓝 (2 * d)) := by
  have hrem : Tendsto (fun n : ℕ ↦ (y n : ℝ) / n - (x n : ℝ) / n - (m n : ℝ) / n)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun n : ℕ ↦ 2 / (n : ℝ))
      tendsto_const_nhds (const_over_nat 2)
    · filter_upwards [hyz] with n hn
      have hl : (x n : ℝ) + m n ≤ y n := by exact_mod_cast hn.1
      simp only [← sub_div]
      exact div_nonneg (by linarith) (Nat.cast_nonneg n)
    · filter_upwards [hyz] with n hn
      have hu : (y n : ℝ) ≤ (x n : ℝ) + m n + 2 := by exact_mod_cast hn.2.1
      simp only [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have hy : Tendsto (fun n : ℕ ↦ (y n : ℝ) / n - (x n : ℝ) / n) atTop (𝓝 d) := by
    simpa only [sub_add_cancel, zero_add] using hrem.add hm
  refine ⟨hy, ?_⟩
  rw [two_mul]
  apply (hy.add hm).congr'
  filter_upwards [hyz] with n hn
  rw [hn.2.2, Nat.cast_add, add_div]
  ring

/-- The mex enumeration satisfies finite coordinate and difference counts. -/
def H1 : Prop :=
  ∃ v : ℕ → Position, IsMexEnumeration v ∧
    let x := fun i : ℕ ↦ (v i).1
    let y := fun i : ℕ ↦ (v i).2.1
    let z := fun i : ℕ ↦ (v i).2.2
    let m := fun i : ℕ ↦ z i - y i
    let Q := fun n : ℕ ↦ ((Icc 1 n).filter fun i ↦ m i < y i - x i).card
    let B := fun t : ℕ ↦ ((Icc 1 t).filter fun i ↦ 2 * m i ≤ t).card
    ∀ n : ℕ, 1 ≤ n →
      n ≤ x n ∧ x n ≤ 3 * n ∧ n ≤ m n ∧ m n ≤ 4 * n ∧
      x n + m n ≤ y n ∧ y n ≤ x n + m n + 2 ∧ z n = y n + m n ∧
      m n ≤ n + Q n + B (m n) ∧ n + Q n + B (m n) ≤ m n + 3 ∧
      x n = n + ((Icc 1 (x n)).filter fun i ↦ y i ≤ x n).card +
        ((Icc 1 (x n)).filter fun i ↦ z i ≤ x n).card

/-- The fraction of rows whose adjacent gaps differ tends to a limit. -/
def H2 : Prop :=
  ∀ v : ℕ → Position, IsMexEnumeration v → ∃ p : ℝ,
    Tendsto (fun n : ℕ ↦
      (((Icc 1 n).filter fun i ↦ (v i).2.2 - (v i).2.1 < (v i).2.1 - (v i).1).card : ℝ) / n)
      atTop (𝓝 p)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_08399.main := by
  intro h₁ h₂
  obtain ⟨v, hv, hstruct⟩ := h₁
  obtain ⟨p, hp⟩ := h₂ v hv
  let x := fun i : ℕ ↦ (v i).1
  let y := fun i : ℕ ↦ (v i).2.1
  let z := fun i : ℕ ↦ (v i).2.2
  let m := fun i : ℕ ↦ z i - y i
  let Q := fun n : ℕ ↦ ((Icc 1 n).filter fun i ↦ m i < y i - x i).card
  have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hmBounds : ∀ᶠ n : ℕ in atTop, n ≤ m n ∧ m n ≤ 4 * n :=
    hpos.mono fun n hn ↦ ⟨(hstruct n hn).2.2.1, (hstruct n hn).2.2.2.1⟩
  have hmCount : ∀ᶠ n : ℕ in atTop,
      let B := ((Icc 1 (m n)).filter fun i ↦ 2 * m i ≤ m n).card
      m n ≤ n + Q n + B ∧ n + Q n + B ≤ m n + 3 := by
    filter_upwards [hpos] with n hn
    obtain ⟨_, _, _, _, _, _, _, hlo, hhi, _⟩ := hstruct n hn
    exact ⟨hlo, hhi⟩
  obtain ⟨d, hd, hm⟩ := difference_limit m Q hp hmBounds hmCount
  have hyz : ∀ᶠ n : ℕ in atTop,
      x n + m n ≤ y n ∧ y n ≤ x n + m n + 2 ∧ z n = y n + m n := by
    filter_upwards [hpos] with n hn
    obtain ⟨_, _, _, _, hlow, hhigh, heq, _⟩ := hstruct n hn
    exact ⟨hlow, hhigh, heq⟩
  obtain ⟨hy, hz⟩ := coordinate_offsets x y z m hm hyz
  have hxBounds : ∀ᶠ n : ℕ in atTop, n ≤ x n ∧ x n ≤ 3 * n :=
    hpos.mono fun n hn ↦ ⟨(hstruct n hn).1, (hstruct n hn).2.1⟩
  have hxCount : ∀ᶠ n : ℕ in atTop,
      x n = n + ((Icc 1 (x n)).filter fun i ↦ y i ≤ x n).card +
        ((Icc 1 (x n)).filter fun i ↦ z i ≤ x n).card := by
    filter_upwards [hpos] with n hn
    obtain ⟨_, _, _, _, _, _, _, _, _, heq⟩ := hstruct n hn
    exact heq
  obtain ⟨a, hx⟩ := coordinate_limit x y z hd hxBounds hy hz hxCount
  have hy' : Tendsto (fun n : ℕ ↦ (y n : ℝ) / n) atTop (𝓝 (d + a)) := by
    simpa only [sub_add_cancel] using hy.add hx
  have hz' : Tendsto (fun n : ℕ ↦ (z n : ℝ) / n) atTop (𝓝 (2 * d + a)) := by
    simpa only [sub_add_cancel] using hz.add hx
  exact ⟨v, hv, a, d + a, 2 * d + a, hx.prodMk_nhds (hy'.prodMk_nhds hz')⟩

end OMA.R_arxiv_2412_08399_R1
