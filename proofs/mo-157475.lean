import OMAStatements.S_mo_157475

/-!
The linear-factor Rolle argument is due to Julien and David E. Speyer.
The choice of two separated peaks by division is from John Monroe's answer.
https://mathoverflow.net/questions/157475
-/

open Set Filter Function
open scoped Topology ContDiff

namespace CompactSupportExtraZero

private def Flat (f : ℝ → ℝ) : Prop :=
  ∀ x, x ∉ Ioo (-1 : ℝ) 1 → f x = 0

private def OrderedZeros (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ z : ℕ → ℝ, StrictMonoOn z (Iio r) ∧
    ∀ i < r, z i ∈ Ioo (-1 : ℝ) 1 ∧ f (z i) = 0

private theorem flatDeriv {f : ℝ → ℝ} (hflat : Flat f) (hf : ContDiff ℝ ∞ f) :
    Flat (deriv f) := by
  have hsup : tsupport f ⊆ Icc (-1 : ℝ) 1 :=
    closure_minimal (fun x hx => Ioo_subset_Icc_self (by
      by_contra hn
      exact hx (hflat x hn))) isClosed_Icc
  have hzero : EqOn (deriv f) (fun _ => (0 : ℝ)) (Icc (-1 : ℝ) 1)ᶜ := by
    intro x hx
    by_contra hn
    exact hx (hsup (support_deriv_subset hn))
  have hclosed := hzero.closure (contDiff_infty_iff_deriv.mp hf).2.continuous continuous_const
  rw [closure_compl, interior_Icc] at hclosed
  exact fun x hx => hclosed hx

private theorem flatIterated {f : ℝ → ℝ} (hflat : Flat f) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) : Flat (iteratedDeriv n f) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hflat
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact flatDeriv ih (by simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv n)

private theorem iterSmooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv n

private theorem rolleGain {f : ℝ → ℝ} {m : ℕ} (hf : Continuous f) (hflat : Flat f)
    (h : OrderedZeros m f) : OrderedZeros (m + 1) (deriv f) := by
  classical
  obtain ⟨z, hmono, hz⟩ := h
  let low (i : ℕ) := if i = 0 then -1 else z (i - 1)
  let high (i : ℕ) := if i = m then 1 else z i
  have hgap (i : ℕ) (hi : i < m + 1) :
      -1 ≤ low i ∧ low i < high i ∧ high i ≤ 1 ∧ f (low i) = f (high i) := by
    have hleft : f (-1) = 0 := hflat (-1) (by simp)
    have hright : f 1 = 0 := hflat 1 (by simp)
    by_cases hi0 : i = 0
    · subst i
      by_cases hm : m = 0
      · subst m
        norm_num [low, high, hleft, hright]
      · obtain ⟨hzi, hfzi⟩ := hz 0 (by omega)
        simpa [low, high, Ne.symm hm, hleft, hfzi] using
          (show (-1 : ℝ) < z 0 ∧ z 0 ≤ 1 from ⟨hzi.1, hzi.2.le⟩)
    · have hip : i - 1 < m := by omega
      obtain ⟨hl, hfl⟩ := hz (i - 1) hip
      by_cases him : i = m
      · subst i
        simp [low, high, hi0, hl.1.le, hl.2, hfl, hright]
      · have hil : i < m := by omega
        obtain ⟨hr, hfr⟩ := hz i hil
        have hlt : z (i - 1) < z i :=
          hmono hip hil (show i - 1 < i by omega)
        simp [low, high, hi0, him, hl.1.le, hr.2.le, hfl, hfr, hlt]
  have hw : ∀ i < m + 1, ∃ x ∈ Ioo (low i) (high i), deriv f x = 0 :=
    fun i hi => exists_deriv_eq_zero (hgap i hi).2.1 hf.continuousOn (hgap i hi).2.2.2
  let w (i : ℕ) : ℝ := if hi : i < m + 1 then Classical.choose (hw i hi) else 0
  have hw' (i : ℕ) (hi : i < m + 1) :
      w i ∈ Ioo (low i) (high i) ∧ deriv f (w i) = 0 := by
    simpa only [w, dif_pos hi] using Classical.choose_spec (hw i hi)
  refine ⟨w, ?_, ?_⟩
  · intro i hi j hj hij
    change i < m + 1 at hi
    change j < m + 1 at hj
    have hin : i ≠ m := by omega
    have hjn : j ≠ 0 := by omega
    have hle : z i ≤ z (j - 1) :=
      hmono.monotoneOn (show i < m by omega) (show j - 1 < m by omega)
        (show i ≤ j - 1 by omega)
    calc
      w i < high i := (hw' i hi).1.2
      _ ≤ low j := by simpa [low, high, hin, hjn] using hle
      _ < w j := (hw' j hj).1.1
  · intro i hi
    obtain ⟨hwi, hzwi⟩ := hw' i hi
    exact ⟨⟨(hgap i hi).1.trans_lt hwi.1, hwi.2.trans_le (hgap i hi).2.2.1⟩, hzwi⟩

private theorem iterLinear (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (c : ℝ) (n : ℕ) :
    iteratedDeriv (n + 1) (fun x => (x - c) * g x) =
      fun x => (x - c) * iteratedDeriv (n + 1) g x + ((n : ℝ) + 1) * iteratedDeriv n g x := by
  have hd (k : ℕ) : Differentiable ℝ (iteratedDeriv k g) :=
    (iterSmooth hg k).differentiable (by simp)
  induction n with
  | zero =>
    funext x
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [deriv_fun_mul (by fun_prop) (hg.differentiable (by simp) x)]
    simp [add_comm]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_fun_mul (by fun_prop) (hd _ x),
      deriv_const_mul_field, deriv_sub_const, deriv_id'']
    simp only [one_mul, ← iteratedDeriv_succ, Nat.cast_succ]
    ring

private theorem linearGain {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hflat : Flat g)
    {c : ℝ} (hc : c ∉ Ioo (-1 : ℝ) 1) {m n : ℕ}
    (h : OrderedZeros m (iteratedDeriv n g)) :
      OrderedZeros (m + 1) (iteratedDeriv (n + 1) (fun x => (x - c) * g x)) := by
  let H (x : ℝ) := (x - c) ^ (n + 1) * iteratedDeriv n g x
  have hH : Continuous H :=
    ((continuous_id.sub continuous_const).pow _).mul (iterSmooth hg n).continuous
  have hHflat : Flat H := fun x hx => by simp [H, flatIterated hflat hg n x hx]
  have hzH : OrderedZeros m H := by
    obtain ⟨z, hmono, hz⟩ := h
    exact ⟨z, hmono, fun i hi => ⟨(hz i hi).1, by simp [H, (hz i hi).2]⟩⟩
  obtain ⟨z, hmono, hz⟩ := rolleGain hH hHflat hzH
  refine ⟨z, hmono, ?_⟩
  intro i hi
  obtain ⟨hzmem, hdz⟩ := hz i hi
  refine ⟨hzmem, ?_⟩
  let x := z i
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr (fun he => hc (he ▸ hzmem))
  have hng : HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g x) x := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_infty_iff_deriv.mp (iterSmooth hg n)).1 x).hasDerivAt
  have hcalc := ((((hasDerivAt_id x).sub_const c).pow (n + 1)).mul hng).deriv
  change deriv (fun t => (t - c) ^ (n + 1) * iteratedDeriv n g t) x =
    ((n + 1 : ℕ) : ℝ) * (x - c) ^ (n + 1 - 1) * 1 * iteratedDeriv n g x +
      (x - c) ^ (n + 1) * iteratedDeriv (n + 1) g x at hcalc
  have hprod :
      deriv H x = (x - c)^n * iteratedDeriv (n + 1) (fun t => (t - c) * g t) x := by
    change deriv (fun t => (t - c) ^ (n + 1) * iteratedDeriv n g t) x = _
    rw [hcalc, iterLinear g hg c n]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  change deriv H x = 0 at hdz
  exact (mul_eq_zero.mp (hprod ▸ hdz)).resolve_left (pow_ne_zero n hxc)

private noncomputable def divideAt (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x / (x - c)

private theorem flatDivide {f : ℝ → ℝ} (h : Flat f) (c : ℝ) : Flat (divideAt c f) :=
  fun x hx => by simp [divideAt, h x hx]

private theorem smoothDivide {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hflat : Flat f)
    {c : ℝ} (hc : c ∉ Icc (-1 : ℝ) 1) : ContDiff ℝ ∞ (divideAt c f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hxc : x = c
  · subst x
    have he : divideAt c f =ᶠ[𝓝 c] (fun _ => (0 : ℝ)) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hc] with y hy
      simp [divideAt, hflat y (fun him => hy (Ioo_subset_Icc_self him))]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have ha : ContDiffAt ℝ ∞ (fun y : ℝ => y - c) x :=
      (contDiff_id.sub contDiff_const).contDiffAt
    exact hf.contDiffAt.div ha (sub_ne_zero.mpr hxc)

private theorem recover {f : ℝ → ℝ} (hflat : Flat f)
    {c : ℝ} (hc : c ∉ Ioo (-1 : ℝ) 1) :
      (fun x => (x - c) * divideAt c f x) = f := by
  funext x
  by_cases hxc : x = c
  · subst x
    simp [hflat c hc]
  · unfold divideAt
    field_simp [sub_ne_zero.mpr hxc]

private theorem divideGain {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hflat : Flat f)
    {c : ℝ} (hc : c ∉ Icc (-1 : ℝ) 1) {m n : ℕ}
    (h : OrderedZeros m (iteratedDeriv n (divideAt c f))) :
      OrderedZeros (m + 1) (iteratedDeriv (n + 1) f) := by
  have hc' : c ∉ Ioo (-1 : ℝ) 1 := fun hc' => hc (Ioo_subset_Icc_self hc')
  have hr := linearGain (smoothDivide hf hflat hc) (flatDivide hflat c) hc' h
  rwa [recover hflat hc'] at hr

private noncomputable def scaled (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k + 1 => divideAt (-6/5) (divideAt (6/5) (scaled f k))

private theorem flatScaled {f : ℝ → ℝ} (hflat : Flat f) (k : ℕ) :
    Flat (scaled f k) := by
  induction k with
  | zero => exact hflat
  | succ k ih => exact flatDivide (flatDivide ih _) _

private theorem smoothScaled {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hflat : Flat f) (k : ℕ) :
    ContDiff ℝ ∞ (scaled f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact smoothDivide (smoothDivide ih (flatScaled hflat k) (by norm_num))
      (flatDivide (flatScaled hflat k) _) (by norm_num)

private theorem scaledFormula (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    scaled f k x = f x / (((x - 6/5) * (x + 6/5)) ^ k) := by
  induction k with
  | zero => simp [scaled]
  | succ k ih =>
    simp only [scaled, divideAt, ih, pow_succ, div_div]
    ring_nf

private theorem gainBack {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hflat : Flat f)
    (k m n : ℕ) (h : OrderedZeros m (iteratedDeriv n (scaled f k))) :
      OrderedZeros (m + 2*k) (iteratedDeriv (n + 2*k) f) := by
  induction k generalizing m n with
  | zero => simpa [scaled] using h
  | succ k ih =>
    have hk := smoothScaled hf hflat k
    have hkflat := flatScaled hflat k
    have h₁ : OrderedZeros (m + 1) (iteratedDeriv (n + 1) (divideAt (6/5) (scaled f k))) :=
      divideGain (smoothDivide hk hkflat (by norm_num)) (flatDivide hkflat _) (by norm_num) h
    have h₂ : OrderedZeros (m + 1 + 1) (iteratedDeriv (n + 1 + 1) (scaled f k)) :=
      divideGain hk hkflat (by norm_num) h₁
    have hm : m + 1 + 1 + 2*k = m + 2*(k + 1) := by omega
    have hn : n + 1 + 1 + 2*k = n + 2*(k + 1) := by omega
    simpa only [hm, hn] using ih (m + 1 + 1) (n + 1 + 1) h₂

private theorem interiorCritical {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (ha : |f a| < |f b|) (hc : |f c| < |f b|) :
      ∃ x ∈ Ioo a c, deriv f x = 0 := by
  let H (x : ℝ) := f x ^ 2
  obtain ⟨x, hx, hm⟩ := (isCompact_Icc (a := a) (b := c)).exists_isMaxOn
    ⟨b, hab.le, hbc.le⟩ (hf.continuous.pow 2).continuousOn
  have hb : H b ≤ H x := hm (show b ∈ Icc a c from ⟨hab.le, hbc.le⟩)
  have hHa : H a < H b := sq_lt_sq.mpr ha
  have hHc : H c < H b := sq_lt_sq.mpr hc
  have hinner : x ∈ Ioo a c := ⟨hx.1.lt_of_ne (fun h => hHa.not_ge (h ▸ hb)),
    hx.2.lt_of_ne (fun h => hHc.not_ge (h ▸ hb))⟩
  have hn : f x ≠ 0 := by
    intro hz
    have hh := hHa.trans_le hb
    simp [H, hz, not_lt.mpr (sq_nonneg (f a))] at hh
  have hzero := (hm.isLocalMax (Icc_mem_nhds hinner.1 hinner.2)).hasDerivAt_eq_zero
    ((hf x).hasDerivAt.pow 2)
  exact ⟨x, hinner, by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hzero
    rcases mul_eq_zero.mp hzero with hbad | hgood
    · exact False.elim ((mul_ne_zero (by norm_num) hn) hbad)
    · exact hgood⟩

private theorem twoPeaks {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hflat : Flat f)
    (hnz : ∀ x ∈ Ioo (-1 : ℝ) 1, f x ≠ 0) :
      ∃ k : ℕ, OrderedZeros 2 (iteratedDeriv 1 (scaled f k)) := by
  have h0 : 0 < |f 0| := abs_pos.mpr (hnz 0 (by norm_num))
  have hl : 0 < |f (-4/5)| := abs_pos.mpr (hnz (-4/5) (by norm_num))
  have hr : 0 < |f (4/5)| := abs_pos.mpr (hnz (4/5) (by norm_num))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (lt_min hl hr) h0)
    (by norm_num : (5/9 : ℝ) < 1)
  let g := scaled f k
  have hcenter : |g 0| = |f 0| / (36/25 : ℝ)^k := by
    rw [show g 0 = scaled f k 0 from rfl, scaledFormula, abs_div, abs_pow]
    norm_num
  have habs (b : ℝ) (hb : b = -4/5 ∨ b = 4/5) : |g b| = |f b| / (4/5 : ℝ)^k := by
    rcases hb with rfl | rfl <;>
      rw [show g _ = scaled f k _ from rfl, scaledFormula, abs_div, abs_pow] <;> norm_num
  have hdom (b : ℝ) (hb : b = -4/5 ∨ b = 4/5) : |g 0| < |g b| := by
    have hm : min |f (-4/5)| |f (4/5)| ≤ |f b| := by
      rcases hb with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    have h := ((lt_div_iff₀ h0).mp hk).trans_le hm
    have hratio : ((5/9 : ℝ)^k) = (4/5 : ℝ)^k / (36/25 : ℝ)^k := by
      rw [← div_pow]
      norm_num
    rw [hratio] at h
    rw [hcenter, habs b hb]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hh := (div_lt_iff₀ (by positivity : 0 < (36/25 : ℝ)^k)).mp
      (show (4/5 : ℝ)^k * |f 0| / (36/25 : ℝ)^k < |f b| by
        simpa only [div_mul_eq_mul_div₀] using h)
    simpa only [mul_comm ((4/5 : ℝ)^k)] using hh
  have hd : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp (smoothScaled hf hflat k)).1
  have hgl : g (-1) = 0 := flatScaled hflat k (-1) (by simp)
  have hgr : g 1 = 0 := flatScaled hflat k 1 (by simp)
  have hleft := hdom (-4/5) (Or.inl rfl)
  have hright := hdom (4/5) (Or.inr rfl)
  obtain ⟨x, hx, hdx⟩ := interiorCritical hd (by norm_num : (-1:ℝ) < -4/5)
    (by norm_num : (-4/5:ℝ) < 0)
    (by rw [hgl, abs_zero]; exact (abs_nonneg _).trans_lt hleft) hleft
  obtain ⟨y, hy, hdy⟩ := interiorCritical hd (by norm_num : (0:ℝ) < 4/5)
    (by norm_num : (4/5:ℝ) < 1)
    hright (by rw [hgr, abs_zero]; exact (abs_nonneg _).trans_lt hright)
  refine ⟨k, fun i => if i = 0 then x else y, ?_, ?_⟩
  · intro i hi j hj hij
    change i < 2 at hi
    change j < 2 at hj
    have hi0 : i = 0 := by omega
    have hj0 : j ≠ 0 := by omega
    simp [hi0, hj0, hx.2.trans hy.1]
  · intro i hi
    rw [show iteratedDeriv 1 g = deriv g by simp [iteratedDeriv_succ]]
    by_cases hi0 : i = 0
    · simp [hi0, hx.1, hx.2.trans (by norm_num : (0 : ℝ) < 1), hdx]
    · simp [hi0, (by norm_num : (-1 : ℝ) < 0).trans hy.1, hy.2, hdy]

private theorem finish (f : ℝ → ℝ) (hf : ∀ m : ℕ, ContDiff ℝ m f) (hflat : Flat f) :
    ∃ (n : ℕ) (s : Finset ℝ), s.card = n + 1 ∧
      ∀ x ∈ s, x ∈ Ioo (-1 : ℝ) 1 ∧ iteratedDeriv n f x = 0 := by
  classical
  by_cases h : ∃ x ∈ Ioo (-1 : ℝ) 1, f x = 0
  · obtain ⟨x, hx, hfx⟩ := h
    exact ⟨0, {x}, by simp, fun z hz => by simpa [Finset.mem_singleton.mp hz, iteratedDeriv_zero] using And.intro hx hfx⟩
  · have hsm : ContDiff ℝ ∞ f := contDiff_infty.mpr hf
    obtain ⟨k, hk⟩ := twoPeaks hsm hflat (fun x hx hz => h ⟨x, hx, hz⟩)
    obtain ⟨z, hm, hz⟩ := gainBack hsm hflat k 2 1 hk
    let j : Fin (2 + 2*k) → ℝ := fun i => z i.val
    have hj : Function.Injective j := (show StrictMono j from fun i i' hii' =>
      hm i.isLt i'.isLt hii').injective
    refine ⟨1 + 2*k, Finset.univ.image j, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hj, Finset.card_univ, Fintype.card_fin]
      omega
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hz i.val i.isLt

end CompactSupportExtraZero

theorem OMA.solution : type_of% @OMA.S_mo_157475.main :=
  CompactSupportExtraZero.finish
