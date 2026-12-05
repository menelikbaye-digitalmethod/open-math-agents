import OMAStatements.S_mo_474556

/-!
The compact set of even digits in base twice a power of two has measure zero.
Reading its digits in the smaller base gives a Hölder surjection onto the unit
interval. I adjoin shrinking translates of the compact set and use the lower
envelope of unit-slope cones to prescribe derivative one half on the original set.
-/
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped NNReal ENNReal Pointwise
namespace OMA.Mo474556

private def cost (y z : ℝ) := z/2 + |y-z|
private def env (S : Set ℝ) (y : ℝ) := sInf (cost y '' S)

private lemma cost_low (y z : ℝ) : y/2 ≤ cost y z := by
  unfold cost
  linarith [le_abs_self (y-z), abs_nonneg (y-z)]

private lemma env_low (S : Set ℝ) (hs : S.Nonempty) (y : ℝ) : y/2 ≤ env S y :=
  le_csInf (hs.image _) (by rintro _ ⟨z,_,rfl⟩; exact cost_low _ _)

private lemma env_le {S : Set ℝ} {z : ℝ} (hz : z ∈ S) (y : ℝ) : env S y ≤ cost y z :=
  csInf_le ⟨y/2, by rintro _ ⟨z,_,rfl⟩; exact cost_low _ _⟩ ⟨z,hz,rfl⟩

private lemma env_on {S : Set ℝ} {z : ℝ} (hz : z ∈ S) : env S z = z/2 :=
  le_antisymm (by simpa [cost] using env_le hz z) (env_low _ ⟨_,hz⟩ _)

private lemma attained {S : Set ℝ} (hS : IsCompact S) (hs : S.Nonempty) (y : ℝ) :
    ∃ z ∈ S, env S y = cost y z := by
  obtain ⟨z,hz,hm⟩ := hS.exists_isMinOn hs (f := cost y) (by unfold cost; fun_prop)
  refine ⟨z,hz,le_antisymm (env_le hz _) (le_csInf (hs.image _) ?_)⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hm hv

private lemma env_lip {S : Set ℝ} (hS : IsCompact S) (hs : S.Nonempty) : LipschitzWith 1 (env S) := by
  apply LipschitzWith.of_le_add
  intro x y
  obtain ⟨z,hz,he⟩ := attained hS hs y
  have h := env_le hz x
  rw [he, Real.dist_eq]
  dsimp [cost] at *
  linarith [abs_sub_le x y z]

private lemma env_unit {S : Set ℝ} (hS : IsCompact S) (hs : S.Nonempty) (hn : volume S = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), |deriv (env S) x| = 1 := by
  filter_upwards [(env_lip hS hs).ae_differentiableAt (μ := (volume : Measure ℝ)),
    (ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hn) : ∀ᵐ x ∂volume, x ∉ S)] with x hd hout
  obtain ⟨z,hz,he⟩ := attained hS hs x
  have hxz : x ≠ z := fun h => hout (h ▸ hz)
  have hm : IsLocalMin (fun y => cost y z - env S y) x := by
    apply Filter.Eventually.of_forall
    intro y
    change cost x z - env S x ≤ cost y z - env S y
    rw [he, sub_self]
    exact sub_nonneg.mpr (env_le hz y)
  have hc := (hasDerivAt_abs (sub_ne_zero.mpr hxz)).comp x ((hasDerivAt_id x).sub_const z)
  have hder : HasDerivAt (fun y => cost y z - env S y)
      ((SignType.sign (x-z) : ℝ) - deriv (env S) x) x := by
    simpa [cost, Function.comp_def, Pi.sub_def] using! (hc.const_add (z/2)).sub hd.hasDerivAt
  have hsg := hder.deriv.symm.trans hm.deriv_eq_zero
  have hv : deriv (env S) x = (SignType.sign (x-z) : ℝ) := by linarith
  rw [hv]
  rcases lt_or_gt_of_ne hxz with h | h
  · simp [sign_neg (sub_neg.mpr h)]
  · simp [sign_pos (sub_pos.mpr h)]

private def grid : Set ℝ := range (fun n : ℕ => (n : ℝ)⁻¹) ∪ range (fun n : ℕ => -(n : ℝ)⁻¹)

private lemma grid_compact : IsCompact grid := by
  have hp := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range
  have hm := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.isCompact_insert_range
  have hz : (0 : ℝ) ∈ range (fun n : ℕ => (n : ℝ)⁻¹) := ⟨0,by simp⟩
  have hn : (0 : ℝ) ∈ range (fun n : ℕ => -(n : ℝ)⁻¹) := ⟨0,by simp⟩
  simpa [grid, insert_eq_of_mem hz, insert_eq_of_mem hn, Function.comp_def] using hp.union hm

private lemma grid_count : grid.Countable := (countable_range _).union (countable_range _)
private lemma grid_zero : (0 : ℝ) ∈ grid := Or.inl ⟨0,by simp⟩

private lemma approx_pos (x : ℝ) (hx : 0 < x) :
    ∃ n : ℕ, |x - (n : ℝ)⁻¹| ≤ x^2 := by
  let n := ⌈x⁻¹⌉₊
  have h₁ : x⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
  have h₂ : (n : ℝ) < x⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp : 0 < (n : ℝ) := (inv_pos.mpr hx).trans_le h₁
  have h₃ : (n : ℝ)⁻¹ ≤ x := (inv_le_comm₀ hp hx).mpr h₁
  refine ⟨n, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h₃)]
  have ht : (n : ℝ)*x < 1 + x := by
    calc _ < (x⁻¹+1)*x := mul_lt_mul_of_pos_right h₂ hx
         _ = _ := by field_simp
  have hn : 1 ≤ (n : ℝ)*x := (inv_le_iff_one_le_mul₀ hx).mp h₁
  have := mul_le_mul_of_nonneg_right hn hx.le
  apply (le_of_mul_le_mul_right _ hp)
  field_simp
  nlinarith

private lemma grid_approx (x : ℝ) : ∃ t ∈ grid, |x-t| ≤ x^2 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · obtain ⟨n,hn⟩ := approx_pos (-x) (neg_pos.mpr h)
    refine ⟨-(n : ℝ)⁻¹, Or.inr ⟨n,rfl⟩, ?_⟩
    rw [show x - -(n : ℝ)⁻¹ = -(-x - (n : ℝ)⁻¹) by ring, abs_neg]
    simpa using hn
  · exact ⟨0,grid_zero,by simp⟩
  · obtain ⟨n,hn⟩ := approx_pos x h
    exact ⟨_,Or.inl ⟨n,rfl⟩,hn⟩

private lemma enlarged_null (S : Set ℝ) (hs : volume S = 0) : volume (S + grid) = 0 := by
  have hc : S + grid ⊆ ⋃ t ∈ grid, ((fun x : ℝ => x + t) '' S) := by
    rintro _ ⟨x,hx,t,ht,rfl⟩
    exact mem_iUnion₂.mpr ⟨t,ht,x,hx,rfl⟩
  apply measure_mono_null hc
  apply (measure_biUnion_null_iff grid_count).mpr
  intro t _
  have he : (fun x : ℝ => x+t) '' S = (fun x : ℝ => x + (-t)) ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩; simpa using hw
    · intro hy; exact ⟨y+(-t),hy,by ring⟩
  rw [he, measure_preimage_add_right, hs]

private lemma env_half {S : Set ℝ} {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (env (S + grid)) (1/2) x := by
  let D := S + grid
  have hxd : x ∈ D := ⟨x,hx,0,grid_zero,add_zero _⟩
  have err (y : ℝ) : |env D y - env D x - (y-x)*(1/2)| ≤ 2 * |y-x|^2 := by
    obtain ⟨t,ht,ha⟩ := grid_approx (y-x)
    have hzt : x+t ∈ D := ⟨x,hx,t,ht,rfl⟩
    have hu := env_le hzt y
    have hl := env_low D ⟨x,hxd⟩ y
    rw [env_on hxd]
    have he : y-(x+t) = (y-x)-t := by ring
    dsimp [cost] at hu
    rw [he] at hu
    rw [abs_of_nonneg (by linarith : 0 ≤ env D y - x/2 - (y-x)*(1/2)), sq_abs]
    linarith [neg_abs_le ((y-x)-t)]
  rw [hasDerivAt_iff_tendsto]
  apply squeeze_zero (fun y => by positivity) (g := fun y => 2 * |y-x|)
  · intro y
    simp only [Real.norm_eq_abs, smul_eq_mul]
    by_cases he : y = x
    · simp [he]
    · have hp : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr he)
      rw [inv_mul_le_iff₀ hp]
      nlinarith [err y]
  · simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_id.sub_const x).abs : Tendsto _ (𝓝 x) _)

private def evenDigit {b : ℕ} (a : Fin b) : Fin (2*b) := ⟨2*a.val, by omega⟩
private def enc {b : ℕ} (s : ℕ → Fin b) : ℝ := Real.ofDigits (fun i => evenDigit (s i))
private def dust (b : ℕ) : Set ℝ := range (@enc b)

private lemma dust_compact (b : ℕ) : IsCompact (dust b) := by
  apply isCompact_range
  unfold enc
  exact Real.continuous_ofDigits.comp (continuous_pi fun i => (continuous_of_discreteTopology (f := @evenDigit b)).comp (continuous_apply i))

private lemma enc_rec {b : ℕ} (hb : 0 < b) (s : ℕ → Fin b) :
    (2*b : ℝ) * enc s - 2 * (s 0 : ℝ) = enc (fun i => s (i+1)) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun i => evenDigit (s i)) 1
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, pow_one, evenDigit,
    Nat.cast_mul, Nat.cast_ofNat] at h
  change (2*(b:ℝ)) * Real.ofDigits (fun i => evenDigit (s i)) - 2 * (s 0 : ℝ) = _
  change (2*(b:ℝ)) * enc s - 2*(s 0 : ℝ) = enc (fun i => s (i+1))
  change enc s = 2*(s 0 : ℝ)*(2*(b:ℝ))⁻¹ + (2*(b:ℝ))⁻¹*enc (fun i => s (i+1)) at h
  rw [h]
  have hb' : (b:ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma dust_null (b : ℕ) (hb : 0 < b) : volume (dust b) = 0 := by
  let B : ℝ := 2*b
  have hB : 0 < B := by dsimp [B]; positivity
  let E (a : Fin b) := (fun x : ℝ => B*x - 2*(a:ℝ)) ⁻¹' dust b
  have cover : dust b ⊆ ⋃ a, E a := by
    rintro _ ⟨s,rfl⟩
    apply mem_iUnion.mpr
    exact ⟨s 0, (show B*enc s - 2*(s 0 : ℝ) ∈ dust b from ⟨_, (enc_rec hb s).symm⟩)⟩
  have volE (a : Fin b) : volume (E a) = ENNReal.ofReal B⁻¹ * volume (dust b) := by
    change volume ((B * ·) ⁻¹' ((fun x : ℝ => x + -(2*(a:ℝ))) ⁻¹' dust b)) = _
    rw [Real.volume_preimage_mul_left hB.ne', abs_of_pos (inv_pos.mpr hB), measure_preimage_add_right]
  have hm := (measure_mono cover).trans (measure_iUnion_fintype_le volume E)
  simp only [volE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have hf := (dust_compact b).measure_ne_top (μ := (volume : Measure ℝ))
  have hfin : (b : ℝ≥0∞) * (ENNReal.ofReal B⁻¹ * volume (dust b)) ≠ ⊤ := by finiteness
  have ht := (ENNReal.toReal_le_toReal hf hfin).mpr hm
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hB.le)] at ht
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hh : (b:ℝ)* B⁻¹ = 1/2 := by dsimp [B]; field_simp
  rw [← mul_assoc, hh] at ht
  exact ((ENNReal.toReal_eq_zero_iff _).mp (by linarith [ENNReal.toReal_nonneg (a := volume (dust b))] : (volume (dust b)).toReal = 0)).resolve_right hf

private lemma enc_sep_one {b : ℕ} (hb : 0 < b) (s t : ℕ → Fin b) (n : ℕ)
    (he : ∀ i < n, s i = t i) (hlt : s n < t n) :
    ((2*(b:ℝ)) ^ (n+1))⁻¹ ≤ enc t - enc s := by
  let u i := evenDigit (s i)
  let v i := evenDigit (t i)
  have hs := Real.ofDigits_eq_sum_add_ofDigits u (n+1)
  have ht := Real.ofDigits_eq_sum_add_ofDigits v (n+1)
  rw [Finset.sum_range_succ] at hs ht
  have hp : (∑ i ∈ Finset.range n, Real.ofDigitsTerm u i) =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm v i :=
    Finset.sum_congr rfl fun i hi => by simp [Real.ofDigitsTerm,u,v,he i (Finset.mem_range.mp hi)]
  rw [hp] at hs
  change _ ≤ Real.ofDigits v - Real.ofDigits u
  rw [ht,hs]
  have hd : (s n : ℝ) + 1 ≤ (t n : ℝ) := by exact_mod_cast (show (s n).val + 1 ≤ (t n).val from hlt)
  have hz := Real.ofDigits_nonneg (fun i => v (i+(n+1)))
  have ho := Real.ofDigits_le_one (fun i => u (i+(n+1)))
  simp only [Real.ofDigitsTerm,u,v,evenDigit,Nat.cast_mul,Nat.cast_ofNat]
  let w : ℝ := ((2*(b:ℝ))^(n+1))⁻¹
  have hw : 0 ≤ w := by positivity
  apply sub_nonneg.mp
  dsimp [w] at hw
  simp only [u,v,evenDigit] at hz ho
  nlinarith only [mul_nonneg (show 0 ≤ (t n : ℝ) - (s n : ℝ) - 1 by linarith) hw,
    mul_nonneg hz hw, mul_nonneg (sub_nonneg.mpr ho) hw]

private lemma enc_sep {b : ℕ} (hb : 0 < b) (s t : ℕ → Fin b) (n : ℕ)
    (he : ∀ i < n, s i = t i) (hne : s n ≠ t n) :
    ((2*(b:ℝ)) ^ (n+1))⁻¹ ≤ |enc s - enc t| := by
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (enc_sep_one hb s t n he hl).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (enc_sep_one hb t s n (fun i hi => (he i hi).symm) hl).trans (le_abs_self _)

private lemma first_diff {b : ℕ} {s t : ℕ → Fin b} (hne : s ≠ t) :
    ∃ n, (∀ i < n, s i = t i) ∧ s n ≠ t n := by
  classical
  have h : ∃ i, s i ≠ t i := Function.ne_iff.mp hne
  exact ⟨Nat.find h, fun i hi => not_not.mp (Nat.find_min h hi), Nat.find_spec h⟩

private lemma enc_inj {b : ℕ} (hb : 0 < b) : Function.Injective (@enc b) := by
  intro s t he
  by_contra hn
  obtain ⟨n,hh,ht⟩ := first_diff hn
  have hg := enc_sep hb s t n hh ht
  rw [he, sub_self, abs_zero] at hg
  have : 0 < ((2*(b:ℝ))^(n+1))⁻¹ := by positivity
  linarith

private lemma decode_bound {b : ℕ} (hb : 0 < b) {r : ℝ≥0} (hr : 0 < r)
    (hbpow : (2*(b:ℝ))^(r:ℝ) = (b:ℝ)) (s t : ℕ → Fin b) :
    |Real.ofDigits s - Real.ofDigits t| ≤ (b:ℝ) * |enc s - enc t|^(r:ℝ) := by
  by_cases h : s=t
  · subst t; simp [Real.zero_rpow (by exact_mod_cast hr.ne' : (r:ℝ) ≠ 0)]
  obtain ⟨n,he,hne⟩ := first_diff h
  have low := enc_sep hb s t n he hne
  have high := Real.abs_ofDigits_sub_ofDigits_le he
  have hpow := Real.rpow_le_rpow (by positivity) low r.coe_nonneg
  have hcast : 0 ≤ 2*(b:ℝ) := by positivity
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hcast, mul_comm (↑(n+1):ℝ) (r:ℝ),
    Real.rpow_mul_natCast hcast, hbpow] at hpow
  calc
    _ ≤ ((b:ℝ)^n)⁻¹ := high
    _ = (b:ℝ) * ((b:ℝ)^(n+1))⁻¹ := by
      have : (b:ℝ) ≠ 0 := by positivity
      field_simp
      exact pow_succ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma dim_dust {b : ℕ} (hb : 1 < b) {r : ℝ≥0} (hr : 0 < r)
    (hbpow : (2*(b:ℝ))^(r:ℝ) = (b:ℝ)) : (r : ℝ≥0∞) ≤ dimH (dust b) := by
  have hb' : 0 < b := by omega
  have : NeZero b := ⟨hb'.ne'⟩
  let g (x : ℝ) := Real.ofDigits (Function.invFun (@enc b) x)
  have hg (s : ℕ → Fin b) : g (enc s) = Real.ofDigits s := by
    unfold g
    rw [Function.leftInverse_invFun (enc_inj hb') s]
  have hold : HolderOnWith (b:ℝ≥0) r g (dust b) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    rw [hg,hg,edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) r.coe_nonneg]
    have hh := ENNReal.ofReal_le_ofReal (decode_bound hb' hr hbpow s t)
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (b:ℝ)), ENNReal.ofReal_natCast, ENNReal.coe_natCast] using hh
  have hi : Icc (0:ℝ) 1 ⊆ g '' dust b := by
    intro x hx
    obtain ⟨s,_,hs⟩ := Real.ofDigits_SurjOn hb hx
    exact ⟨enc s, ⟨s,rfl⟩, (hg s).trans hs⟩
  have hI : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [← segment_eq_Icc zero_le_one]
    exact Real.dimH_segment zero_ne_one
  have he := (dimH_mono hi).trans (hold.dimH_image_le hr)
  rw [hI, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hr.ne')) (Or.inl ENNReal.coe_ne_top), one_mul] at he
  exact he

private abbrev exc (f : ℝ → ℝ) (ε : ℝ) :=
  {x : ℝ | DifferentiableAt ℝ f x ∧ ε < |deriv f x| ∧ |deriv f x| < 1-ε}

private abbrev vals (ε : ℝ) : Set ℝ≥0∞ :=
  {d | ∃ f : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzWith K f) ∧
    (∀ᵐ x ∂(volume : Measure ℝ), |deriv f x| = 1) ∧ d = dimH (exc f ε)}

private lemma lower (ε : ℝ) (hε : ε < 1/2) (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal ((n:ℝ)/(n+1)) ≤ sSup (vals ε) := by
  let b : ℕ := 2^n
  have hb : 1 < b := one_lt_pow₀ (by decide) hn.ne'
  let r : ℝ≥0 := ⟨(n:ℝ)/(n+1), by positivity⟩
  have hr : 0 < r := by change 0 < (n:ℝ)/(n+1); positivity
  have hbpow : (2*(b:ℝ))^(r:ℝ) = (b:ℝ) := by
    have hB : 2*(b:ℝ) = (2:ℝ)^(n+1) := by simp [b,pow_succ, mul_comm]
    rw [hB, ← Real.rpow_natCast_mul (by norm_num)]
    have he : (↑(n+1):ℝ) * (r:ℝ) = n := by
      change ((n+1:ℕ):ℝ) * ((n:ℝ)/(n+1)) = n
      push_cast
      field_simp
    rw [he, Real.rpow_natCast]
    simp [b]
  have hd := dim_dust hb hr hbpow
  let S := dust b
  have hs : S.Nonempty := ⟨enc (fun _ => (⟨0, by omega⟩ : Fin b)), _, rfl⟩
  let D := S + grid
  have hD : D.Nonempty := hs.add ⟨_,grid_zero⟩
  have hc : IsCompact D := (dust_compact b).add grid_compact
  have hsub : S ⊆ exc (env D) ε := by
    intro x hx
    have hf := env_half hx
    refine ⟨hf.differentiableAt, ?_⟩
    rw [hf.deriv, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact ⟨hε,by linarith⟩
  have hv : dimH (exc (env D) ε) ∈ vals ε :=
    ⟨_,⟨1,env_lip hc hD⟩,env_unit hc hD (enlarged_null S (dust_null b (by omega))),rfl⟩
  have he : ENNReal.ofReal ((n:ℝ)/(n+1)) = (r:ℝ≥0∞) := by
    exact @ENNReal.ofReal_coe_nnreal r
  rw [he]
  exact hd.trans ((dimH_mono hsub).trans (le_sSup hv))

private theorem result (ε : ℝ) :
    sSup (vals ε) = if ε < 1/2 then 1 else 0 := by
  split_ifs with he
  · apply le_antisymm
    · apply sSup_le
      rintro d ⟨f,_,_,rfl⟩
      exact (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
    · have hlim := (ENNReal.continuous_ofReal.tendsto 1).comp (tendsto_natCast_div_add_atTop (1:ℝ))
      have hl : ENNReal.ofReal 1 ≤ sSup (vals ε) := le_of_tendsto hlim
        (Filter.eventually_atTop.mpr ⟨1,fun n hn => lower ε he n (by omega)⟩)
      simpa using hl
  · apply le_antisymm _ bot_le
    apply sSup_le
    rintro d ⟨f,_,_,rfl⟩
    have hz : exc f ε = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_,ha,hb⟩
      linarith
    simp [hz]

end OMA.Mo474556

theorem OMA.solution : type_of% @OMA.S_mo_474556.main := by
  intro ε _
  exact OMA.Mo474556.result ε
