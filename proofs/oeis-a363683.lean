import OMAStatements.S_oeis_a363683


open Filter Set
open scoped Topology

namespace OMA.DecimalPowers

/-- A positive multiple brings both coordinates within ε of integers. -/
theorem simultaneous_return (x y ε : ℝ) (hε : 0 < ε) :
    ∃ e : ℕ, 0 < e ∧ ∃ a b : ℤ,
      |(e : ℝ)*x-a| < ε ∧ |(e : ℝ)*y-b| < ε := by
  let u (n : ℕ) : ℝ × ℝ := (Int.fract (n*x), Int.fract (n*y))
  have hu (n : ℕ) : u n ∈ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
     ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  obtain ⟨w, _, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).isSeqCompact hu
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  have H := hN (N+1) (by omega) N le_rfl
  rw [Prod.dist_eq, max_lt_iff] at H
  have hn : φ N < φ (N+1) := hφ (by omega)
  refine ⟨φ (N+1)-φ N, by omega, ⌊(φ (N+1):ℝ)*x⌋-⌊(φ N:ℝ)*x⌋,
    ⌊(φ (N+1):ℝ)*y⌋-⌊(φ N:ℝ)*y⌋, ?_, ?_⟩
  · convert H.1 using 1 <;> first | rfl |
      simp only [Function.comp_apply, u, Real.dist_eq, Int.fract, Nat.cast_sub hn.le, Int.cast_sub]
      ring_nf
  · convert H.2 using 1 <;> first | rfl |
      simp only [Function.comp_apply, u, Real.dist_eq, Int.fract, Nat.cast_sub hn.le, Int.cast_sub]
      ring_nf

end OMA.DecimalPowers



open Filter Set
open scoped Topology

namespace OMA.A363683

def Hit (x y : ℝ) : Prop := ∃ (i j : ℤ) (d : ℕ), 1 ≤ d ∧ d ≤ 9 ∧
  (i:ℝ) + Real.logb 10 (d:ℝ) ≤ x ∧ x < (i:ℝ) + Real.logb 10 ((d+1:ℕ):ℝ) ∧
  (j:ℝ) + Real.logb 10 (d:ℝ) ≤ y ∧ y < (j:ℝ) + Real.logb 10 ((d+1:ℕ):ℝ)

private theorem sampled (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (T : ℝ) (hT : 0 < T) :
    ∃ m : ℕ → ℕ, (∀ᶠ n in atTop, 0 < m n) ∧
      Tendsto (fun n => (m n:ℝ)*h n) atTop (𝓝 T) := by
  let m (n : ℕ) := ⌊T / h n⌋₊
  have h1 (n) : (m n:ℝ)*h n ≤ T :=
    (le_div_iff₀ (hh n)).mp (Nat.floor_le (div_nonneg hT.le (hh n).le))
  have h2 (n) : T < ((m n:ℝ) + 1)*h n :=
    (div_lt_iff₀ (hh n)).mp (Nat.lt_floor_add_one _)
  have hc : Tendsto (fun n => (m n:ℝ)*h n) atTop (𝓝 T) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => T-h n) atTop (𝓝 T) by simpa using tendsto_const_nhds.sub hh0)
      tendsto_const_nhds (fun n => ?_) h1
    linarith [h2 n]
  refine ⟨m, ?_, hc⟩
  filter_upwards [hc.eventually_const_lt hT] with n hn
  exact Nat.pos_of_ne_zero fun he => by simp [he] at hn

theorem opposite_cross_of_diagonal
    (diag : ∀ {s : ℝ}, 0 < s → s < 1 → ∃ (r : ℕ) (i : ℤ) (d : ℕ),
      (r = 1 ∨ r = 4) ∧ 1 ≤ d ∧ d ≤ 9 ∧ (i : ℝ) + Real.logb 10 (d:ℝ) < (r:ℝ)*s ∧
        (r:ℝ)*s < (i:ℝ) + Real.logb 10 ((d+1:ℕ):ℝ))
    (u v : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, v n < 0)
    (hu0 : Tendsto u atTop (𝓝 0)) (hv0 : Tendsto v atTop (𝓝 0)) :
    ∃ n m : ℕ, 0 < m ∧ Hit (m*u n) (m*v n) := by
  let h (n : ℕ) := u n - v n
  let w (n : ℕ) := u n / h n
  have hh n : 0 < h n := sub_pos.mpr (lt_of_lt_of_le (hv n) (hu n))
  have hw n : w n ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hu n) (hh n).le, (div_le_one (hh n)).mpr (by simp [h, (hv n).le])⟩
  obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.isSeqCompact hw
  have hh0 : Tendsto (h ∘ φ) atTop (𝓝 0) := by
    simpa [h, Function.comp_def] using (hu0.sub hv0).comp hφ.tendsto_atTop
  have sampleRay (T : ℝ) (hT : 0 < T) : ∃ m : ℕ → ℕ,
      (∀ᶠ n in atTop, 0 < m n) ∧
      Tendsto (fun n => (m n:ℝ)*u (φ n)) atTop (𝓝 (T*s)) ∧
      Tendsto (fun n => (m n:ℝ)*v (φ n)) atTop (𝓝 (T*(s-1))) := by
    obtain ⟨m, hm, hmh⟩ := sampled (h ∘ φ) (fun n => hh _) hh0 T hT
    refine ⟨m, hm, ?_, ?_⟩
    · apply (hmh.mul hlim).congr
      intro n
      dsimp [w, Function.comp_def]
      field_simp [(hh (φ n)).ne']
    · apply (hmh.mul (hlim.sub (tendsto_const_nhds (x := (1:ℝ))))).congr
      intro n
      dsimp [w, Function.comp_def]
      field_simp [(hh (φ n)).ne']
      dsimp [h]
      ring
  have l2 : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) (by norm_num)
  have u2 : Real.logb 10 2 < 1 := by
    simpa [Real.logb_self_eq_one (by norm_num : (1:ℝ)<10)] using (Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<10))
  have l9 : 0 < Real.logb 10 9 := Real.logb_pos (by norm_num) (by norm_num)
  have u9 : Real.logb 10 9 < 1 := by
    simpa [Real.logb_self_eq_one (by norm_num : (1:ℝ)<10)] using (Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num : (0:ℝ)<9) (by norm_num : (9:ℝ)<10))
  rcases hs.1.eq_or_lt with hs0 | hs0
  · subst s
    let T := 1 - Real.logb 10 2 / 2
    obtain ⟨m, hm, hx, hy⟩ := sampleRay T (by dsimp [T]; linarith)
    have e1 := hx.eventually_lt_const (show T*0 < Real.logb 10 2 by simpa)
    have e2 := hy.eventually_const_lt (show -1 < T*(0-1) by dsimp [T]; linarith)
    have e3 := hy.eventually_lt_const (show T*(0-1) < -1+Real.logb 10 2 by dsimp [T]; linarith)
    obtain ⟨n, hm', h1, h2, h3⟩ := (hm.and (e1.and (e2.and e3))).exists
    refine ⟨φ n, m n, hm', 0, -1, 1, by decide, by decide, ?_⟩
    norm_num at *
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hu _), h1, h2.le, h3⟩
  rcases hs.2.eq_or_lt with hs1 | hs1
  · subst s
    let T := (1+Real.logb 10 9) / 2
    obtain ⟨m, hm, hx, hy⟩ := sampleRay T (by dsimp [T]; linarith)
    have e1 := hx.eventually_const_lt (show Real.logb 10 9 < T*1 by dsimp [T]; linarith)
    have e2 := hx.eventually_lt_const (show T*1 < 1 by dsimp [T]; linarith)
    have e3 := hy.eventually_const_lt (show -1+Real.logb 10 9 < T*(1-1) by linarith)
    obtain ⟨n, hm', h1, h2, h3⟩ := (hm.and (e1.and (e2.and e3))).exists
    refine ⟨φ n, m n, hm', 0, -1, 9, by decide, by decide, ?_⟩
    norm_num at *
    exact ⟨h1.le, h2, h3.le, mul_neg_of_pos_of_neg (by exact_mod_cast hm') (hv _)⟩
  obtain ⟨r,i,d,hr,hd,hd',h1,h2⟩ := diag hs0 hs1
  obtain ⟨m,hm,hx,hy⟩ := sampleRay r (by rcases hr with rfl | rfl <;> norm_num)
  have h3 : ((i-r:ℤ):ℝ)+Real.logb 10 d < (r:ℝ)*(s-1) := by push_cast; linarith
  have h4 : (r:ℝ)*(s-1) < ((i-r:ℤ):ℝ)+Real.logb 10 ((d+1:ℕ):ℝ) := by push_cast at *; linarith
  obtain ⟨n,hm',hx1,hx2,hy1,hy2⟩ := (hm.and ((hx.eventually_const_lt h1).and
    ((hx.eventually_lt_const h2).and ((hy.eventually_const_lt h3).and (hy.eventually_lt_const h4))))).exists
  exact ⟨φ n, m n, hm', i, i-r, d, hd, hd', hx1.le, hx2, hy1.le, hy2⟩

end OMA.A363683



namespace OMA.A363683

/-- Every interior diagonal point on the decimal log scale has a multiple
strictly inside a leading-digit interval. At a boundary use the fourth power. -/
theorem diagonal {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ (r : ℕ) (i : ℤ) (d : ℕ), (r = 1 ∨ r = 4) ∧ 1 ≤ d ∧ d ≤ 9 ∧
      (i : ℝ) + Real.logb 10 (d : ℝ) < (r : ℝ)*s ∧
      (r : ℝ)*s < (i : ℝ) + Real.logb 10 ((d+1 : ℕ) : ℝ) := by
  have hb : (1:ℝ) < 10 := by norm_num
  have last : s < Real.logb 10 ((10 : ℕ) : ℝ) := by
    simpa [Real.logb_self_eq_one hb] using hs'
  let P (x : ℕ) := s < Real.logb 10 (x : ℝ)
  have hex : ∃ x, P x := ⟨10,last⟩
  let j := Nat.find hex
  have hj : P j := Nat.find_spec hex
  have hjmax : j ≤ 10 := Nat.find_min' hex last
  have hjmin : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> simp_all [P] <;> linarith
  let d := j-1
  have hpred : d+1=j := by dsimp [d]; omega
  have hd : 1 ≤ d := by omega
  have hd' : d ≤ 9 := by omega
  have hle : Real.logb 10 (d:ℝ) ≤ s := le_of_not_gt
    (Nat.find_min hex (by change d<j; omega))
  by_cases he : Real.logb 10 (d:ℝ) = s
  · have hd2 : 2 ≤ d := by
      by_contra! h
      have : d=1 := by omega
      simp [this] at he
      linarith
    have table : ∀ a : Fin 10, 2 ≤ a.val → ∃ (i : Fin 4) (e : Fin 10),
        1 ≤ e.val ∧ 10^i.val * e.val < a.val^4 ∧ a.val^4 < 10^i.val * (e.val+1) := by
      decide
    obtain ⟨i,e,he',hlo,hhi⟩ := table ⟨d,by omega⟩ hd2
    change 10^i.val * e.val < d^4 at hlo
    change d^4 < 10^i.val * (e.val+1) at hhi
    have hepos : (0:ℝ) < e.val := by exact_mod_cast he'
    have hdpos : (0:ℝ) < d := by exact_mod_cast hd
    have lower := Real.logb_lt_logb hb
      (show (0:ℝ) < 10^i.val * e.val by positivity)
      (show (10:ℝ)^i.val*e.val < (d:ℝ)^4 by exact_mod_cast hlo)
    have upper := Real.logb_lt_logb hb (show 0 < (d:ℝ)^4 by positivity)
      (show (d:ℝ)^4 < (10:ℝ)^i.val*((e.val+1 : ℕ):ℝ) by exact_mod_cast hhi)
    rw [Real.logb_mul (by positivity) hepos.ne'] at lower
    rw [Real.logb_mul (by positivity) (by positivity)] at upper
    simp only [Real.logb_pow,Real.logb_self_eq_one hb,mul_one,he] at lower upper
    exact ⟨4,(i.val:ℤ),e.val,Or.inr rfl,he',by omega,
      by exact_mod_cast lower,by exact_mod_cast upper⟩
  · refine ⟨1,0,d,Or.inl rfl,hd,hd',?_,?_⟩
    · simpa using lt_of_le_of_ne hle he
    · simpa [hpred] using (show s < Real.logb 10 (↑(d+1):ℝ) by simpa [hpred] using hj)

end OMA.A363683


namespace OMA.A363683
open Filter Set
open scoped Topology

private theorem hit_swap {x y : ℝ} (h : Hit x y) : Hit y x := by
  obtain ⟨i,j,d,hd,hd',h1,h2,h3,h4⟩ := h
  exact ⟨j,i,d,hd,hd',h3,h4,h1,h2⟩

private theorem hit_add {x y : ℝ} (h : Hit x y) (a b : ℤ) : Hit (x+a) (y+b) := by
  obtain ⟨i,j,d,hd,hd',h1,h2,h3,h4⟩ := h
  push_cast at h2 h4
  exact ⟨i+a,j+b,d,hd,hd', by push_cast; linarith, by push_cast; linarith,
    by push_cast; linarith, by push_cast; linarith⟩

/-- Arbitrary real rotations on the decimal logarithmic circle have a positive
simultaneous multiple in a common half-open leading-digit interval. -/
theorem same_decimal (x y : ℝ) : ∃ e : ℕ, 0 < e ∧ Hit (e*x) (e*y) := by
  by_contra! hbad
  have hb : (1:ℝ)<10 := by norm_num
  have l2 : 0 < Real.logb 10 2 := Real.logb_pos hb (by norm_num)
  have l9 : Real.logb 10 9 < 1 := by
    simpa [Real.logb_self_eq_one hb] using
      Real.logb_lt_logb hb (by norm_num : (0:ℝ)<9) (by norm_num : (9:ℝ)<10)
  let c := min (Real.logb 10 2) (1 - Real.logb 10 9)
  have hc : 0 < c := lt_min l2 (by linarith)
  let δ (n : ℕ) := c / (n+1:ℝ)
  have hδ (n : ℕ) : 0 < δ n := div_pos hc (by positivity)
  have hδc (n : ℕ) : δ n ≤ c := div_le_self hc.le (by norm_num)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
      apply tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith)
      exact tendsto_natCast_atTop_atTop
    simpa [δ,div_eq_mul_inv] using
      (tendsto_const_nhds (x:=c)).mul
        (tendsto_inv_atTop_zero.comp hnat)
  choose e he a b ha hb' using fun n => OMA.DecimalPowers.simultaneous_return x y (δ n) (hδ n)
  let A (n : ℕ) := (e n:ℝ)*x-a n
  let B (n : ℕ) := (e n:ℝ)*y-b n
  have hA n : |A n| < δ n := ha n
  have hB n : |B n| < δ n := hb' n
  have impossible (n m : ℕ) (hm : 0 < m) (h : Hit (m*A n) (m*B n)) : False := by
    apply hbad (m*e n) (Nat.mul_pos hm (he n))
    convert hit_add h ((m:ℤ)*a n) ((m:ℤ)*b n) using 1 <;> dsimp [A,B] <;> push_cast <;> ring
  have no (n) : ¬ Hit (A n) (B n) := fun h => impossible n 1 (by decide) (by simpa using h)
  have hpos n : 0 ≤ max (A n) (B n) := by
    by_contra! hn
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
    have h3 := (abs_lt.mp (hA n)).1
    have h4 := (abs_lt.mp (hB n)).1
    have h5 : δ n ≤ 1-Real.logb 10 9 := le_trans (hδc _) (min_le_right _ _)
    apply no n
    refine ⟨-1,-1,9,by decide,by decide,?_⟩
    norm_num [Real.logb_self_eq_one hb]
    exact ⟨by linarith,h1,by linarith,h2⟩
  have hneg n : min (A n) (B n) < 0 := by
    by_contra! hn
    obtain ⟨h1,h2⟩ := le_min_iff.mp hn
    have h3 := (abs_lt.mp (hA n)).2
    have h4 := (abs_lt.mp (hB n)).2
    have h5 : δ n ≤ Real.logb 10 2 := le_trans (hδc _) (min_le_left _ _)
    apply no n
    refine ⟨0,0,1,by decide,by decide,?_⟩
    norm_num
    exact ⟨h1,by linarith,h2,by linarith⟩
  have squeeze (f : ℕ → ℝ) (hf : ∀ n, |f n| < δ n) : Tendsto f atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto (fun n => -δ n) atTop (𝓝 0) by simpa using hδ0.neg)
      hδ0 (fun n => (abs_lt.mp (hf n)).1.le) (fun n => (abs_lt.mp (hf n)).2.le)
  have hA0 := squeeze A hA
  have hB0 := squeeze B hB
  obtain ⟨n,m,hm,hh⟩ := opposite_cross_of_diagonal (@diagonal)
    (fun n => max (A n) (B n)) (fun n => min (A n) (B n)) hpos hneg
    (by simpa using hA0.max hB0) (by simpa using hA0.min hB0)
  apply impossible n m hm
  rcases le_total (A n) (B n) with H | H
  · exact hit_swap (by simpa [max_eq_right H,min_eq_left H] using hh)
  · simpa [max_eq_left H,min_eq_right H] using hh

end OMA.A363683
open OMA.S_oeis_a363683

namespace OMA.A363683Digits

lemma digit_interval {x d j : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9)
    (lo : d * 10^j ≤ x) (hi : x < (d+1)*10^j) : initialDigit x = d := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, mul_one] at lo hi
    have : x = d := by omega
    subst x
    simp [initialDigit, Nat.digits_of_lt 10 d (by omega) (by omega)]
  | succ j ih =>
    simp only [pow_succ, ← Nat.mul_assoc] at lo hi
    have h₁ : d * 10^j ≤ x/10 := by omega
    have h₂ : x/10 < (d+1) * 10^j := by omega
    have hdiv : 0 < x/10 := (Nat.mul_pos hd (by positivity : 0 < 10^j)).trans_le h₁
    have hl : (Nat.digits 10 (x/10)).reverse ≠ [] := by
      simp [Nat.digits_ne_nil_iff_ne_zero.mpr hdiv.ne']
    have step := ih h₁ h₂
    unfold initialDigit at step ⊢
    rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (by omega : 0 < x), List.reverse_cons]
    cases hh : (Nat.digits 10 (x/10)).reverse with
    | nil => exact (hl hh).elim
    | cons a l => simpa [hh] using step

lemma of_log_interval {a e d : ℕ} {i : ℤ} (ha : 0 < a) (hd : 1 ≤ d) (hd' : d ≤ 9)
    (lo : (i:ℝ) + Real.logb 10 d ≤ e * Real.logb 10 a)
    (hi : (e:ℝ) * Real.logb 10 a < i + Real.logb 10 ((d:ℝ)+1)) :
    initialDigit (a^e) = d := by
  have hb : (1:ℝ) < 10 := by norm_num
  have hn : 0 ≤ (e:ℝ) * Real.logb 10 a := mul_nonneg (by positivity) (Real.logb_nonneg hb (by exact_mod_cast ha))
  have hdlog : Real.logb 10 ((d:ℝ)+1) ≤ 1 := by
    calc
      _ ≤ Real.logb 10 10 := Real.logb_le_logb_of_le hb (by positivity) (by exact_mod_cast (show d+1 ≤ 10 by omega))
      _ = 1 := Real.logb_self_eq_one hb
  have hi₀ : 0 ≤ i := by
    by_contra! h
    have : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    linarith
  lift i to ℕ using hi₀
  push_cast at lo hi
  apply digit_interval hd hd' (j:=i)
  · have h := (Real.logb_le_logb hb (by positivity : 0 < (d:ℝ)*10^i) (by positivity : 0 < (a:ℝ)^e)).mp (by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hb]
      linarith)
    exact_mod_cast h
  · have h := (Real.logb_lt_logb_iff hb (by positivity : 0 < (a:ℝ)^e) (by positivity : 0 < ((d:ℝ)+1)*10^i)).mp (by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hb]
      linarith)
    exact_mod_cast h

lemma finish
    (H : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → ∃ (e : ℕ) (i j : ℤ) (d : ℕ), 0 < e ∧ 1 ≤ d ∧ d ≤ 9 ∧
      i + Real.logb 10 d ≤ e*α ∧ e*α < i + Real.logb 10 ((d:ℝ)+1) ∧
      j + Real.logb 10 d ≤ e*β ∧ e*β < j + Real.logb 10 ((d:ℝ)+1)) :
    ∀ i : ℕ, 1 ≤ i → 0 < sequence i := by
  have hp (n : ℕ) : 0 < (antidiagonalPair n).1 ∧ 0 < (antidiagonalPair n).2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      simp only [antidiagonalPair]
      split <;> simp_all
      omega
  intro i _
  obtain ⟨ha,hb⟩ := hp (i-1)
  let p := antidiagonalPair (i-1)
  change 0 < p.1 at ha
  change 0 < p.2 at hb
  have h₁ := Real.logb_nonneg (by norm_num : (1:ℝ)<10) (by exact_mod_cast ha : 1 ≤ (p.1:ℝ))
  have h₂ := Real.logb_nonneg (by norm_num : (1:ℝ)<10) (by exact_mod_cast hb : 1 ≤ (p.2:ℝ))
  obtain ⟨e,j,k,d,he,hd,hd',h₃,h₄,h₅,h₆⟩ := H _ _ h₁ h₂
  have hex : ∃ e : ℕ, 0 < e ∧ initialDigit (p.1^e) = initialDigit (p.2^e) :=
    ⟨e,he,(of_log_interval ha hd hd' h₃ h₄).trans (of_log_interval hb hd hd' h₅ h₆).symm⟩
  change (0 : ℤ) < array p.1 p.2
  simp only [array, dif_pos hex]
  exact_mod_cast (Nat.find_spec hex).1

end OMA.A363683Digits
theorem OMA.solution : type_of% @OMA.S_oeis_a363683.main := by
  apply OMA.A363683Digits.finish
  intro x y _ _
  obtain ⟨e,he,i,j,d,hd,hd',h1,h2,h3,h4⟩ := OMA.A363683.same_decimal x y
  exact ⟨e,i,j,d,he,hd,hd',h1,by simpa using h2,h3,by simpa using h4⟩
