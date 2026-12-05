import OMAStatements.S_mo_322505

open OMA.S_mo_322505 Filter Finset MeasureTheory
open scoped BigOperators

namespace LogisticFiltering

private theorem scalar_likelihood (b : Bool) (x y d : ℝ) (hd : 0 ≤ d) (hxy : |x-y| ≤ d) :
    0 < likelihood b x ∧ likelihood b x ≤ 1 ∧
      likelihood b x ≤ Real.exp d*likelihood b y ∧
      likelihood b y ≤ Real.exp d*likelihood b x := by
  have localBound (u v : ℝ) (h : |u-v| ≤ d) :
      1/(1+Real.exp u) ≤ Real.exp d*(1/(1+Real.exp v)) := by
    have hu : 0 < 1+Real.exp u := by positivity
    have hv : 0 < 1+Real.exp v := by positivity
    rw [← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ hu hv).2
    have hE : Real.exp v ≤ Real.exp d*Real.exp u := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.mp h).1])
    have h1 : (1:ℝ) ≤ Real.exp d := Real.one_le_exp_iff.2 hd
    nlinarith only [hE,h1]
  have localData (u v : ℝ) (h : |u-v| ≤ d) :
      0 < 1/(1+Real.exp u) ∧ 1/(1+Real.exp u) ≤ 1 ∧
        1/(1+Real.exp u) ≤ Real.exp d*(1/(1+Real.exp v)) ∧
        1/(1+Real.exp v) ≤ Real.exp d*(1/(1+Real.exp u)) := by
    have hup : 0 < 1+Real.exp u := by positivity
    exact ⟨one_div_pos.2 hup, (div_le_one hup).2 (by linarith [Real.exp_pos u]),
      localBound u v h, localBound v u (by rwa [abs_sub_comm v u])⟩
  cases b
  · simpa [likelihood] using localData x y hxy
  · have hn : |(-x)-(-y)| ≤ d := by
      rw [show -x-(-y) = -(x-y) by ring,abs_neg]
      exact hxy
    simpa [likelihood] using localData (-x) (-y) hn

private theorem shared_increments (u z z' : ℕ → ℝ) (obs : ℕ → Bool) (δ : ℝ) (hδ : 0 ≤ δ)
    (hinit : |z 0-z' 0| ≤ δ) (hz : ∀ t, z (t+1)=z t+u t)
    (hz' : ∀ t, |z' (t+1)-(z' t+u t)| ≤ δ) :
    (∀ n, |z n-z' n| ≤ δ*((n:ℝ)+1)) ∧
    (∀ n, pathWeight obs z n ≤ Real.exp (accumulatedError δ n)*pathWeight obs z' n ∧
      pathWeight obs z' n ≤ Real.exp (accumulatedError δ n)*pathWeight obs z n) := by
  have herr (n : ℕ) : |z n-z' n| ≤ δ*((n:ℝ)+1) := by
    induction n with
    | zero => simpa using hinit
    | succ n ih =>
      rw [hz n,show z n+u n-z' (n+1) = (z n-z' n)+(-(z' (n+1)-(z' n+u n))) by ring]
      calc
        _ ≤ |z n-z' n|+|-(z' (n+1)-(z' n+u n))| := abs_add_le _ _
        _ ≤ δ*((n:ℝ)+1)+δ := by
          rw [abs_neg]
          exact add_le_add ih (hz' n)
        _ = _ := by push_cast; ring
  have hsum (n : ℕ) :
      (∑ t ∈ range (n+1), δ*((t:ℝ)+1))=accumulatedError δ n := by
    induction n with
    | zero => norm_num [accumulatedError]
    | succ n ih =>
      rw [sum_range_succ _ (n+1),ih]
      simp only [accumulatedError,Nat.cast_succ]
      ring
  have hprefix (x y : ℕ → ℝ) (h : ∀ t, |x t-y t| ≤ δ*((t:ℝ)+1)) (n : ℕ) :
      pathWeight obs x n ≤ Real.exp (accumulatedError δ n)*pathWeight obs y n := by
    have hδn (t : ℕ) : 0 ≤ δ*((t:ℝ)+1) := by positivity
    unfold pathWeight
    calc
      _ ≤ ∏ t ∈ range (n+1), Real.exp (δ*((t:ℝ)+1))*likelihood (obs t) (y t) := by
        apply Finset.prod_le_prod
        · intro t _
          exact (scalar_likelihood (obs t) (x t) (y t) _ (hδn t) (h t)).1.le
        · intro t _
          exact (scalar_likelihood (obs t) (x t) (y t) _ (hδn t) (h t)).2.2.1
      _ = _ := by rw [prod_mul_distrib,← Real.exp_sum,hsum]
  exact ⟨herr,fun n => ⟨hprefix z z' herr n,
    hprefix z' z (fun t => by rw [abs_sub_comm]; exact herr t) n⟩⟩

private theorem odds_difference (h p q : ℝ) (hh : 1 ≤ h) (hp : 0 ≤ p)
    (hcross : q*(1-p) ≤ h^2*p*(1-q)) : q-p ≤ (h-1)/(h+1) := by
  let D := 1+(h^2-1)*p
  let B := (h-1)/(h+1)
  have hplus : 0 < h+1 := by linarith
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.2 hh) hplus.le
  have hsq : 0 ≤ h^2-1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hh) hplus.le]
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hsq hp)
  have hq : q*D ≤ h^2*p := by
    dsimp [D]
    nlinarith only [hcross]
  have heq : (p+B)*D-h^2*p = B*((h+1)*p-1)^2 := by
    dsimp [D,B]
    field_simp [hplus.ne']
    ring
  have hb : h^2*p ≤ (p+B)*D := sub_nonneg.mp (heq ▸ mul_nonneg hB (sq_nonneg _))
  have hend := le_of_mul_le_mul_right (hq.trans hb) hD
  change q-p ≤ B
  linarith

private theorem normalized_direction (h A B x y : ℝ) (hh : 1 ≤ h)
    (hA : 0 < A) (hB : 0 < B) (hx : 0 ≤ x) (hxA : x ≤ A)
    (hnum : y ≤ h*x) (hcomp : A-x ≤ h*(B-y)) : y/B-x/A ≤ (h-1)/(h+1) := by
  have hmul : y*(A-x) ≤ h^2*x*(B-y) := calc
    _ ≤ (h*x)*(h*(B-y)) :=
      mul_le_mul hnum hcomp (sub_nonneg.2 hxA) (mul_nonneg (by linarith) hx)
    _ = _ := by ring
  have hcross : (y/B)*(1-x/A) ≤ h^2*(x/A)*(1-y/B) := by
    have hf₁ : (y/B)*(1-x/A) = (y*(A-x))/(A*B) := by
      field_simp [hA.ne',hB.ne']
    have hf₂ : h^2*(x/A)*(1-y/B) = (h^2*x*(B-y))/(A*B) := by
      field_simp [hA.ne',hB.ne']
    rw [hf₁,hf₂]
    exact div_le_div_of_nonneg_right hmul (mul_nonneg hA.le hB.le)
  exact odds_difference h (x/A) (y/B) hh (div_nonneg hx hA.le) hcross

private theorem posterior_bound (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (a b f g : Ω → ℝ) (h ε : ℝ) (hh : 1 ≤ h) (ha : Integrable a μ) (hb : Integrable b μ)
    (haf : Integrable (fun ω => a ω*f ω) μ) (hbf : Integrable (fun ω => b ω*f ω) μ)
    (hbg : Integrable (fun ω => b ω*g ω) μ)
    (hcross : ∀ᵐ ω ∂μ, 0 ≤ a ω ∧ 0 ≤ b ω ∧ a ω ≤ h*b ω ∧ b ω ≤ h*a ω)
    (hfg : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ 1 ∧ 0 ≤ g ω ∧ g ω ≤ 1 ∧ |f ω-g ω| ≤ ε)
    (hA : 0 < (∫ ω, a ω ∂μ)) :
    0 < (∫ ω, b ω ∂μ) ∧
      |posteriorMean μ a f-posteriorMean μ b g| ≤ ε+(h-1)/(h+1) := by
  let A := ∫ ω, a ω ∂μ
  let B := ∫ ω, b ω ∂μ
  let x := ∫ ω, a ω*f ω ∂μ
  let y := ∫ ω, b ω*f ω ∂μ
  let y₀ := ∫ ω, b ω*g ω ∂μ
  have hn : 0 ≤ h := by linarith
  have hAB : A ≤ h*B := by
    dsimp [A,B]
    rw [← integral_const_mul]
    exact integral_mono_ae ha (hb.const_mul _) (hcross.mono fun _ ht => ht.2.2.1)
  have hB : 0 < B := by
    by_contra! h'
    exact hA.not_ge (hAB.trans (mul_nonpos_of_nonneg_of_nonpos hn h'))
  have hx : 0 ≤ x := by
    apply integral_nonneg_of_ae
    filter_upwards [hcross,hfg] with ω hw hf
    exact mul_nonneg hw.1 hf.1
  have hy : 0 ≤ y := by
    apply integral_nonneg_of_ae
    filter_upwards [hcross,hfg] with ω hw hf
    exact mul_nonneg hw.2.1 hf.1
  have hxA : x ≤ A := by
    apply integral_mono_ae haf ha
    filter_upwards [hcross,hfg] with ω hw hf
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hf.2.1 hw.1
  have hyB : y ≤ B := by
    apply integral_mono_ae hbf hb
    filter_upwards [hcross,hfg] with ω hw hf
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hf.2.1 hw.2.1
  have hnum₁ : y ≤ h*x := by
    dsimp [x,y]
    rw [← integral_const_mul]
    apply integral_mono_ae hbf (haf.const_mul _)
    filter_upwards [hcross,hfg] with ω hw hf
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw.2.2.2 hf.1
  have hnum₂ : x ≤ h*y := by
    dsimp [x,y]
    rw [← integral_const_mul]
    apply integral_mono_ae haf (hbf.const_mul _)
    filter_upwards [hcross,hfg] with ω hw hf
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw.2.2.1 hf.1
  have hac : Integrable (fun ω => a ω-a ω*f ω) μ := ha.sub haf
  have hbc : Integrable (fun ω => b ω-b ω*f ω) μ := hb.sub hbf
  have hc₁ : A-x ≤ h*(B-y) := by
    dsimp [A,B,x,y]
    rw [← integral_sub ha haf,← integral_sub hb hbf,← integral_const_mul]
    apply integral_mono_ae hac (hbc.const_mul _)
    filter_upwards [hcross,hfg] with ω hw hf
    have hm := mul_le_mul_of_nonneg_right hw.2.2.1 (sub_nonneg.2 hf.2.1)
    linarith only [hm]
  have hc₂ : B-y ≤ h*(A-x) := by
    dsimp [A,B,x,y]
    rw [← integral_sub ha haf,← integral_sub hb hbf,← integral_const_mul]
    apply integral_mono_ae hbc (hac.const_mul _)
    filter_upwards [hcross,hfg] with ω hw hf
    have hm := mul_le_mul_of_nonneg_right hw.2.2.2 (sub_nonneg.2 hf.2.1)
    linarith only [hm]
  have hmean : |x/A-y/B| ≤ (h-1)/(h+1) := by
    have h₁ := normalized_direction h A B x y hh hA hB hx hxA hnum₁ hc₁
    have h₂ := normalized_direction h B A y x hh hB hA hy hyB hnum₂ hc₂
    exact abs_le.2 ⟨by linarith, h₂⟩
  have hd : |y-y₀| ≤ ε*B := by
    dsimp [y,y₀,B]
    rw [← integral_sub hbf hbg,← integral_const_mul]
    apply abs_le.2
    constructor
    · rw [← integral_neg]
      apply integral_mono_ae (hb.const_mul _).neg (hbf.sub hbg)
      filter_upwards [hcross,hfg] with ω hw hf
      have hp := mul_le_mul_of_nonneg_left (abs_le.mp hf.2.2.2.2).1 hw.2.1
      change -(ε*b ω) ≤ b ω*f ω-b ω*g ω
      nlinarith only [hp]
    · apply integral_mono_ae (hbf.sub hbg) (hb.const_mul _)
      filter_upwards [hcross,hfg] with ω hw hf
      have hp := mul_le_mul_of_nonneg_left (abs_le.mp hf.2.2.2.2).2 hw.2.1
      change b ω*f ω-b ω*g ω ≤ ε*b ω
      nlinarith only [hp]
  have hfmean : |y/B-y₀/B| ≤ ε := by
    rw [← sub_div,abs_div,abs_of_pos hB]
    exact (div_le_iff₀ hB).2 hd
  refine ⟨hB,?_⟩
  change |x/A-y₀/B| ≤ ε+(h-1)/(h+1)
  calc
    _ ≤ |x/A-y/B|+|y/B-y₀/B| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

private theorem overflow_bound (retained lost x y overflow : ℝ) (hr : 0 < retained)
    (hl : 0 ≤ lost) (ho : lost ≤ overflow) (hx₀ : 0 ≤ x) (hx : x ≤ retained)
    (hy₀ : 0 ≤ y) (hy : y ≤ lost) :
    |(x+y)/(retained+lost)-x/retained| ≤ overflow/(retained+overflow) := by
  have hs : 0 < retained+lost := add_pos_of_pos_of_nonneg hr hl
  have ho' : 0 < retained+overflow := add_pos_of_pos_of_nonneg hr (hl.trans ho)
  have hdiff : (x+y)/(retained+lost)-x/retained =
      (retained*y-lost*x)/(retained*(retained+lost)) := by
    field_simp [hr.ne',hs.ne']
    ring
  have habs : |retained*y-lost*x| ≤ retained*lost := by
    apply abs_le.2
    constructor
    · nlinarith only [mul_nonneg hr.le hy₀,mul_le_mul_of_nonneg_left hx hl]
    · nlinarith only [mul_nonneg hl hx₀,mul_le_mul_of_nonneg_left hy hr.le]
  rw [hdiff,abs_div,abs_of_pos (mul_pos hr hs)]
  calc
    _ ≤ (retained*lost)/(retained*(retained+lost)) :=
      div_le_div_of_nonneg_right habs (mul_nonneg hr.le hs.le)
    _ = lost/(retained+lost) := by field_simp [hr.ne',hs.ne']
    _ ≤ _ := (div_le_div_iff₀ hs ho').2 (by
      nlinarith only [mul_le_mul_of_nonneg_left ho hr.le])

end LogisticFiltering

theorem OMA.solution : type_of% @OMA.S_mo_322505.main :=
  ⟨LogisticFiltering.scalar_likelihood,LogisticFiltering.shared_increments,
    LogisticFiltering.posterior_bound,LogisticFiltering.overflow_bound⟩
