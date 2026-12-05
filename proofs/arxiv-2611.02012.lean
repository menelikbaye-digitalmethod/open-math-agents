import OMAStatements.S_arxiv_2611_02012

open OMA.S_arxiv_2611_02012 Filter MeasureTheory ProbabilityTheory
open scoped Topology

private noncomputable def av (f : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, f i) / n

private lemma av_le {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (n : ℕ) : av f n ≤ av g n :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private lemma av_add (f g : ℕ → ℝ) (n : ℕ) : av (fun i => f i + g i) n = av f n + av g n := by
  simp [av, Finset.sum_add_distrib, add_div]

private lemma lower {f g : ℕ → ℝ} {q a : ℝ}
    (hf : Tendsto (av f) atTop (𝓝 q)) (h : ∀ᶠ i in atTop, f i ≤ g i) (ha : a < q) :
    ∀ᶠ n in atTop, a < av g n := by
  let d := fun i => min (g i - f i) 0
  have hd : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.congr' (h.mono fun i hi => by
    simp [d, min_eq_right (sub_nonneg.mpr hi)])
  have hda : Tendsto (av d) atTop (𝓝 0) := by
    apply hd.cesaro.congr
    intro n
    dsimp [av]
    rw [div_eq_mul_inv, mul_comm]
  have lim : Tendsto (fun n => av f n + av d n) atTop (𝓝 q) := by simpa using hf.add hda
  filter_upwards [lim.eventually_const_lt ha] with n hn
  refine lt_of_lt_of_le hn ?_
  rw [← av_add]
  apply av_le
  intro i
  have := min_le_left (g i - f i) (0:ℝ)
  dsimp [d]
  linarith

private lemma upper {f g : ℕ → ℝ} {q a : ℝ}
    (hf : Tendsto (av f) atTop (𝓝 q)) (h : ∀ᶠ i in atTop, g i ≤ f i) (ha : q < a) :
    ∀ᶠ n in atTop, av g n < a := by
  have negav (v : ℕ → ℝ) (n : ℕ) : av (fun i => -v i) n = -av v n := by simp [av, neg_div]
  have hl : Tendsto (av (fun i => -f i)) atTop (𝓝 (-q)) := by simpa only [funext (negav f)] using hf.neg
  have hh := lower (g := fun i => -g i) hl (h.mono fun i hi => neg_le_neg hi) (neg_lt_neg ha)
  filter_upwards [hh] with n hn
  simpa [negav] using hn

private lemma grows {N : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, a < (N n : ℝ)/n) : Tendsto N atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have large : Tendsto (fun n : ℕ => a * n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).2 tendsto_natCast_atTop_atTop
  filter_upwards [h, large.eventually_ge_atTop (b:ℝ), eventually_gt_atTop (0:ℕ)] with n hn hb hp
  have := (lt_div_iff₀ (show (0:ℝ) < n by exact_mod_cast hp)).mp hn
  exact_mod_cast hb.trans this.le

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02012.main := by
  intro Ω _ μ _ U M θ G m N _ _ mono inside cont law means count
  have uu : ∀ᵐ ω ∂μ, ∀ q : ℚ, 0 < q → q < 1 →
      Tendsto (av fun i => hit (U i ω) q) atTop (𝓝 (q:ℝ)) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < q ∧ q < 1
    · obtain ⟨hi, hp, hd, he⟩ := law q hq.1 hq.2
      have h := strong_law_ae_real _ hi hp hd
      rw [he] at h
      exact h.mono fun ω hw _ _ => hw
    · exact Eventually.of_forall fun _ a b => (hq ⟨a,b⟩).elim
  filter_upwards [uu, means, count] with ω hu hm hc
  let p := fun i => G (M true (m+N true i ω) ω - M false (m+N false i ω) ω)
  let sel := fun i => hit (U i ω) (p i)
  have hs (n : ℕ) : av sel n = (N true n ω : ℝ)/n := by
    exact congrArg (fun t : ℝ => t/n) (hc n).1.symm
  have hc' (n : ℕ) : (N true n ω : ℝ) + N false n ω = n := by exact_mod_cast (hc n).2
  have hh {a b u : ℝ} (h : a ≤ b) : hit u a ≤ hit u b := by
    simp only [hit]; split_ifs <;> grind
  obtain ⟨L, hL⟩ := (hm true).bddBelow_range
  obtain ⟨H, hH⟩ := (hm false).bddAbove_range
  obtain ⟨L', hL'⟩ := (hm false).bddBelow_range
  obtain ⟨H', hH'⟩ := (hm true).bddAbove_range
  have plo (i : ℕ) : G (L-H) ≤ p i := mono (sub_le_sub (hL ⟨_,rfl⟩) (hH ⟨_,rfl⟩))
  have phi (i : ℕ) : p i ≤ G (H'-L') := mono (sub_le_sub (hH' ⟨_,rfl⟩) (hL' ⟨_,rfl⟩))
  obtain ⟨lo, h0, hlo⟩ := exists_rat_btwn (inside (L-H)).1
  obtain ⟨hi, hhi, h1⟩ := exists_rat_btwn (inside (H'-L')).2
  have llim := hu lo (by exact_mod_cast h0) (by exact_mod_cast hlo.trans (inside _).2)
  have ulim := hu hi (by exact_mod_cast (inside _).1.trans hhi) (by exact_mod_cast h1)
  have left := lower llim (g:=sel) (Eventually.of_forall fun i => hh (hlo.le.trans (plo i))) (show (lo:ℝ)/2 < lo by linarith)
  have right := upper ulim (g:=sel) (Eventually.of_forall fun i => hh ((phi i).trans hhi.le)) (show (hi:ℝ) < (hi+1)/2 by linarith)
  have tA := grows (N:=fun n => N true n ω) (show 0 < (lo:ℝ)/2 by linarith) (by simpa only [hs] using left)
  have tB : Tendsto (fun n => N false n ω) atTop atTop := by
    apply grows (a:=(1-(hi:ℝ))/2) (by linarith)
    filter_upwards [right, eventually_gt_atTop (0:ℕ)] with n hn hn0
    have pos : (0:ℝ) < n := by exact_mod_cast hn0
    rw [hs, div_lt_iff₀ pos] at hn
    apply (lt_div_iff₀ pos).2
    linarith [hc' n]
  have sh (j : Bool) (h : Tendsto (fun n => N j n ω) atTop atTop) :
      Tendsto (fun n => m+N j n ω) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left _ _) h
  have plim : Tendsto p atTop (𝓝 (G (θ true-θ false))) :=
    cont.tendsto.comp (((hm true).comp (sh true tA)).sub ((hm false).comp (sh false tB)))
  let g := G (θ true-θ false)
  have gl := inside (θ true-θ false)
  have l : Tendsto (av sel) atTop (𝓝 g) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      obtain ⟨q, hq, qg⟩ := exists_rat_btwn (max_lt ha gl.1)
      apply lower (hu q (by exact_mod_cast (max_lt_iff.mp hq).2) (by exact_mod_cast qg.trans gl.2))
        ((plim.eventually_const_lt qg).mono fun i h => hh h.le) (max_lt_iff.mp hq).1
    · intro a ha
      obtain ⟨q, gq, hq⟩ := exists_rat_btwn (lt_min ha gl.2)
      apply upper (hu q (by exact_mod_cast gl.1.trans gq) (by exact_mod_cast (lt_min_iff.mp hq).2))
        ((plim.eventually_lt_const gq).mono fun i h => hh h.le) (lt_min_iff.mp hq).1
  refine ⟨l.congr (fun n => hs n), ?_, by linarith⟩
  apply (tendsto_const_nhds.sub l).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [hs]
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith [hc' n]
