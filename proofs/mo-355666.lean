import OMAStatements.S_mo_355666

namespace OMA.P_mo_355666

open Filter Topology OMA.S_mo_355666

private lemma tendsto_add_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) :
    Tendsto (fun p : E × ℝ => p.1 + p.2 • v)
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
  have h1 : Tendsto (fun p : E × ℝ => p.1)
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := tendsto_fst
  have h2 : Tendsto (fun p : E × ℝ => p.2 • v)
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : E)) := by
    have h0 : Tendsto (fun p : E × ℝ => p.2)
        (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    simpa using h0.smul_const v
  simpa using h1.add h2

private lemma isBounded_clarke_of_lipschitz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x v : E} {K : NNReal} {s : Set E}
    (hs : s ∈ nhds x) (hL : LipschitzOnWith K h s) :
    ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |(h (p.1 + p.2 • v) - h p.1) / p.2| ≤ (K : ℝ) * ‖v‖ := by
  have h1 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0), p.1 ∈ s :=
    tendsto_fst.eventually hs
  have h2 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0), p.1 + p.2 • v ∈ s :=
    (tendsto_add_smul x v).eventually hs
  have h3 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < p.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  have hd : ‖h (p.1 + p.2 • v) - h p.1‖ ≤ (K : ℝ) * ‖(p.1 + p.2 • v) - p.1‖ := by
    simpa [dist_eq_norm] using hL.dist_le_mul (p.1 + p.2 • v) hp2 p.1 hp1
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp3.le] at hd
  rw [abs_div, abs_of_pos hp3, div_le_iff₀ hp3]
  have hd' : |h (p.1 + p.2 • v) - h p.1| ≤ (K : ℝ) * (p.2 * ‖v‖) := by
    simpa [Real.norm_eq_abs] using hd
  linarith

private lemma isBoundedUnder_of_abs_le {α : Type} {l : Filter α} [l.NeBot] {u : α → ℝ} {C : ℝ}
    (h : ∀ᶠ a in l, |u a| ≤ C) :
    IsBoundedUnder (· ≤ ·) l u ∧ IsCoboundedUnder (· ≤ ·) l u := by
  refine ⟨⟨C, ?_⟩, isCoboundedUnder_le_of_eventually_le l (h.mono fun a ha => (abs_le.mp ha).1)⟩
  simpa using h.mono fun a ha => (abs_le.mp ha).2

private lemma prod_nhds_nhdsWithin_neBot {E : Type} [TopologicalSpace E] (x : E) :
    (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  exact Filter.prod_neBot.mpr ⟨inferInstance, this⟩

private lemma locally_lipschitz_of_hasStrictFDerivAt
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasStrictFDerivAt f f' x) :
    ∃ K : NNReal, ∃ s ∈ nhds x, LipschitzOnWith K f s := by
  have ho := hf.isLittleO.bound (by norm_num : (0 : ℝ) < 1)
  rw [Filter.Eventually, Metric.mem_nhds_iff] at ho
  rcases ho with ⟨r, hr, hball⟩
  let K : NNReal := ⟨‖f'‖ + 1, by positivity⟩
  refine ⟨K, Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  have hmem : (a, b) ∈ Metric.ball (x, x) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨ha, hb⟩
  have h1 : ‖f a - f b - f' (a - b)‖ ≤ 1 * ‖a - b‖ := hball hmem
  have h2 : ‖f a - f b‖ ≤ ‖f' (a - b)‖ + ‖f a - f b - f' (a - b)‖ := by
    have := norm_add_le (f' (a - b)) (f a - f b - f' (a - b))
    simpa [add_sub_cancel] using this
  have h3 : ‖f' (a - b)‖ ≤ ‖f'‖ * ‖a - b‖ := f'.le_opNorm (a - b)
  have hK : (K : ℝ) = ‖f'‖ + 1 := rfl
  simp only [dist_eq_norm, hK]
  linarith

private lemma locally_lipschitz_comp
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {g : F → ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x)
    (hg : ∃ K : NNReal, ∃ s ∈ nhds (f x), LipschitzOnWith K g s) :
    ∃ K : NNReal, ∃ s ∈ nhds x, LipschitzOnWith K (g ∘ f) s := by
  rcases hg with ⟨Kg, sg, hsg, hLg⟩
  rcases locally_lipschitz_of_hasStrictFDerivAt hf with ⟨Kf, sf, hsf, hLf⟩
  have hpre : f ⁻¹' sg ∈ nhds x := hf.continuousAt.preimage_mem_nhds hsg
  refine ⟨Kg * Kf, sf ∩ f ⁻¹' sg, Filter.inter_mem hsf hpre, ?_⟩
  exact hLg.comp (hLf.mono Set.inter_subset_left) Set.inter_subset_right

private lemma tendsto_remainder_zero
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {g : F → ℝ} {x v : E}
    (hf : HasStrictFDerivAt f f' x)
    (hg : ∃ K : NNReal, ∃ s ∈ nhds (f x), LipschitzOnWith K g s) :
    Tendsto
      (fun p : E × ℝ => (g (f (p.1 + p.2 • v)) - g (f p.1 + p.2 • f' v)) / p.2)
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  rcases hg with ⟨K, s, hs, hL⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (((K : ℝ) + 1) * (‖v‖ + 1)) := by positivity
  have ho : ∀ᶠ q : E × E in nhds (x, x),
      ‖f q.1 - f q.2 - f' (q.1 - q.2)‖ ≤ (ε / (((K : ℝ) + 1) * (‖v‖ + 1))) * ‖q.1 - q.2‖ :=
    hf.isLittleO.bound hδ
  have hpair : Tendsto (fun p : E × ℝ => (p.1 + p.2 • v, p.1))
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (x, x)) := by
    rw [nhds_prod_eq]
    exact (tendsto_add_smul x v).prodMk tendsto_fst
  have h1 := hpair.eventually ho
  have h2 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
      f (p.1 + p.2 • v) ∈ s := (hf.continuousAt.tendsto.comp (tendsto_add_smul x v)).eventually hs
  have h3 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
      f p.1 + p.2 • f' v ∈ s := by
    have hft : Tendsto (fun p : E × ℝ => f p.1 + p.2 • f' v)
        (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (f x)) := by
      have ha : Tendsto (fun p : E × ℝ => f p.1)
          (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (f x)) :=
        hf.continuousAt.tendsto.comp tendsto_fst
      have hb : Tendsto (fun p : E × ℝ => p.2 • f' v)
          (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : F)) := by
        have h0 : Tendsto (fun p : E × ℝ => p.2)
            (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) :=
          tendsto_snd.mono_right nhdsWithin_le_nhds
        simpa using h0.smul_const (f' v)
      simpa using ha.add hb
    exact hft.eventually hs
  have h4 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < p.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp4, div_lt_iff₀ hp4]
  have hlip : |g (f (p.1 + p.2 • v)) - g (f p.1 + p.2 • f' v)| ≤
      (K : ℝ) * ‖f (p.1 + p.2 • v) - (f p.1 + p.2 • f' v)‖ := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using
      hL.dist_le_mul (f (p.1 + p.2 • v)) hp2 (f p.1 + p.2 • f' v) hp3
  have heq : f (p.1 + p.2 • v) - (f p.1 + p.2 • f' v) =
      f (p.1 + p.2 • v) - f p.1 - f' ((p.1 + p.2 • v) - p.1) := by
    rw [add_sub_cancel_left, map_smul, sub_sub]
  rw [heq] at hlip
  have hnorm : ‖(p.1 + p.2 • v) - p.1‖ = p.2 * ‖v‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp4.le]
  rw [hnorm] at hp1
  have hmul : (K : ℝ) * ((ε / (((K : ℝ) + 1) * (‖v‖ + 1))) * (p.2 * ‖v‖)) < ε * p.2 := by
    have hKv : (K : ℝ) * ‖v‖ < ((K : ℝ) + 1) * (‖v‖ + 1) := by
      have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
      have hv0 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg v
      nlinarith
    have hpos : (0 : ℝ) < ((K : ℝ) + 1) * (‖v‖ + 1) := by positivity
    calc
      (K : ℝ) * ((ε / (((K : ℝ) + 1) * (‖v‖ + 1))) * (p.2 * ‖v‖))
          = ((K : ℝ) * ‖v‖) / (((K : ℝ) + 1) * (‖v‖ + 1)) * (ε * p.2) := by ring
      _ < 1 * (ε * p.2) := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact (div_lt_one hpos).mpr hKv
      _ = ε * p.2 := one_mul _
  calc
    |g (f (p.1 + p.2 • v)) - g (f p.1 + p.2 • f' v)|
        ≤ (K : ℝ) * ‖f (p.1 + p.2 • v) - f p.1 - f' ((p.1 + p.2 • v) - p.1)‖ := hlip
    _ ≤ (K : ℝ) * ((ε / (((K : ℝ) + 1) * (‖v‖ + 1))) * (p.2 * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hp1 K.coe_nonneg
    _ < ε * p.2 := hmul

private lemma clarkeDeriv_comp_le
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (f' : E →L[ℝ] F) (g : F → ℝ) (x v : E)
    (hf : HasStrictFDerivAt f f' x)
    (hg : ∃ K : NNReal, ∃ s ∈ nhds (f x), LipschitzOnWith K g s) :
    clarkeDeriv (g ∘ f) x v ≤ clarkeDeriv g (f x) (f' v) := by
  have := prod_nhds_nhdsWithin_neBot x
  have := prod_nhds_nhdsWithin_neBot (f x)
  rcases locally_lipschitz_comp hf hg with ⟨Kc, sc, hsc, hLc⟩
  have hbc := isBoundedUnder_of_abs_le (isBounded_clarke_of_lipschitz (v := v) hsc hLc)
  rcases hg with ⟨Kg, sg, hsg, hLg⟩
  have hbg := isBoundedUnder_of_abs_le (isBounded_clarke_of_lipschitz (v := f' v) hsg hLg)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlt : clarkeDeriv g (f x) (f' v) < clarkeDeriv g (f x) (f' v) + ε / 2 := by linarith
  have h1 : ∀ᶠ q : F × ℝ in nhds (f x) ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (g (q.1 + q.2 • f' v) - g q.1) / q.2 < clarkeDeriv g (f x) (f' v) + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt hlt hbg.1
  have hmap : Tendsto (fun p : E × ℝ => (f p.1, p.2))
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (f x) ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    (hf.continuousAt.tendsto.comp tendsto_fst).prodMk tendsto_snd
  have h1' := hmap.eventually h1
  have h2 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (g (f (p.1 + p.2 • v)) - g (f p.1 + p.2 • f' v)) / p.2 < ε / 2 := by
    have hrem := tendsto_remainder_zero (v := v) hf ⟨Kg, sg, hsg, hLg⟩
    exact (Metric.tendsto_nhds.mp hrem (ε / 2) (by linarith)).mono fun p hp => by
      rw [Real.dist_eq, sub_zero] at hp
      exact (abs_lt.mp hp).2
  apply Filter.limsup_le_of_le hbc.2
  filter_upwards [h1', h2] with p hp1 hp2
  have hsplit : ((g ∘ f) (p.1 + p.2 • v) - (g ∘ f) p.1) / p.2 =
      (g (f p.1 + p.2 • f' v) - g (f p.1)) / p.2 +
      (g (f (p.1 + p.2 • v)) - g (f p.1 + p.2 • f' v)) / p.2 := by
    simp only [Function.comp_apply]
    ring
  rw [hsplit]
  linarith

private lemma clarkeDeriv_add_neg_nonneg
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x v : E}
    (hL : ∃ K : NNReal, ∃ s ∈ nhds x, LipschitzOnWith K h s) :
    0 ≤ clarkeDeriv h x v + clarkeDeriv h x (-v) := by
  have hnb := prod_nhds_nhdsWithin_neBot x
  rcases hL with ⟨K, s, hs, hLip⟩
  have hb1 := isBoundedUnder_of_abs_le (isBounded_clarke_of_lipschitz (v := v) hs hLip)
  have hb2 := isBoundedUnder_of_abs_le (isBounded_clarke_of_lipschitz (v := -v) hs hLip)
  by_contra hneg
  push Not at hneg
  set L1 := clarkeDeriv h x v
  set L2 := clarkeDeriv h x (-v)
  set δ := -(L1 + L2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlt1 : Filter.limsup (fun p : E × ℝ => (h (p.1 + p.2 • v) - h p.1) / p.2)
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) < L1 + δ := by
    change L1 < L1 + δ
    linarith
  have hlt2 : Filter.limsup (fun q : E × ℝ => (h (q.1 + q.2 • (-v)) - h q.1) / q.2)
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) < L2 + δ := by
    change L2 < L2 + δ
    linarith
  have h1 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (h (p.1 + p.2 • v) - h p.1) / p.2 < L1 + δ :=
    Filter.eventually_lt_of_limsup_lt hlt1 hb1.1
  have h2 : ∀ᶠ q : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (h (q.1 + q.2 • (-v)) - h q.1) / q.2 < L2 + δ :=
    Filter.eventually_lt_of_limsup_lt hlt2 hb2.1
  have hmap : Tendsto (fun p : E × ℝ => (p.1 + p.2 • v, p.2))
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    (tendsto_add_smul x v).prodMk tendsto_snd
  have h2' := hmap.eventually h2
  have hboth : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
    filter_upwards [h1, h2'] with p hp1 hp2
    have hcancel : (p.1 + p.2 • v) + p.2 • (-v) = p.1 := by
      rw [smul_neg, add_neg_cancel_right]
    rw [hcancel] at hp2
    have hsum : (h (p.1 + p.2 • v) - h p.1) / p.2 + (h p.1 - h (p.1 + p.2 • v)) / p.2 = 0 := by
      ring
    have hlt : (0 : ℝ) < L1 + δ + (L2 + δ) := by linarith
    dsimp [δ] at hlt
    linarith
  exact hboth.exists.elim fun _ hf => hf

private lemma clarkeDeriv_comp_eq_of_regular
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (f' : E →L[ℝ] F) (g : F → ℝ) (x v : E)
    (hf : HasStrictFDerivAt f f' x)
    (hg : ∃ K : NNReal, ∃ s ∈ nhds (f x), LipschitzOnWith K g s)
    (hreg : Tendsto (fun t : ℝ => (g (f x + t • f' v) - g (f x)) / t)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (clarkeDeriv g (f x) (f' v)))) :
    clarkeDeriv (g ∘ f) x v = clarkeDeriv g (f x) (f' v) := by
  have := prod_nhds_nhdsWithin_neBot x
  apply le_antisymm (clarkeDeriv_comp_le f f' g x v hf hg)
  rcases locally_lipschitz_comp hf hg with ⟨Kc, sc, hsc, hLc⟩
  have hbc := isBoundedUnder_of_abs_le (isBounded_clarke_of_lipschitz (v := v) hsc hLc)
  by_contra hlt
  push Not at hlt
  set L := clarkeDeriv g (f x) (f' v)
  set δ := (L - clarkeDeriv (g ∘ f) x v) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlt1 : Filter.limsup (fun p : E × ℝ => ((g ∘ f) (p.1 + p.2 • v) - (g ∘ f) p.1) / p.2)
      (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) < L - δ := by
    change clarkeDeriv (g ∘ f) x v < L - δ
    dsimp [δ]
    linarith
  have h1 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((g ∘ f) (p.1 + p.2 • v) - (g ∘ f) p.1) / p.2 < L - δ :=
    Filter.eventually_lt_of_limsup_lt hlt1 hbc.1
  have h2 : ∀ᶠ p : E × ℝ in nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |(g (f (p.1 + p.2 • v)) - g (f p.1 + p.2 • f' v)) / p.2| < δ / 2 := by
    have hrem := tendsto_remainder_zero (v := v) hf hg
    exact (Metric.tendsto_nhds.mp hrem (δ / 2) (by linarith)).mono fun p hp => by
      rw [Real.dist_eq, sub_zero] at hp
      exact hp
  have hray : Tendsto (fun t : ℝ => (x, t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    tendsto_const_nhds.prodMk tendsto_id
  have h1' := hray.eventually h1
  have h2' := hray.eventually h2
  have h3 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      L - δ / 2 < (g (f x + t • f' v) - g (f x)) / t := by
    exact (Metric.tendsto_nhds.mp hreg (δ / 2) (by linarith)).mono fun t ht => by
      rw [Real.dist_eq] at ht
      linarith [(abs_lt.mp ht).1]
  have hbot : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
    filter_upwards [h1', h2', h3] with t ht1 ht2 ht3
    have hsplit : ((g ∘ f) (x + t • v) - (g ∘ f) x) / t =
        (g (f x + t • f' v) - g (f x)) / t +
        (g (f (x + t • v)) - g (f x + t • f' v)) / t := by
      simp only [Function.comp_apply]
      ring
    rw [hsplit] at ht1
    linarith [(abs_lt.mp ht2).1]
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  exact hbot.exists.elim fun _ hf => hf

private lemma strict_ineq_witness :
    ∃ (f : ℝ → ℝ × ℝ) (f' : ℝ →L[ℝ] ℝ × ℝ) (g : ℝ × ℝ → ℝ) (x v : ℝ) (K : NNReal),
      HasStrictFDerivAt f f' x ∧ LipschitzWith K g ∧
      clarkeDeriv (g ∘ f) x v < clarkeDeriv g (f x) (f' v) := by
  let f' : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  let g : ℝ × ℝ → ℝ := fun z => |z.1| - |z.2|
  have hLip : LipschitzWith 2 g := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [g, Real.dist_eq, Prod.dist_eq, NNReal.coe_ofNat]
    have h1 : |(|a.1| - |b.1|)| ≤ |a.1 - b.1| := abs_abs_sub_abs_le_abs_sub a.1 b.1
    have h2 : |(|a.2| - |b.2|)| ≤ |a.2 - b.2| := abs_abs_sub_abs_le_abs_sub a.2 b.2
    have h3 : |(|a.1| - |a.2|) - (|b.1| - |b.2|)| ≤ |(|a.1| - |b.1|)| + |(|a.2| - |b.2|)| := by
      have : (|a.1| - |a.2|) - (|b.1| - |b.2|) = (|a.1| - |b.1|) - (|a.2| - |b.2|) := by ring
      rw [this]
      exact abs_sub _ _
    have hm1 : |a.1 - b.1| ≤ max |a.1 - b.1| |a.2 - b.2| := le_max_left _ _
    have hm2 : |a.2 - b.2| ≤ max |a.1 - b.1| |a.2 - b.2| := le_max_right _ _
    linarith
  refine ⟨f', f', g, 0, 1, 2, f'.hasStrictFDerivAt, hLip, ?_⟩
  have hzero : clarkeDeriv (g ∘ f') 0 1 = 0 := by
    unfold clarkeDeriv
    have hconst : (fun p : ℝ × ℝ => ((g ∘ f') (p.1 + p.2 • (1 : ℝ)) - (g ∘ f') p.1) / p.2) =
        fun _ => (0 : ℝ) := by
      funext p
      simp [g, f']
    rw [hconst]
    have := prod_nhds_nhdsWithin_neBot (0 : ℝ)
    exact Filter.limsup_const (0 : ℝ)
  rw [hzero]
  have hgt : (2 : ℝ) ≤ clarkeDeriv g (f' 0) (f' 1) := by
    have := prod_nhds_nhdsWithin_neBot (f' 0)
    have hb := isBoundedUnder_of_abs_le
      (isBounded_clarke_of_lipschitz (x := f' 0) (v := f' 1) Filter.univ_mem hLip.lipschitzOnWith)
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ q : (ℝ × ℝ) × ℝ in nhds (f' 0) ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (g (q.1 + q.2 • f' 1) - g q.1) / q.2 < 2 :=
      Filter.eventually_lt_of_limsup_lt hlt hb.1
    have hpath : Tendsto (fun t : ℝ => (((0 : ℝ), -t), t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (f' 0) ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      have h0 : Tendsto (fun t : ℝ => t) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) :=
        nhdsWithin_le_nhds
      have hpair : Tendsto (fun t : ℝ => ((0 : ℝ), -t))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((0 : ℝ), (0 : ℝ))) := by
        rw [nhds_prod_eq]
        exact tendsto_const_nhds.prodMk (by simpa using h0.neg)
      have hf0 : f' 0 = ((0 : ℝ), (0 : ℝ)) := rfl
      rw [hf0]
      exact hpair.prodMk tendsto_id
    have hbot : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [hpath.eventually hev, self_mem_nhdsWithin] with t ht hpos
      have hpos' : (0 : ℝ) < t := hpos
      have hval : (g (((0 : ℝ), -t) + t • f' 1) - g ((0 : ℝ), -t)) / t = 2 := by
        have hf1 : f' 1 = ((1 : ℝ), (1 : ℝ)) := rfl
        rw [hf1]
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, zero_add, neg_add_cancel,
          g, abs_zero, abs_neg, abs_of_pos hpos', sub_zero, zero_sub, sub_neg_eq_add]
        field_simp [hpos'.ne']
        ring
      linarith
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
    exact hbot.exists.elim fun _ hf => hf
  linarith

end OMA.P_mo_355666

theorem OMA.solution : type_of% @OMA.S_mo_355666.main := by
  refine ⟨?_, OMA.P_mo_355666.strict_ineq_witness⟩
  intro E F _ _ _ _ f f' g x v hf hg
  have hup := OMA.P_mo_355666.clarkeDeriv_comp_le f f' g x v hf hg
  have hlow : -OMA.S_mo_355666.clarkeDeriv g (f x) (-(f' v)) ≤
      OMA.S_mo_355666.clarkeDeriv (g ∘ f) x v := by
    have hcomp_lip := OMA.P_mo_355666.locally_lipschitz_comp hf hg
    have hadd := OMA.P_mo_355666.clarkeDeriv_add_neg_nonneg (v := v) hcomp_lip
    have hup_neg := OMA.P_mo_355666.clarkeDeriv_comp_le f f' g x (-v) hf hg
    rw [map_neg] at hup_neg
    linarith
  exact ⟨hlow, hup, OMA.P_mo_355666.clarkeDeriv_comp_eq_of_regular f f' g x v hf hg⟩
