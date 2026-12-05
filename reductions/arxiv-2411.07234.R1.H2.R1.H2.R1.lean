import OMAReductions.R_arxiv_2411_07234_R1_H2_R1
import Mathlib
/- Adapted from OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0
(OAI.Dynamics.MultipleMixing: Entropy, Tail). Centered tail correlations are reduced to the
zero entropy of remote-past observables and the finite-alphabet zero-entropy correlation cut. -/
open MeasureTheory Filter
open scoped Topology BigOperators
namespace OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1

/-- A finite-valued observable of the completed remote past has zero entropy rate. -/
def H1 : Prop := ∀ (X A B : Type) [m₀ : MeasurableSpace X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ → ∀ a : X → A, Measurable a → ∀ b : X → B, Measurable b → (∀ U : Set B, ∀ n : ℕ, ∃ t, MeasurableSet[⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance] t ∧ μ.real (symmDiff (b ⁻¹' U) t) = 0) → Tendsto (fun n : ℕ => (∑ w : Fin n → B, let p := μ.real {x | (fun i : Fin n => b ((T^[i.val]) x)) = w}; -p * Real.log p) / n) atTop (𝓝 0)

/-- Finite-alphabet zero-entropy correlation cut. -/
def H2 : Prop := ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω), MeasurePreserving T μ μ → (∀ s t : Set Ω, MeasurableSet s → MeasurableSet t → Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) → 3 ≤ Fintype.card I → ∀ d : ℕ → I → ℕ, (∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω, (∀ j, MeasurableSet (s j)) → Tendsto (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop (𝓝 (∏ j, μ (s j)))) → ∀ (A B : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] (a : Ω → A), Measurable a → ∀ (b : A → B) (v : B → ℝ), (∫ x, v (b (a x)) ∂μ) = 0 → Tendsto (fun n : ℕ => (∑ w : Fin n → B, let p := μ.real {x | (fun i : Fin n => b (a ((T^[i.val]) x))) = w}; -p * Real.log p) / n) atTop (𝓝 0) → ∀ (i : I) (f : I → A → ℝ), (∀ j z, |f j z| ≤ 1) → (∀ z, f i z = v (b z)) → Tendsto (fun r => ∫ x, ∏ j, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0)

section
variable {Ω : Type} [m₀ : MeasurableSpace Ω]

lemma integral_comp_mp (μ : Measure Ω) (U : Ω → Ω) (hU : MeasurePreserving U μ μ)
    (f : Ω → ℝ) (hf : Measurable f) : (∫ x, f (U x) ∂μ) = ∫ x, f x ∂μ := by
  have h := integral_map (μ := μ) hU.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map U μ))
  simpa only [hU.map_eq] using h.symm

lemma integral_mean_unit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hg : Measurable g) (hb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, g x ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  have hi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  exact ⟨integral_nonneg fun x => (hb x).1, by
    simpa using integral_mono hi (integrable_const (1:ℝ)) (fun x => (hb x).2)⟩

lemma simple_unit_approx (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (g : Ω → ℝ) (hg : Measurable[m] g) (hb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Ω → ℝ, (Set.range s).Finite ∧ Measurable[m] s ∧ (∀ x, s x ∈ Set.Icc (0:ℝ) 1) ∧
      (∫ x, |s x-g x| ∂μ) < ε := by
  let s : ℕ → @SimpleFunc Ω m ℝ := fun n =>
    SimpleFunc.approxOn g hg (Set.Icc 0 1) 0 (by norm_num) n
  have hs n x : s n x ∈ Set.Icc (0:ℝ) 1 := SimpleFunc.approxOn_mem hg (by norm_num) n x
  have hsm n : Measurable[m₀] (s n) := (s n).measurable.mono hm le_rfl
  have hgm : Measurable[m₀] g := hg.mono hm le_rfl
  have hlim x : Tendsto (fun n => |s n x-g x|) atTop (𝓝 (0:ℝ)) := by
    have ht : Tendsto (fun n => s n x) atTop (𝓝 (g x)) :=
      SimpleFunc.tendsto_approxOn hg (by norm_num) (subset_closure (hb x))
    simpa only [sub_self,abs_zero] using (ht.sub_const (g x)).abs
  have hbound n : ∀ᵐ x ∂μ, ‖|s n x-g x|‖ ≤ (1:ℝ) := by
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_le.mpr ⟨by have h1 := (hs n x).1; have h2 := (hb x).2; linarith,
      by have h1 := (hs n x).2; have h2 := (hb x).1; linarith⟩
  have hsf n : (Set.range (s n)).Finite := (s n).finite_range
  have hst n : Measurable[m] (s n) := (s n).measurable
  let : MeasurableSpace Ω := m₀
  have ht : Tendsto (fun n => ∫ x, |s n x-g x| ∂μ) atTop (𝓝 (0:ℝ)) := by
    simpa only [integral_zero,Pi.sub_apply] using tendsto_integral_of_dominated_convergence (μ := μ)
      (fun _ => (1:ℝ)) (fun n => ((hsm n).sub hgm).abs.aestronglyMeasurable)
      (integrable_const _) hbound (Eventually.of_forall hlim)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨s n,hsf n,hst n,hs n,hn⟩

lemma pairing_distance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → Ω) (hU : MeasurePreserving U μ μ)
    (g s w : Ω → ℝ) (hg : Measurable g) (hs : Measurable s) (hw : Measurable w)
    (hgb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (hsb : ∀ x, s x ∈ Set.Icc (0:ℝ) 1)
    (hwb : ∀ x, |w x| ≤ 1) :
    |(∫ x, (g (U x)-∫ y, g y ∂μ)*w x ∂μ) -
      (∫ x, (s (U x)-∫ y, s y ∂μ)*w x ∂μ)| ≤ 2*∫ x, |s x-g x| ∂μ := by
  have bound {v : Ω → ℝ} (hv : Measurable v) (hb : ∀ x, |v x| ≤ 1) : Integrable v μ :=
    Integrable.of_bound hv.aestronglyMeasurable 1 (Eventually.of_forall fun x => by simpa using hb x)
  have hg1 x : |g x| ≤ 1 := by rw [abs_of_nonneg (hgb x).1]; exact (hgb x).2
  have hs1 x : |s x| ≤ 1 := by rw [abs_of_nonneg (hsb x).1]; exact (hsb x).2
  have hgi := bound hg hg1
  have hsi := bound hs hs1
  have hgm := integral_mean_unit μ g hg hgb
  have hsm := integral_mean_unit μ s hs hsb
  have cg x : |g (U x)-∫ y, g y ∂μ| ≤ 1 := abs_le.mpr ⟨by have := (hgb (U x)).1; linarith [hgm.2],by have := (hgb (U x)).2; linarith [hgm.1]⟩
  have cs x : |s (U x)-∫ y, s y ∂μ| ≤ 1 := abs_le.mpr ⟨by have := (hsb (U x)).1; linarith [hsm.2],by have := (hsb (U x)).2; linarith [hsm.1]⟩
  have hgp : Integrable (fun x => (g (U x)-∫ y, g y ∂μ)*w x) μ := bound (((hg.comp hU.measurable).sub measurable_const).mul hw)
    (fun x => by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (cg x)).trans (hwb x))
  have hsp : Integrable (fun x => (s (U x)-∫ y, s y ∂μ)*w x) μ := bound (((hs.comp hU.measurable).sub measurable_const).mul hw)
    (fun x => by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (cs x)).trans (hwb x))
  rw [←integral_sub hgp hsp]
  have hiabs : Integrable (fun x => |s x-g x|) μ := (hsi.sub hgi).abs
  have hiU : Integrable (fun x => |s (U x)-g (U x)|) μ := hU.integrable_comp_of_integrable hiabs
  have hmean : |(∫ y, s y ∂μ)-(∫ y, g y ∂μ)| ≤ ∫ y, |s y-g y| ∂μ := by
    rw [←integral_sub hsi hgi]
    exact abs_integral_le_integral_abs
  calc
    _ ≤ ∫ x, |(g (U x)-∫ y, g y ∂μ)*w x-(s (U x)-∫ y, s y ∂μ)*w x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (|s (U x)-g (U x)|+|(∫ y, s y ∂μ)-(∫ y, g y ∂μ)|) ∂μ := by
      apply integral_mono (hgp.sub hsp).abs (hiU.add (integrable_const _))
      intro x
      calc
        _ = |(g (U x)-s (U x))+((∫ y, s y ∂μ)-(∫ y, g y ∂μ))| * |w x| := by simp only [Pi.sub_apply]; rw [←abs_mul]; congr 1; ring
        _ ≤ |(g (U x)-s (U x))+((∫ y, s y ∂μ)-(∫ y, g y ∂μ))| := mul_le_of_le_one_right (abs_nonneg _) (hwb x)
        _ ≤ _ := by simpa only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,abs_sub_comm] using abs_add_le (g (U x)-s (U x)) ((∫ y, s y ∂μ)-(∫ y, g y ∂μ))
    _ = (∫ x, |s x-g x| ∂μ)+|(∫ y, s y ∂μ)-(∫ y, g y ∂μ)| := by
      rw [integral_add hiU (integrable_const _),integral_comp_mp μ U hU (fun x => |s x-g x|) (hs.sub hg).abs]
      simp
    _ ≤ _ := by linarith

lemma prod_replace {I : Type} [Fintype I] [DecidableEq I] (i : I) (v f : I → ℝ) :
    (∏ j, if j=i then v j else f j) = v i * ∏ j ∈ Finset.univ.erase i, f j := by
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj)]

lemma perm_neg_pow (T : Ω ≃ᵐ Ω) (k : ℕ) :
    ⇑((T.toEquiv : Equiv.Perm Ω) ^ (-(k:ℤ))) = (T.symm : Ω → Ω)^[k] := by
  simp only [zpow_neg,zpow_natCast,←inv_pow,Equiv.Perm.coe_pow]
  rfl

end

theorem core (hent : H1) (hcut : H2) {X A : Type} [m₀ : MeasurableSpace X] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set X, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t)))
    {k : ℕ} (hk : 3 ≤ k) (d : ℕ → Fin k → ℕ)
    (hrect : ∀ J : Finset (Fin k), J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) →
      Tendsto (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop (𝓝 (∏ j : J, μ (s j))))
    (a : X → A) (ha : Measurable a) {M : ULift.{0} (MeasurableSpace X)} (g : X → ℝ) (hg : Measurable[M.down] g)
    (hm : M.down ≤ m₀)
    (hpast : ∀ s, MeasurableSet[M.down] s → ∀ n : ℕ, ∃ t, MeasurableSet[⨆ q : ℕ, MeasurableSpace.comap
      (fun x => a ((T.symm)^[n+q+1] x)) inferInstance] t ∧ μ.real (symmDiff s t) = 0)
    (hgb : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin k) (f : Fin k → A → ℝ) (hf : ∀ j z, |f j z| ≤ 1) :
    Tendsto (fun r => ∫ x, (g ((T^[d r i]) x) - ∫ y, g y ∂μ) *
      ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  classical
  have hcard : 3 ≤ Fintype.card (Fin k) := by simpa using hk
  have hgm : Measurable g := hg.mono hm le_rfl
  let w r x := ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x))
  have hwm r : Measurable (w r) := Finset.measurable_prod _ (fun j _ =>
    (measurable_of_finite (f j)).comp (ha.comp (T.measurable.iterate _)))
  have hwb r x : |w r x| ≤ 1 := by
    dsimp [w]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hf j _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hsfin,hsmTail,hs,hsapprox⟩ := simple_unit_approx μ M.down hm g hg hgb (ε/4) (by positivity)
  let B := ↥(Set.range s)
  letI : Fintype B := hsfin.fintype
  let b : X → B := fun x => ⟨s x,⟨x,rfl⟩⟩
  have hbm : Measurable[M.down] b := hsmTail.subtype_mk
  have hsm : Measurable (fun x => s x) := hsmTail.mono hm le_rfl
  have hbm' : Measurable b := hbm.mono hm le_rfl
  have hsrange : ∀ z ∈ Set.range s, z ∈ Set.Icc (0:ℝ) 1 := fun _ ⟨x,e⟩ => e ▸ hs x
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let : Nonempty B := ⟨b (Classical.arbitrary X)⟩
  let v : B → ℝ := fun z => z.val-∫ x, s x ∂μ
  have hmean := integral_mean_unit μ s hsm hs
  have hv z : |v z| ≤ 1 := by
    have hz := hsrange z.val z.property
    dsimp [v]
    exact abs_le.mpr ⟨by linarith [hmean.2,hz.1],by linarith [hmean.1,hz.2]⟩
  have hc : ∫ x, v (b x) ∂μ = 0 := by
    change (∫ x, s x-(∫ y, s y ∂μ) ∂μ) = 0
    have hi : Integrable (fun x => s x) μ := Integrable.of_bound hsm.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hs x).1]; exact (hs x).2)
    rw [integral_sub hi (integrable_const _)]
    simp
  have hH := hent X A B μ T hT a ha b hbm' (fun U n => hpast _ (hbm (Set.toFinite U).measurableSet) n)
  letI : Nonempty A := ⟨a (Classical.arbitrary X)⟩
  letI : TopologicalSpace (A × B) := ⊥
  letI : DiscreteTopology (A × B) := ⟨rfl⟩
  have ht := hcut X (Fin k) μ T hT hmix hcard d hrect (A × B) B
    (fun x => (a x,b x)) (ha.prodMk hbm') Prod.snd v hc hH i
    (fun j z => if j=i then v z.2 else f j z.1)
    (fun j z => by split_ifs; exact hv _; exact hf _ _) (fun _ => if_pos rfl)
  have ht' : Tendsto (fun r => ∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ) atTop (𝓝 0) := by
    simpa only [prod_replace,b,v,w] using ht
  have he := ht'.eventually (Metric.ball_mem_nhds (0:ℝ) (by positivity : 0 < ε/2))
  filter_upwards [he] with r hr
  change dist (∫ x, (g ((T^[d r i]) x)-∫ y, g y ∂μ)*w r x ∂μ) 0 < ε
  rw [Real.dist_eq,sub_zero]
  have hd := pairing_distance μ (T^[d r i]) (hT.iterate _) g s (w r) hgm hsm (hwm r) hgb hs (hwb r)
  have hr' : |∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ| < ε/2 := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hr
  have htri := abs_add_le
    ((∫ x, (g ((T^[d r i]) x)-∫ y, g y ∂μ)*w r x ∂μ) -
      (∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ))
    (∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ)
  rw [sub_add_cancel] at htri
  linarith

theorem main : H1 → H2 → OMA.R_arxiv_2411_07234_R1_H2_R1.H2 := by
  intro hent hcut X A _ _ _ _ μ _ T hT hmix k hk d hrect a ha g hg hgb i f hf
  refine core hent hcut μ T hT hmix hk d hrect a ha (M := ⟨_⟩) g hg
    (fun s hs => (MeasurableSpace.measurableSet_iInf.mp hs 0).1) ?_ hgb i f hf
  intro s hs n
  obtain ⟨_,t,ht,he⟩ := MeasurableSpace.measurableSet_iInf.mp hs n
  refine ⟨t,?_,?_⟩
  · revert ht
    apply (show ∀ m' : ULift.{0} (MeasurableSpace X), (∀ q : {q : ℤ // q < -(n:ℤ)},
        MeasurableSpace.comap (fun x => a (⇑((T.toEquiv : Equiv.Perm X) ^ (q:ℤ)) x)) inferInstance ≤ m'.down) →
        ∀ t, MeasurableSet[⨆ q : {q : ℤ // q < -(n:ℤ)},
          MeasurableSpace.comap (fun x => a (⇑((T.toEquiv : Equiv.Perm X) ^ (q:ℤ)) x)) inferInstance] t →
        MeasurableSet[m'.down] t from fun m' h => iSup_le h) ⟨_⟩
    intro q
    obtain ⟨p,hp⟩ : ∃ p : ℕ, (q:ℤ) = -((n+p+1 : ℕ) : ℤ) := ⟨((-(q:ℤ))-n-1).toNat,by have := q.property; omega⟩
    refine le_iSup_of_le p ?_
    rw [hp,perm_neg_pow]
  · apply (measureReal_eq_zero_iff (μ := μ)).mpr
    rw [measure_symmDiff_eq_zero_iff]
    exact eventuallyEq_set.mpr he

end OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1
