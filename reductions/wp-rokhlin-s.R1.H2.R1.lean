import OMAReductions.R_wp_rokhlin_s_R1
import Mathlib
/- Adapted from OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0
(OAI.Dynamics.MultipleMixing: Entropy, HilbertCodes, Tail, Main). The completed tail of the
past of a process is described by its measurable sets instead of a named definition. -/
open MeasureTheory Filter
open scoped Topology BigOperators
namespace OMA.R_wp_rokhlin_s_R1_H2_R1

/-- Backward conditional-expectation pairing along an antitone filtration. -/
def H1 : Prop := ∀ (X : Type) [m₀ : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ → MeasurableSpace X), (∀ n, m n ≤ m₀) → Antitone m → ∀ f : X → ℝ, MemLp f 2 μ → ∀ w : ℕ → X → ℝ, (∀ n, Measurable[m n] (w n)) → (∀ n x, |w n x| ≤ 1) → ∀ mt : MeasurableSpace X, (∀ s, MeasurableSet[mt] s ↔ MeasurableSet[m₀] s ∧ ∀ n, ∃ t, MeasurableSet[m n] t ∧ μ.real (symmDiff s t) = 0) → Tendsto (fun n => ∫ x, (f x - μ[f | mt] x) * w n x ∂μ) atTop (𝓝 0)

/-- A finite-valued observable of the completed remote past has zero entropy rate. -/
def H2 : Prop := ∀ (X A B : Type) [m₀ : MeasurableSpace X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ → ∀ a : X → A, Measurable a → ∀ b : X → B, Measurable b → (∀ U : Set B, ∀ n : ℕ, ∃ t, MeasurableSet[⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance] t ∧ μ.real (symmDiff (b ⁻¹' U) t) = 0) → Tendsto (fun n : ℕ => (∑ w : Fin n → B, let p := μ.real {x | (fun i : Fin n => b ((T^[i.val]) x)) = w}; -p * Real.log p) / n) atTop (𝓝 0)

/-- Finite-alphabet zero-entropy correlation cut. -/
def H3 : Prop := ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω), MeasurePreserving T μ μ → (∀ s t : Set Ω, MeasurableSet s → MeasurableSet t → Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) → 3 ≤ Fintype.card I → ∀ d : ℕ → I → ℕ, (∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω, (∀ j, MeasurableSet (s j)) → Tendsto (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop (𝓝 (∏ j, μ (s j)))) → ∀ (A B : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] (a : Ω → A), Measurable a → ∀ (b : A → B) (v : B → ℝ), (∫ x, v (b (a x)) ∂μ) = 0 → Tendsto (fun n : ℕ => (∑ w : Fin n → B, let p := μ.real {x | (fun i : Fin n => b (a ((T^[i.val]) x))) = w}; -p * Real.log p) / n) atTop (𝓝 0) → ∀ (i : I) (f : I → A → ℝ), (∀ j z, |f j z| ≤ 1) → (∀ z, f i z = v (b z)) → Tendsto (fun r => ∫ x, ∏ j, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0)

section
variable {Ω : Type} [m₀ : MeasurableSpace Ω]

lemma tail_exists (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω) :
    ∃ mt : MeasurableSpace Ω, ∀ s, MeasurableSet[mt] s ↔
      MeasurableSet[m₀] s ∧ ∀ n, ∃ t, MeasurableSet[m n] t ∧ μ.real (symmDiff s t) = 0 := by
  refine ⟨{ MeasurableSet' := fun s => MeasurableSet[m₀] s ∧ ∀ n, ∃ t, MeasurableSet[m n] t ∧
      μ.real (symmDiff s t) = 0
            measurableSet_empty := ⟨MeasurableSet.empty,fun n =>
              ⟨∅,@MeasurableSet.empty Ω (m n),by simp⟩⟩
            measurableSet_compl := ?_
            measurableSet_iUnion := ?_ },fun s => Iff.rfl⟩
  · rintro s ⟨hs,h⟩
    refine ⟨hs.compl,fun n => ?_⟩
    obtain ⟨t,ht,he⟩ := h n
    exact ⟨tᶜ,ht.compl,by rwa [compl_symmDiff_compl]⟩
  · intro s hs
    refine ⟨MeasurableSet.iUnion fun i => (hs i).1,fun n => ?_⟩
    choose t ht he using fun i => (hs i).2 n
    refine ⟨⋃ i, t i,MeasurableSet.iUnion ht,?_⟩
    have h0 i : μ (symmDiff (s i) (t i)) = 0 := (measureReal_eq_zero_iff (μ := μ)).mp (he i)
    apply (measureReal_eq_zero_iff (μ := μ)).mpr
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null h0)
    simp only [Set.mem_symmDiff,Set.mem_iUnion,not_exists] at hx ⊢
    rcases hx with ⟨⟨i,hi⟩,hn⟩ | ⟨⟨i,hi⟩,hn⟩
    · exact ⟨i,Or.inl ⟨hi,hn i⟩⟩
    · exact ⟨i,Or.inr ⟨hi,hn i⟩⟩

lemma tail_le {μ : Measure Ω} {m : ℕ → MeasurableSpace Ω} {mt : MeasurableSpace Ω}
    (hmt : ∀ s, MeasurableSet[mt] s ↔
      MeasurableSet[m₀] s ∧ ∀ n, ∃ t, MeasurableSet[m n] t ∧ μ.real (symmDiff s t) = 0) : mt ≤ m₀ :=
  fun s hs => ((hmt s).mp hs).1

lemma integral_comp_preserving (μ : Measure Ω) (U : Ω → Ω) (hU : MeasurePreserving U μ μ)
    (f : Ω → ℝ) (hf : Measurable f) : (∫ x, f (U x) ∂μ) = ∫ x, f x ∂μ := by
  have h := integral_map (μ := μ) hU.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map U μ))
  simpa only [hU.map_eq] using h.symm

lemma integral_mean_interval (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hg : Measurable g) (hb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, g x ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  have hi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  exact ⟨integral_nonneg fun x => (hb x).1, by
    simpa using integral_mono hi (integrable_const (1:ℝ)) (fun x => (hb x).2)⟩

lemma real_integrable_bound (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (C : ℝ) (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

lemma clipped_ae (μ : Measure Ω) (m : MeasurableSpace Ω) (f : Ω → ℝ)
    (hf : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0:ℝ) 1) :
    (fun x => max 0 (min 1 (μ[f | m] x))) =ᵐ[μ] μ[f | m] := by
  let : MeasurableSpace Ω := m₀
  have hn := condExp_nonneg (m := m) (hf.mono fun _ h => h.1)
  have hb := condExp_le_nonneg_const (m := m) (show (0:ℝ) ≤ 1 by norm_num) (hf.mono fun _ h => h.2)
  filter_upwards [hn,hb] with x hx hy
  change (0:ℝ) ≤ μ[f | m] x at hx
  simp only [min_eq_right hy,max_eq_right hx]

lemma exists_simple_interval_approx (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (g : Ω → ℝ) (hg : Measurable[m] g) (hb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s : @SimpleFunc Ω m ℝ, (∀ x, s x ∈ Set.Icc (0:ℝ) 1) ∧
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
  let : MeasurableSpace Ω := m₀
  have ht : Tendsto (fun n => ∫ x, |s n x-g x| ∂μ) atTop (𝓝 (0:ℝ)) := by
    simpa only [integral_zero,Pi.sub_apply] using tendsto_integral_of_dominated_convergence (μ := μ)
      (fun _ => (1:ℝ)) (fun n => ((hsm n).sub hgm).abs.aestronglyMeasurable)
      (integrable_const _) hbound (Eventually.of_forall hlim)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨s n,hs n,hn⟩

lemma centered_pairing_distance (μ : Measure Ω) [IsProbabilityMeasure μ]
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
  have hgm := integral_mean_interval μ g hg hgb
  have hsm := integral_mean_interval μ s hs hsb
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
      rw [integral_add hiU (integrable_const _),integral_comp_preserving μ U hU (fun x => |s x-g x|) (hs.sub hg).abs]
      simp
    _ ≤ _ := by linarith

lemma prod_replace_dep {I : Type} [Fintype I] [DecidableEq I] (i : I) (v f : I → ℝ) :
    (∏ j, if j=i then v j else f j) = v i * ∏ j ∈ Finset.univ.erase i, f j := by
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj)]

end

section
variable {Ω I A : Type} [m₀ : MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]

/-- Remote past generated by the observable at times `-(n+1), -(n+2), …`. -/
lemma past_coord (T : Ω ≃ᵐ Ω) (a : Ω → A) (n q : ℕ) :
    Measurable[⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance]
      (fun x => a ((T.symm)^[n+q+1] x)) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le q le_rfl)

lemma past_le (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a) (n : ℕ) :
    (⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance) ≤ m₀ :=
  iSup_le fun q => (ha.comp (T.symm.measurable.iterate _)).comap_le

lemma past_anti (T : Ω ≃ᵐ Ω) (a : Ω → A) :
    Antitone fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance := by
  intro n l h
  apply iSup_le
  intro q
  refine le_iSup_of_le (l-n+q) ?_
  have : n+(l-n+q)+1 = l+q+1 := by omega
  simp only [this]
  exact le_rfl

lemma symm_iterate_apply (T : Ω ≃ᵐ Ω) (p q : ℕ) (x : Ω) :
    (T.symm)^[p] ((T^[p+q]) x) = (T^[q]) x := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply,show p+1+q = (q+p)+1 by omega,Function.iterate_succ_apply',
      MeasurableEquiv.symm_apply_apply,show q+p = p+q by omega,ih]

theorem tail_correlation_zero (hcut : H3) (hent : H2) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    (a : Ω → A) (ha : Measurable a)
    (g : Ω → ℝ) (hg : Measurable[Classical.choose (tail_exists μ (fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance))] g) (hgb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (i : I) (f : I → A → ℝ) (hf : ∀ j z, |f j z| ≤ 1) :
    Tendsto (fun r => ∫ x, (g ((T^[d r i]) x)-∫ y, g y ∂μ) *
      ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  have hmt := Classical.choose_spec (tail_exists μ (fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance))
  generalize Classical.choose (tail_exists μ (fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance)) = mt at hmt hg
  let : MeasurableSpace Ω := m₀
  have hm : mt ≤ m₀ := tail_le hmt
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
  obtain ⟨s,hs,hsapprox⟩ := exists_simple_interval_approx μ mt hm g hg hgb (ε/4) (by positivity)
  let : MeasurableSpace Ω := mt
  let B := ↥s.range
  let b : Ω → B := fun x => ⟨s x,s.mem_range_self x⟩
  have hbm : Measurable[mt] b := s.measurable.subtype_mk
  have hsm : Measurable[m₀] (fun x => s x) := s.measurable.mono hm le_rfl
  have hsrange : ∀ z ∈ s.range, z ∈ Set.Icc (0:ℝ) 1 := SimpleFunc.forall_mem_range.mpr hs
  let : MeasurableSpace Ω := m₀
  have hbm' : Measurable b := hbm.mono hm le_rfl
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let : Nonempty B := ⟨b (Classical.arbitrary Ω)⟩
  let v : B → ℝ := fun z => z.val-∫ x, s x ∂μ
  have hmean := integral_mean_interval μ s hsm hs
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
  have hH := hent Ω A B μ T hT a ha b hbm' (fun U n => by
    obtain ⟨t,ht,he⟩ := ((hmt _).mp (hbm (Set.toFinite U).measurableSet)).2 n
    exact ⟨t,ht,he⟩)
  have ht := hcut Ω I μ T hT hmix hk d hrect (A × B) B
    (fun x => (a x,b x)) (ha.prodMk hbm') Prod.snd v hc hH i
    (fun j z => if j=i then v z.2 else f j z.1)
    (fun j z => by split_ifs; exact hv _; exact hf _ _) (fun _ => if_pos rfl)
  have ht' : Tendsto (fun r => ∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ) atTop (𝓝 0) := by
    simpa only [prod_replace_dep,b,v,w] using ht
  have he := ht'.eventually (Metric.ball_mem_nhds (0:ℝ) (by positivity : 0 < ε/2))
  filter_upwards [he] with r hr
  change dist (∫ x, (g ((T^[d r i]) x)-∫ y, g y ∂μ)*w r x ∂μ) 0 < ε
  rw [Real.dist_eq,sub_zero]
  have hd := centered_pairing_distance μ (T^[d r i]) (hT.iterate _) g s (w r) hgm hsm (hwm r) hgb hs (hwb r)
  have hr' : |∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ| < ε/2 := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hr
  have htri := abs_add_le
    ((∫ x, (g ((T^[d r i]) x)-∫ y, g y ∂μ)*w r x ∂μ) -
      (∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ))
    (∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ)
  rw [sub_add_cancel] at htri
  linarith

theorem remote_last_replacement (hmart : H1) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (d : ℕ → I → ℕ) (i : I) (hremote : ∀ r j, j ≠ i → d r j+r < d r i)
    (a : Ω → A) (ha : Measurable a)
    (f : I → A → ℝ) (hf : ∀ j z, f j z ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun r => ∫ x,
      (f i (a ((T^[d r i]) x)) - max 0 (min 1 (μ[(fun y => f i (a y)) | Classical.choose (tail_exists μ (fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance))] ((T^[d r i]) x)))) *
      ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  have hmt := Classical.choose_spec (tail_exists μ (fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance))
  generalize Classical.choose (tail_exists μ (fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance)) = mt at hmt ⊢
  let : MeasurableSpace Ω := m₀
  let m (n : ℕ) := ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance
  have hm n : m n ≤ m₀ := past_le T a ha n
  have hm' : mt ≤ m₀ := tail_le hmt
  let w r x := ∏ j ∈ Finset.univ.erase i, f j (a ((T.symm)^[d r i-d r j] x))
  have hw r : Measurable[m r] (w r) := by
    apply Finset.measurable_prod
    intro j hj
    apply (measurable_of_finite (f j)).comp
    have hh := hremote r j (Finset.ne_of_mem_erase hj)
    have he : d r i-d r j = r+(d r i-d r j-r-1)+1 := by omega
    rw [he]
    exact past_coord T a r _
  have hwb r x : |w r x| ≤ 1 := by
    dsimp [w]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => by
      rw [abs_of_nonneg (hf j _).1]; exact (hf j _).2)
  have hfm : Measurable (fun x => f i (a x)) := (measurable_of_finite _).comp ha
  have hfb x : |f i (a x)| ≤ 1 := by rw [abs_of_nonneg (hf i _).1]; exact (hf i _).2
  have hflp : MemLp (fun x => f i (a x)) 2 μ := MemLp.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hfb x)
  have hrep := hmart Ω μ m hm (past_anti T a) _ hflp w hw hwb mt hmt
  let g := fun x => max 0 (min 1 (μ[(fun y => f i (a y)) | mt] x))
  have hgm : Measurable g := (measurable_const.max (measurable_const.min
    (stronglyMeasurable_condExp (m := mt)).measurable)).mono hm' le_rfl
  have hgae : g =ᵐ[μ] μ[(fun x => f i (a x)) | mt] :=
    clipped_ae μ mt _ (Eventually.of_forall fun x => hf i (a x))
  have he r : (∫ x, (f i (a x)-g x)*w r x ∂μ) =
      ∫ x, (f i (a x)-μ[(fun x => f i (a x)) | mt] x)*w r x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hgae] with x hx
    rw [hx]
  have ht : Tendsto (fun r => ∫ x, (f i (a x)-g x)*w r x ∂μ) atTop (𝓝 0) := by
    simpa only [he] using hrep
  convert ht using 1
  funext r
  have hwm : Measurable (w r) := (hw r).mono (hm r) le_rfl
  have hi := integral_comp_preserving μ (T^[d r i]) (hT.iterate (d r i))
    (fun x => (f i (a x)-g x)*w r x) ((hfm.sub hgm).mul hwm)
  rw [←hi]
  apply integral_congr_ae
  filter_upwards with x
  change (_-g ((T^[d r i]) x))*_ = (_-g ((T^[d r i]) x))*_
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hh := hremote r j (Finset.ne_of_mem_erase hj)
  have hs := symm_iterate_apply T (d r i-d r j) (d r j) x
  rw [Nat.sub_add_cancel (by omega : d r j ≤ d r i)] at hs
  rw [hs]

theorem last_centered (hmart : H1) (hent : H2) (hcut : H3) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    (i : I) (hremote : ∀ r j, j ≠ i → d r j+r < d r i)
    (a : Ω → A) (ha : Measurable a) (f : I → A → ℝ)
    (hf : ∀ j z, f j z ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun r => ∫ x, (f i (a ((T^[d r i]) x))-∫ y, f i (a y) ∂μ) *
      ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  have hmt := Classical.choose_spec (tail_exists μ (fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance))
  have htail := tail_correlation_zero hcut hent μ T hT hmix hk d hrect a ha
    (fun x => max 0 (min 1 (μ[(fun y => f i (a y)) | Classical.choose (tail_exists μ (fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance))] x)))
    (measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable))
    (fun x => ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩) i f
    (fun j z => by rw [abs_of_nonneg (hf j z).1]; exact (hf j z).2)
  have hrep := remote_last_replacement hmart μ T hT d i hremote a ha f hf
  generalize Classical.choose (tail_exists μ (fun n : ℕ => ⨆ q : ℕ, MeasurableSpace.comap (fun x => a ((T.symm)^[n+q+1] x)) inferInstance)) = mt at hmt htail hrep
  let : MeasurableSpace Ω := m₀
  have hm : mt ≤ m₀ := tail_le hmt
  let g := fun x => max 0 (min 1 (μ[(fun y => f i (a y)) | mt] x))
  have hg : Measurable[mt] g :=
    measurable_const.max (measurable_const.min (stronglyMeasurable_condExp (m := mt)).measurable)
  have hgb x : g x ∈ Set.Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hgm : Measurable g := hg.mono hm le_rfl
  have hf1 j z : |f j z| ≤ 1 := by rw [abs_of_nonneg (hf j z).1]; exact (hf j z).2
  have hc : (∫ x, g x ∂μ) = ∫ x, f i (a x) ∂μ := by
    rw [integral_congr_ae (clipped_ae μ mt _ (Eventually.of_forall fun x => hf i (a x))),
      integral_condExp hm]
  have ht := hrep.add htail
  rw [add_zero] at ht
  convert ht using 1
  funext r
  let w x := ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x))
  have hwm : Measurable w := Finset.measurable_prod _ fun j _ =>
    (measurable_of_finite _).comp (ha.comp (T.measurable.iterate _))
  have hw x : |w x| ≤ 1 := by
    dsimp [w]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hf1 j _)
  have hfm : Measurable (fun x => f i (a ((T^[d r i]) x))) :=
    (measurable_of_finite _).comp (ha.comp (T.measurable.iterate _))
  have hi1 : Integrable (fun x => (f i (a ((T^[d r i]) x))-g ((T^[d r i]) x))*w x) μ := by
    apply real_integrable_bound μ ((hfm.sub (hgm.comp (T.measurable.iterate _))).mul hwm) 1
    intro x
    simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hw x)
    exact abs_le.mpr ⟨by linarith [(hf i (a ((T^[d r i]) x))).1,(hgb ((T^[d r i]) x)).2],
      by linarith [(hf i (a ((T^[d r i]) x))).2,(hgb ((T^[d r i]) x)).1]⟩
  have hmean := integral_mean_interval μ g hgm hgb
  have hi2 : Integrable (fun x => (g ((T^[d r i]) x)-∫ y, g y ∂μ)*w x) μ := by
    apply real_integrable_bound μ (((hgm.comp (T.measurable.iterate _)).sub measurable_const).mul hwm) 1
    intro x
    simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hw x)
    exact abs_le.mpr ⟨by linarith [(hgb ((T^[d r i]) x)).1,hmean.2],
      by linarith [(hgb ((T^[d r i]) x)).2,hmean.1]⟩
  change (∫ x, (_-_)*w x ∂μ) = (∫ x, _*w x ∂μ)+(∫ x, _*w x ∂μ)
  rw [←integral_add hi1 hi2]
  apply integral_congr_ae
  filter_upwards with x
  simp only [hc]
  ring

end

section
variable {Ω : Type} [MeasurableSpace Ω]

lemma ind_prod {I : Type} [Fintype I] (s : I → Set Ω) (x : Ω) :
    (∏ i, (s i).indicator (1 : Ω → ℝ) x) = (⋂ i, s i).indicator 1 x := by
  classical
  by_cases hx : x ∈ ⋂ i, s i
  · have hmem i : x ∈ s i := Set.mem_iInter.mp hx i
    simp [hx,hmem]
  · have hn : ∃ i, x ∉ s i := by simpa only [Set.mem_iInter,not_forall] using hx
    obtain ⟨i,hi⟩ := hn
    rw [Set.indicator_of_notMem hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem higher_rectangle (hmart : H1) (hent : H2) (hcut : H3) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    {k : ℕ} (hk : 3 ≤ k) (d : ℕ → Fin k → ℕ) (hd : ∀ r i j, i < j → d r i+r < d r j)
    (hrect : ∀ J : Finset (Fin k), J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop (𝓝 (∏ j : J, μ (s j))))
    (S : Fin k → Set Ω) (hS : ∀ j, MeasurableSet (S j)) :
    Tendsto (fun r => μ (⋂ j, (T^[d r j]) ⁻¹' S j)) atTop (𝓝 (∏ j, μ (S j))) := by
  classical
  let i : Fin k := ⟨k-1,by omega⟩
  have hremote r j (hj : j ≠ i) : d r j+r < d r i := by
    apply hd r j i
    have hne : j.val ≠ k-1 := fun h => hj (Fin.ext h)
    have := j.isLt
    change j.val < k-1
    omega
  let a : Ω → (Fin k → Bool) := fun x j => if x ∈ S j then true else false
  have ha : Measurable a := measurable_pi_lambda _ fun j =>
    Measurable.ite (hS j) measurable_const measurable_const
  let f : Fin k → (Fin k → Bool) → ℝ := fun j z => if z j then 1 else 0
  have hf j z : f j z ∈ Set.Icc (0:ℝ) 1 := by dsimp [f]; split_ifs <;> norm_num
  have hfa j x : f j (a x) = (S j).indicator 1 x := by
    by_cases hx : x ∈ S j <;> simp [f,a,hx]
  have ht := last_centered hmart hent hcut μ T hT hmix (by simpa using hk) d hrect i hremote a ha f hf
  simp_rw [hfa] at ht
  rw [integral_indicator_one (hS i)] at ht
  let J : Finset (Fin k) := Finset.univ.erase i
  have hJ : J ≠ Finset.univ := by
    intro h
    have : i ∈ J := h ▸ Finset.mem_univ i
    exact Finset.notMem_erase i Finset.univ this
  have hp := hrect J hJ (fun j => S j) (fun j => hS j)
  have hpR := (ENNReal.continuousAt_toReal (show (∏ j : J, μ (S j)) ≠ ⊤ from
    ENNReal.prod_ne_top (fun _ _ => measure_ne_top μ _))).tendsto.comp hp
  let w r x := ∏ j ∈ J, (S j).indicator (1 : Ω → ℝ) ((T^[d r j]) x)
  let B r j := (T^[d r j]) ⁻¹' S j
  have hB r j : MeasurableSet (B r j) := (hS j).preimage (T.measurable.iterate _)
  have hpre r j x : (S j).indicator (1 : Ω → ℝ) ((T^[d r j]) x) = (B r j).indicator 1 x := rfl
  have wind r x : w r x = (⋂ j : J, B r j).indicator 1 x := by
    rw [← ind_prod (fun j : J => B r j) x]
    exact (Finset.prod_coe_sort J (fun j => (B r j).indicator (1 : Ω → ℝ) x)).symm
  have hind (s : Set Ω) (hs : MeasurableSet s) : Integrable (s.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hwi r : Integrable (w r) μ := by
    rw [funext (wind r)]; exact hind _ (MeasurableSet.iInter (fun j => hB r (j : J)))
  have hew r : (∫ x, w r x ∂μ) = (μ (⋂ j : J, (T^[d r j]) ⁻¹' S j)).toReal := by
    simp_rw [wind]; exact integral_indicator_one (MeasurableSet.iInter (fun j => hB r (j : J)))
  have hpR' : Tendsto (fun r => ∫ x, w r x ∂μ) atTop (𝓝 (∏ j ∈ J, (μ (S j)).toReal)) := by
    change Tendsto (fun r => (μ (⋂ j : J, (T^[d r j]) ⁻¹' S j)).toReal) atTop
      (𝓝 ((∏ j : J, μ (S j)).toReal)) at hpR
    rw [ENNReal.toReal_prod,Finset.prod_coe_sort J (fun j => (μ (S j)).toReal)] at hpR
    simpa only [hew] using hpR
  have hwhole r : (∫ x, ∏ j, (S j).indicator (1 : Ω → ℝ) ((T^[d r j]) x) ∂μ) =
      (μ (⋂ j, (T^[d r j]) ⁻¹' S j)).toReal := by
    simp_rw [hpre,ind_prod]
    exact integral_indicator_one (MeasurableSet.iInter (hB r))
  have hsplit r : (∫ x, ((S i).indicator (1 : Ω → ℝ) ((T^[d r i]) x)-(μ (S i)).toReal)*w r x ∂μ) =
      (μ (⋂ j, (T^[d r j]) ⁻¹' S j)).toReal - (μ (S i)).toReal*(∫ x, w r x ∂μ) := by
    have hi : Integrable (fun x => (S i).indicator (1 : Ω → ℝ) ((T^[d r i]) x)*w r x) μ := by
      have e x : (S i).indicator (1 : Ω → ℝ) ((T^[d r i]) x) * w r x = (⋂ j, B r j).indicator 1 x := by
        rw [← ind_prod (B r) x]
        exact Finset.mul_prod_erase _ (fun j => (B r j).indicator (1 : Ω → ℝ) x) (Finset.mem_univ i)
      simp_rw [e]; exact hind _ (MeasurableSet.iInter (hB r))
    simp_rw [sub_mul]
    rw [integral_sub hi ((hwi r).const_mul _),integral_const_mul]
    congr 1
    rw [←hwhole]
    apply integral_congr_ae
    filter_upwards with x
    exact Finset.mul_prod_erase Finset.univ (fun j => (S j).indicator (1 : Ω → ℝ) ((T^[d r j]) x)) (Finset.mem_univ i)
  change Tendsto (fun r => ∫ x, ((S i).indicator (1 : Ω → ℝ) ((T^[d r i]) x)-(μ (S i)).toReal)*w r x ∂μ) atTop (𝓝 0) at ht
  simp_rw [hsplit] at ht
  have hconst : Tendsto (fun _ : ℕ => (μ (S i)).toReal) atTop (𝓝 ((μ (S i)).toReal)) := tendsto_const_nhds
  have hsum := ht.add (hconst.mul hpR')
  change Tendsto (fun r => ((μ (⋂ j, (T^[d r j]) ⁻¹' S j)).toReal -
    (μ (S i)).toReal*(∫ x, w r x ∂μ))+(μ (S i)).toReal*(∫ x, w r x ∂μ)) atTop
    (𝓝 (0+(μ (S i)).toReal*(∏ j ∈ J, (μ (S j)).toReal))) at hsum
  simp only [sub_add_cancel,zero_add] at hsum
  have hprod : (μ (S i)).toReal*(∏ j ∈ J, (μ (S j)).toReal) = (∏ j, μ (S j)).toReal := by
    rw [ENNReal.toReal_prod]
    exact Finset.mul_prod_erase Finset.univ (fun j => (μ (S j)).toReal) (Finset.mem_univ i)
  rw [hprod] at hsum
  exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top μ _)
    (ENNReal.prod_ne_top (fun _ _ => measure_ne_top μ _))).mp hsum

end

theorem main : H1 → H2 → H3 → OMA.R_wp_rokhlin_s_R1.H2 := by
  intro hmart hent hcut X _ μ _ T hT hmix k hk d hd hrect A hA
  exact higher_rectangle hmart hent hcut μ T hT hmix hk d hd hrect A hA

end OMA.R_wp_rokhlin_s_R1_H2_R1
