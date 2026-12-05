import OMAStatements.S_mo_433936

namespace OrdinalClubMeasure

open Set Filter MeasureTheory Order Cardinal
open scoped Cardinal Ordinal ENNReal Topology Classical

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] [Nonempty α]
variable {X : Type*} (e : α → X)

def Large (s : Set X) := ∃ c : Set α, IsClub c ∧ c ⊆ e ⁻¹' s

theorem large_mono {s t : Set X} (h : s ⊆ t) : Large e s → Large e t := by
  rintro ⟨c,hc,hs⟩
  exact ⟨c,hc,hs.trans (preimage_mono h)⟩

theorem large_univ : Large e univ := ⟨univ,.univ,by simp⟩

theorem not_large_empty : ¬ Large e ∅ := by
  rintro ⟨c,hc,hs⟩
  obtain ⟨x,hx⟩ := hc.nonempty
  exact hs hx

theorem incompatible (cof' : cof α ≠ ℵ₀) {s t : Set X} (hd : Disjoint s t) :
    Large e s → ¬ Large e t := by
  rintro ⟨c,hc,hcs⟩ ⟨d,hd',hdt⟩
  obtain ⟨x,hxc,hxd⟩ := (hc.inter cof' hd').nonempty
  exact Set.disjoint_left.mp hd (hcs hxc) (hdt hxd)

theorem large_compl_union (cof' : cof α ≠ ℵ₀) {s : ℕ → Set X}
    (h : ∀ n, Large e (s n)ᶜ) : Large e (⋃ n, s n)ᶜ := by
  choose c hc hs using h
  refine ⟨⋂ n, c n,IsClub.iInter_of_countable cof' hc,?_⟩
  intro x hx he
  obtain ⟨n,hn⟩ := mem_iUnion.mp he
  exact hs n (mem_iInter.mp hx n) hn

variable [TopologicalSpace α] [OrderTopology α] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]

theorem dir_closed {s : Set α} (hs : IsClosed s) : DirSupClosed s := by
  intro t ht ne _ x hx
  exact closure_minimal ht hs (hx.mem_closure ne)

theorem dichotomy (cont : Continuous e) (cof' : cof α ≠ ℵ₀) {s : Set X}
    (hs : MeasurableSet s) : Large e s ∨ Large e sᶜ := by
  rw [BorelSpace.measurable_eq (α := X),borel_eq_generateFrom_isClosed] at hs
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC s hs _ =>
    have hcl : IsClosed (e ⁻¹' s) := (show IsClosed s from hs).preimage cont
    by_cases h : IsCofinal (e ⁻¹' s)
    · exact Or.inl ⟨_,⟨dir_closed hcl,h⟩,Subset.rfl⟩
    · obtain ⟨a,ha⟩ := not_isCofinal_iff.mp h
      refine Or.inr ⟨Ici a,⟨dir_closed isClosed_Ici,?_⟩,?_⟩
      · intro x
        exact ⟨max a x,le_max_left _ _,le_max_right _ _⟩
      · exact fun x hx he => (ha x he).not_ge hx
  | empty => exact Or.inr (by simpa using large_univ e)
  | compl s _ ih => simpa only [compl_compl] using ih.symm
  | iUnion s _ ih =>
    by_cases h : ∃ i, Large e (s i)
    · obtain ⟨i,hi⟩ := h
      exact Or.inl (large_mono e (subset_iUnion _ i) hi)
    · exact Or.inr (large_compl_union e cof' (fun i => (ih i).resolve_left (fun hi => h ⟨i,hi⟩)))

theorem measure_exists (cont : Continuous e) (cof' : cof α ≠ ℵ₀) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ s : Set X, MeasurableSet s → μ s = (if Large e s then (1 : ENNReal) else 0) := by
  classical
  let w (s : Set X) : ENNReal := if Large e s then 1 else 0
  have zero : w ∅ = 0 := if_neg (not_large_empty e)
  have count {f : ℕ → Set X} (hm : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (Function.onFun Disjoint f)) : w (⋃ i, f i) = ∑' i, w (f i) := by
    by_cases h : ∃ i, Large e (f i)
    · obtain ⟨i,hi⟩ := h
      rw [tsum_eq_single i]
      · simp [w,hi,large_mono e (subset_iUnion f i) hi]
      · intro j hj
        exact if_neg (incompatible e cof' (hd hj.symm) hi)
    · have nh (i : ℕ) : ¬ Large e (f i) := fun hi => h ⟨i,hi⟩
      have comp := large_compl_union e cof' fun i => (dichotomy e cont cof' (hm i)).resolve_left (nh i)
      have tot : ¬ Large e (⋃ i, f i) := incompatible e cof' disjoint_compl_left comp
      simp [w,nh,tot]
  let μ : Measure X := Measure.ofMeasurable (fun s _ => w s) zero (fun {_} hm hd => count hm hd)
  have eqv (s : Set X) (hs : MeasurableSet s) : μ s = w s := Measure.ofMeasurable_apply s hs
  exact ⟨μ,⟨by rw [eqv _ MeasurableSet.univ]; exact if_pos (large_univ e)⟩,eqv⟩

theorem zero_one_ergodic {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (h : ∀ s : Set Y, MeasurableSet s → μ s = 0 ∨ μ s = 1) : Ergodic id μ := by
  refine ⟨MeasurePreserving.id μ,⟨?_⟩⟩
  intro s hs _
  rw [eventuallyConst_set']
  simpa [hs] using (h s hs)

end OrdinalClubMeasure

open OrdinalClubMeasure Set Filter MeasureTheory Order Cardinal
open scoped Cardinal Ordinal ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433936.main) := by
  classical
  intro all
  let α := (ω₁ : Ordinal.{0}).ToType
  haveI : Nonempty α := Ordinal.nonempty_toType_iff.mpr (isSuccLimit_omega 1).ne_bot
  letI : OrderBot α := WellFoundedLT.toOrderBot α
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot α
  letI : NoMaxOrder α := Ordinal.toType_noMax_of_succ_lt (fun a ha => (isSuccLimit_omega 1).succ_lt ha)
  letI : TopologicalSpace α := Preorder.topology α
  haveI : OrderTopology α := ⟨rfl⟩
  haveI : WeaklyLocallyCompactSpace α := ⟨fun a => by
    obtain ⟨b,hab⟩ := exists_gt a
    exact ⟨Icc ⊥ b,isCompact_Icc,mem_of_superset (Iio_mem_nhds hab) (fun x hx => ⟨bot_le,hx.le⟩)⟩⟩
  let X := OnePoint α
  let e : α → X := OnePoint.some
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  have cof' : cof α ≠ ℵ₀ := by
    change cof (ω₁ : Ordinal.{0}).ToType ≠ _
    rw [Ordinal.cof_toType,Cardinal.cof_omega_one]
    exact aleph0_lt_aleph_one.ne'
  obtain ⟨μ,hp,calcμ⟩ := measure_exists e OnePoint.continuous_coe cof'
  letI : IsProbabilityMeasure μ := hp
  have erg : Ergodic id μ := zero_one_ergodic μ fun s hs => by
    rw [calcμ s hs]; split <;> simp
  have single (x : X) : μ {x} = 0 := by
    rw [calcμ _ (measurableSet_singleton _)]
    apply if_neg
    rintro ⟨c,hc,sub⟩
    obtain ⟨a,ha⟩ := hc.nonempty
    obtain ⟨b,hab⟩ := exists_gt a
    obtain ⟨d,hd,hbd⟩ := hc.isCofinal b
    have ea : e a = x := sub ha
    have ed : e d = x := sub hd
    exact (hab.trans_le hbd).ne (OnePoint.coe_injective (ea.trans ed.symm))
  let E := {ν : Measure X // IsProbabilityMeasure ν ∧ Ergodic id ν}
  let m : E := ⟨μ,hp,erg⟩
  obtain ⟨f,hf⟩ := all X id continuous_id
  obtain ⟨hs,one,other⟩ := hf m
  have empty : f m = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    let dx : E := ⟨Measure.dirac x,inferInstance,zero_one_ergodic _ fun _ _ => Measure.dirac_apply_eq_zero_or_one⟩
    have ne : dx ≠ m := by
      intro he
      have h := congrArg (fun a : E => a.val {x}) he
      change Measure.dirac x {x} = μ {x} at h
      simpa [single] using h
    have h := other dx ne
    change Measure.dirac x (f m) = 0 at h
    rw [Measure.dirac_apply_of_mem hx] at h
    exact one_ne_zero h
  rw [empty,measure_empty] at one
  exact zero_ne_one one
