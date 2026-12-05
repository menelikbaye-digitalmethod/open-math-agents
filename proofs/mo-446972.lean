import OMAStatements.S_mo_446972

namespace VectorMeasureLimits

open MeasureTheory Set Filter OMA.S_mo_446972
open scoped ENNReal Topology

variable {S A : Type*} [MeasurableSpace S] [NormedAddCommGroup A] [NormedSpace ℂ A]

theorem dual_bound (μ : VectorMeasure S A) (x : A →L[ℂ] ℂ) (hx : ‖x‖ ≤ 1) :
    (μ.mapRange x.toAddMonoidHom x.continuous).variation univ ≤ semivar μ :=
  le_iSup_of_le x (le_iSup_of_le hx le_rfl)

theorem point_bound (μ : VectorMeasure S A) (E : Set S) : ‖μ E‖ₑ ≤ semivar μ := by
  obtain ⟨x,hx,he⟩ := exists_dual_vector'' ℂ (μ E)
  let ν := μ.mapRange x.toAddMonoidHom x.continuous
  have h : ‖ν E‖ₑ ≤ semivar μ :=
    (ν.enorm_measure_le_variation E).trans ((measure_mono (subset_univ E)).trans (dual_bound μ x hx))
  change ‖x (μ E)‖ₑ ≤ _ at h
  simpa [← ofReal_norm,he] using h

theorem add_bound (μ ν : VectorMeasure S A) : semivar (μ+ν) ≤ semivar μ + semivar ν := by
  simp only [semivar,iSup_le_iff]
  intro x hx
  let f : A →+ ℂ := x.toAddMonoidHom
  have he : (μ+ν).mapRange f x.continuous = μ.mapRange f x.continuous + ν.mapRange f x.continuous :=
    VectorMeasure.mapRange_add (f := f) x.continuous
  change ((μ+ν).mapRange f x.continuous).variation univ ≤ _
  rw [he]
  exact (VectorMeasure.variation_add_le univ).trans (add_le_add (dual_bound μ x hx) (dual_bound ν x hx))

theorem limit_bound {μ : ℕ → VectorMeasure S A} {ν : VectorMeasure S A}
    (pt : ∀ E, Tendsto (fun n => μ n E) atTop (𝓝 (ν E))) {a : ENNReal}
    (bd : ∀ᶠ n in atTop, semivar (μ n) ≤ a) : semivar ν ≤ a := by
  simp only [semivar,iSup_le_iff]
  intro x hx
  by_contra! h
  obtain ⟨P,hP,hd,_,hlt⟩ := VectorMeasure.exists_lt_sum_of_lt_variation _ MeasurableSet.univ h
  apply hlt.not_ge
  apply le_of_tendsto (tendsto_finsetSum P (fun E _ => (x.continuous.tendsto _ |>.comp (pt E)).enorm))
  filter_upwards [bd] with n hn
  exact ((μ n |>.mapRange x.toAddMonoidHom x.continuous).le_variation MeasurableSet.univ hP hd).trans
    ((dual_bound (μ n) x hx).trans hn)

end VectorMeasureLimits

open VectorMeasureLimits MeasureTheory Filter Set OMA.S_mo_446972
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_446972.main := by
  classical
  intro S A _ _ _ _ μ hf hc
  have bd (m n : ℕ) (E : Set S) : edist (μ m E) (μ n E) ≤ semivar (μ m - μ n) := by
    rw [edist_eq_enorm_sub]
    exact point_bound (μ m - μ n) E
  have cv (E : Set S) : ∃ a : A, Tendsto (fun n => μ n E) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,h⟩ := hc ε hε
    exact ⟨N,fun m hm n hn => (bd _ _ E).trans_lt (h m n hm hn)⟩
  choose v hv using cv
  have uni : TendstoUniformly (fun n E => μ n E) v atTop := by
    rw [EMetric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ,hδ,hδε⟩ := exists_between hε
    obtain ⟨N,h⟩ := hc δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn
    intro E
    apply lt_of_le_of_lt _ hδε
    apply le_of_tendsto ((hv E).edist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (bd m n E).trans (h m n hm hn).le
  let ν : VectorMeasure S A := {
    measureOf' := v
    empty' := tendsto_nhds_unique (hv ∅) (by simp)
    not_measurable' := by
      intro E h
      exact tendsto_nhds_unique (hv E) (by simpa only [VectorMeasure.not_measurable _ h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:A)) atTop (𝓝 0)))
    m_iUnion' := by
      intro E hm hd
      let U (I : Finset ℕ) := ⋃ i ∈ I, E i
      have eqs (n : ℕ) (I : Finset ℕ) : μ n (U I) = ∑ i ∈ I, μ n (E i) :=
        VectorMeasure.of_biUnion_finset (fun _ _ _ _ hj => hd hj) (fun i _ => hm i)
      have es (I : Finset ℕ) : v (U I) = ∑ i ∈ I, v (E i) := tendsto_nhds_unique (hv _)
        (by simpa only [eqs] using tendsto_finsetSum I (fun i _ => hv (E i)))
      change Tendsto (fun I : Finset ℕ => ∑ i ∈ I, v (E i)) atTop (𝓝 (v (⋃ i, E i)))
      simp_rw [← es]
      have u' : TendstoUniformly (fun n I => μ n (U I)) (fun I => v (U I)) atTop := by
        rw [EMetric.tendstoUniformly_iff] at uni ⊢
        intro ε hε
        filter_upwards [uni ε hε] with n hn
        exact fun I => hn (U I)
      apply u'.tendsto_of_eventually_tendsto _ (hv (⋃ i, E i))
      exact Eventually.of_forall fun n => by
        simp only [eqs]
        exact (μ n).m_iUnion hm hd
  }
  have pt (E : Set S) : Tendsto (fun n => μ n E) atTop (𝓝 (ν E)) := hv E
  have both (ε : ENNReal) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, semivar (μ n - ν) ≤ ε ∧ semivar (ν - μ n) ≤ ε := by
    obtain ⟨N,h⟩ := hc ε hε
    refine ⟨N,fun n hn => ⟨?_,?_⟩⟩
    · apply limit_bound (μ := fun m => μ n - μ m) (fun E => tendsto_const_nhds.sub (pt E))
      exact (eventually_ge_atTop N).mono fun m hm => (h n m hn hm).le
    · apply limit_bound (μ := fun m => μ m - μ n) (fun E => (pt E).sub tendsto_const_nhds)
      exact (eventually_ge_atTop N).mono fun m hm => (h m n hm hn).le
  refine ⟨ν,?_,ENNReal.tendsto_nhds_zero.mpr ?_⟩
  · obtain ⟨N,h⟩ := both 1 one_pos
    have hsum := add_bound (ν - μ N) (μ N)
    rw [sub_add_cancel] at hsum
    exact hsum.trans_lt (ENNReal.add_lt_top.mpr ⟨(h N le_rfl).2.trans_lt (by simp),hf N⟩)
  · intro ε hε
    obtain ⟨N,h⟩ := both ε hε
    exact (eventually_ge_atTop N).mono fun n hn => (h n hn).1
