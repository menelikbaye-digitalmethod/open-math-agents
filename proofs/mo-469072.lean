import OMAStatements.S_mo_469072

namespace OMA.P_mo_469072

open MeasureTheory TopologicalSpace OMA.S_mo_469072

/-- Separability of L^p(X,Y), given an isometric embedding of `Y` into a separable normed group
`E`: transport the question to the second-countable space `Lp E p μ`. -/
theorem core {X Y E : Type*} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [NormedAddCommGroup E] [SeparableSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] [MeasureTheory.IsSeparable μ] (p : ℝ) (hp : 1 ≤ p)
    (ι : Y → E) (hι : Isometry ι) :
    ∃ S : Set (X → Y), S.Countable ∧ S ⊆ LpSet μ p ∧
      ∀ f ∈ LpSet μ p, ∀ ε : ℝ, 0 < ε → ∃ g ∈ S, Dp μ p f g < ENNReal.ofReal ε := by
  obtain ⟨P, hP⟩ : ∃ P : ENNReal, P = ENNReal.ofReal p := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    rw [hP, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hP0 : P ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  have hPtop : P ≠ ⊤ := by
    rw [hP]
    exact ENNReal.ofReal_ne_top
  have hPr : P.toReal = p := by
    rw [hP]
    exact ENNReal.toReal_ofReal (by linarith)
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ P) := ⟨hP1⟩
  have : Fact (P ≠ ⊤) := ⟨hPtop⟩
  -- every member of L^p(X,Y) gives a member of `Lp E P μ`
  have hmem : ∀ f ∈ LpSet μ p, MemLp (fun x => ι (f x)) P μ := by
    rintro f ⟨hf, y₀, hy₀⟩
    have haesm : AEStronglyMeasurable (fun x => ι (f x)) μ :=
      (hι.continuous.comp_stronglyMeasurable hf.stronglyMeasurable).aestronglyMeasurable
    have h1 : MemLp (fun x => ι (f x) - ι y₀) P μ := by
      refine ⟨haesm.sub aestronglyMeasurable_const, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hP0 hPtop, hPr]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have e : (∫⁻ x, ‖ι (f x) - ι y₀‖ₑ ^ p ∂μ) = ∫⁻ x, edist (f x) y₀ ^ p ∂μ :=
        lintegral_congr fun x => by rw [← edist_eq_enorm_sub, hι.edist_eq]
      rw [e]
      exact hy₀.ne
    have h2 : MemLp (fun _ : X => ι y₀) P μ := memLp_const _
    have h3 := h1.add h2
    have e : ((fun x => ι (f x) - ι y₀) + fun _ : X => ι y₀) = fun x => ι (f x) := by
      funext x
      simp
    rw [e] at h3
    exact h3
  have hdist : ∀ (f g : X → Y) (hf : f ∈ LpSet μ p) (hg : g ∈ LpSet μ p),
      edist ((hmem f hf).toLp _) ((hmem g hg).toLp _) = Dp μ p f g := by
    intro f g hf hg
    rw [Lp.edist_toLp_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hP0 hPtop, hPr]
    unfold Dp
    congr 1
    exact lintegral_congr fun x => by
      rw [Pi.sub_apply, ← edist_eq_enorm_sub, hι.edist_eq]
  -- the image of L^p(X,Y) in the second-countable space `Lp E P μ`
  obtain ⟨A, hA⟩ : ∃ A : Set (Lp E P μ),
      A = {u | ∃ (f : X → Y) (hf : f ∈ LpSet μ p), u = (hmem f hf).toLp _} := ⟨_, rfl⟩
  obtain ⟨t, htA, htc, hAt⟩ := (IsSeparable.of_separableSpace A).exists_countable_dense_subset
  have hch : ∀ u : t, ∃ (f : X → Y) (hf : f ∈ LpSet μ p), (u : Lp E P μ) = (hmem f hf).toLp _ := by
    intro u
    have := htA u.2
    rw [hA] at this
    exact this
  choose φ hφ hφeq using hch
  have : Countable t := htc.to_subtype
  refine ⟨Set.range φ, Set.countable_range φ, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact hφ u
  · intro f hf ε hε
    have hfA : (hmem f hf).toLp _ ∈ A := by
      rw [hA]
      exact ⟨f, hf, rfl⟩
    obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.mp (hAt hfA) ε hε
    refine ⟨φ ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩, ?_⟩
    rw [← hdist f _ hf (hφ ⟨b, hb⟩), ← hφeq ⟨b, hb⟩]
    exact edist_lt_ofReal.mpr hdb

end OMA.P_mo_469072

open OMA.P_mo_469072 TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_469072.main := by
  intro X Y _ _ _ _ _ _ _ _ μ _ p hp
  obtain ⟨ι₀, hι₀⟩ := KuratowskiEmbedding.exists_isometric_embedding Y
  have hsep := ((isSeparable_range hι₀.continuous).span (R := ℝ)).closure
  have hss : SeparableSpace (Submodule.span ℝ (Set.range ι₀)).topologicalClosure :=
    hsep.separableSpace
  exact core μ p hp
    (fun y => (⟨ι₀ y, subset_closure (Submodule.subset_span (Set.mem_range_self y))⟩ :
      (Submodule.span ℝ (Set.range ι₀)).topologicalClosure))
    (fun a b => hι₀ a b)
