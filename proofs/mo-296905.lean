import OMAStatements.S_mo_296905


namespace Mo296905Proof

open MeasureTheory ProbabilityTheory Set Topology
open OMA.S_mo_296905
open scoped ENNReal NNReal

def projection : ℝ × ℝ →+ ℝ := AddMonoidHom.fst ℝ ℝ

theorem proj_measurable : Measurable projection :=
  measurable_fst

theorem regular_dirac (x : ℝ × ℝ) : RegularProbability (Measure.dirac x) :=
  ⟨inferInstance, inferInstance⟩

noncomputable def graphKernel (f : ℝ → ℝ) (hf : Measurable f) : Kernel ℝ (ℝ × ℝ) :=
  Kernel.deterministic (fun h => (h, f h)) (measurable_id.prodMk hf)

theorem graph_dirac (f : ℝ → ℝ) (hf : Measurable f) (h : ℝ) :
    Disintegrates projection (Measure.dirac (h, f h)) (graphKernel f hf) := by
  have hmap : (Measure.dirac (h, f h)).map projection = Measure.dirac h :=
    Measure.map_dirac' proj_measurable _
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [graphKernel, Kernel.deterministic_apply]
    exact regular_dirac _
  · rw [hmap, ae_dirac_eq]
    change graphKernel f hf h (projection ⁻¹' {h}) = 1
    rw [graphKernel, Kernel.deterministic_apply]
    exact Measure.dirac_apply_of_mem (by rfl)
  · intro B _
    rw [hmap, lintegral_dirac, graphKernel, Kernel.deterministic_apply]

theorem kernel_at_atom (x : ℝ × ℝ) (K : Kernel ℝ (ℝ × ℝ))
    (hK : Disintegrates projection (Measure.dirac x) K) :
    K x.1 = Measure.dirac x := by
  ext B hB
  have h := hK.2.2 B hB
  rw [Measure.map_dirac' proj_measurable, lintegral_dirac] at h
  exact h.symm

theorem conflict (K : Kernel ℝ (ℝ × ℝ))
    (h₁ : Disintegrates projection (Measure.dirac (1, 1)) K)
    (h₂ : Disintegrates projection (Measure.dirac (1, 0)) K) : False := by
  have h := (kernel_at_atom (1, 1) K h₁).symm.trans (kernel_at_atom (1, 0) K h₂)
  have hs := congrArg (fun μ : Measure (ℝ × ℝ) => μ {(1, 1)}) h
  norm_num [Measure.dirac_apply, Set.indicator_apply] at hs

theorem no_fiber_rule : ¬ FiberRule projection := by
  rintro ⟨F, hF⟩
  let K := graphKernel id measurable_id
  let L := graphKernel (fun _ => 0) measurable_const
  apply conflict (F K L)
  · have h := hF (Measure.dirac (1, 1)) (Measure.dirac (0, 0)) K L
        (regular_dirac _) (regular_dirac _)
        (graph_dirac id measurable_id 1) (graph_dirac (fun _ => 0) measurable_const 0)
    simpa [Prod.mk_add_mk] using h
  · have h := hF (Measure.dirac (0, 0)) (Measure.dirac (1, 0)) K L
        (regular_dirac _) (regular_dirac _)
        (graph_dirac id measurable_id 0) (graph_dirac (fun _ => 0) measurable_const 1)
    simpa [Prod.mk_add_mk] using h

noncomputable def drift (a b : ℝ) (t : ℝ≥0) : Measure (ℝ × ℝ) :=
  Measure.dirac (a * (t : ℝ), b * (t : ℝ))

theorem drift_semigroup (a b : ℝ) : IsConvolutionSemigroup (drift a b) := by
  constructor
  · change drift a b 0 = Measure.dirac ((0 : ℝ), (0 : ℝ))
    simp [drift]
  · intro s t
    simp [drift, mul_add, Prod.mk_add_mk]

theorem no_semigroup_rule : ¬ SemigroupFiberRule projection := by
  rintro ⟨F, hF⟩
  let K : ℝ≥0 → Kernel ℝ (ℝ × ℝ) := fun _ => graphKernel id measurable_id
  let L : ℝ≥0 → Kernel ℝ (ℝ × ℝ) := fun _ => graphKernel (fun _ => 0) measurable_const
  have hdiag (t : ℝ≥0) :
      RegularProbability (drift 1 1 t) ∧ Disintegrates projection (drift 1 1 t) (K t) :=
    ⟨regular_dirac _, by simpa [drift, K] using graph_dirac id measurable_id (t : ℝ)⟩
  have hk0 (t : ℝ≥0) :
      RegularProbability (drift 0 0 t) ∧ Disintegrates projection (drift 0 0 t) (K t) :=
    ⟨regular_dirac _, by simpa [drift, K] using graph_dirac id measurable_id 0⟩
  have hl0 (t : ℝ≥0) :
      RegularProbability (drift 0 0 t) ∧ Disintegrates projection (drift 0 0 t) (L t) :=
    ⟨regular_dirac _, by simpa [drift, L] using graph_dirac (fun _ => 0) measurable_const 0⟩
  have hhor (t : ℝ≥0) :
      RegularProbability (drift 1 0 t) ∧ Disintegrates projection (drift 1 0 t) (L t) :=
    ⟨regular_dirac _, by simpa [drift, L] using graph_dirac (fun _ => 0) measurable_const (t : ℝ)⟩
  apply conflict (F K L 1 1)
  · simpa [drift, Prod.mk_add_mk] using hF _ _ K L (drift_semigroup 1 1)
      (drift_semigroup 0 0) hdiag hl0 1 1
  · simpa [drift, Prod.mk_add_mk] using hF _ _ K L (drift_semigroup 0 0)
      (drift_semigroup 1 0) hk0 hhor 1 1

end Mo296905Proof

open Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296905.main) := by
  intro h
  have hq : IsQuotientMap Mo296905Proof.projection := isQuotientMap_fst
  have hboth := h (ℝ × ℝ) ℝ Mo296905Proof.projection hq
  have hfail := And.intro Mo296905Proof.no_fiber_rule Mo296905Proof.no_semigroup_rule
  tauto
