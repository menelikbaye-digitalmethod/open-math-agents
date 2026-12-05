import OMAStatements.S_mo_95754
import Mathlib

open Bundle Topology

namespace OMA.MO95754Aux

/-- A trivialization built from a fiberwise homeomorphism over an open set. -/
noncomputable def mkTriv {X E I : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace I] [Nonempty I] (f : E → X) (x : X) (U : Set X) (hxU : x ∈ U)
    (hU : IsOpen U) (hfU : IsOpen (f ⁻¹' U)) (H : f ⁻¹' U ≃ₜ U × I)
    (hH : ∀ e, (H e).1.1 = f e) : Trivialization I f := by
  classical exact
  { toFun e := if he : f e ∈ U then ⟨(H ⟨e, he⟩).1, (H ⟨e, he⟩).2⟩ else ⟨x, Classical.arbitrary I⟩
    invFun xi := H.symm (if hx : xi.1 ∈ U then ⟨xi.1, hx⟩ else ⟨x, hxU⟩, xi.2)
    source := f ⁻¹' U
    target := U ×ˢ Set.univ
    map_source' e (he : f e ∈ U) := by simp [he]
    map_target' _ _ := Subtype.coe_prop _
    left_inv' e (he : f e ∈ U) := by simp [he]
    right_inv' xi := by rintro ⟨hx, -⟩; simpa [hx] using fun h ↦ (h (H.symm _).2).elim
    open_source := hfU
    open_target := hU.prod isOpen_univ
    continuousOn_toFun := continuousOn_iff_continuous_domRestrict.mpr <|
      ((continuous_subtype_val.prodMap continuous_id).comp H.continuous).congr
      fun ⟨e, (he : f e ∈ U)⟩ ↦ by simp [Prod.map, he]
    continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr <|
      ((continuous_subtype_val.comp H.symm.continuous).comp (by fun_prop :
        Continuous fun ui ↦ ⟨⟨_, ui.2.1⟩, ui.1.2⟩)).congr fun ⟨⟨x, i⟩, ⟨hx, _⟩⟩ ↦ by simp [hx]
    baseSet := U
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun e (he : f e ∈ U) := by simp [he, hH] }

/-- Product of a local fiberwise homeomorphism with a constant factor. -/
def prodHom {X B I K : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace I]
    [TopologicalSpace K] {f : X → B} {U : Set B} (Hm : f ⁻¹' U ≃ₜ U × I) :
    (fun z : X × K => f z.1) ⁻¹' U ≃ₜ U × (I × K) where
  toFun z := ((Hm ⟨z.1.1, z.2⟩).1, (Hm ⟨z.1.1, z.2⟩).2, z.1.2)
  invFun w := ⟨((Hm.symm (w.1, w.2.1)).1, w.2.2), (Hm.symm (w.1, w.2.1)).2⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv w := by
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Charts of the sheets of the product with the discrete integers. -/
def chartZ (H : Type*) [TopologicalSpace H] (n : ℤ) : OpenPartialHomeomorph (ℤ × H) H where
  toFun z := z.2
  invFun h := (n, h)
  source := {z | z.1 = n}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := rfl
  left_inv' z hz := by
    change z.1 = n at hz
    ext <;> simp [hz]
  right_inv' _ _ := rfl
  open_source := (isOpen_discrete {n}).preimage continuous_fst
  open_target := isOpen_univ
  continuousOn_toFun := continuous_snd.continuousOn
  continuousOn_invFun := (continuous_const.prodMk continuous_id).continuousOn

instance chartedZ (H : Type*) [TopologicalSpace H] : ChartedSpace H (ℤ × H) where
  atlas := Set.range (chartZ H)
  chartAt z := chartZ H z.1
  mem_chart_source _ := rfl
  chart_mem_atlas z := ⟨z.1, rfl⟩

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

instance : SecondCountableTopology L2 := by
  have b : HilbertBasis ℕ ℝ L2 := default
  have h1 : TopologicalSpace.IsSeparable (Submodule.span ℝ (Set.range b) : Set L2) :=
    (Set.countable_range b).isSeparable.span
  have h2 := h1.closure
  rw [← Submodule.topologicalClosure_coe, b.dense_span] at h2
  have : TopologicalSpace.SeparableSpace L2 :=
    TopologicalSpace.isSeparable_univ_iff.1 (by simpa using h2)
  exact UniformSpace.secondCountable_of_separable L2

theorem notFD : ¬ FiniteDimensional ℝ L2 := by
  intro h
  have b : HilbertBasis ℕ ℝ L2 := default
  exact Module.Finite.not_linearIndependent_of_infinite _ b.orthonormal.linearIndependent

noncomputable def fiberMap (x : Circle) (n : ℤ) : Circle.exp ⁻¹' {x} :=
  ⟨(Circle.exp_surjective x).choose + n * (2 * Real.pi),
    (Circle.exp_eq_exp.2 ⟨n, rfl⟩).trans (Circle.exp_surjective x).choose_spec⟩

theorem fiberMap_bij (x : Circle) : Function.Bijective (fiberMap x) := by
  constructor
  · intro n m hnm
    have h := congrArg Subtype.val hnm
    simp only [fiberMap] at h
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    have : (n : ℝ) = m := mul_right_cancel₀ hp (add_left_cancel h)
    exact_mod_cast this
  · rintro ⟨s, hs⟩
    have hs' : Circle.exp s = Circle.exp (Circle.exp_surjective x).choose := by
      rw [(Circle.exp_surjective x).choose_spec]; exact hs
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hs'
    exact ⟨m, Subtype.ext hm.symm⟩

theorem evenZ (x : Circle) : IsEvenlyCovered Circle.exp x ℤ := by
  have hc := Circle.isCoveringMap_exp x
  have := hc.discreteTopology_fiber
  exact hc.of_fiber_homeomorph (Equiv.ofBijective _ (fiberMap_bij x)).toHomeomorphOfDiscrete.symm

end OMA.MO95754Aux

open OMA.MO95754Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95754.main) := by
  intro h
  obtain ⟨g, -⟩ := h (EuclideanSpace ℝ (Fin 1)) L2 Circle (ℤ × L2) (ℝ × L2)
    (fun z => Circle.exp z.1) notFD (Circle.exp.continuous.comp continuous_fst)
    (fun b => ⟨((Circle.exp_surjective b).choose, 0), (Circle.exp_surjective b).choose_spec⟩)
    (fun b => by
      obtain ⟨_, U, hxU, hU, hfU, Hm, hH⟩ := evenZ b
      exact ⟨mkTriv (fun z : ℝ × L2 => Circle.exp z.1) b U hxU hU
        (hfU.preimage continuous_fst) (prodHom Hm) (fun z => hH _), hxU⟩)
  have hp : PreconnectedSpace (ℝ × L2) := inferInstance
  have := hp.constant (f := fun z => (g z).2.1) (by fun_prop)
    (x := g.symm (1, (0, 0))) (y := g.symm (1, (1, 0)))
  simp at this
