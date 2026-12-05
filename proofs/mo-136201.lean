import OMAStatements.S_mo_136201
import Mathlib

/-!
Proof idea (a direct construction, using only basic topology and measure theory).

1. Fix a countable basis `B` of the compact metrizable space `X`. Code a point `x` by the
   Boolean vector `code x : B → Bool`, `code x U = true` iff `x ∈ closure U`. Each coordinate is
   the indicator of a closed set, so `code` is Borel measurable (but not continuous).
2. Let `Γ` be the closure in `(B → Bool) × X` of the graph `{(code x, x)}`. Key lemma: two points
   of `Γ` with the same first coordinate are equal. Indeed if `(a, x), (a, y) ∈ Γ` with `x ≠ y`,
   pick a basic `U` with `x ∈ U` and `y ∉ closure U` (regularity). If `a U = true`, the closed set
   `{r | r.1 U = false ∨ r.2 ∈ closure U}` contains the graph, hence `Γ`, so `y ∈ closure U`;
   if `a U = false`, the closed set `{r | r.1 U = true ∨ r.2 ∉ U}` contains `Γ`, so `x ∉ U`.
3. Let `Y` be the set of `c : ℤ^d → (B → Bool) × X` with `c v ∈ Γ` and `(c v).2 = v +ᵥ (c 0).2`
   for all `v`, with the shift action `(w +ᵥ c) v = c (v + w)` and `F c = (c 0).2`. `Y` is closed
   in a compact product, hence compact Hausdorff; it is totally separated because two distinct
   points differ at some `v`, and then (by the key lemma) in some Boolean coordinate, which gives
   a clopen set; so the clopen sets form a basis. `F` is continuous, equivariant and onto.
4. The map `s x = (v ↦ (code (v +ᵥ x), v +ᵥ x))` lands in `Y`, is Borel measurable (all spaces
   are second countable, so Borel sets of the countable products are the product σ-algebras),
   satisfies `F ∘ s = id` and `s (w +ᵥ x) = w +ᵥ s x`. Hence `ν = s_* μ` is a probability measure
   with `F_* ν = μ` and `(w +ᵥ ·)_* ν = s_* ((w +ᵥ ·)_* μ) = s_* μ = ν`.
-/

open MeasureTheory TopologicalSpace

universe u

namespace I1P

variable (d : ℕ) (X : Type u) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [AddAction (Fin d → ℤ) X] [ContinuousConstVAdd (Fin d → ℤ) X]

/-- index set: the elements of a countable basis -/
abbrev Idx : Type u := ↥(countableBasis X)

open scoped Classical in
noncomputable def code (x : X) : Idx X → Bool := fun U => decide (x ∈ closure U.1)

/-- the closure of the graph of the code -/
def Gam : Set ((Idx X → Bool) × X) := closure (Set.range fun x : X => (code X x, x))

lemma key (p q : (Idx X → Bool) × X) (hp : p ∈ Gam X) (hq : q ∈ Gam X) (h : p.1 = q.1) :
    p.2 = q.2 := by
  have : SecondCountableTopology X := by
    let _ := metrizableSpaceMetric X; infer_instance
  by_contra hne
  have hB := isBasis_countableBasis X
  obtain ⟨V, hV, hVc, hVy⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_compl_singleton.mem_nhds (show p.2 ∈ ({q.2}ᶜ : Set X) from hne))
  obtain ⟨U, hU, hxU, hUV⟩ := hB.mem_nhds_iff.1 hV
  have hy : q.2 ∉ closure U := fun h' => (hVy ((closure_minimal hUV hVc) h')) rfl
  set i : Idx X := ⟨U, hU⟩
  cases ha : p.1 i with
  | true =>
    have hS : IsClosed {r : (Idx X → Bool) × X | r.1 i = false ∨ r.2 ∈ closure U} := by
      apply IsClosed.union
      · have hc : Continuous fun r : (Idx X → Bool) × X => r.1 i := by fun_prop
        exact IsClosed.preimage hc (isClosed_discrete ({false} : Set Bool))
      · exact isClosed_closure.preimage continuous_snd
    have hsub : Gam X ⊆ {r : (Idx X → Bool) × X | r.1 i = false ∨ r.2 ∈ closure U} := by
      apply closure_minimal _ hS
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ closure U
      · exact Or.inr hx
      · left; simp [code, i, hx]
    rcases hsub hq with h1 | h1
    · rw [← h, ha] at h1; exact absurd h1 (by decide)
    · exact hy h1
  | false =>
    have hS : IsClosed {r : (Idx X → Bool) × X | r.1 i = true ∨ r.2 ∈ Uᶜ} := by
      apply IsClosed.union
      · have hc : Continuous fun r : (Idx X → Bool) × X => r.1 i := by fun_prop
        exact IsClosed.preimage hc (isClosed_discrete ({true} : Set Bool))
      · exact (hB.isOpen hU).isClosed_compl.preimage continuous_snd
    have hsub : Gam X ⊆ {r : (Idx X → Bool) × X | r.1 i = true ∨ r.2 ∈ Uᶜ} := by
      apply closure_minimal _ hS
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ closure U
      · left; simp [code, i, hx]
      · right; exact fun h' => hx (subset_closure h')
    rcases hsub hp with h1 | h1
    · rw [ha] at h1; exact absurd h1 (by decide)
    · exact h1 hxU


/-- the set of admissible codes -/
def Ys : Set ((Fin d → ℤ) → (Idx X → Bool) × X) :=
  {c | ∀ v, c v ∈ Gam X ∧ (c v).2 = v +ᵥ (c 0).2}

abbrev Y : Type u := ↥(Ys d X)

lemma shift_mem (w : Fin d → ℤ) (c : Y d X) : (fun v => c.1 (v + w)) ∈ Ys d X := by
  intro v
  refine ⟨(c.2 (v + w)).1, ?_⟩
  simp only [zero_add]
  rw [(c.2 (v + w)).2, (c.2 w).2, add_vadd]

instance act : AddAction (Fin d → ℤ) (Y d X) where
  vadd w c := ⟨fun v => c.1 (v + w), shift_mem d X w c⟩
  zero_vadd c := by
    apply Subtype.ext; funext v; show c.1 (v + 0) = c.1 v; rw [add_zero]
  add_vadd w₁ w₂ c := by
    apply Subtype.ext; funext v
    show c.1 (v + (w₁ + w₂)) = c.1 (v + w₁ + w₂)
    rw [add_assoc]

lemma vadd_val (w : Fin d → ℤ) (c : Y d X) (v : Fin d → ℤ) :
    (w +ᵥ c).1 v = c.1 (v + w) := rfl

instance : ContinuousConstVAdd (Fin d → ℤ) (Y d X) where
  continuous_const_vadd w := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    exact (continuous_apply (v + w)).comp continuous_subtype_val

lemma isClosed_Ys : IsClosed (Ys d X) := by
  have : Ys d X = ⋂ v, ({c | c v ∈ Gam X} ∩ {c | (c v).2 = v +ᵥ (c 0).2}) := by
    ext c; simp [Ys]
  rw [this]
  refine isClosed_iInter fun v => IsClosed.inter ?_ ?_
  · exact isClosed_closure.preimage (continuous_apply v)
  · exact isClosed_eq (continuous_snd.comp (continuous_apply v))
      ((continuous_const_vadd v).comp (continuous_snd.comp (continuous_apply 0)))

instance : CompactSpace (Y d X) := isCompact_iff_compactSpace.1 (isClosed_Ys d X).isCompact

instance : TotallySeparatedSpace (Y d X) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro c c' hne
  have : ∃ v, c.1 v ≠ c'.1 v := Function.ne_iff.1 (fun h => hne (Subtype.ext h))
  obtain ⟨v, hv⟩ := this
  have h1 : (c.1 v).1 ≠ (c'.1 v).1 := by
    intro h1
    exact hv (Prod.ext h1 (key X _ _ (c.2 v).1 (c'.2 v).1 h1))
  have : ∃ U, (c.1 v).1 U ≠ (c'.1 v).1 U := Function.ne_iff.1 h1
  obtain ⟨U, hU⟩ := this
  refine ⟨(fun e : Y d X => (e.1 v).1 U) ⁻¹' {(c.1 v).1 U}, ?_, rfl, ?_⟩
  · have hc : Continuous fun e : Y d X => (e.1 v).1 U :=
      ((continuous_apply U).comp continuous_fst).comp
        ((continuous_apply v).comp continuous_subtype_val)
    exact (isClopen_discrete _).preimage hc
  · simpa [eq_comm] using hU


lemma vadd_F (w : Fin d → ℤ) (c : Y d X) : ((w +ᵥ c).1 0).2 = w +ᵥ (c.1 0).2 := by
  rw [vadd_val, zero_add, (c.2 w).2]

lemma sec_mem (x : X) : (fun v : Fin d → ℤ => (code X (v +ᵥ x), v +ᵥ x)) ∈ Ys d X := by
  intro v
  exact ⟨subset_closure ⟨_, rfl⟩, by simp⟩

noncomputable def sec (x : X) : Y d X := ⟨_, sec_mem d X x⟩

lemma sec_vadd (w : Fin d → ℤ) (x : X) : sec d X (w +ᵥ x) = w +ᵥ sec d X x := by
  apply Subtype.ext; funext v
  show (code X (v +ᵥ (w +ᵥ x)), v +ᵥ (w +ᵥ x)) = (code X ((v + w) +ᵥ x), (v + w) +ᵥ x)
  rw [add_vadd]

lemma F_sec (x : X) : ((sec d X x).1 0).2 = x := by
  show (0 : Fin d → ℤ) +ᵥ x = x
  rw [zero_vadd]

instance secX : SecondCountableTopology X := by
  let _ := metrizableSpaceMetric X; infer_instance

variable [MeasurableSpace X] [BorelSpace X]

lemma measurable_code : Measurable (code X) := by
  apply measurable_pi_lambda
  intro U
  apply measurable_to_countable'
  intro b
  cases b
  · have : (fun x => code X x U) ⁻¹' {false} = (closure U.1)ᶜ := by
      ext x; simp [code]
    rw [this]; exact isClosed_closure.measurableSet.compl
  · have : (fun x => code X x U) ⁻¹' {true} = closure U.1 := by
      ext x; simp [code]
    rw [this]; exact isClosed_closure.measurableSet

lemma measurable_sec : Measurable (sec d X) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact ((measurable_code X).comp (continuous_const_vadd v).measurable).prodMk
    (continuous_const_vadd v).measurable

end I1P

theorem main' (d : ℕ) (X : Type u) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [AddAction (Fin d → ℤ) X] [ContinuousConstVAdd (Fin d → ℤ) X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hinv : ∀ v : Fin d → ℤ, μ.map (fun x => v +ᵥ x) = μ)
    (_hfaithful : μ.IsOpenPosMeasure) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : MeasurableSpace Y)
      (_ : AddAction (Fin d → ℤ) Y),
      BorelSpace Y ∧ CompactSpace Y ∧ T2Space Y ∧ MetrizableSpace Y ∧
      IsTopologicalBasis {s : Set Y | IsClopen s} ∧
      ContinuousConstVAdd (Fin d → ℤ) Y ∧
      ∃ F : Y → X, Continuous F ∧ Function.Surjective F ∧
        (∀ (v : Fin d → ℤ) (y : Y), F (v +ᵥ y) = v +ᵥ F y) ∧
        ∃ ν : Measure Y, IsProbabilityMeasure ν ∧
          (∀ v : Fin d → ℤ, ν.map (fun y => v +ᵥ y) = ν) ∧ ν.map F = μ := by
  refine ⟨I1P.Y d X, inferInstance, inferInstance, I1P.act d X, inferInstance, inferInstance,
    inferInstance, inferInstance, isTopologicalBasis_isClopen, inferInstance, fun c => (c.1 0).2, ?_, ?_, ?_,
    μ.map (I1P.sec d X), ?_, ?_, ?_⟩
  · exact continuous_snd.comp ((continuous_apply 0).comp continuous_subtype_val)
  · intro x; exact ⟨I1P.sec d X x, I1P.F_sec d X x⟩
  · intro v c; exact I1P.vadd_F d X v c
  · exact Measure.isProbabilityMeasure_map (I1P.measurable_sec d X).aemeasurable
  · intro v
    rw [Measure.map_map (continuous_const_vadd v).measurable (I1P.measurable_sec d X)]
    have : (fun y : I1P.Y d X => v +ᵥ y) ∘ I1P.sec d X = I1P.sec d X ∘ (fun x => v +ᵥ x) := by
      funext x; exact (I1P.sec_vadd d X v x).symm
    rw [this, ← Measure.map_map (I1P.measurable_sec d X) (continuous_const_vadd v).measurable,
      hinv v]
  · have hF : Continuous fun c : I1P.Y d X => (c.1 0).2 :=
      continuous_snd.comp ((continuous_apply 0).comp continuous_subtype_val)
    rw [Measure.map_map hF.measurable (I1P.measurable_sec d X)]
    have : (fun c : I1P.Y d X => (c.1 0).2) ∘ I1P.sec d X = id := by
      funext x; exact I1P.F_sec d X x
    rw [this, Measure.map_id]

theorem OMA.solution : type_of% @OMA.S_mo_136201.main :=
  fun d X _ _ _ _ _ _ _ μ _ hinv hf => main' d X μ hinv hf
