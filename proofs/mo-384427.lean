import OMAStatements.S_mo_384427
import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_384427
universe u
variable {k : Type u} [Field k]
private theorem aff {R : CommRingCat.{u}} (f : Spec R ⟶ B k) : FiniteExtensions f := by
  intro D T j _ h d b
  apply Set.Subsingleton.finite
  intro a ha c hc
  exact h R (ha.1.trans hc.1.symm)
private theorem sub {X Y : Scheme.{u}} (i : X ⟶ Y) [Mono i] {f : Y ⟶ B k} (h : FiniteExtensions f) : FiniteExtensions (i ≫ f) := by
  intro D T j ht hj d b
  apply Set.Finite.of_finite_image (f := fun a => a ≫ i) _ (fun a _ c _ e => (cancel_mono i).mp e)
  apply (h j ht hj (d ≫ i) b).subset
  rintro _ ⟨a, ⟨e,v⟩, rfl⟩
  exact ⟨by rw [← Category.assoc,e], by rwa [Category.assoc]⟩
theorem OMA.solution : type_of% @OMA.S_mo_384427.main := by
  classical
  intro k _ X f hf
  induction hf with
  | space => exact aff _
  | affinize => exact aff _
  | closed i _ h => exact sub i h
  | opened i _ h => exact sub i h
  | prod hf hg h g =>
    rename_i X Y f q
    intro D T j ht hj d b
    let p := pullback.fst f q
    let r := pullback.snd f q
    apply Set.Finite.of_finite_image (f := fun a => (a ≫ p, a ≫ r)) _ (fun a _ c _ e => pullback.hom_ext (congrArg Prod.fst e) (congrArg Prod.snd e))
    apply ((h j ht hj (d ≫ p) b).prod (g j ht hj (d ≫ r) b)).subset
    rintro _ ⟨a, ⟨e,v⟩, rfl⟩
    exact ⟨⟨by rw [← Category.assoc,e], by simpa [p] using v⟩, ⟨by rw [← Category.assoc,e], by simpa [r,Category.assoc,← pullback.condition] using v⟩⟩
  | @glue X f s cov h ih =>
    intro D T j ht hj d b
    obtain ⟨t, ht⟩ := ht
    let S := {a : T ⟶ X | j ≫ a = d ∧ a ≫ f = b}
    let P (U : X.Opens) := {a ∈ S | Set.range a ⊆ Set.range U.ι}
    have hp (U : X.Opens) (hu : U ∈ s) : (P U).Finite := by
      by_cases hn : (P U).Nonempty
      · obtain ⟨a, ha⟩ := hn
        let l := IsOpenImmersion.lift U.ι a ha.2
        have hl : l ≫ U.ι = a := IsOpenImmersion.lift_fac ..
        apply ((ih U hu j ⟨t,ht⟩ hj (j ≫ l) b).image (fun z => z ≫ U.ι)).subset
        intro c hc
        let m := IsOpenImmersion.lift U.ι c hc.2
        have hm : m ≫ U.ι = c := IsOpenImmersion.lift_fac ..
        refine ⟨m, ⟨(cancel_mono U.ι).mp ?_, ?_⟩, hm⟩
        · simp only [Category.assoc, hm, hl]; exact hc.1.1.trans ha.1.1.symm
        · rw [← Category.assoc,hm]; exact hc.1.2
      · rw [Set.not_nonempty_iff_eq_empty.mp hn]; exact Set.finite_empty
    apply (s.finite_toSet.biUnion hp).subset
    intro a ha
    obtain ⟨U,hu, hU⟩ := cov (a t)
    refine Set.mem_iUnion₂.mpr ⟨U,hu,ha,?_⟩
    rintro _ ⟨x,rfl⟩
    rw [Scheme.Opens.range_ι]
    have e := ht (a ⁻¹ᵁ U) hU
    change x ∈ a ⁻¹ᵁ U
    rw [e]; trivial
