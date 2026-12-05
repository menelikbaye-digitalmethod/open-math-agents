import OMAStatements.S_mo_263955
import Mathlib

open Set Filter TopologicalSpace Topology OMA.S_mo_263955

theorem OMA.solution : type_of% @OMA.S_mo_263955.main := by
  refine ⟨fun X Y _ _ t ht hexp => ?_, fun h => ?_⟩
  · classical
    let _ := t; have _ := ht
    let g : Prop → Opens X := fun p => if p then ⊤ else ⊥
    have hg : Continuous g := (hexp Prop sierpinskiSpace g).2 <| by
      convert (continuous_fst : Continuous (Prod.fst : Prop × X → Prop)) using 1
      ext p; by_cases hp : p.1 <;> simp [g, hp]
    have htb : (⊤ : Opens X) = ⊥ := by_contra fun hne => by
      have hf := Filter.mem_top_iff_forall.1 (nhds_false ▸ (isOpen_compl_singleton.preimage hg).mem_nhds (by simp [g, Ne.symm hne] : False ∈ g ⁻¹' {⊤}ᶜ)) True
      simp [g] at hf
    have _ : IsEmpty X := ⟨fun x => by have hx : x ∈ (⊤ : Opens X) := trivial; simp [htb] at hx⟩
    let _ : TopologicalSpace C(X, Y) := onMaps t
    have _ : Subsingleton C(X, Y) := ⟨fun _ _ => ContinuousMap.ext fun x => isEmptyElim x⟩
    exact ⟨inferInstance, inferInstance⟩
  · let _ : TopologicalSpace (Opens Unit) := ⊥
    have _ : DiscreteTopology (Opens Unit) := ⟨rfl⟩
    let _ : TopologicalSpace C(Unit, OnePoint ℕ) := onMaps (⊥ : TopologicalSpace (Opens Unit))
    have _ : CompactSpace C(Unit, OnePoint ℕ) := h Unit (OnePoint ℕ) ⊥ inferInstance inferInstance
    have _ : DiscreteTopology C(Unit, OnePoint ℕ) := discreteTopology_iff_isOpen_singleton.2 fun f =>
      isOpen_generateFrom_of_mem ⟨{⊥}, isOpen_discrete _, ⟨{f ()}ᶜ, isOpen_compl_singleton⟩, by
        ext g; simp only [mem_singleton_iff, mem_setOf]; refine ⟨fun e => ?_, fun he => ContinuousMap.ext fun | () => ?_⟩
        · subst e; ext ⟨⟩; simp [Opens.coe_comap]
        · by_contra hne; have hm : () ∈ Opens.comap g ⟨{f ()}ᶜ, isOpen_compl_singleton⟩ := hne; simp [he] at hm⟩
    have _ : Infinite C(Unit, OnePoint ℕ) := Infinite.of_injective (fun n : ℕ => ContinuousMap.const Unit (n : OnePoint ℕ))
      fun _ _ he => OnePoint.coe_injective (congrArg (· ()) he)
    have _ : Finite C(Unit, OnePoint ℕ) := finite_of_compact_of_discrete
    exact _root_.not_finite C(Unit, OnePoint ℕ)
