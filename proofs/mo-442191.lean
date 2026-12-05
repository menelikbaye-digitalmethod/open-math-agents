import OMAStatements.S_mo_442191
import Mathlib

open OMA.S_mo_442191

theorem OMA.solution : type_of% @OMA.S_mo_442191.main := by
  intro X _ _
  classical
  let U : Ultrafilter X := Filter.hyperfilter X
  let φ : Set X → Bool := fun A => decide (A ∈ U)
  let t : TopologicalSpace (Set X) := TopologicalSpace.induced φ ⊥
  have hφ : @Continuous _ _ t _ φ := continuous_induced_dom
  refine ⟨t, ?_, ?_⟩
  · intro htop
    have hopen : @IsOpen _ t {A : Set X | φ A = true} := ⟨{true}, isOpen_discrete _, rfl⟩
    rw [htop] at hopen
    rcases TopologicalSpace.isOpen_top_iff _ |>.1 hopen with h | h
    · have : (Set.univ : Set X) ∈ ({A : Set X | φ A = true}) := by
        exact decide_eq_true (Ultrafilter.mem_coe.1 Filter.univ_mem)
      rw [h] at this; exact this
    · have : (∅ : Set X) ∈ ({A : Set X | φ A = true}) := by rw [h]; trivial
      simp [φ] at this
  · letI : TopologicalSpace (Set X) := t
    have hp : Continuous fun ab : Set X × Set X => (φ ab.1, φ ab.2) :=
      (hφ.comp continuous_fst).prodMk (hφ.comp continuous_snd)
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply continuous_induced_rng.2
      have : (φ ∘ fun x : X => ({x} : Set X)) = fun _ => false := by
        funext x
        simp only [Function.comp, φ, decide_eq_false_iff_not]
        exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton x)
      rw [this]; exact continuous_const
    · apply continuous_induced_rng.2
      have : (φ ∘ fun ab : Set X × Set X => ab.1 ∪ ab.2) =
          (fun p : Bool × Bool => p.1 || p.2) ∘ fun ab => (φ ab.1, φ ab.2) := by
        funext ab; simp [φ, Ultrafilter.union_mem_iff]
      rw [this]; exact continuous_of_discreteTopology.comp hp
    · apply continuous_induced_rng.2
      have : (φ ∘ fun ab : Set X × Set X => ab.1 ∩ ab.2) =
          (fun p : Bool × Bool => p.1 && p.2) ∘ fun ab => (φ ab.1, φ ab.2) := by
        funext ab; simp [φ, ← Ultrafilter.mem_coe, Filter.inter_mem_iff]
      rw [this]; exact continuous_of_discreteTopology.comp hp
    · apply continuous_induced_rng.2
      have : (φ ∘ fun ab : Set X × Set X => ab.1 \ ab.2) =
          (fun p : Bool × Bool => p.1 && !p.2) ∘ fun ab => (φ ab.1, φ ab.2) := by
        funext ab; simp [φ, Set.diff_eq, ← Ultrafilter.mem_coe, Filter.inter_mem_iff]
        simp [Ultrafilter.mem_coe, Ultrafilter.compl_mem_iff_notMem]
      rw [this]; exact continuous_of_discreteTopology.comp hp
