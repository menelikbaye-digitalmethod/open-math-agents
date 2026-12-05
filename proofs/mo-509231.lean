import OMAStatements.S_mo_509231
import Mathlib
open Set Filter Topology OMA.S_mo_509231
private lemma basic (A : Set ℕ) : IsOpen {q : Ultrafilter ℕ | A ∈ q} := by
  constructor
  exact ⟨A, rfl⟩
private lemma traceOpen {p : Ultrafilter ℕ} {U : Set (Ultrafilter ℕ)} (hu : IsOpen U) (hp : p ∈ U) : (pure ⁻¹' U : Set ℕ) ∈ p := by
  induction hu with
  | basic s hs =>
    rcases hs with ⟨A, rfl⟩
    exact hp
  | univ => exact univ_mem
  | inter s t hs ht ihs iht => exact inter_mem (ihs hp.1) (iht hp.2)
  | sUnion S hS ih =>
    rcases hp with ⟨s, hsS, hps⟩
    exact mem_of_superset (ih s hsS hps) (fun _ hn => ⟨s, hsS, hn⟩)

theorem OMA.solution : type_of% @OMA.S_mo_509231.main := by
  ext p
  simp only [mem_setOf_eq, mem_iInter]
  constructor
  · intro h k
    rw [mem_closure_iff]
    intro V hVo hVp
    obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hVo (fun _ : Fin k => p) hVp
    let A : Set ℕ := ⋂ i ∈ I, pure ⁻¹' u i
    have hI : A ∈ p := by
      exact Filter.iInter_mem.mpr fun i => Filter.iInter_mem.mpr fun hi => traceOpen (hu i hi).1 (hu i hi).2
    obtain ⟨a,d,hd,ha⟩ := h _ hI k
    refine ⟨fun i => pure (a + i.val * d), hsub ?_, a,d,hd, fun _ => rfl⟩
    intro i hi
    exact mem_iInter.mp (mem_iInter.mp (ha i) i) hi
  · intro h A hA k
    let V : Set (Fin k → Ultrafilter ℕ) := ⋂ i, (fun v => v i) ⁻¹' {q | A ∈ q}
    have hVo : IsOpen V := isOpen_iInter_of_finite fun i => (basic A).preimage (continuous_apply i)
    obtain ⟨v,hv,a,d,hd,he⟩ := mem_closure_iff.mp (h k) V hVo (mem_iInter.mpr fun _ => hA)
    refine ⟨a,d,hd,fun i => ?_⟩
    have hi : A ∈ v i := mem_iInter.mp hv i
    rw [he i] at hi
    exact hi
