import OMAStatements.S_mo_362926
import Mathlib
open OMA.S_mo_362926 Filter Topology
private abbrev K := ZMod 2
local instance : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
private abbrev R := ℕ → K
private def res (s : Finset ℕ) : R →ₐ[K] (s → K) := { toFun := fun f i => f i.val, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl, commutes' := fun _ => rfl }
private lemma basic (U : Set R) (hU : U ∈ 𝓝 0) : ∃ s : Finset ℕ, ∀ f : R, (∀ i ∈ s, f i = 0) → f ∈ U := by
  rw [nhds_pi] at hU
  obtain ⟨s, hfin, V, hV, hs⟩ := Filter.mem_pi.mp hU
  refine ⟨hfin.toFinset, fun f hf => hs (fun i hi => ?_)⟩
  rw [hf i (hfin.mem_toFinset.mpr hi)]
  exact mem_of_mem_nhds (hV i)
private lemma prof : ProfiniteAlg K R := by
  intro U hU
  obtain ⟨s,hs⟩ := basic U hU
  let a := res s
  refine ⟨RingHom.ker a.toRingHom, ?_, ?_, ?_⟩
  · change IsOpen (a ⁻¹' {0})
    exact (isOpen_discrete _).preimage (continuous_pi (fun i => continuous_apply i.val))
  · intro f hf
    apply hs f
    intro i hi
    exact congrFun (show a f = 0 from hf) ⟨i,hi⟩
  · have hsur : Function.Surjective a := by
      intro g
      refine ⟨fun i => if h : i ∈ s then g ⟨i,h⟩ else 0, ?_⟩
      funext i
      change (if h : i.val ∈ s then g ⟨i.val,h⟩ else 0) = g i
      simp [i.property]
    let b := Ideal.quotientKerAlgEquivOfSurjective hsur
    exact FiniteDimensional.of_injective b.toLinearMap b.injective
theorem OMA.solution : type_of% @OMA.S_mo_362926.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k R _ _ _ _ _ _ _ _ h U hU
    obtain ⟨I,hI,hS,-⟩ := h U hU
    exact ⟨I,hI,hS⟩
  · intro R _ _ _ _ _ _ h
    exact h.1
  · intro h
    obtain ⟨I,ho,hp⟩ := (h K R prof).2
    obtain ⟨s,hs⟩ := basic _ (ho.mem_nhds I.zero_mem)
    obtain ⟨j,hj⟩ := s.exists_notMem
    let e : R := fun i => if i = j then 1 else 0
    have he : e ∈ I := hs _ (by intro i hi; simp [e, show i ≠ j by intro he; subst i; contradiction])
    have hu : {f : R | f j = 0} ∈ 𝓝 0 := by
      change (fun f : R => f j) ⁻¹' ({0} : Set K) ∈ 𝓝 0
      apply IsOpen.mem_nhds
      · exact IsOpen.preimage (continuous_apply j) (isOpen_discrete _)
      · rfl
    obtain ⟨n,hn⟩ := hp _ hu
    have hz := hn (Ideal.pow_mem_pow he n)
    change (e ^ n) j = 0 at hz
    simpa [Pi.pow_apply,e] using hz
