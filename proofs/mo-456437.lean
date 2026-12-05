import OMAStatements.S_mo_456437
import Mathlib
open OMA.S_mo_456437 Set Topology Filter
private abbrev B := ℕ → ℕ
private abbrev e : B → OnePoint B := OnePoint.some

-- The trace on Baire space of the image of any closed set is closed.
private theorem traceClosed {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(Y, OnePoint B)) {s : Set Y} (hs : IsClosed s) : IsClosed (e ⁻¹' (f '' s)) := by
  apply IsSeqClosed.isClosed
  intro v b hv hlim
  let K := insert b (range v)
  have hk : IsCompact K := hlim.isCompact_insert_range
  have hc : IsClosed (e '' K) := OnePoint.isClosed_image_coe.mpr ⟨hk.isClosed, hk⟩
  let D := s ∩ f ⁻¹' (e '' K)
  have hd : IsCompact (f '' D) := (hs.inter (hc.preimage f.continuous)).isCompact.image f.continuous
  have hsub : f '' D ⊆ range e := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, -, h⟩ := hy.2
    exact ⟨k, h⟩
  have heq : e '' (e ⁻¹' (f '' D)) = f '' D := by rw [image_preimage_eq_inter_range, inter_eq_self_of_subset_left hsub]
  have hcompact : IsCompact (e ⁻¹' (f '' D)) := OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr (heq.symm ▸ hd : IsCompact (e '' (e ⁻¹' (f '' D))))
  have hmem : b ∈ e ⁻¹' (f '' D) := hcompact.isClosed.mem_of_tendsto hlim (Eventually.of_forall (fun n => by
    obtain ⟨y, hy, h⟩ := hv n
    exact ⟨y, ⟨hy, ⟨v n, Or.inr ⟨n,rfl⟩, h.symm⟩⟩, h⟩))
  obtain ⟨y, hy, h⟩ := hmem
  exact ⟨y,hy.1,h⟩

private theorem impossible {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y, OnePoint B)) (sur : Function.Surjective f) : False := by
  let z : B := fun _ => 0
  obtain ⟨U,hU,hz,hcl⟩ := normal_exists_closure_subset ((isClosed_singleton (x := e z)).preimage f.continuous) (OnePoint.isOpen_range_coe.preimage f.continuous) (by intro y hy; exact ⟨z, hy.symm⟩)
  let V := (e ⁻¹' (f '' Uᶜ))ᶜ
  have hopen : IsOpen V := (traceClosed f hU.isClosed_compl).isOpen_compl
  have hzV : z ∈ V := by rintro ⟨y,hy,h⟩; exact hy (hz h)
  let L := e ⁻¹' (f '' closure U)
  have heq : e '' L = f '' closure U := by
    ext t
    constructor
    · rintro ⟨_,h,rfl⟩; exact h
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨b,h⟩ := hcl hy
      exact ⟨b, ⟨y,hy,h.symm⟩, h⟩
  have hL : IsCompact L := OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr (heq ▸ isClosed_closure.isCompact.image f.continuous)
  have hVL : V ⊆ L := by
    intro b hb
    obtain ⟨y,hy⟩ := sur (e b)
    have : y ∈ U := by by_contra hn; exact hb ⟨y,hn,hy⟩
    exact ⟨y,subset_closure this,hy⟩
  -- A neighborhood restricts finitely many coordinates, but every coordinate
  -- projection of a compact subset of Baire space has finite image.
  obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hopen z hzV
  obtain ⟨i,hi⟩ := I.exists_notMem
  have hfin := (hL.image (continuous_apply i)).finite_of_discrete
  obtain ⟨n,hn⟩ := hfin.exists_notMem
  apply hn
  refine ⟨Function.update z i n, hVL (hsub ?_), Function.update_self ..⟩
  intro j hj
  rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  exact (hu j hj).2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456437.main) := by
  rintro ⟨F, -⟩
  let A : Input := ⟨TopCat.of (OnePoint B), inferInstanceAs (CompactSpace (OnePoint B)), inferInstanceAs (T1Space (OnePoint B))⟩
  exact impossible (F A).p (F A).onto
