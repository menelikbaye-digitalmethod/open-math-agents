import OMAStatements.S_mo_453978
import Mathlib
open OMA.S_mo_453978 Filter
private theorem conv {G : Type*} [Group G] {F : Filter G} {hn : F.NeBot} {hc : CauchyRes F} {g : G} (e : canon g = limits F hn hc) : ConvergesRes F g := by
  intro N
  have h := congrArg (fun x : Lim G => x.val N) e
  exact (hc N).choose_spec.mono fun k hk => hk.trans h.symm

theorem OMA.solution : type_of% @OMA.S_mo_453978.main := by
  intro G _
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨hi,hs⟩
    constructor
    · intro g hg
      by_contra! hh
      apply hg
      apply hi
      apply Subtype.ext
      funext N
      exact (QuotientGroup.eq_one_iff g).mpr (hh N) |>.trans (map_one (residue N)).symm
    · intro F hn hc
      obtain ⟨g,e⟩ := hs (limits F hn hc)
      exact ⟨g,conv e⟩
  · rintro ⟨hr,hc⟩
    constructor
    · intro a b e
      by_contra h
      obtain ⟨N,hn⟩ := hr (a⁻¹*b) (fun he => h (inv_mul_eq_one.mp he))
      exact hn (QuotientGroup.eq.mp (congrArg (fun x : Lim G => x.val N) e))
    · intro x
      let f (N : Idx G) : G := (QuotientGroup.mk_surjective (x.val N)).choose
      have hf (N : Idx G) : residue N (f N) = x.val N := (QuotientGroup.mk_surjective (x.val N)).choose_spec
      let F := Filter.map f atBot
      letI : Nonempty (Idx G) := ⟨⟨⊤,inferInstance,inferInstance⟩⟩
      haveI hnF : F.NeBot := atBot_neBot.map f
      have ev (N : Idx G) : ∀ᶠ k in F, residue N k = x.val N := by
        apply (eventually_le_atBot N).mono
        intro M hM
        exact x.property M N hM _ (hf M)
      obtain ⟨g,hg⟩ := hc F hnF (fun N => ⟨_,ev N⟩)
      refine ⟨g, Subtype.ext (funext fun N => ?_)⟩
      obtain ⟨k,hk,hk'⟩ := ((hg N).and (ev N)).exists
      exact hk.symm.trans hk'
  · rintro F hn hc h ⟨g,e⟩
    exact h ⟨g,conv e⟩
