import OMAStatements.S_mo_407051

namespace OMA.X_mo_407051

open OMA.S_mo_407051

private lemma isolated_swap {V : Type*} (A : SimpleGraph V) (x y : V)
    (hx : ¬ ∃ v, A.Adj x v) (hy : ¬ ∃ v, A.Adj y v) :
    ∃ σ : autos A, σ.val x = y := by
  classical
  let s := Equiv.swap x y
  have keep (u v : V) (h : A.Adj u v) : s u = u := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e
      exact hx ⟨v,e ▸ h⟩
    · intro e
      exact hy ⟨v,e ▸ h⟩
  have preserv (u v : V) (h : A.Adj u v) : A.Adj (s u) (s v) := by
    rwa [keep u v h,keep v u h.symm]
  refine ⟨⟨s,fun u v => ⟨fun h => ?_,preserv u v⟩⟩,Equiv.swap_apply_left _ _⟩
  simpa [s] using preserv (s u) (s v) h

private lemma degree_bound {G V : Type*} [Group G] (ρ : G →* Equiv.Perm V) (tag : V → Bool)
    (hs : ∀ x y, tag x = tag y → ∃ g, ρ g x = y) : Nonempty (V ↪ Bool × G) := by
  classical
  let pick (t : Set.range tag) := t.property.choose
  let t (x : V) : Set.range tag := ⟨tag x,x,rfl⟩
  have hp (x : V) : tag (pick (t x)) = tag x := (t x).property.choose_spec
  choose k hk using fun x => hs (pick (t x)) x (hp x)
  refine ⟨⟨fun x => (tag x,k x),?_⟩⟩
  intro x y h
  have he : t x = t y := Subtype.ext (congrArg Prod.fst h)
  have hk' : k x = k y := congrArg Prod.snd h
  exact (hk x).symm.trans ((congrArg₂ (fun g p => ρ g (pick p)) hk' he).trans (hk y))

private lemma characterize {G V : Type*} [Group G] (A : SimpleGraph V)
    (ht : arcTransitive A) (e : G ≃* autos A) :
    ∃ (_ : V ↪ Bool × G) (ρ : G →* Equiv.Perm V), Function.Injective ρ ∧
      ∃ O : Set (V × V),
        (O = ∅ ∨ ∃ a b : V, a ≠ b ∧ O = Set.range (fun g : G => (ρ g a,ρ g b))) ∧
        (∀ x y : V, (x,y) ∈ O ↔ (y,x) ∈ O) ∧
        ∀ σ : Equiv.Perm V, σ ∈ ρ.range ↔ ∀ x y : V, (σ x,σ y) ∈ O ↔ (x,y) ∈ O := by
  classical
  let ρ := (autos A).subtype.comp e.toMonoidHom
  have hρ (g : G) : ρ g = (e g).val := rfl
  have hinj : Function.Injective ρ := Subtype.val_injective.comp e.injective
  have hrange (σ : Equiv.Perm V) : σ ∈ ρ.range ↔ σ ∈ autos A := by
    constructor
    · rintro ⟨g,rfl⟩
      exact (e g).property
    · intro h
      exact ⟨e.symm ⟨σ,h⟩,congrArg Subtype.val (e.apply_symm_apply ⟨σ,h⟩)⟩
  let tag (x : V) := decide (∃ v, A.Adj x v)
  have hclass (x y : V) (h : tag x = tag y) : ∃ g, ρ g x = y := by
    have hh : (∃ v, A.Adj x v) ↔ ∃ v, A.Adj y v := by simpa [tag] using h
    suffices ∃ σ : autos A, σ.val x = y by
      obtain ⟨σ,hσ⟩ := this
      exact ⟨e.symm σ,by simpa [hρ] using hσ⟩
    by_cases hx : ∃ v, A.Adj x v
    · obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hh.mp ⟨u,hu⟩
      obtain ⟨σ,hσ,_⟩ := ht x u y v hu hv
      exact ⟨σ,hσ⟩
    · exact isolated_swap A x y hx (fun hy => hx (hh.mpr hy))
  obtain ⟨j⟩ := degree_bound ρ tag hclass
  let O := {p : V × V | A.Adj p.1 p.2}
  refine ⟨j,ρ,hinj,O,?_,fun x y => ⟨fun h => (A.adj_comm x y).mp h,fun h => (A.adj_comm y x).mp h⟩,hrange⟩
  by_cases hx : ∃ a b, A.Adj a b
  · obtain ⟨a,b,hab⟩ := hx
    right
    refine ⟨a,b,A.ne_of_adj hab,?_⟩
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨σ,hx,hy⟩ := ht a b x y hab h
      exact ⟨e.symm σ,by simp [hρ,hx,hy]⟩
    · rintro ⟨g,hg⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hg
      exact ((e g).property a b).mpr hab
  · left
    exact Set.eq_empty_iff_forall_notMem.mpr fun p hp => hx ⟨p.1,p.2,hp⟩

end OMA.X_mo_407051

open OMA.S_mo_407051 OMA.X_mo_407051 in
theorem OMA.solution : type_of% @OMA.S_mo_407051.main := by
  intro G _
  constructor
  · rintro ⟨V,A,ht,⟨e⟩⟩
    exact ⟨V,characterize A ht e⟩
  · rintro ⟨S,_,ρ,hinj,O,hshape,hs,hfull⟩
    let A : SimpleGraph S := {
      Adj := fun x y => (x,y) ∈ O
      symm := ⟨fun x y h => (hs x y).mp h⟩
      loopless := ⟨fun x h => by
        rcases hshape with rfl | ⟨a,b,hab,rfl⟩
        · exact h
        · obtain ⟨g,hg⟩ := h
          exact hab ((ρ g).injective ((congrArg Prod.fst hg).trans (congrArg Prod.snd hg).symm))⟩ }
    let f : G →* autos A := ρ.codRestrict (autos A) (fun g => (hfull _).mp ⟨g,rfl⟩)
    have hf : Function.Bijective f := by
      refine ⟨fun x y h => hinj (congrArg Subtype.val h),?_⟩
      intro σ
      obtain ⟨g,hg⟩ := (hfull σ.val).mpr σ.property
      exact ⟨g,Subtype.ext hg⟩
    refine ⟨S,A,?_,⟨MulEquiv.ofBijective f hf⟩⟩
    intro x y u v hxy huv
    change (x,y) ∈ O at hxy
    change (u,v) ∈ O at huv
    rcases hshape with rfl | ⟨a,b,_,rfl⟩
    · exact hxy.elim
    · obtain ⟨g,hg⟩ := hxy
      obtain ⟨k,hk⟩ := huv
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hg
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
      refine ⟨f (k*g⁻¹),?_,?_⟩
      · change ρ (k*g⁻¹) (ρ g a) = ρ k a
        simp [Equiv.Perm.mul_apply]
      · change ρ (k*g⁻¹) (ρ g b) = ρ k b
        simp [Equiv.Perm.mul_apply]

