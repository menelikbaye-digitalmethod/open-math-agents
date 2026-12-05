import OMAReductions.R_arxiv_2309_16252_R1

namespace NikolovLift
open Function
open scoped commutatorElement
/-- The image of a commutator subgroup under an epimorphism. -/
private theorem derived_image {F G : Type} [Group F] [Group G] (f : F →* G) (hf : Surjective f) :
    (commutator F).map f = commutator G := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, commutator_def]

private theorem descend {I A : Type} [Group A] (w : I → FreeGroup I) (e : FreeGroup I →* A)
    (he : ∀ i, e (FreeGroup.of i) = e (w i)) :
    ∃ g : PresentedGroup (Set.range fun i => FreeGroup.of i * (w i)⁻¹) →* A,
      ∀ u, g (PresentedGroup.mk _ u) = e u := by
  let R := Set.range fun i => FreeGroup.of i * (w i)⁻¹
  have ker : Subgroup.normalClosure R ≤ e.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    simp [MonoidHom.mem_ker,he]
  exact ⟨QuotientGroup.lift _ e (fun x hx => MonoidHom.mem_ker.mp (ker hx)), fun _ => rfl⟩

/-- An image surjecting modulo a central kernel contains the whole derived
subgroup. In a perfect total group the lifted homomorphism is surjective. -/
private theorem central_surj {P A B : Type} [Group P] [Group A] [Group B]
    (g : P →* A) (q : A →* B) (hc : q.ker ≤ Subgroup.center A)
    (hs : Surjective (q.comp g)) (perf : commutator A = ⊤) : Surjective g := by
  have decomp (a : A) : ∃ p : P, ∃ z : Subgroup.center A, a = g p * z.val := by
    obtain ⟨p,hp⟩ := hs (q a)
    change q (g p) = q a at hp
    refine ⟨p,⟨(g p)⁻¹*a, hc ?_⟩, by simp⟩
    simp [MonoidHom.mem_ker,hp]
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← perf, commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a,b,rfl⟩
  obtain ⟨x,z,rfl⟩ := decomp a
  obtain ⟨y,t,rfl⟩ := decomp b
  refine ⟨⁅x,y⁆, ?_⟩
  rw [map_commutatorElement,commutatorElement_mul_left_eq_conj_mul,
    (show Commute z.val (g y * t.val) from (Subgroup.mem_center_iff.mp z.property _).symm).commutator_eq]
  rw [commutatorElement_mul_right_eq_mul_conj,
    (show Commute (g x) t.val from Subgroup.mem_center_iff.mp t.property _).commutator_eq]
  simp

/-- A fixed finite perfect presentation lifts all epimorphisms from the
original group through arbitrary central extensions with perfect total group. -/
theorem lift_perfect (Γ : Type) [Group Γ] (fg : Group.FG Γ) (perf : commutator Γ = ⊤) :
    ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
      ∃ p : P →* Γ, Surjective p ∧
        ∀ (A B : Type) [Group A] [Group B] (q : A →* B) (f : Γ →* B),
          Surjective q → q.ker ≤ Subgroup.center A → commutator A = ⊤ → Surjective f →
          ∃ g : P →* A, Surjective g ∧ q.comp g = f.comp p := by
  classical
  obtain ⟨I,finite,π,onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp fg
  let : Finite I := finite
  have full : (commutator (FreeGroup I)).map π = ⊤ := (derived_image π onto).trans perf
  have words (i : I) : ∃ w ∈ commutator (FreeGroup I), π w = π (FreeGroup.of i) := by
    exact (show π (FreeGroup.of i) ∈ (commutator (FreeGroup I)).map π by rw [full]; trivial)
  choose w hw hwπ using words
  let R := Set.range fun i => FreeGroup.of i * (w i)⁻¹
  let m := PresentedGroup.mk R
  have hm : Surjective m := PresentedGroup.mk_surjective R
  have mw (i : I) : m (FreeGroup.of i) = m (w i) :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨i,rfl⟩
  have perfect : commutator (PresentedGroup R) = ⊤ := by
    apply top_unique
    rw [← MonoidHom.range_eq_top.mpr hm, MonoidHom.range_eq_map, ← FreeGroup.closure_range_of I, MonoidHom.map_closure]
    rw [Subgroup.closure_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rw [mw, ← derived_image m hm]
    exact ⟨w i, hw i, rfl⟩
  obtain ⟨p,hp⟩ := descend w π (fun i => (hwπ i).symm)
  have pon : Surjective p := fun a => by obtain ⟨u,hu⟩ := onto a; exact ⟨m u,(hp u).trans hu⟩
  refine ⟨PresentedGroup R,inferInstance,Group.fg_of_surjective hm,perfect,p,pon,?_⟩
  intro A B _ _ q f hq hc hA hf
  choose a ha using fun i : I => hq (f (π (FreeGroup.of i)))
  let e := FreeGroup.lift a
  have qe : q.comp e = f.comp π := FreeGroup.ext_hom _ _ (fun i => by simpa [e] using ha i)
  have eqe (u) : q (e u) = f (π u) := DFunLike.congr_fun qe u
  -- Each generator lift differs from the lift of its chosen word by a central element.
  let δ (i : I) : Subgroup.center A :=
    ⟨(e (FreeGroup.of i))⁻¹ * e (w i), hc (by simp [MonoidHom.mem_ker,eqe,hwπ])⟩
  let z := FreeGroup.lift δ
  let adjusted : FreeGroup I →* A :=
    { toFun := fun u => e u * (z u).val
      map_one' := by simp
      map_mul' := by
        intro u v
        simp only [map_mul, Subgroup.coe_mul]
        calc
          e u * e v * ((z u).val * (z v).val) = e u * (e v * (z u).val) * (z v).val := by group
          _ = e u * ((z u).val * e v) * (z v).val := by rw [Subgroup.mem_center_iff.mp (z u).property (e v)]
          _ = _ := by group }
  have fixed (i : I) : adjusted (FreeGroup.of i) = e (w i) := by
    change e (FreeGroup.of i) * (z (FreeGroup.of i)).val = _
    simp [z,δ]
  -- The correction is an abelian-valued homomorphism, hence trivial on commutator words.
  have keep (i : I) : adjusted (w i) = e (w i) := by
    have kill : commutator (FreeGroup I) ≤ z.ker := by
      rw [commutator_eq_closure,Subgroup.closure_le]
      rintro _ ⟨u,v,rfl⟩
      change z ⁅u,v⁆ = 1
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact Subtype.ext (Subgroup.mem_center_iff.mp (z v).property (z u).val)
    have h := MonoidHom.mem_ker.mp (kill (hw i))
    change e (w i) * (z (w i)).val = _
    simp [h]
  obtain ⟨g,hg⟩ := descend w adjusted (fun i => (fixed i).trans (keep i).symm)
  have square : q.comp g = f.comp p := by
    have eq : (q.comp g).comp m = (f.comp p).comp m := by
      apply FreeGroup.ext_hom
      intro i
      change q (g (m (FreeGroup.of i))) = f (p (m (FreeGroup.of i)))
      rw [hg,fixed,eqe,hwπ,hp]
    apply MonoidHom.ext
    intro x
    obtain ⟨u,rfl⟩ := hm x
    exact DFunLike.congr_fun eq u
  exact ⟨g,central_surj g q hc (square ▸ hf.comp pon) hA,square⟩
end NikolovLift

namespace OMA.R_arxiv_2309_16252_R1_H1_R1

/-- Centerless targets without nontrivial abelian normal subgroups. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ → Subgroup.center H = ⊥ →
        (∀ N : Subgroup H, N.Normal → (∀ x y : N, x*y = y*x) → N = ⊥) →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

/-- Centerless targets with a nontrivial abelian normal subgroup. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ → Subgroup.center H = ⊥ →
        (∃ N : Subgroup H, N.Normal ∧ (∀ x y : N, x*y = y*x) ∧ N ≠ ⊥) →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

-- The center-quotient argument follows the reduction proposed in PR #143625.
-- The finite perfect presentation and its simultaneous central lifting theorem
-- above discharge the entire lifting step of that reduction.
theorem centerless_cases : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  classical
  intro h₁ h₂ d hd
  obtain ⟨U,_,fgU,perfU,first⟩ := h₁ d hd
  obtain ⟨V,_,fgV,perfV,second⟩ := h₂ d hd
  let : Group.FG U := fgU
  let : Group.FG V := fgV
  have prodPerfect : commutator (U × V) = ⊤ := by
    have h := Subgroup.commutator_prod_prod (⊤ : Subgroup U) ⊤ (⊤ : Subgroup V) ⊤
    simpa only [Subgroup.top_prod_top, ← commutator_def, perfU, perfV] using h
  obtain ⟨P,_,fgP,perfP,p,_,lift⟩ := NikolovLift.lift_perfect (U × V) inferInstance prodPerfect
  refine ⟨P,inferInstance,fgP,perfP,?_⟩
  intro H _ _ perf ⟨s,count,gen⟩
  let : Group.IsPerfect H := ⟨perf⟩
  let Q := H ⧸ Subgroup.center H
  let q : H →* Q := QuotientGroup.mk' (Subgroup.center H)
  have onto : Function.Surjective q := QuotientGroup.mk'_surjective _
  have bounded : ∃ t : Finset Q, t.card ≤ d ∧ Subgroup.closure (t : Set Q) = ⊤ := by
    refine ⟨s.image q,Finset.card_image_le.trans count,?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure,gen, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr onto
  have universal : ∃ f : U × V →* Q, Function.Surjective f := by
    by_cases ab : ∃ N : Subgroup Q, N.Normal ∧ (∀ x y : N, x*y = y*x) ∧ N ≠ ⊥
    · obtain ⟨f,hf⟩ := second Q Group.IsPerfect.commutator_eq_top
          (Group.IsPerfect.center_quotient_center_eq_bot H) ab bounded
      exact ⟨f.comp (MonoidHom.snd _ _),hf.comp Prod.snd_surjective⟩
    · have none (N : Subgroup Q) (hn : N.Normal) (hc : ∀ x y : N, x*y = y*x) : N = ⊥ :=
        Classical.byContradiction fun ne => ab ⟨N,hn,hc,ne⟩
      obtain ⟨f,hf⟩ := first Q Group.IsPerfect.commutator_eq_top
          (Group.IsPerfect.center_quotient_center_eq_bot H) none bounded
      exact ⟨f.comp (MonoidHom.fst _ _),hf.comp Prod.fst_surjective⟩
  obtain ⟨f,hf⟩ := universal
  obtain ⟨g,hg,_⟩ := lift H Q q f onto (QuotientGroup.ker_mk' _).le perf hf
  exact ⟨g,hg⟩

/-- All quotient maps of one fixed finitely generated perfect group use the
same commutator word for each generator, independently of the finite target. -/
theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1.H1 := by
  classical
  intro first second d hd
  obtain ⟨G,_,fg,perf,universal⟩ := centerless_cases first second d hd
  obtain ⟨α,finite,π,hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
  let : Fintype α := Fintype.ofFinite α
  let n := Fintype.card α
  let reindex : Fin n ≃ α := (Fintype.equivFin α).symm
  let q := π.comp (FreeGroup.map reindex)
  have onto : Function.Surjective q := hπ.comp (FreeGroup.map_surjective reindex.surjective)
  have full : (commutator (FreeGroup (Fin n))).map q = ⊤ := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr onto,← commutator_def,perf]
  have words (i : Fin n) : ∃ w : commutator (FreeGroup (Fin n)), q (FreeGroup.of i) = q w.val := by
    have mem : q (FreeGroup.of i) ∈ (commutator (FreeGroup (Fin n))).map q := by rw [full]; trivial
    obtain ⟨w,hw,e⟩ := mem
    exact ⟨⟨w,hw⟩,e.symm⟩
  choose w hw using words
  refine ⟨n,Finset.univ.image w,?_⟩
  intro H _ _ hH generators
  obtain ⟨f,hf⟩ := universal H hH generators
  exact ⟨f.comp q,hf.comp onto,fun i => ⟨w i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,congrArg f (hw i)⟩⟩
end OMA.R_arxiv_2309_16252_R1_H1_R1
