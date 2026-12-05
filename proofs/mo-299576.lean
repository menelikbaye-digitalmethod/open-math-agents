import OMAStatements.S_mo_299576

open Set OMA.S_mo_299576

variable {Y : Type*} [TopologicalSpace Y]

/-- An open set of `βY` lies in the closure of its trace on `Y`. -/
private lemma open_subset_cl {A : Set (StoneCech Y)} (hA : IsOpen A) :
    A ⊆ closure (stoneCechUnit '' (stoneCechUnit ⁻¹' A)) := by
  rw [image_preimage_eq_inter_range]
  exact (denseRange_stoneCechUnit).open_subset_closure_inter hA

/-- A clopen set of `βY` is the closure of its trace on `Y`. -/
private lemma clopen_eq_cl {A : Set (StoneCech Y)} (hA : IsClopen A) :
    A = closure (stoneCechUnit '' (stoneCechUnit ⁻¹' A)) := by
  apply Subset.antisymm (open_subset_cl hA.isOpen)
  exact closure_minimal (image_preimage_subset _ _) hA.isClosed

/-- The closure of a clopen set of `Y` is clopen in `βY` and has trace exactly that set. -/
private lemma cl_clopen {B : Set Y} (hB : IsClopen B) :
    IsClopen (closure ((stoneCechUnit : Y → StoneCech Y) '' B)) ∧
      stoneCechUnit ⁻¹' closure ((stoneCechUnit : Y → StoneCech Y) '' B) = B := by
  have hg : Continuous B.boolIndicator := (continuous_boolIndicator_iff_isClopen B).mpr hB
  set G := stoneCechExtend hg with hGdef
  have hGc : Continuous G := continuous_stoneCechExtend hg
  have hU : IsClopen (G ⁻¹' {true}) :=
    (isClopen_discrete {true}).preimage hGc
  have hpre : stoneCechUnit ⁻¹' (G ⁻¹' {true}) = B := by
    rw [← preimage_comp, hGdef, stoneCechExtend_extends hg, preimage_boolIndicator_true]
  have heq : G ⁻¹' {true} = closure ((stoneCechUnit : Y → StoneCech Y) '' B) := by
    have := clopen_eq_cl hU
    rw [hpre] at this
    exact this
  rw [← heq]
  exact ⟨hU, hpre⟩

private lemma cl_union (B : Set Y) :
    closure ((stoneCechUnit : Y → StoneCech Y) '' B) ∪
      closure ((stoneCechUnit : Y → StoneCech Y) '' Bᶜ) = univ := by
  rw [← closure_union, ← image_union, union_compl_self, image_univ,
    (denseRange_stoneCechUnit).closure_range]

private lemma trace_inter {p : StoneCech Y} {B C : Set Y} (hB : B ∈ clopenTrace p)
    (hC : C ∈ clopenTrace p) : B ∩ C ∈ clopenTrace p := by
  refine ⟨hB.1.inter hC.1, ?_⟩
  have hBc := cl_clopen hB.1
  have hCc := cl_clopen hC.1
  have hO : IsOpen (closure ((stoneCechUnit : Y → StoneCech Y) '' B) ∩
      closure ((stoneCechUnit : Y → StoneCech Y) '' C)) :=
    hBc.1.isOpen.inter hCc.1.isOpen
  have := open_subset_cl hO ⟨hB.2, hC.2⟩
  rwa [preimage_inter, hBc.2, hCc.2] at this

private lemma trace_ultra (p : StoneCech Y) : IsClopenUltrafilter (clopenTrace p) := by
  refine ⟨fun B hB => hB.1, ⟨isClopen_univ, ?_⟩, ?_, fun B hB C hC => trace_inter hB hC,
    ?_, ?_⟩
  · rw [image_univ, (denseRange_stoneCechUnit).closure_range]; trivial
  · intro h
    have := h.2
    rw [image_empty, closure_empty] at this
    exact this
  · intro B hB C hC hBC
    exact ⟨hC, closure_mono (image_mono hBC) hB.2⟩
  · intro B hB
    have : p ∈ closure ((stoneCechUnit : Y → StoneCech Y) '' B) ∪
        closure ((stoneCechUnit : Y → StoneCech Y) '' Bᶜ) := by
      rw [cl_union]; trivial
    rcases this with h | h
    · exact Or.inl ⟨hB, h⟩
    · exact Or.inr ⟨hB.compl, h⟩

private lemma trace_not_both {p : StoneCech Y} {B : Set Y} (hB : B ∈ clopenTrace p)
    (hB' : Bᶜ ∈ clopenTrace p) : False := by
  apply (trace_ultra p).2.2.1
  have h := trace_inter hB hB'
  rwa [inter_compl_self] at h

/-- Every ultrafilter of clopen sets is the trace of a point, by compactness of `βY`. -/
private lemma trace_surj (F : Set (Set Y)) (hF : IsClopenUltrafilter F) :
    ∃ p : StoneCech Y, clopenTrace p = F := by
  obtain ⟨hcl, huniv, hemp, hinter, -, hult⟩ := hF
  let t : F → Set (StoneCech Y) := fun B => closure (stoneCechUnit '' B.1)
  have : Nonempty F := ⟨⟨univ, huniv⟩⟩
  have hdir : Directed (· ⊇ ·) t := by
    intro B C
    refine ⟨⟨B.1 ∩ C.1, hinter _ B.2 _ C.2⟩, ?_, ?_⟩
    · exact closure_mono (image_mono inter_subset_left)
    · exact closure_mono (image_mono inter_subset_right)
  have hne : ∀ B, (t B).Nonempty := by
    intro B
    have : B.1.Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h; exact hemp (h ▸ B.2)
    obtain ⟨y, hy⟩ := this
    exact ⟨stoneCechUnit y, subset_closure (mem_image_of_mem _ hy)⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun B => isClosed_closure.isCompact) (fun B => isClosed_closure)
  rw [mem_iInter] at hp
  refine ⟨p, ?_⟩
  have hsub : F ⊆ clopenTrace p := fun B hB => ⟨hcl B hB, hp ⟨B, hB⟩⟩
  apply Subset.antisymm _ hsub
  intro B hB
  rcases hult B hB.1 with h | h
  · exact h
  · exact (trace_not_both hB (hsub h)).elim

private lemma mem_quasi_symm {X : Type*} [TopologicalSpace X] {p q : X}
    (h : q ∈ quasiComponent p) : p ∈ quasiComponent q := by
  rw [quasiComponent, mem_sInter] at h ⊢
  rintro A ⟨hA, hqA⟩
  by_contra hpA
  exact h Aᶜ ⟨hA.compl, hpA⟩ hqA

private lemma trace_sub_of_quasi {p q : StoneCech Y} (h : q ∈ quasiComponent p) :
    clopenTrace p ⊆ clopenTrace q := by
  intro B hB
  refine ⟨hB.1, ?_⟩
  rw [quasiComponent, mem_sInter] at h
  exact h _ ⟨(cl_clopen hB.1).1, hB.2⟩

/-- Two points have the same trace exactly when they lie in the same quasicomponent. -/
private lemma trace_eq_iff (p q : StoneCech Y) :
    clopenTrace p = clopenTrace q ↔ q ∈ quasiComponent p := by
  constructor
  · intro h
    rw [quasiComponent, mem_sInter]
    rintro A ⟨hA, hpA⟩
    have hB : stoneCechUnit ⁻¹' A ∈ clopenTrace p := by
      refine ⟨hA.preimage continuous_stoneCechUnit, ?_⟩
      rw [← clopen_eq_cl hA]; exact hpA
    rw [h] at hB
    have := hB.2
    rwa [← clopen_eq_cl hA] at this
  · intro h
    exact Subset.antisymm (trace_sub_of_quasi h) (trace_sub_of_quasi (mem_quasi_symm h))

theorem OMA.solution : type_of% @OMA.S_mo_299576.main := by
  intro Y _ _ _
  exact ⟨trace_ultra, trace_surj, trace_eq_iff⟩
