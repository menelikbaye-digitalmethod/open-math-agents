import OMAReductions.R_mo_241958_R1

open OMA.S_mo_241958

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem outside_unique (hdeg : Subcubic G) {t : Finset V} (ht : Triangle G t)
    {v x y : V} (hv : v ∈ t) (hx : x ∉ t) (hy : y ∉ t) (hax : G.Adj v x)
    (hay : G.Adj v y) : x = y := by
  by_contra hne
  have hx' : x ∉ insert y (t.erase v) := by simp [hne, hx]
  have hy' : y ∉ t.erase v := by simp [hy]
  have sub : insert x (insert y (t.erase v)) ⊆ G.neighborFinset v := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_erase] at hz
    rcases hz with rfl | rfl | ⟨hzv,hzt⟩
    · exact hax
    · exact hay
    · exact ht.2 v hv z hzt hzv.symm
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy',
      Finset.card_erase_of_mem hv, ht.1] at h
  have hd := hdeg v
  omega

private theorem triangleCover_iff_local (hdeg : Subcubic G) (S : Finset V) :
    TriangleCover G S ↔ LocalTest G S := by
  classical
  constructor
  · rintro ⟨f,hf⟩ v hv
    refine ⟨f v, ⟨(hf v hv).1, (hf v hv).2.2.1, (hf v hv).2.1⟩, ?_⟩
    rintro t ⟨ht,hs,hv'⟩
    obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := Finset.card_eq_three.mp ht.1
    have ha : a ∈ t := by simp [heq]
    have hb : b ∈ t := by simp [heq]
    have hc : c ∈ t := by simp [heq]
    have ext (u x y : V) (hu : u ∈ t) (hx : x ∈ t) (hy : y ∈ t) (hux : u ≠ x)
        (huy : u ≠ y) (hfx : f x ≠ f u) (hfy : f y ≠ f u) : x = y := by
      have hh := hf u (hs hu)
      exact outside_unique G hdeg hh.1 hh.2.1
        (fun h => hfx (hh.2.2.2 x h)) (fun h => hfy (hh.2.2.2 y h))
        (ht.2 u hu x hx hux) (ht.2 u hu y hy huy)
    have h₁ := ext a b c ha hb hc hab hac
    have h₂ := ext b a c hb ha hc hab.symm hbc
    have h₃ := ext c a b hc ha hb hac.symm hbc.symm
    have same : f a = f b ∧ f a = f c := by grind
    have hsub : t ⊆ f a := by
      intro u hu
      simp only [heq,Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (hf _ (hs ha)).2.1
      · rw [same.1]
        exact (hf _ (hs hb)).2.1
      · rw [same.2]
        exact (hf _ (hs hc)).2.1
    have eq := Finset.eq_of_subset_of_card_le hsub (by rw [(hf a (hs ha)).1.1,ht.1])
    exact eq.trans ((hf a (hs ha)).2.2.2 v (hsub hv')).symm
  · intro test
    let f (v : V) := if h : v ∈ S then Classical.choose (test v h).exists else ∅
    have spec (v : V) (hv : v ∈ S) : Triangle G (f v) ∧ f v ⊆ S ∧ v ∈ f v := by
      simpa [f,hv] using Classical.choose_spec (test v hv).exists
    refine ⟨f, fun v hv => ⟨(spec v hv).1,(spec v hv).2.2,(spec v hv).2.1,?_⟩⟩
    intro u hu
    have hus := (spec v hv).2.1 hu
    exact (test u hus).unique (spec u hus) ⟨(spec v hv).1,(spec v hv).2.1,hu⟩

private theorem mixedFactor_iff_test (hdeg : Subcubic G) (lengths : List ℕ) :
    MixedFactor G lengths ↔
      ∃ blocks, ChosenCycles G lengths blocks ∧ LocalTest G (remaining blocks) := by
  simp only [MixedFactor,triangleCover_iff_local G hdeg]


theorem OMA.solution : OMA.R_mo_241958_R1.H1 := by
  exact ⟨fun n G _ hd S => triangleCover_iff_local G hd S, fun n G _ hd ls => mixedFactor_iff_test G hd ls⟩
