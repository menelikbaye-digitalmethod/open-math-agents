import OMAStatements.S_mo_356405
import Mathlib
open CategoryTheory OMA.S_mo_356405
private theorem subquot {E G : ℕᵒᵖ ⥤ AddCommGrpCat}
    (hE : ProTrivial E) (h : SubquotientPresentation E G) : ProTrivial G := by
  obtain ⟨S, ι, q, hi, hq⟩ := h
  intro s
  obtain ⟨t, hst, hz⟩ := hE s
  let f := (homOfLE hst).op
  change E.map f = 0 at hz
  refine ⟨t, hst, ConcreteCategory.hom_ext _ _ ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := hq _ x
  have r := ConcreteCategory.congr_hom (ι.naturality f) y
  change ι.app _ (S.map f y) = E.map f (ι.app _ y) at r
  have hy : S.map f y = 0 := hi _ (by rw [r, hz]; simp)
  have r' := ConcreteCategory.congr_hom (q.naturality f) y
  change q.app _ (S.map f y) = G.map f (q.app _ y) at r'
  change G.map f (q.app _ y) = 0
  rw [← r', hy]; simp

private theorem extension {A B G : ℕᵒᵖ ⥤ AddCommGrpCat}
    (hB : ProTrivial B) (hG : ProTrivial G) (h : FiltrationStep A B G) :
    ProTrivial A := by
  obtain ⟨ι, q, hi, he⟩ := h
  intro s
  obtain ⟨t, hst, ht⟩ := hB s
  obtain ⟨u, htu, hu⟩ := hG t
  let f := (homOfLE hst).op
  let g := (homOfLE htu).op
  change B.map f = 0 at ht
  change G.map g = 0 at hu
  have hfg : (homOfLE (hst.trans htu)).op = g ≫ f := Subsingleton.elim _ _
  refine ⟨u, hst.trans htu, ?_⟩
  rw [hfg, A.map_comp]
  apply ConcreteCategory.hom_ext
  intro x
  have r := ConcreteCategory.congr_hom (q.naturality g) x
  change q.app _ (A.map g x) = G.map g (q.app _ x) at r
  rw [hu] at r
  obtain ⟨y, hy⟩ := (he _ _).mp r
  change A.map f (A.map g x) = 0
  rw [← hy]
  have r' := ConcreteCategory.congr_hom (ι.naturality f) y
  change ι.app _ (B.map f y) = A.map f (ι.app _ y) at r'
  rw [← r', ht]; simp

theorem OMA.solution : type_of% @OMA.S_mo_356405.main := by
  intro n F E G h0 hE hG hF
  apply Nat.decreasingInduction (motive := fun p _ => ProTrivial (F p)) _ _ (Nat.zero_le n)
  · intro p hp ih
    exact extension ih (subquot (hE p hp) (hG p hp)) (hF p hp)
  · intro s
    refine ⟨s, le_rfl, ConcreteCategory.hom_ext _ _ ?_⟩
    intro x
    exact h0 _ _
