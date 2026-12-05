import OMAStatements.S_mo_288499
import Mathlib

open Set OMA.S_mo_288499

private def T : TopologicalSpace Bool where
  IsOpen s := IsLowerSet s
  isOpen_univ := by intro a b h hb; trivial
  isOpen_inter := fun _ _ hs ht _ _ h hx => ⟨hs h hx.1, ht h hx.2⟩
  isOpen_sUnion := by
    rintro S h a b hab ⟨s, hs, hb⟩
    exact ⟨s, hs, h s hs hab hb⟩

private theorem extC {X : Type} (c d : Cech X) (e : c.cl = d.cl) : c = d := by
  cases c; cases d; cases e; rfl

theorem OMA.solution : type_of% @OMA.S_mo_288499.main := by
  rintro ⟨P, ht, hr⟩
  letI : TopologicalSpace Bool := T
  have eqc : ofTop Bool = ofRel (· ≤ ·) (fun x : Bool => le_refl x) := by
    apply extC
    funext s; ext y
    change y ∈ closure s ↔ ∃ x ∈ s, x ≤ y
    rw [mem_closure_iff]
    constructor
    · intro h
      obtain ⟨x, hx, hs⟩ := h (Iic y) (isLowerSet_Iic y) (self_mem_Iic)
      exact ⟨x, hs, hx⟩
    · rintro ⟨x, hx, hxy⟩ o ho hy
      exact ⟨x, (show IsLowerSet o from ho) hxy hy, hx⟩
  let f : unitInterval → Bool := fun t => if t = 0 then true else false
  have cf : Continuous f := by
    rw [continuous_def]
    intro s hs
    change IsLowerSet s at hs
    by_cases hy : true ∈ s
    · have hall : f ⁻¹' s = univ := by
        ext t; simp only [mem_preimage, mem_univ, iff_true]; exact hs (Bool.le_true _) hy
      rw [hall]; exact isOpen_univ
    · by_cases hn : false ∈ s
      · have he : f ⁻¹' s = {0}ᶜ := by ext t; by_cases h : t = 0 <;> simp [f, h, hy, hn]
        rw [he]; exact isOpen_compl_singleton
      · have he : f ⁻¹' s = ∅ := by ext t; by_cases h : t = 0 <;> simp [f, h, hy, hn]
        rw [he]; exact isOpen_empty
  have p : Path true false := ⟨⟨f, cf⟩, by simp [f], by simp [f]⟩
  have H := (ht Bool T true false).2 ⟨p⟩
  rw [eqc] at H
  have walk := (hr _ _ _ _ _).1 H
  have bad : true ≤ false := walk.trans_induction_on (fun _ => le_rfl) (fun h => h) (fun _ _ => le_trans)
  exact (by decide : ¬ true ≤ false) bad
