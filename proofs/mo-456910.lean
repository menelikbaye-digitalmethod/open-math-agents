import OMAStatements.S_mo_456910
-- Credit: @RGerhardt-Pressmind
open OMA.S_mo_456910
theorem OMA.solution : type_of% @OMA.S_mo_456910.main := by
  constructor
  · intro I H inst v on d hd unique
    constructor
    · rintro ⟨h,hh⟩
      obtain ⟨w,hw,hc⟩ := Finset.exists_subset_card_eq (show d+1≤(v∩on h).card from hh)
      have ne : w.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a,ha⟩ := ne
      have nw : (w.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha];omega)
      obtain ⟨b,hb⟩ := nw
      have bg := Finset.mem_erase.mp hb
      have subV : w ⊆ v := fun j hj => (Finset.mem_inter.mp (hw hj)).1
      have subH : w ⊆ on h := fun j hj => (Finset.mem_inter.mp (hw hj)).2
      refine ⟨w.erase a,w.erase b,(Finset.erase_subset _ _).trans subV,
          (Finset.erase_subset _ _).trans subV,?_,?_,?_,h,
          (Finset.erase_subset _ _).trans subH,(Finset.erase_subset _ _).trans subH⟩
      · rw [Finset.card_erase_of_mem ha];omega
      · rw [Finset.card_erase_of_mem bg.2];omega
      · intro e;rw [e] at hb; simpa using hb
    · rintro ⟨s,t,sv,tv,sc,tc,st,h,sh,th⟩
      have sub (j) (hj : j∈s∪t) : j∈v∩on h := by
        rcases Finset.mem_union.mp hj with k|k
        · exact Finset.mem_inter.mpr ⟨sv k,sh k⟩
        · exact Finset.mem_inter.mpr ⟨tv k,th k⟩
      refine ⟨h,?_⟩
      by_contra! hle
      have leu : (s∪t).card≤d := (Finset.card_le_card sub).trans hle
      have e1 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂:=t)) (by omega : (s∪t).card ≤ s.card)
      have e2 := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁:=s)) (by omega : (s∪t).card ≤ t.card)
      exact st (e1.trans e2.symm)
  · intro I f g i hi
    by_cases h : f i=0
    · refine ⟨1,0,?_,by simp [h],?_⟩
      · by_contra! hh
        obtain ⟨q,_⟩ := hi 1 0 hh
        norm_num at q
      · intro j a b;simp [a,b]
    · refine ⟨g i,-f i,?_,by ring,?_⟩
      · by_contra! hh
        obtain ⟨_,q⟩ := hi (g i) (-f i) hh
        exact h (neg_eq_zero.mp q)
      · intro j a b;simp [a,b]
