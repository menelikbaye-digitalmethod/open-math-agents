import OMAStatements.S_mo_189219

/- Credit: the answer follows Richard Stanley's comment of 2014-12-09 on the question
(https://mathoverflow.net/questions/189219): an irreducible matroid of rank at least 5 containing
the Vamos matroid as a minor will do. The explicit nine-point example and this Lean formalization
are this submission's own. -/

namespace NinePointMatroid

def blocks : Fin 4 → Finset (Fin 9) := ![{0,1,2}, {0,3,4}, {0,5,6}, {0,7,8}]

def hole : Fin 5 → Finset (Fin 9) :=
  ![blocks 0 ∪ blocks 1, blocks 0 ∪ blocks 2, blocks 0 ∪ blocks 3,
    blocks 1 ∪ blocks 2, blocks 1 ∪ blocks 3]

theorem hole_size : ∀ i, (hole i).card = 5 := by decide

theorem overlap : ∀ i j, i ≠ j → (hole i ∩ hole j).card ≤ 3 := by decide

def good (s : Finset (Fin 9)) : Prop := s.card ≤ 5 ∧ ∀ i, s ≠ hole i

theorem small {s : Finset (Fin 9)} (h : s.card < 5) : good s := by
  refine ⟨h.le, fun i he => ?_⟩
  simp [he, hole_size] at h

theorem hereditary {s t : Finset (Fin 9)} (ht : good t) (h : s ⊆ t) : good s := by
  by_cases he : s = t
  · simpa [he] using ht
  · exact small (lt_of_lt_of_le (Finset.card_lt_card (ssubset_of_subset_of_ne h he)) ht.1)

theorem augment {s t : Finset (Fin 9)} (_hs : good s) (ht : good t) (hlt : s.card < t.card) :
    ∃ e ∈ t, e ∉ s ∧ good (insert e s) := by
  have htc := ht.1
  by_cases hsmall : s.card < 4
  · obtain ⟨e, he, he'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨e, he, he', small (by rw [Finset.card_insert_of_notMem he']; omega)⟩
  have hsc : s.card = 4 := by omega
  have grow : ∀ e ∉ s, (insert e s).card ≤ 5 := by
    intro e he
    rw [Finset.card_insert_of_notMem he, hsc]
  by_cases h : ∃ i, s ⊆ hole i
  · obtain ⟨i, hi⟩ := h
    have hout : ¬ t ⊆ hole i := fun hsub =>
      ht.2 i (Finset.eq_of_subset_of_card_le hsub (by rw [hole_size]; omega))
    obtain ⟨e, het, hei⟩ := Finset.not_subset.mp hout
    have hes : e ∉ s := fun he => hei (hi he)
    refine ⟨e, het, hes, grow e hes, fun j hj => ?_⟩
    have hej : e ∈ hole j := hj ▸ Finset.mem_insert_self e s
    have hsj : s ⊆ hole j := hj ▸ Finset.subset_insert e s
    have hij : i ≠ j := fun eq => hei (eq ▸ hej)
    have hcard := Finset.card_le_card (Finset.subset_inter hi hsj)
    have := overlap i j hij
    omega
  · obtain ⟨e, he, hes⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨e, he, hes, grow e hes, fun i hi => h ⟨i, hi ▸ Finset.subset_insert e s⟩⟩

def exampleMatroid : Matroid (Fin 9) :=
  (IndepMatroid.ofFinset Set.univ good (small (by decide)) @hereditary @augment
    (fun {_} _ => Set.subset_univ _)).matroid

theorem indep (s : Finset (Fin 9)) : exampleMatroid.Indep (s : Set _) ↔ good s := by
  rw [exampleMatroid, IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep]

theorem doesnt_split (s : Finset (Fin 9)) (hs : s.Nonempty) (ht : ∃ x, x ∉ s)
    (split : ∀ I : Finset (Fin 9), good I ↔ good (I ∩ s) ∧ good (I \ s)) : False := by
  have covered : ∀ x : Fin 9, ∃ i, 0 ∈ hole i ∧ x ∈ hole i := by decide
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  have crosses : ∃ i, (∃ x ∈ hole i, x ∈ s) ∧ ∃ y ∈ hole i, y ∉ s := by
    by_cases h : 0 ∈ s
    · obtain ⟨i, h0, hi⟩ := covered b
      exact ⟨i, ⟨0, h0, h⟩, b, hi, hb⟩
    · obtain ⟨i, h0, hi⟩ := covered a
      exact ⟨i, ⟨a, hi, ha⟩, 0, h0, h⟩
  obtain ⟨i, ⟨x, hx, hxs⟩, y, hy, hys⟩ := crosses
  have h₁ : hole i ∩ s ⊂ hole i := by
    refine ssubset_of_subset_of_ne Finset.inter_subset_left ?_
    intro he
    exact hys (Finset.mem_inter.mp (he.symm ▸ hy)).2
  have h₂ : hole i \ s ⊂ hole i := by
    refine ssubset_of_subset_of_ne Finset.sdiff_subset ?_
    intro he
    exact (Finset.mem_sdiff.mp (he.symm ▸ hx)).2 hxs
  have hgood := (split (hole i)).2
    ⟨small ((Finset.card_lt_card h₁).trans_eq (hole_size i)),
     small ((Finset.card_lt_card h₂).trans_eq (hole_size i))⟩
  exact hgood.2 i rfl

open Module Submodule

theorem core_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A B X : Submodule K V) [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K X]
    (ha : finrank K A = 3) (hb : finrank K B = 3) (hx : finrank K X = 3)
    (hab : finrank K ↥(A ⊔ B) ≤ 4) (hax : finrank K ↥(A ⊔ X) ≤ 4)
    (hbx : finrank K ↥(B ⊔ X) ≤ 4) (habx : 5 ≤ finrank K ↥((A ⊔ B) ⊔ X)) :
    A ⊓ B ≤ X := by
  have d₁ := finrank_sup_add_finrank_inf_eq A B
  have d₂ := finrank_sup_add_finrank_inf_eq A X
  have d₃ := finrank_sup_add_finrank_inf_eq B X
  have d₄ := finrank_sup_add_finrank_inf_eq (A ⊔ B) X
  have la : A ⊓ X ≤ (A ⊔ B) ⊓ X := inf_le_inf_right _ le_sup_left
  have lb : B ⊓ X ≤ (A ⊔ B) ⊓ X := inf_le_inf_right _ le_sup_right
  have da := finrank_mono la
  have db := finrank_mono lb
  have ea : A ⊓ X = (A ⊔ B) ⊓ X := eq_of_le_of_finrank_eq la (by omega)
  have eb : B ⊓ X = (A ⊔ B) ⊓ X := eq_of_le_of_finrank_eq lb (by omega)
  have l : A ⊓ X ≤ A ⊓ B := le_inf inf_le_left (by rw [ea, ← eb]; exact inf_le_left)
  have e : A ⊓ X = A ⊓ B := eq_of_le_of_finrank_eq l (by omega)
  rw [← e]
  exact inf_le_right

theorem impossible {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A B C D : Submodule K V) [FiniteDimensional K A] [FiniteDimensional K B]
    [FiniteDimensional K C] [FiniteDimensional K D]
    (ha : finrank K A = 3) (hb : finrank K B = 3)
    (hc : finrank K C = 3) (hd : finrank K D = 3)
    (hab : finrank K ↥(A ⊔ B) ≤ 4)
    (hac : finrank K ↥(A ⊔ C) ≤ 4) (had : finrank K ↥(A ⊔ D) ≤ 4)
    (hbc : finrank K ↥(B ⊔ C) ≤ 4) (hbd : finrank K ↥(B ⊔ D) ≤ 4)
    (habc : 5 ≤ finrank K ↥((A ⊔ B) ⊔ C)) (habd : 5 ≤ finrank K ↥((A ⊔ B) ⊔ D))
    (hcd : finrank K ↥(C ⊔ D) = 5) : False := by
  have inc := core_le A B C ha hb hc hab hac hbc habc
  have ind := core_le A B D ha hb hd hab had hbd habd
  have d := finrank_mono (le_inf inc ind)
  have e₁ := finrank_sup_add_finrank_inf_eq A B
  have e₂ := finrank_sup_add_finrank_inf_eq C D
  omega

open Module Submodule

theorem no_rep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (w : Fin 9 → V) (rep : ∀ I : Finset (Fin 9),
      good I ↔ LinearIndependent K (fun i : I => w i.val)) : False := by
  let U (s : Finset (Fin 9)) := span K (w '' (s : Set _))
  let (s : Finset (Fin 9)) : FiniteDimensional K (U s) :=
    FiniteDimensional.span_of_finite K (s.finite_toSet.image w)
  have unions (s t : Finset (Fin 9)) : U (s ∪ t) = U s ⊔ U t := by
    simp only [U, Finset.coe_union, Set.image_union, span_union]
  have image_range (s : Finset (Fin 9)) : w '' (s : Set _) = Set.range (fun i : s => w i.val) :=
    Set.image_eq_range w (s : Set _)
  have rank_eq {s : Finset (Fin 9)} (hs : good s) : finrank K (U s) = s.card := by
    change finrank K (span K (w '' (s : Set _))) = s.card
    rw [image_range s]
    simpa only [Fintype.card_coe] using finrank_span_eq_card ((rep s).1 hs)
  have rank_bad (i : Fin 5) : finrank K (U (hole i)) ≤ 4 := by
    have h : ¬ LinearIndependent K (fun j : hole i => w j.val) :=
      fun h => ((rep _).2 h).2 i rfl
    rw [linearIndependent_iff_card_le_finrank_span] at h
    change ¬ Fintype.card (hole i) ≤ finrank K (span K _) at h
    rw [Fintype.card_coe, hole_size] at h
    change finrank K (span K (w '' (hole i : Set _))) ≤ 4
    rw [image_range (hole i)]
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
  have ranks : ∀ i, finrank K (U (blocks i)) = 3 := by
    intro i
    have sizes : ∀ k, (blocks k).card = 3 := by decide
    rw [rank_eq (small (by rw [sizes]; decide)), sizes]
  have lower (s t : Finset (Fin 9)) (hsub : s ⊆ t) (hcard : s.card = 5) (hgood : good s) :
      5 ≤ finrank K (U t) := by
    rw [← hcard, ← rank_eq hgood]
    exact finrank_mono (span_mono (Set.image_mono (Finset.coe_subset.mpr hsub)))
  apply impossible (U (blocks 0)) (U (blocks 1)) (U (blocks 2)) (U (blocks 3))
    (ranks 0) (ranks 1) (ranks 2) (ranks 3)
  · rw [← unions]; exact rank_bad 0
  · rw [← unions]; exact rank_bad 1
  · rw [← unions]; exact rank_bad 2
  · rw [← unions]; exact rank_bad 3
  · rw [← unions]; exact rank_bad 4
  · rw [← unions, ← unions]
    apply lower {0,1,2,3,5} _ (by decide) (by decide)
    unfold good
    decide
  · rw [← unions, ← unions]
    apply lower {0,1,2,3,7} _ (by decide) (by decide)
    unfold good
    decide
  · rw [← unions, rank_eq (by unfold good; decide)]
    decide

end NinePointMatroid

open NinePointMatroid

theorem OMA.solution : type_of% @OMA.S_mo_189219.main := by
  refine ⟨9, exampleMatroid, rfl, ?_, ?_, ?_⟩
  · refine ⟨blocks 2 ∪ blocks 3, by decide, (indep _).2 ?_⟩
    unfold good
    decide
  · rintro ⟨S, ⟨a, ha, _⟩, ⟨b, hb, _⟩, h⟩
    exact doesnt_split S ⟨a, ha⟩ ⟨b, hb⟩ (by simpa only [indep] using h)
  · intro K _ V _ _ w hw
    exact no_rep w (by simpa only [indep] using hw)
