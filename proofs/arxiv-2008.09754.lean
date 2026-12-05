import OMAStatements.S_arxiv_2008_09754

-- Credit: ＠zanperko (Žan Perko), shorter proof

namespace OMA.P_arxiv_2008_09754
open OMA.S_arxiv_2008_09754 Finset

def legs (i : Fin 9) : ℕ := if i = 0 then 7 else 2

def P : Finset (Fin 9 × ℕ) := univ.image (·, 0)

def T : Finset (Fin 9 × ℕ) := univ.image fun i => (i, legs i - 1)

def Q : Finset (Fin 9 × ℕ) := {(0,1),(0,2),(0,3),(0,4),(0,5),(0,6)}

lemma L (S : Finset ℕ) (h : ∀ z ∈ S, 0 < z) : #S * (#S + 1) ≤ 2 * ∑ z ∈ S, z := by
  induction S using induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have := card_le_card (t := Ico 1 a) fun x hx => mem_Ico.2 ⟨h x (by simp [hx]), hs x hx⟩
    simp at this
    have := h a (by simp)
    rw [card_insert_of_notMem fun h => (hs a h).false, sum_insert fun h => (hs a h).false]
    nlinarith [ih fun z hz => h z (by simp [hz]), (by omega : #s + 1 ≤ a)]

end OMA.P_arxiv_2008_09754

open OMA.S_arxiv_2008_09754 OMA.P_arxiv_2008_09754 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2008_09754.main) := by
  intro h
  have sz : size legs = 23 := by decide +kernel
  have fl : ∀ i, 2 ≤ legs i := by decide +kernel
  obtain ⟨f, ⟨lab, -⟩, ten⟩ := (h 9 legs (by decide) fl (by omega) (by unfold listed; decide +kernel)).1
  have bd : ∀ e ∈ edges legs, 1 ≤ f e ∧ f e ≤ 23 := fun e h => by simpa [sz] using lab.1 h
  have inj := lab.2.1
  have me : ∀ i j, (i,j) ∈ edges legs ↔ j < legs i := by simp [edges]
  have LS : ∀ S ⊆ edges legs, #S * (#S + 1) ≤ 2 * ∑ e ∈ S, f e := fun S hS => by
    have := L (S.image f) (forall_mem_image.2 fun x hx => (bd _ (hS hx)).1)
    rwa [card_image_of_injOn (inj.mono hS), sum_image (inj.mono hS)] at this
  have hP : P ⊆ edges legs := by decide +kernel
  have c0 : ∑ e ∈ P, f e = center f := sum_image fun _ _ _ _ => congrArg Prod.fst
  have Pc : #P = 9 := by decide +kernel
  have c1 := LS P hP
  rw [c0, Pc] at c1
  have hT : T ⊆ edges legs := by decide +kernel
  have eq : insert (center f) (T.image f) = colors legs f :=
    eq_of_subset_of_card_le (insert_subset_insert _ (image_subset_iff.2 fun t ht => mem_image.2 ⟨t, hT ht,
      by simp [endpoint, (by decide +kernel : ∀ t ∈ T, ¬ t.2 + 1 < legs t.1) t ht]⟩))
      (by
        rw [ten, card_insert_of_notMem, card_image_of_injOn (inj.mono hT)]
        · decide +kernel
        · simp
          intro a b h
          have := bd _ (hT h)
          omega)
  have key : ∀ e ∈ edges legs, endpoint legs f e = center f ∨ endpoint legs f e ≤ 23 := fun e he => by
    have : endpoint legs f e ∈ colors legs f := mem_insert_of_mem (mem_image_of_mem _ he)
    rw [← eq] at this
    simp only [mem_insert, mem_image] at this
    exact this.imp_right fun ⟨t,h,h'⟩ => h' ▸ (bd _ (hT h)).2
  obtain ⟨⟨i,j⟩, he, h23⟩ := lab.2.2 (show 23 ∈ (Icc 1 (size legs) : Set ℕ) by simp [sz])
  have hj := (me i j).1 he
  obtain ⟨a, ha, hb⟩ : ∃ a, (j = a ∨ j = a+1) ∧ a+1 < legs i := ⟨j-1, by have := fl i; omega⟩
  have m1 := (me i a).2 (by omega)
  have m2 := (me i (a+1)).2 hb
  have k := key _ m1
  simp only [endpoint, hb, if_true] at k
  have ne : f (i,a) ≠ f (i,a+1) := fun h => by simpa using inj m1 m2 h
  have := bd _ m1
  have := bd _ m2
  have c45 : center f ≤ 45 := by rcases ha with rfl|rfl <;> omega
  have hQ : ∀ e ∈ Q, e ∈ edges legs ∧ e ∉ P := by decide +kernel
  have X : ∀ e ∈ Q, 10 ≤ f e ∧ f e ≤ 23 ∧ (endpoint legs f e = center f ∨ endpoint legs f e ≤ 23) := fun e h => by
    have := LS _ (insert_subset (hQ e h).1 hP)
    rw [card_insert_of_notMem (hQ e h).2, sum_insert (hQ e h).2, c0, Pc] at this
    exact ⟨by omega, (bd e (hQ e h).1).2, key e (hQ e h).1⟩
  simp [Q, endpoint, legs] at X
  have : Q.image f ⊆ Icc 10 13 ∨ Q.image f ⊆ Icc 22 23 := by
    simp [Q, subset_iff]
    omega
  rcases this with h|h <;> have := card_le_card h <;>
    rw [card_image_of_injOn (inj.mono fun e h => (hQ e h).1)] at this <;> simp [Q] at this
