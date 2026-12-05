import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
Symmetry reduction and forced medium lines for layout three.
Using the singleton swaps 14 <-> 15 and 10 <-> 11, the three medium lines
through the triple point 9 = {2, 3, 5} are forced to be {0, 9, 14},
{5, 9, 10}, and {9, 11, 15}. The involution swapping five-secants 2 <-> 3
preserves these three medium lines and exchanges the only two heavy medium
triples {2, 7, 8} and {4, 6, 8}, splitting layout three into three cases.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [0, 5], [2, 3, 5],
     [1], [1], [2], [3], [4], [4], [5], [5], [5]] :
    List (List (Fin 6)))[p.val]!).toFinset

private def col (M : Model) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true

private def Valid (M : Model) : Prop :=
  let A (p : Points) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (p : Points) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
  (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)

private def HasTriple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37,
    M (.inr (.inl b)) (.inl p) = true ∧
    M (.inr (.inl b)) (.inl q) = true ∧
    M (.inr (.inl b)) (.inl r) = true

private def ForcedNine (M : Model) : Prop :=
  HasTriple M 0 9 14 ∧ HasTriple M 5 9 10 ∧ HasTriple M 9 11 15

private def NoHeavyTriple (M : Model) : Prop :=
  ∀ b : Fin 37,
    (univ.filter fun p : Fin 10 =>
      M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2

private lemma count_equiv {α : Type} [Fintype α] (e : α ≃ α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun a => P (e a)).card = (univ.filter P).card := by
  classical
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (e.subtypeEquivOfSubtype (p := P))

private lemma relabel_model (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p)
    (r : Equiv.Perm (Fin 6)) (c : Equiv.Perm (Fin 19))
    (hsym : ∀ p a, r a ∈ D (c p) ↔ a ∈ D p) :
    let N : Model := fun l p => M (Equiv.sumCongr r (Equiv.refl _) l) (Equiv.sumCongr c (Equiv.refl _) p)
    Valid N ∧ (∀ p, col N p = D p) := by
  let er : Rows ≃ Rows := Equiv.sumCongr r (Equiv.refl _)
  let ec : Points ≃ Points := Equiv.sumCongr c (Equiv.refl _)
  let N : Model := fun l p => M (er l) (ec p)
  have hcol : ∀ p, col N p = D p := by
    intro p
    ext a
    simp only [col, mem_filter, mem_univ, true_and, N, er, ec, Equiv.sumCongr_apply, Sum.map_inl]
    have hcp : M (.inl (r a)) (.inl (c p)) = true ↔ r a ∈ D (c p) := by
      rw [← hc (c p)]
      simp [col]
    exact hcp.trans (hsym p a)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcol⟩
  · intro l
    change (univ.filter fun p => M (er l) (ec p) = true).card = 11
    rw [count_equiv ec (fun p => M (er l) p = true)]
    exact hv.1 (er l)
  · intro p
    change (univ.filter fun l => M (er l) (ec p) = true).card = 11
    rw [count_equiv er (fun l => M l (ec p) = true)]
    exact hv.2.1 (ec p)
  · intro l m hlm
    obtain ⟨p, hp, hu⟩ := hv.2.2.1 (er l) (er m) (fun h => hlm (er.injective h))
    refine ⟨ec.symm p, ?_, ?_⟩
    · change M (er l) (ec (ec.symm p)) = true ∧ M (er m) (ec (ec.symm p)) = true
      simpa using hp
    · intro q hq
      have heq : ec q = p := hu (ec q) hq
      simpa using congrArg ec.symm heq
  · intro p q hpq
    obtain ⟨l, hl, hu⟩ := hv.2.2.2.1 (ec p) (ec q) (fun h => hpq (ec.injective h))
    refine ⟨er.symm l, ?_, ?_⟩
    · change M (er (er.symm l)) (ec p) = true ∧ M (er (er.symm l)) (ec q) = true
      simpa using hl
    · intro m hm
      have heq : er m = l := hu (er m) hm
      simpa using congrArg er.symm heq
  · intro a
    change (univ.filter fun p : Fin 19 => M (.inl (r a)) (.inl (c p)) = true).card = 5
    rw [count_equiv c (fun p : Fin 19 => M (.inl (r a)) (.inl p) = true)]
    exact hv.2.2.2.2.1 (r a)
  · intro b
    change (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl (c p)) = true).card = 3
    rw [count_equiv c (fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true)]
    exact hv.2.2.2.2.2.1 b
  · intro k
    change (univ.filter fun p : Fin 19 => M (.inr (.inr k)) (.inl (c p)) = true).card = 1
    rw [count_equiv c (fun p : Fin 19 => M (.inr (.inr k)) (.inl p) = true)]
    exact hv.2.2.2.2.2.2.1 k
  · intro p
    have hA : (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card =
        (univ.filter fun a : Fin 6 => M (.inl a) (.inl (c p)) = true).card := by
      change (univ.filter fun a : Fin 6 => M (.inl (r a)) (.inl (c p)) = true).card = _
      exact count_equiv r (fun a : Fin 6 => M (.inl a) (.inl (c p)) = true)
    have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card =
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl (c p)) = true).card := rfl
    change (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
        2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card = 9
    rw [hA, hB]
    exact hv.2.2.2.2.2.2.2.1 (c p)
  · intro p
    have hA : (univ.filter fun a : Fin 6 => N (.inl a) (.inr p) = true).card =
        (univ.filter fun a : Fin 6 => M (.inl a) (.inr p) = true).card := by
      change (univ.filter fun a : Fin 6 => M (.inl (r a)) (.inr p) = true).card = _
      exact count_equiv r (fun a : Fin 6 => M (.inl a) (.inr p) = true)
    have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr p) = true).card =
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card := rfl
    change (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr p) = true).card +
        2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inr p) = true).card = 4
    rw [hA, hB]
    exact hv.2.2.2.2.2.2.2.2 p

private lemma third_point_for_disjoint (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p)
    (p q : Fin 19) (hpq : p ≠ q) (hdisj : Disjoint (D p) (D q)) :
    ∃ (b : Fin 37) (t : Fin 19),
      t ≠ p ∧ t ≠ q ∧
      M (.inr (.inl b)) (.inl p) = true ∧
      M (.inr (.inl b)) (.inl q) = true ∧
      M (.inr (.inl b)) (.inl t) = true ∧
      Disjoint (D t) (D p ∪ D q) := by
  have loc (x : Fin 19) (a : Fin 6) : a ∈ D x ↔ M (.inl a) (.inl x) = true := by
    rw [← hc x]
    simp [col]
  obtain ⟨l, hl, _⟩ := hv.2.2.2.1 (.inl p) (.inl q) (fun h => hpq (Sum.inl.inj h))
  rcases l with a | (b | c)
  · exact False.elim (Finset.disjoint_left.mp hdisj ((loc p a).mpr hl.1) ((loc q a).mpr hl.2))
  · let S := univ.filter fun x : Fin 19 => M (.inr (.inl b)) (.inl x) = true
    have hcard : S.card = 3 := hv.2.2.2.2.2.1 b
    have hne : (S \ ({p, q} : Finset (Fin 19))).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      have hle := Finset.card_le_card hsub
      have h2 : ({p, q} : Finset (Fin 19)).card ≤ 2 :=
        (Finset.card_insert_le p {q}).trans_eq (by simp)
      omega
    obtain ⟨t, ht⟩ := hne
    obtain ⟨htS, htnot⟩ := Finset.mem_sdiff.mp ht
    have htb : M (.inr (.inl b)) (.inl t) = true := (Finset.mem_filter.mp htS).2
    have htp : t ≠ p := fun h => htnot (h ▸ Finset.mem_insert_self _ _)
    have htq : t ≠ q := fun h => htnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine ⟨b, t, htp, htq, hl.1, hl.2, htb, Finset.disjoint_left.mpr ?_⟩
    intro a hat hapq
    have hta := (loc t a).mp hat
    obtain ⟨_, _, huniq⟩ := hv.2.2.1 (.inl a) (.inr (.inl b)) (by simp)
    rcases Finset.mem_union.mp hapq with hap | haq
    · exact htp (Sum.inl.inj ((huniq (.inl t) ⟨hta, htb⟩).trans
        (huniq (.inl p) ⟨(loc p a).mp hap, hl.1⟩).symm))
    · exact htq (Sum.inl.inj ((huniq (.inl t) ⟨hta, htb⟩).trans
        (huniq (.inl q) ⟨(loc q a).mp haq, hl.2⟩).symm))
  · let S := univ.filter fun x : Fin 19 => M (.inr (.inr c)) (.inl x) = true
    have hcard : S.card ≤ 1 := (hv.2.2.2.2.2.2.1 c).le
    exact False.elim (hpq (Finset.card_le_one.mp hcard p
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.1⟩)
      q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2⟩)))

private lemma not_four_on_medium (M : Model) (hv : Valid M) (b : Fin 37)
    (x y z w : Fin 19) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hx : M (.inr (.inl b)) (.inl x) = true)
    (hy : M (.inr (.inl b)) (.inl y) = true)
    (hz : M (.inr (.inl b)) (.inl z) = true)
    (hw : M (.inr (.inl b)) (.inl w) = true) : False := by
  let S := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true
  have hsub : ({x, y, z, w} : Finset (Fin 19)) ⊆ S := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
  have h4 : ({x, y, z, w} : Finset (Fin 19)).card = 4 := by
    simp [hxy, hxz, hxw, hyz, hyw, hzw]
  have hle := card_le_card hsub
  have h3 : S.card = 3 := hv.2.2.2.2.2.1 b
  omega

private lemma force_nine (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p) :
    ∃ N : Model, Valid N ∧ (∀ p, col N p = D p) ∧ ForcedNine N := by
  have opt09 : ∀ t : Fin 19, t ≠ 0 → t ≠ 9 → Disjoint (D t) (D 0 ∪ D 9) →
      t = 14 ∨ t = 15 := by decide
  have opt59 : ∀ t : Fin 19, t ≠ 5 → t ≠ 9 → Disjoint (D t) (D 5 ∪ D 9) →
      t = 10 ∨ t = 11 := by decide
  have opt911 : ∀ t : Fin 19, t ≠ 9 → t ≠ 11 → Disjoint (D t) (D 9 ∪ D 11) →
      t = 5 ∨ t = 14 ∨ t = 15 := by decide
  have hsym14 : ∀ p a, a ∈ D (Equiv.swap (14 : Fin 19) 15 p) ↔ a ∈ D p := by decide
  have hsym10 : ∀ p a, a ∈ D (Equiv.swap (10 : Fin 19) 11 p) ↔ a ∈ D p := by decide
  obtain ⟨b1, t1, ht10, ht19, hb10, hb19, hb1t, hdisj1⟩ :=
    third_point_for_disjoint M hv hc 0 9 (by decide) (by decide)
  have hstep1 : ∃ M1 : Model, Valid M1 ∧ (∀ p, col M1 p = D p) ∧ HasTriple M1 0 9 14 := by
    rcases opt09 t1 ht10 ht19 hdisj1 with rfl | rfl
    · exact ⟨M, hv, hc, b1, hb10, hb19, hb1t⟩
    · obtain ⟨hv1, hc1⟩ := relabel_model M hv hc (Equiv.refl _) (Equiv.swap 14 15) hsym14
      refine ⟨_, hv1, hc1, b1, ?_, ?_, ?_⟩
      · simpa [Equiv.swap_apply_of_ne_of_ne] using hb10
      · simpa [Equiv.swap_apply_of_ne_of_ne] using hb19
      · simpa using hb1t
  obtain ⟨M1, hv1, hc1, h0914_1⟩ := hstep1
  obtain ⟨b2, t2, ht25, ht29, hb25, hb29, hb2t, hdisj2⟩ :=
    third_point_for_disjoint M1 hv1 hc1 5 9 (by decide) (by decide)
  have hstep2 : ∃ M2 : Model, Valid M2 ∧ (∀ p, col M2 p = D p) ∧
      HasTriple M2 0 9 14 ∧ HasTriple M2 5 9 10 := by
    rcases opt59 t2 ht25 ht29 hdisj2 with rfl | rfl
    · exact ⟨M1, hv1, hc1, h0914_1, b2, hb25, hb29, hb2t⟩
    · obtain ⟨hv2, hc2⟩ := relabel_model M1 hv1 hc1 (Equiv.refl _) (Equiv.swap 10 11) hsym10
      obtain ⟨b0, hb00, hb09, hb014⟩ := h0914_1
      refine ⟨_, hv2, hc2, ⟨b0, ?_, ?_, ?_⟩, ⟨b2, ?_, ?_, ?_⟩⟩
      · simpa [Equiv.swap_apply_of_ne_of_ne] using hb00
      · simpa [Equiv.swap_apply_of_ne_of_ne] using hb09
      · simpa [Equiv.swap_apply_of_ne_of_ne] using hb014
      · simpa [Equiv.swap_apply_of_ne_of_ne] using hb25
      · simpa [Equiv.swap_apply_of_ne_of_ne] using hb29
      · simpa using hb2t
  obtain ⟨M2, hv2, hc2, h0914, h5910⟩ := hstep2
  obtain ⟨b3, t3, ht39, ht311, hb39, hb311, hb3t, hdisj3⟩ :=
    third_point_for_disjoint M2 hv2 hc2 9 11 (by decide) (by decide)
  refine ⟨M2, hv2, hc2, h0914, h5910, ?_⟩
  rcases opt911 t3 ht39 ht311 hdisj3 with rfl | rfl | rfl
  · obtain ⟨b2, hb25, hb29, hb210⟩ := h5910
    obtain ⟨_, _, huniq⟩ := hv2.2.2.2.1 (.inl (5 : Fin 19)) (.inl (9 : Fin 19)) (by decide)
    have hbeq : b3 = b2 :=
      Sum.inl.inj (Sum.inr.inj ((huniq _ ⟨hb3t, hb39⟩).trans (huniq _ ⟨hb25, hb29⟩).symm))
    subst hbeq
    exact False.elim (not_four_on_medium M2 hv2 b3 5 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb25 hb29 hb210 hb311)
  · obtain ⟨b1, hb10, hb19, hb114⟩ := h0914
    obtain ⟨_, _, huniq⟩ := hv2.2.2.2.1 (.inl (9 : Fin 19)) (.inl (14 : Fin 19)) (by decide)
    have hbeq : b3 = b1 :=
      Sum.inl.inj (Sum.inr.inj ((huniq _ ⟨hb39, hb3t⟩).trans (huniq _ ⟨hb19, hb114⟩).symm))
    subst hbeq
    exact False.elim (not_four_on_medium M2 hv2 b3 0 9 11 14
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb10 hb19 hb311 hb114)
  · exact ⟨b3, hb39, hb311, hb3t⟩

set_option maxHeartbeats 1000000 in
private lemma heavy_triples_layout3 :
    ∀ s : Finset (Fin 10),
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        Disjoint (D ⟨p.val, by omega⟩) (D ⟨q.val, by omega⟩)) →
      3 ≤ s.card → s = {2, 7, 8} ∨ s = {4, 6, 8} := by
  decide +kernel

private lemma swap_heavy_triples (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p)
    (hf : ForcedNine M) (h468 : HasTriple M 4 6 8) (hn278 : ¬ HasTriple M 2 7 8) :
    ∃ N : Model, Valid N ∧ (∀ p, col N p = D p) ∧
      ForcedNine N ∧ HasTriple N 2 7 8 ∧ ¬ HasTriple N 4 6 8 := by
  let r : Equiv.Perm (Fin 6) :=
    { toFun := fun a => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[a.val]!
      invFun := fun a => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[a.val]!
      left_inv := by decide
      right_inv := by decide }
  let c : Equiv.Perm (Fin 19) :=
    { toFun := fun p =>
        ([0, 3, 4, 1, 2, 5, 7, 6, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18] : List (Fin 19))[p.val]!
      invFun := fun p =>
        ([0, 3, 4, 1, 2, 5, 7, 6, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18] : List (Fin 19))[p.val]!
      left_inv := by decide
      right_inv := by decide }
  have hsym : ∀ p a, r a ∈ D (c p) ↔ a ∈ D p := by decide
  obtain ⟨hv', hc'⟩ := relabel_model M hv hc r c hsym
  let N : Model := fun l p => M (Equiv.sumCongr r (Equiv.refl _) l) (Equiv.sumCongr c (Equiv.refl _) p)
  have hN (b : Fin 37) (p : Fin 19) : N (.inr (.inl b)) (.inl p) = M (.inr (.inl b)) (.inl (c p)) := rfl
  refine ⟨N, hv', hc', ?_, ?_, ?_⟩
  · rcases hf with ⟨⟨b1, h1⟩, ⟨b2, h2⟩, ⟨b3, h3⟩⟩
    exact ⟨⟨b1, by simpa [hN, c] using h1⟩, ⟨b2, by simpa [hN, c] using h2⟩, ⟨b3, by simpa [hN, c] using h3⟩⟩
  · rcases h468 with ⟨b, hb4, hb6, hb8⟩
    refine ⟨b, ?_, ?_, ?_⟩
    · simpa [hN, c] using hb4
    · simpa [hN, c] using hb6
    · simpa [hN, c] using hb8
  · rintro ⟨b, hb4, hb6, hb8⟩
    apply hn278
    refine ⟨b, ?_, ?_, ?_⟩
    · simpa [hN, c] using hb4
    · simpa [hN, c] using hb6
    · simpa [hN, c] using hb8

/-- Layout three with forced triple-point lines and both heavy triples {2, 7, 8} and {4, 6, 8}. -/
def H1 : Prop :=
  ¬ ∃ M : Model, Valid M ∧ (∀ p : Fin 19, col M p = D p) ∧
    ForcedNine M ∧ HasTriple M 2 7 8 ∧ HasTriple M 4 6 8

/-- Layout three with forced triple-point lines, heavy triple {2, 7, 8}, and without {4, 6, 8}. -/
def H2 : Prop :=
  ¬ ∃ M : Model, Valid M ∧ (∀ p : Fin 19, col M p = D p) ∧
    ForcedNine M ∧ HasTriple M 2 7 8 ∧ ¬ HasTriple M 4 6 8

/-- Layout three with forced triple-point lines and no heavy medium triple on Fin 10. -/
def H3 : Prop :=
  ¬ ∃ M : Model, Valid M ∧ (∀ p : Fin 19, col M p = D p) ∧
    ForcedNine M ∧ NoHeavyTriple M

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3
  rintro ⟨M, hValid, hCols⟩
  have hcol : ∀ p : Fin 19, col M p = D p := by
    intro p
    fin_cases p <;> exact hCols _
  obtain ⟨M', hv', hc', hf'⟩ := force_nine M hValid hcol
  by_cases h278 : HasTriple M' 2 7 8
  · by_cases h468 : HasTriple M' 4 6 8
    · exact h1 ⟨M', hv', hc', hf', h278, h468⟩
    · exact h2 ⟨M', hv', hc', hf', h278, h468⟩
  · by_cases h468 : HasTriple M' 4 6 8
    · obtain ⟨N, hvN, hcN, hfN, hN278, hN468⟩ :=
        swap_heavy_triples M' hv' hc' hf' h468 h278
      exact h2 ⟨N, hvN, hcN, hfN, hN278, hN468⟩
    · apply h3
      refine ⟨M', hv', hc', hf', ?_⟩
      intro b
      by_contra hlt
      let s : Finset (Fin 10) := univ.filter fun p : Fin 10 =>
        M' (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true
      have hs : 3 ≤ s.card := by
        dsimp only [s]
        omega
      have compat : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
          Disjoint (D ⟨p.val, by omega⟩) (D ⟨q.val, by omega⟩) := by
        intro p hp q hq hpq
        apply Finset.disjoint_left.mpr
        intro a hap haq
        have hpA : M' (.inl a) (.inl ⟨p.val, by omega⟩) = true := by
          have hm : a ∈ col M' ⟨p.val, by omega⟩ := by rw [hc']; exact hap
          exact (mem_filter.mp hm).2
        have hqA : M' (.inl a) (.inl ⟨q.val, by omega⟩) = true := by
          have hm : a ∈ col M' ⟨q.val, by omega⟩ := by rw [hc']; exact haq
          exact (mem_filter.mp hm).2
        have hpB : M' (.inr (.inl b)) (.inl ⟨p.val, by omega⟩) = true := (mem_filter.mp hp).2
        have hqB : M' (.inr (.inl b)) (.inl ⟨q.val, by omega⟩) = true := (mem_filter.mp hq).2
        obtain ⟨_, _, huniq⟩ := hv'.2.2.1 (.inl a) (.inr (.inl b)) (by simp)
        have heq := (huniq _ ⟨hpA, hpB⟩).trans (huniq _ ⟨hqA, hqB⟩).symm
        apply hpq
        apply Fin.ext
        exact congrArg (fun x : Fin 19 => x.val) (Sum.inl.inj heq)
      rcases heavy_triples_layout3 s compat hs with hcase | hcase
      · apply h278
        refine ⟨b, ?_, ?_, ?_⟩
        · have hm : (2 : Fin 10) ∈ s := by rw [hcase]; decide
          exact (mem_filter.mp hm).2
        · have hm : (7 : Fin 10) ∈ s := by rw [hcase]; decide
          exact (mem_filter.mp hm).2
        · have hm : (8 : Fin 10) ∈ s := by rw [hcase]; decide
          exact (mem_filter.mp hm).2
      · apply h468
        refine ⟨b, ?_, ?_, ?_⟩
        · have hm : (4 : Fin 10) ∈ s := by rw [hcase]; decide
          exact (mem_filter.mp hm).2
        · have hm : (6 : Fin 10) ∈ s := by rw [hcase]; decide
          exact (mem_filter.mp hm).2
        · have hm : (8 : Fin 10) ∈ s := by rw [hcase]; decide
          exact (mem_filter.mp hm).2

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
