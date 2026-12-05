import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1
import Mathlib

-- Step TuzaConjecture.tuza_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction TuzaConjecture.tuza_conjecture.R1.H2.R1
-- Credit: @UrielSC26

/-! Tuza's bound `τ ≤ 2ν` for graphs with `ν ≤ 2`.

`ν = 0`: no triangle. `ν = 1`: the triangles pairwise share an edge, and such a family is a book
on one edge or sits inside a `K4` (`family_structure`), so two edges cover it.
`ν = 2`: take a maximum packing `{T1, T2}`. `F1` is the family of triangles sharing no edge with
`T2`, `F2` the family sharing no edge with `T1`; each is pairwise edge-sharing because `ν = 2`.
The remaining triangles share an edge with both `T1` and `T2`, so they pass through the common
vertex `v` of `T1` and `T2`; the four cover edges are chosen case by case on the shapes of
`F1` and `F2`. -/

open TuzaConjecture

namespace TuzaNu2

section logic

variable {pv pa pb pc pd px : Prop}

lemma or4a {A B C D : Prop} (h : A) : A ∨ B ∨ C ∨ D := Or.inl h

lemma or4b {A B C D : Prop} (h : B) : A ∨ B ∨ C ∨ D := Or.inr (Or.inl h)

lemma or4c {A B C D : Prop} (h : C) : A ∨ B ∨ C ∨ D := Or.inr (Or.inr (Or.inl h))

lemma or4d {A B C D : Prop} (h : D) : A ∨ B ∨ C ∨ D := Or.inr (Or.inr (Or.inr h))

lemma prop_t0 (k : (pv ∧ pa) ∨ (pv ∧ pb) ∨ (pa ∧ pb)) (h : ¬(pv ∧ (pa ∨ pb))) :
    pa ∧ pb ∧ ¬pv := by
  by_cases hv : pv <;> by_cases ha : pa <;> by_cases hb : pb <;> simp_all

lemma prop_t1 (k1 : (pv ∧ pa) ∨ (pv ∧ pb) ∨ (pa ∧ pb))
    (k2 : (pa ∧ pb) ∨ (pa ∧ px) ∨ (pb ∧ px)) (h : ¬(pa ∧ pb)) : px ∧ pv := by
  by_cases hv : pv <;> by_cases ha : pa <;> by_cases hb : pb <;> by_cases hx : px <;> simp_all

lemma prop_k4a (j1 : (pv ∧ pa) ∨ (pv ∧ pb) ∨ (pa ∧ pb))
    (j2 : (pa ∧ pb) ∨ (pa ∧ px) ∨ (pb ∧ px)) (j3 : (pv ∧ pa) ∨ (pv ∧ px) ∨ (pa ∧ px))
    (n4 : ¬(pv ∧ pa ∧ pb ∧ px)) :
    ((pv ∧ pa) ∨ (pb ∧ px)) ∧ ((pv ∧ pb) ∨ (pa ∧ px)) := by
  by_cases hv : pv <;> by_cases ha : pa <;> by_cases hb : pb <;> by_cases hx : px <;> simp_all

lemma prop_k4b (j1 : (pv ∧ pa) ∨ (pv ∧ pb) ∨ (pa ∧ pb))
    (j2 : (pa ∧ pb) ∨ (pa ∧ px) ∨ (pb ∧ px)) (j3 : (pv ∧ pb) ∨ (pv ∧ px) ∨ (pb ∧ px))
    (n4 : ¬(pv ∧ pa ∧ pb ∧ px)) :
    ((pv ∧ pa) ∨ (pb ∧ px)) ∧ ((pv ∧ pb) ∨ (pa ∧ px)) := by
  by_cases hv : pv <;> by_cases ha : pa <;> by_cases hb : pb <;> by_cases hx : px <;> simp_all

lemma prop_bridge (j1 : (pv ∧ pa) ∨ (pv ∧ pb) ∨ (pa ∧ pb))
    (j2 : (pv ∧ pc) ∨ (pv ∧ pd) ∨ (pc ∧ pd)) (n1 : ¬(pv ∧ pa ∧ pb ∧ pc))
    (n2 : ¬(pv ∧ pa ∧ pb ∧ pd)) (n3 : ¬(pa ∧ pb ∧ pc ∧ pd)) (n4 : ¬(pv ∧ pa ∧ pc ∧ pd))
    (n5 : ¬(pv ∧ pb ∧ pc ∧ pd)) : pv ∧ (pa ∨ pb) ∧ (pc ∨ pd) := by
  by_cases hv : pv <;> by_cases ha : pa <;> by_cases hb : pb <;> by_cases hc : pc <;>
    by_cases hd : pd <;> simp_all

end logic

section finset

variable {V : Type} [DecidableEq V]

lemma two_of {t : Finset V} {p q r : V} (h : 2 ≤ (t ∩ {p, q, r}).card) :
    (p ∈ t ∧ q ∈ t) ∨ (p ∈ t ∧ r ∈ t) ∨ (q ∈ t ∧ r ∈ t) := by
  by_contra hc
  simp only [not_or, not_and] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  have : (t ∩ {p, q, r}).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu w hw => ?_
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with ⟨hut, rfl | rfl | rfl⟩ <;> rcases hw with ⟨hwt, rfl | rfl | rfl⟩ <;>
      first
      | rfl
      | exact absurd hwt (c1 hut)
      | exact absurd hut (c1 hwt)
      | exact absurd hwt (c2 hut)
      | exact absurd hut (c2 hwt)
      | exact absurd hwt (c3 hut)
      | exact absurd hut (c3 hwt)
  omega

lemma eq3 {t : Finset V} (ht : t.card = 3) {p q r : V} (hp : p ∈ t) (hq : q ∈ t) (hr : r ∈ t)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : t = {p, q, r} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · rw [ht, Finset.card_eq_three.mpr ⟨p, q, r, pq, pr, qr, rfl⟩]

/-- A triangle sharing an edge with the triangle `t' ∋ p, q, r` contains two of `p, q, r`. -/
lemma inter3 {t t' : Finset V} (ht' : t'.card = 3) {p q r : V} (hp : p ∈ t') (hq : q ∈ t')
    (hr : r ∈ t') (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (h : 2 ≤ (t ∩ t').card) :
    (p ∈ t ∧ q ∈ t) ∨ (p ∈ t ∧ r ∈ t) ∨ (q ∈ t ∧ r ∈ t) := by
  rw [eq3 ht' hp hq hr pq pr qr] at h
  exact two_of h

lemma sh_of_mem {t t' : Finset V} {p q : V} (hp : p ∈ t) (hq : q ∈ t) (hp' : p ∈ t')
    (hq' : q ∈ t') (hne : p ≠ q) : 2 ≤ (t ∩ t').card := by
  have hsub : ({p, q} : Finset V) ⊆ t ∩ t' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.2 ⟨hp, hp'⟩
    · exact Finset.mem_inter.2 ⟨hq, hq'⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at this

lemma no4 {t : Finset V} (ht : t.card = 3) {p q r s : V} (hp : p ∈ t) (hq : q ∈ t) (hr : r ∈ t)
    (hs : s ∈ t) (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    False := by
  have h3 : ({q, r, s} : Finset V).card = 3 := Finset.card_eq_three.mpr ⟨q, r, s, qr, qs, rs, rfl⟩
  have hsub : insert p ({q, r, s} : Finset V) ⊆ t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hp' : p ∉ ({q, r, s} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pq, pr, ps⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hp', h3, ht] at this
  omega

lemma third {t : Finset V} (ht : t.card = 3) {p q : V} (pq : p ≠ q) :
    ∃ x ∈ t, x ≠ p ∧ x ≠ q := by
  by_contra hno
  have hsub : t ⊆ {p, q} := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hy'
    simp only [not_or] at hy'
    exact hno ⟨y, hy, hy'.1, hy'.2⟩
  have := Finset.card_le_card hsub
  rw [ht, Finset.card_pair pq] at this
  omega

lemma others {t : Finset V} (ht : t.card = 3) {v : V} (hv : v ∈ t) :
    ∃ a b, a ∈ t ∧ b ∈ t ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b := by
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := Finset.card_eq_three.mp ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨y, z, by simp, by simp, xy, xz, yz⟩
  · exact ⟨x, z, by simp, by simp, xy.symm, yz, xz⟩
  · exact ⟨x, y, by simp, by simp, xz.symm, yz.symm, xy⟩

lemma card_inter_le_one {t t' : Finset V} {p : V} (h : ∀ u, u ∈ t → u ∈ t' → u = p) :
    (t ∩ t').card ≤ 1 :=
  Finset.card_le_one.mpr fun u hu w hw => by
    rw [Finset.mem_inter] at hu hw
    rw [h u hu.1 hu.2, h w hw.1 hw.2]

end finset

section basics

variable {V : Type}

lemma adj_of {G : SimpleGraph V} {t : Finset V} (ht : G.IsNClique 3 t) {u w : V} (hu : u ∈ t)
    (hw : w ∈ t) (hne : u ≠ w) : G.Adj u w :=
  ht.1 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hw) hne

lemma cover_ge (G : SimpleGraph V) {C : Set (Sym2 V)} (h : IsTriangleCover G C) :
    triangleCoverNumber G ≤ C.ncard :=
  Nat.sInf_le ⟨C, h, rfl⟩

lemma mem2 (u w : V) (t : Finset V) : (∀ x ∈ s(u, w), x ∈ t) ↔ u ∈ t ∧ w ∈ t := by
  simp [Sym2.mem_iff]

/-- Two edges that meet every triangle give a cover of size at most two. -/
lemma cover2 (G : SimpleGraph V) {p1 q1 p2 q2 : V} (h1 : G.Adj p1 q1) (h2 : G.Adj p2 q2)
    (hcov : ∀ t, G.IsNClique 3 t → (p1 ∈ t ∧ q1 ∈ t) ∨ (p2 ∈ t ∧ q2 ∈ t)) :
    ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard ≤ 2 := by
  refine ⟨{s(p1, q1), s(p2, q2)}, ⟨?_, fun t ht => ?_⟩, ?_⟩
  · intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2
  · rcases hcov t ht with h | h
    · exact ⟨s(p1, q1), by simp, (mem2 _ _ _).2 h⟩
    · exact ⟨s(p2, q2), by simp, (mem2 _ _ _).2 h⟩
  · have a1 := Set.ncard_insert_le (s(p1, q1)) ({s(p2, q2)} : Set (Sym2 V))
    have a2 := Set.ncard_singleton (s(p2, q2))
    omega

/-- Four edges that meet every triangle give a cover of size at most four. -/
lemma cover4 (G : SimpleGraph V) {p1 q1 p2 q2 p3 q3 p4 q4 : V} (h1 : G.Adj p1 q1)
    (h2 : G.Adj p2 q2) (h3 : G.Adj p3 q3) (h4 : G.Adj p4 q4)
    (hcov : ∀ t, G.IsNClique 3 t →
      (p1 ∈ t ∧ q1 ∈ t) ∨ (p2 ∈ t ∧ q2 ∈ t) ∨ (p3 ∈ t ∧ q3 ∈ t) ∨ (p4 ∈ t ∧ q4 ∈ t)) :
    ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard ≤ 4 := by
  refine ⟨{s(p1, q1), s(p2, q2), s(p3, q3), s(p4, q4)}, ⟨?_, fun t ht => ?_⟩, ?_⟩
  · intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · rcases hcov t ht with h | h | h | h
    · exact ⟨s(p1, q1), by simp, (mem2 _ _ _).2 h⟩
    · exact ⟨s(p2, q2), by simp, (mem2 _ _ _).2 h⟩
    · exact ⟨s(p3, q3), by simp, (mem2 _ _ _).2 h⟩
    · exact ⟨s(p4, q4), by simp, (mem2 _ _ _).2 h⟩
  · have a1 := Set.ncard_insert_le (s(p1, q1)) ({s(p2, q2), s(p3, q3), s(p4, q4)} : Set (Sym2 V))
    have a2 := Set.ncard_insert_le (s(p2, q2)) ({s(p3, q3), s(p4, q4)} : Set (Sym2 V))
    have a3 := Set.ncard_insert_le (s(p3, q3)) ({s(p4, q4)} : Set (Sym2 V))
    have a4 := Set.ncard_singleton (s(p4, q4))
    omega

variable [Fintype V]

lemma bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n} :=
  ⟨Nat.card (Finset V), fun _ ⟨T, _, hT⟩ => hT ▸ Set.ncard_le_card T⟩

lemma packing_le (G : SimpleGraph V) {T : Set (Finset V)} (h : IsTrianglePacking G T) :
    T.ncard ≤ trianglePackingNumber G :=
  le_csSup (bdd G) ⟨T, h, rfl⟩

lemma exists_packing (G : SimpleGraph V) :
    ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = trianglePackingNumber G := by
  have hne : {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}.Nonempty :=
    ⟨0, ∅, ⟨fun t ht => absurd ht (Set.notMem_empty t),
      fun t ht => absurd ht (Set.notMem_empty t)⟩, Set.ncard_empty _⟩
  exact Nat.sSup_mem hne (bdd G)

end basics

section main

variable {V : Type} [Fintype V] [DecidableEq V]

/-- With `ν ≤ 1` any two triangles share an edge. -/
lemma no_two (G : SimpleGraph V) (hν : trianglePackingNumber G ≤ 1) {t1 t2 : Finset V}
    (h1 : G.IsNClique 3 t1) (h2 : G.IsNClique 3 t2) (h12 : (t1 ∩ t2).card ≤ 1) : False := by
  have ne12 : t1 ≠ t2 := by
    rintro rfl
    rw [Finset.inter_self, h1.card_eq] at h12
    omega
  have hP : IsTrianglePacking G {t1, t2} := by
    refine ⟨?_, fun u1 hu1 u2 hu2 hne => ?_⟩
    · intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · exact h1
      · exact h2
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
      rw [← Finset.coe_inter, Set.ncard_coe_finset]
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;>
        first
        | exact absurd rfl hne
        | assumption
        | (rw [Finset.inter_comm]; assumption)
  have hc : ({t1, t2} : Set (Finset V)).ncard = 2 := Set.ncard_pair ne12
  have := packing_le G hP
  omega

/-- With `ν ≤ 2` there are no three pairwise edge-disjoint triangles. -/
lemma no_three (G : SimpleGraph V) (hν : trianglePackingNumber G ≤ 2) {t1 t2 t3 : Finset V}
    (h1 : G.IsNClique 3 t1) (h2 : G.IsNClique 3 t2) (h3 : G.IsNClique 3 t3)
    (h12 : (t1 ∩ t2).card ≤ 1) (h13 : (t1 ∩ t3).card ≤ 1) (h23 : (t2 ∩ t3).card ≤ 1) :
    False := by
  have ne12 : t1 ≠ t2 := by
    rintro rfl
    rw [Finset.inter_self, h1.card_eq] at h12
    omega
  have ne13 : t1 ≠ t3 := by
    rintro rfl
    rw [Finset.inter_self, h1.card_eq] at h13
    omega
  have ne23 : t2 ≠ t3 := by
    rintro rfl
    rw [Finset.inter_self, h2.card_eq] at h23
    omega
  have hP : IsTrianglePacking G {t1, t2, t3} := by
    refine ⟨?_, fun u1 hu1 u2 hu2 hne => ?_⟩
    · intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
      rw [← Finset.coe_inter, Set.ncard_coe_finset]
      rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | assumption
        | (rw [Finset.inter_comm]; assumption)
  have hc : ({t1, t2, t3} : Set (Finset V)).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨t1, t2, t3, ne12, ne13, ne23, rfl⟩
  have := packing_le G hP
  omega

omit [Fintype V] in
/-- Structure of a pairwise edge-sharing family of triangles containing a triangle on `v a b`:
every member contains `v` and one of `a, b`; or every member contains `a b`; or the family lives
on `v a b x` for one more vertex `x`. -/
lemma family_structure (G : SimpleGraph V) (F : Finset V → Prop)
    (hF : ∀ t, F t → G.IsNClique 3 t) (hpair : ∀ t t', F t → F t' → 2 ≤ (t ∩ t').card)
    {T : Finset V} (hT : F T) {v a b : V} (hv : v ∈ T) (ha : a ∈ T) (hb : b ∈ T)
    (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b) :
    (∀ t, F t → v ∈ t ∧ (a ∈ t ∨ b ∈ t)) ∨ (∀ t, F t → a ∈ t ∧ b ∈ t) ∨
    ∃ x, x ≠ v ∧ x ≠ a ∧ x ≠ b ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj v x ∧
      (∃ t0, F t0 ∧ a ∈ t0 ∧ b ∈ t0 ∧ x ∈ t0) ∧ (∃ t1, F t1 ∧ v ∈ t1 ∧ x ∈ t1) ∧
      ∀ t, F t → ((v ∈ t ∧ a ∈ t) ∨ (b ∈ t ∧ x ∈ t)) ∧ ((v ∈ t ∧ b ∈ t) ∨ (a ∈ t ∧ x ∈ t)) := by
  by_cases hα : ∀ t, F t → v ∈ t ∧ (a ∈ t ∨ b ∈ t)
  · exact Or.inl hα
  by_cases hβ : ∀ t, F t → a ∈ t ∧ b ∈ t
  · exact Or.inr (Or.inl hβ)
  right; right
  simp only [not_forall] at hα hβ
  obtain ⟨t0, ht0, h0⟩ := hα
  obtain ⟨t1, ht1, h1⟩ := hβ
  have cT := (hF T hT).card_eq
  have c0 := (hF t0 ht0).card_eq
  have c1 := (hF t1 ht1).card_eq
  obtain ⟨ha0, hb0, hv0⟩ := prop_t0 (inter3 cT hv ha hb va vb ab (hpair t0 T ht0 hT)) h0
  obtain ⟨x, hx0, hxa, hxb⟩ := third c0 ab
  have hxv : x ≠ v := fun h => hv0 (h ▸ hx0)
  have k1 := inter3 cT hv ha hb va vb ab (hpair t1 T ht1 hT)
  obtain ⟨hx1, hv1⟩ :=
    prop_t1 k1 (inter3 c0 ha0 hb0 hx0 ab hxa.symm hxb.symm (hpair t1 t0 ht1 ht0)) h1
  refine ⟨x, hxv, hxa, hxb, adj_of (hF t0 ht0) ha0 hx0 hxa.symm,
    adj_of (hF t0 ht0) hb0 hx0 hxb.symm, adj_of (hF t1 ht1) hv1 hx1 hxv.symm,
    ⟨t0, ht0, ha0, hb0, hx0⟩, ⟨t1, ht1, hv1, hx1⟩, ?_⟩
  intro t ht
  have ct := (hF t ht).card_eq
  have j1 := inter3 cT hv ha hb va vb ab (hpair t T ht hT)
  have j2 := inter3 c0 ha0 hb0 hx0 ab hxa.symm hxb.symm (hpair t t0 ht ht0)
  have n4 : ¬(v ∈ t ∧ a ∈ t ∧ b ∈ t ∧ x ∈ t) := fun ⟨g1, g2, g3, g4⟩ =>
    no4 ct g1 g2 g3 g4 va vb hxv.symm ab hxa.symm hxb.symm
  rcases k1 with h | h | h
  · exact prop_k4a j1 j2 (inter3 c1 h.1 h.2 hx1 va hxv.symm hxa.symm (hpair t t1 ht ht1)) n4
  · exact prop_k4b j1 j2 (inter3 c1 h.1 h.2 hx1 vb hxv.symm hxb.symm (hpair t t1 ht ht1)) n4
  · exact absurd h h1

omit [Fintype V] in
/-- A pairwise edge-sharing family of triangles is covered by two edges. -/
lemma family_cover (G : SimpleGraph V) (F : Finset V → Prop)
    (hF : ∀ t, F t → G.IsNClique 3 t) (hpair : ∀ t t', F t → F t' → 2 ≤ (t ∩ t').card)
    {T : Finset V} (hT : F T) :
    ∃ p q r s, G.Adj p q ∧ G.Adj r s ∧ ∀ t, F t → (p ∈ t ∧ q ∈ t) ∨ (r ∈ t ∧ s ∈ t) := by
  have hcl := hF T hT
  obtain ⟨v, a, b, va, vb, ab, rfl⟩ := Finset.card_eq_three.mp hcl.card_eq
  have hv : v ∈ ({v, a, b} : Finset V) := by simp
  have ha : a ∈ ({v, a, b} : Finset V) := by simp
  have hb : b ∈ ({v, a, b} : Finset V) := by simp
  rcases family_structure G F hF hpair hT hv ha hb va vb ab with
    h | h | ⟨x, -, -, -, -, hbx, -, -, -, h⟩
  · refine ⟨v, a, v, b, adj_of hcl hv ha va, adj_of hcl hv hb vb, fun t ht => ?_⟩
    obtain ⟨g, g' | g'⟩ := h t ht
    · exact Or.inl ⟨g, g'⟩
    · exact Or.inr ⟨g, g'⟩
  · exact ⟨a, b, a, b, adj_of hcl ha hb ab, adj_of hcl ha hb ab, fun t ht => Or.inl (h t ht)⟩
  · exact ⟨v, a, b, x, adj_of hcl hv ha va, hbx, fun t ht => (h t ht).1⟩

/-- Tuza's bound for `ν = 1`: two edges meet every triangle. -/
theorem cover_of_nu_one (G : SimpleGraph V) (hν : trianglePackingNumber G ≤ 1) {T : Finset V}
    (hT : G.IsNClique 3 T) : ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard ≤ 2 := by
  have pair : ∀ t t', G.IsNClique 3 t → G.IsNClique 3 t' → 2 ≤ (t ∩ t').card := by
    intro t t' ht ht'
    by_contra hlt
    exact no_two G hν ht ht' (by omega)
  obtain ⟨p, q, r, s, e, e', c⟩ := family_cover G _ (fun _ h => h) pair hT
  exact cover2 G e e' c

/-- Tuza's bound for `ν = 2`: four edges meet every triangle. -/
theorem cover_of_nu_two (G : SimpleGraph V) (hν : trianglePackingNumber G = 2) :
    ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard ≤ 4 := by
  obtain ⟨P, hP, hPc⟩ := exists_packing G
  rw [hν] at hPc
  obtain ⟨T1, T2, hne, rfl⟩ := Set.ncard_eq_two.mp hPc
  have hT1 : G.IsNClique 3 T1 := hP.1 T1 (by simp)
  have hT2 : G.IsNClique 3 T2 := hP.1 T2 (by simp)
  have h12 : (T1 ∩ T2).card ≤ 1 := by
    have := hP.2 T1 (by simp) T2 (by simp) hne
    rwa [← Finset.coe_inter, Set.ncard_coe_finset] at this
  have h21 : (T2 ∩ T1).card ≤ 1 := by rwa [Finset.inter_comm]
  have cT1 := hT1.card_eq
  have cT2 := hT2.card_eq
  -- the two private families: triangles sharing no edge with `T2`, resp. with `T1`
  have hF1 : ∀ t, (G.IsNClique 3 t ∧ (t ∩ T2).card ≤ 1) → G.IsNClique 3 t := fun t h => h.1
  have hF2 : ∀ t, (G.IsNClique 3 t ∧ (t ∩ T1).card ≤ 1) → G.IsNClique 3 t := fun t h => h.1
  have pair1 : ∀ t t', (G.IsNClique 3 t ∧ (t ∩ T2).card ≤ 1) →
      (G.IsNClique 3 t' ∧ (t' ∩ T2).card ≤ 1) → 2 ≤ (t ∩ t').card := by
    intro t t' ht ht'
    by_contra hlt
    exact no_three G hν.le ht.1 ht'.1 hT2 (by omega) ht.2 ht'.2
  have pair2 : ∀ t t', (G.IsNClique 3 t ∧ (t ∩ T1).card ≤ 1) →
      (G.IsNClique 3 t' ∧ (t' ∩ T1).card ≤ 1) → 2 ≤ (t ∩ t').card := by
    intro t t' ht ht'
    by_contra hlt
    exact no_three G hν.le ht.1 ht'.1 hT1 (by omega) ht.2 ht'.2
  have m1 : G.IsNClique 3 T1 ∧ (T1 ∩ T2).card ≤ 1 := ⟨hT1, h12⟩
  have m2 : G.IsNClique 3 T2 ∧ (T2 ∩ T1).card ≤ 1 := ⟨hT2, h21⟩
  obtain ⟨p1, q1, r1, s1, e1, e1', c1⟩ := family_cover G _ hF1 pair1 m1
  obtain ⟨p2, q2, r2, s2, e2, e2', c2⟩ := family_cover G _ hF2 pair2 m2
  by_cases hcommon : ∃ v, v ∈ T1 ∧ v ∈ T2
  swap
  · -- vertex-disjoint packing: no triangle shares an edge with both
    refine cover4 G e1 e1' e2 e2' fun t ht => ?_
    by_cases g2 : (t ∩ T2).card ≤ 1
    · rcases c1 t ⟨ht, g2⟩ with h | h
      · exact or4a h
      · exact or4b h
    by_cases g1 : (t ∩ T1).card ≤ 1
    · rcases c2 t ⟨ht, g1⟩ with h | h
      · exact or4c h
      · exact or4d h
    exfalso
    have hd : Disjoint (t ∩ T1) (t ∩ T2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hcommon ⟨x, (Finset.mem_inter.1 hx1).2, (Finset.mem_inter.1 hx2).2⟩
    have hu : ((t ∩ T1) ∪ (t ∩ T2)).card ≤ t.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    rw [Finset.card_union_of_disjoint hd, ht.card_eq] at hu
    omega
  obtain ⟨v, hv1, hv2⟩ := hcommon
  obtain ⟨a, b, ha, hb, va, vb, ab⟩ := others cT1 hv1
  obtain ⟨c, d, hc, hd, vc, vd, cd⟩ := others cT2 hv2
  have ha2 : a ∉ T2 := fun h => by
    have := sh_of_mem hv1 ha hv2 h va
    omega
  have hb2 : b ∉ T2 := fun h => by
    have := sh_of_mem hv1 hb hv2 h vb
    omega
  have ac : a ≠ c := fun h => ha2 (h ▸ hc)
  have ad : a ≠ d := fun h => ha2 (h ▸ hd)
  have bc : b ≠ c := fun h => hb2 (h ▸ hc)
  have bd : b ≠ d := fun h => hb2 (h ▸ hd)
  have Eva := adj_of hT1 hv1 ha va
  have Evb := adj_of hT1 hv1 hb vb
  have Eab := adj_of hT1 ha hb ab
  have Evc := adj_of hT2 hv2 hc vc
  have Evd := adj_of hT2 hv2 hd vd
  have Ecd := adj_of hT2 hc hd cd
  -- a triangle sharing an edge with both `T1` and `T2` passes through `v`
  have bridge : ∀ t, G.IsNClique 3 t → ¬(t ∩ T2).card ≤ 1 → ¬(t ∩ T1).card ≤ 1 →
      v ∈ t ∧ (a ∈ t ∨ b ∈ t) ∧ (c ∈ t ∨ d ∈ t) := by
    intro t ht g2 g1
    have ct := ht.card_eq
    exact prop_bridge (inter3 cT1 hv1 ha hb va vb ab (t := t) (by omega))
      (inter3 cT2 hv2 hc hd vc vd cd (t := t) (by omega))
      (fun ⟨g1, g2, g3, g4⟩ => no4 ct g1 g2 g3 g4 va vb vc ab ac bc)
      (fun ⟨g1, g2, g3, g4⟩ => no4 ct g1 g2 g3 g4 va vb vd ab ad bd)
      (fun ⟨g1, g2, g3, g4⟩ => no4 ct g1 g2 g3 g4 ab ac ad bc bd cd)
      (fun ⟨g1, g2, g3, g4⟩ => no4 ct g1 g2 g3 g4 va vc vd ac ad cd)
      (fun ⟨g1, g2, g3, g4⟩ => no4 ct g1 g2 g3 g4 vb vc vd bc bd cd)
  rcases family_structure G _ hF1 pair1 m1 hv1 ha hb va vb ab with α1 | S1
  · -- every private triangle of `T1` passes through `v`: `va`, `vb` also meet the bridges
    refine cover4 G Eva Evb e2 e2' fun t ht => ?_
    by_cases g2 : (t ∩ T2).card ≤ 1
    · obtain ⟨g, h | h⟩ := α1 t ⟨ht, g2⟩
      · exact or4a ⟨g, h⟩
      · exact or4b ⟨g, h⟩
    by_cases g1 : (t ∩ T1).card ≤ 1
    · rcases c2 t ⟨ht, g1⟩ with h | h
      · exact or4c h
      · exact or4d h
    obtain ⟨g, h | h, -⟩ := bridge t ht g2 g1
    · exact or4a ⟨g, h⟩
    · exact or4b ⟨g, h⟩
  rcases family_structure G _ hF2 pair2 m2 hv2 hc hd vc vd cd with α2 | S2
  · refine cover4 G Evc Evd e1 e1' fun t ht => ?_
    by_cases g2 : (t ∩ T2).card ≤ 1
    · rcases c1 t ⟨ht, g2⟩ with h | h
      · exact or4c h
      · exact or4d h
    by_cases g1 : (t ∩ T1).card ≤ 1
    · obtain ⟨g, h | h⟩ := α2 t ⟨ht, g1⟩
      · exact or4a ⟨g, h⟩
      · exact or4b ⟨g, h⟩
    obtain ⟨g, -, h | h⟩ := bridge t ht g2 g1
    · exact or4a ⟨g, h⟩
    · exact or4b ⟨g, h⟩
  rcases S1 with β1 | ⟨x, hxv, hxa, hxb, Eax, Ebx, -, ⟨t0, ht0, ha0, hb0, hx0⟩,
    ⟨t1, ht1, hv1', hx1⟩, K1⟩
  · rcases S2 with β2 | ⟨y, -, -, -, -, Edy, -, -, -, K2⟩
    · -- both private families are books on `ab` and `cd`
      refine cover4 G Eab Ecd Eva Evb fun t ht => ?_
      by_cases g2 : (t ∩ T2).card ≤ 1
      · exact or4a (β1 t ⟨ht, g2⟩)
      by_cases g1 : (t ∩ T1).card ≤ 1
      · exact or4b (β2 t ⟨ht, g1⟩)
      obtain ⟨g, h | h, -⟩ := bridge t ht g2 g1
      · exact or4c ⟨g, h⟩
      · exact or4d ⟨g, h⟩
    · refine cover4 G Eab Evd Evc Edy fun t ht => ?_
      by_cases g2 : (t ∩ T2).card ≤ 1
      · exact or4a (β1 t ⟨ht, g2⟩)
      by_cases g1 : (t ∩ T1).card ≤ 1
      · rcases (K2 t ⟨ht, g1⟩).1 with h | h
        · exact or4c h
        · exact or4d h
      obtain ⟨g, -, h | h⟩ := bridge t ht g2 g1
      · exact or4c ⟨g, h⟩
      · exact or4b ⟨g, h⟩
  · rcases S2 with β2 | ⟨y, -, -, -, Ecy, Edy, -, -, -, K2⟩
    · refine cover4 G Ecd Evb Eva Ebx fun t ht => ?_
      by_cases g2 : (t ∩ T2).card ≤ 1
      · rcases (K1 t ⟨ht, g2⟩).1 with h | h
        · exact or4c h
        · exact or4d h
      by_cases g1 : (t ∩ T1).card ≤ 1
      · exact or4a (β2 t ⟨ht, g1⟩)
      obtain ⟨g, h | h, -⟩ := bridge t ht g2 g1
      · exact or4c ⟨g, h⟩
      · exact or4b ⟨g, h⟩
    · -- both private families sit in a `K4`: the bridges `v a c` and `v b d` cannot both exist
      have xc : x ≠ c := fun h => by
        have := sh_of_mem hv1' hx1 hv2 (h ▸ hc) hxv.symm
        have := ht1.2
        omega
      have xd : x ≠ d := fun h => by
        have := sh_of_mem hv1' hx1 hv2 (h ▸ hd) hxv.symm
        have := ht1.2
        omega
      have c0 := ht0.1.card_eq
      have hv0 : v ∉ t0 := fun h => no4 c0 h ha0 hb0 hx0 va vb hxv.symm ab hxa.symm hxb.symm
      have hc0 : c ∉ t0 := fun h => no4 c0 ha0 hb0 hx0 h ab hxa.symm ac hxb.symm bc xc
      have hd0 : d ∉ t0 := fun h => no4 c0 ha0 hb0 hx0 h ab hxa.symm ad hxb.symm bd xd
      have hbr : ¬(G.Adj a c ∧ G.Adj b d) := by
        rintro ⟨Eac, Ebd⟩
        have A : G.IsNClique 3 {v, a, c} := SimpleGraph.is3Clique_triple_iff.mpr ⟨Eva, Evc, Eac⟩
        have B : G.IsNClique 3 {v, b, d} := SimpleGraph.is3Clique_triple_iff.mpr ⟨Evb, Evd, Ebd⟩
        refine no_three G hν.le ht0.1 A B ?_ ?_ ?_
        · refine card_inter_le_one (p := a) fun u hu hu' => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl | rfl
          · exact absurd hu hv0
          · rfl
          · exact absurd hu hc0
        · refine card_inter_le_one (p := b) fun u hu hu' => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl | rfl
          · exact absurd hu hv0
          · rfl
          · exact absurd hu hd0
        · refine card_inter_le_one (p := v) fun u hu hu' => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hu'
          rcases hu with rfl | rfl | rfl
          · rfl
          · rcases hu' with h | h | h
            · exact h
            · exact absurd h ab
            · exact absurd h ad
          · rcases hu' with h | h | h
            · exact h
            · exact absurd h bc.symm
            · exact absurd h cd
      by_cases Ebd : G.Adj b d
      · have nac : ¬G.Adj a c := fun h => hbr ⟨h, Ebd⟩
        refine cover4 G Evb Eax Evd Ecy fun t ht => ?_
        by_cases g2 : (t ∩ T2).card ≤ 1
        · rcases (K1 t ⟨ht, g2⟩).2 with h | h
          · exact or4a h
          · exact or4b h
        by_cases g1 : (t ∩ T1).card ≤ 1
        · rcases (K2 t ⟨ht, g1⟩).2 with h | h
          · exact or4c h
          · exact or4d h
        obtain ⟨g, h | h, h' | h'⟩ := bridge t ht g2 g1
        · exact absurd (adj_of ht h h' ac) nac
        · exact or4c ⟨g, h'⟩
        · exact or4a ⟨g, h⟩
        · exact or4a ⟨g, h⟩
      · refine cover4 G Eva Ebx Evc Edy fun t ht => ?_
        by_cases g2 : (t ∩ T2).card ≤ 1
        · rcases (K1 t ⟨ht, g2⟩).1 with h | h
          · exact or4a h
          · exact or4b h
        by_cases g1 : (t ∩ T1).card ≤ 1
        · rcases (K2 t ⟨ht, g1⟩).1 with h | h
          · exact or4c h
          · exact or4d h
        obtain ⟨g, h | h, h' | h'⟩ := bridge t ht g2 g1
        · exact or4a ⟨g, h⟩
        · exact or4a ⟨g, h⟩
        · exact or4c ⟨g, h'⟩
        · exact absurd (adj_of ht h h' bd) Ebd

end main

end TuzaNu2

open TuzaNu2 in
theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1.H1 := by
  intro V _ G hν
  classical
  by_cases hfree : G.CliqueFree 3
  · rw [triangleCoverNumber_eq_zero G hfree]
    omega
  simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hfree
  obtain ⟨T0, hT0⟩ := hfree
  have hν1 : 1 ≤ trianglePackingNumber G := by
    have hP : IsTrianglePacking G {T0} := by
      refine ⟨fun t ht => ?_, fun t1 h1 t2 h2 hne => ?_⟩
      · rw [Set.mem_singleton_iff] at ht
        exact ht ▸ hT0
      · rw [Set.mem_singleton_iff] at h1 h2
        exact absurd (h1.trans h2.symm) hne
    have := packing_le G hP
    rwa [Set.ncard_singleton] at this
  rcases Nat.lt_or_ge (trianglePackingNumber G) 2 with h1 | h2
  · obtain ⟨C, hC, hc⟩ := cover_of_nu_one G (by omega) hT0
    have := cover_ge G hC
    omega
  · obtain ⟨C, hC, hc⟩ := cover_of_nu_two G (by omega)
    have := cover_ge G hC
    omega
