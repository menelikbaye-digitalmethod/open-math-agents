import OMAStatements.S_mo_103442
import Mathlib.Tactic

-- Problem: mo-103442
-- Credit: @apullin

namespace Mo103442

open Finset

variable {α β ι γ : Type*}

def Four (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- The alternating incidence pattern of a simple cycle of length eight. -/
def Free (R : α → β → Prop) : Prop :=
  ∀ ⦃a b c d : α⦄ ⦃w x y z : β⦄, Four a b c d → Four w x y z →
    R a w → R b w → R b x → R c x → R c y → R d y → R d z → R a z → False

def flip (R : α → β → Prop) : β → α → Prop := fun b a => R a b

lemma Free.flip {R : α → β → Prop} (h : Free R) : Free (flip R) := by
  intro a b c d w x y z hl hr e1 e2 e3 e4 e5 e6 e7 e8
  exact h hr (show Four b c d a by grind [Four]) e2 e3 e4 e5 e6 e7 e8 e1

instance flipDec (R : α → β → Prop) [DecidableRel R] : DecidableRel (flip R) :=
  fun _ _ => inferInstanceAs (Decidable (R _ _))

lemma four_card [DecidableEq α] (a b c d : α) (h : Four a b c d) : ({a, b, c, d} : Finset α).card = 4 := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  simp [card_insert_of_notMem, h₁, h₂, h₃, h₄, h₅, h₆]

lemma two_of_card {s : Finset α} (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  apply Finset.one_lt_card.mp
  omega

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def row (R : α → β → Prop) [DecidableRel R] (a : α) : Finset β := univ.filter (R a)

def col (R : α → β → Prop) [DecidableRel R] (b : β) : Finset α :=
  univ.filter fun a => R a b

variable {R : α → β → Prop} [DecidableRel R]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
@[simp] lemma mem_row {a : α} {b : β} : b ∈ row R a ↔ R a b := by simp [row]

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
@[simp] lemma mem_col {a : α} {b : β} : a ∈ col R b ↔ R a b := by simp [col]

section Packing

variable [DecidableEq ι] [DecidableEq γ]

/-- No three distinct witnesses connect four distinct indices in sequence. -/
def NoPath (I : Finset ι) (F : ι → Finset γ) : Prop :=
  ∀ ⦃a b c d : ι⦄ ⦃u v w : γ⦄,
    a ∈ I → b ∈ I → c ∈ I → d ∈ I → Four a b c d →
    u ≠ v → u ≠ w → v ≠ w →
    u ∈ F a → u ∈ F b → v ∈ F b → v ∈ F c → w ∈ F c → w ∈ F d → False

omit [DecidableEq β] in
lemma noPath_common (hf : Free R) {p : α} {I : Finset β} {F : β → Finset α}
    (hI : I ⊆ row R p) (hF : ∀ b ∈ I, F b ⊆ (col R b).erase p) : NoPath I F := by
  intro a b c d x y z ha hb hc hd habcd hxy hxz hyz hxa hxb hyb hyc hzc hzd
  have H {e : β} {s : α} (he : e ∈ I) (hs : s ∈ F e) : s ≠ p ∧ R s e := by
    simpa only [mem_erase, mem_col] using hF e he hs
  exact hf (show Four p x y z by grind [Four, H ha hxa, H hb hyb, H hc hzc]) habcd
    (mem_row.mp (hI ha)) (H ha hxa).2 (H hb hxb).2 (H hb hyb).2
    (H hc hyc).2 (H hc hzc).2 (H hd hzd).2 (mem_row.mp (hI hd))

/-- Endpoints of a two-step path and two outside indices give two pairs.
Any intersection across the pairs must use a witness of the path. -/
lemma cross_packing {I : Finset ι} {F : ι → Finset γ} (hI : 5 ≤ I.card) (hf : NoPath I F) :
    ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, ∃ d ∈ I, Four a b c d ∧
      ∃ T : Finset γ, ((F a ∪ F b) ∩ (F c ∪ F d)) ⊆ T ∧ T.card ≤ 2 ∧
        (T.card = 2 → ∃ e ∈ I, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧ T ⊆ F e) := by
  classical
  let mid : Prop := ∃ a ∈ I, ∃ e ∈ I, ∃ b ∈ I, a ≠ e ∧ a ≠ b ∧ e ≠ b ∧
      ∃ u ∈ F a ∩ F e, ∃ v ∈ F e ∩ F b, u ≠ v
  by_cases hm : mid
  · rcases hm with ⟨a, ha, e, he, b, hb, hae, hab, heb, u, hu, v, hv, huv⟩
    let J := ((I.erase a).erase e).erase b
    have hJ : 2 ≤ J.card := by
      dsimp [J]
      rw [card_erase_of_mem (by simp [hb, ne_comm, heb, hab]),
        card_erase_of_mem (by simp [he, ne_comm, hae]), card_erase_of_mem ha]
      omega
    obtain ⟨c, hc, d, hd, hcd⟩ := two_of_card hJ
    simp only [J, mem_erase] at hc hd
    simp only [mem_inter] at hu hv
    refine ⟨a, ha, b, hb, c, hc.2.2.2, d, hd.2.2.2, by grind [Four], {u, v}, ?_, ?_, ?_⟩
    · have H {i : ι} (hi : i ∈ I) (hia : i ≠ a) (hie : i ≠ e) (hib : i ≠ b)
          {z : γ} (hz : z ∈ F i) (hz' : z ∈ F a ∨ z ∈ F b) : z = u ∨ z = v := by
        by_contra! h
        rcases hz' with hz' | hz'
        · exact hf hi ha he hb (by grind [Four]) h.1 h.2 huv hz hz' hu.1 hu.2 hv.1 hv.2
        · exact hf ha he hb hi (by grind [Four]) huv h.1.symm h.2.symm hu.1 hu.2 hv.1 hv.2 hz' hz
      intro z hz
      simp only [mem_inter, mem_union, mem_insert, mem_singleton] at hz ⊢
      exact hz.2.elim (fun h => H hc.2.2.2 hc.2.2.1 hc.2.1 hc.1 h hz.1)
        (fun h => H hd.2.2.2 hd.2.2.1 hd.2.1 hd.1 h hz.1)
    · simp [card_pair huv]
    · intro _
      exact ⟨e, he, hae.symm, heb, hc.2.1.symm, hd.2.1.symm, by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu.2
        · exact hv.1⟩
  · have pack_of_pair {a b : ι} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
        ∃ c ∈ I, ∃ d ∈ I, Four a b c d := by
      have hj : 2 ≤ ((I.erase a).erase b).card := by
        rw [card_erase_of_mem (by simp [hb, hab.symm]), card_erase_of_mem ha]
        omega
      obtain ⟨c, hc, d, hd, hcd⟩ := two_of_card hj
      simp only [mem_erase] at hc hd
      exact ⟨c, hc.2.2, d, hd.2.2, by grind [Four]⟩
    by_cases hs : ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ ∃ u, u ∈ F a ∧ u ∈ F b
    · obtain ⟨a, ha, b, hb, hab, u, hua, hub⟩ := hs
      obtain ⟨c, hc, d, hd, habcd⟩ := pack_of_pair ha hb hab
      refine ⟨a, ha, b, hb, c, hc, d, hd, habcd, {u}, ?_, by simp, by simp⟩
      have H {i : ι} (hi : i ∈ I) (hia : i ≠ a) (hib : i ≠ b) {z : γ}
          (hz : z ∈ F i) (hz' : z ∈ F a ∨ z ∈ F b) : z = u := by
        by_contra hzu
        apply hm
        rcases hz' with hz' | hz'
        · exact ⟨i, hi, a, ha, b, hb, hia, hib, hab, z, mem_inter.mpr ⟨hz, hz'⟩,
            u, mem_inter.mpr ⟨hua, hub⟩, hzu⟩
        · exact ⟨a, ha, b, hb, i, hi, hab, hia.symm, hib.symm, u, mem_inter.mpr ⟨hua, hub⟩,
            z, mem_inter.mpr ⟨hz', hz⟩, (fun eq => hzu eq.symm)⟩
      intro z hz
      simp only [mem_inter, mem_union, mem_singleton] at hz ⊢
      exact hz.2.elim (fun h => H hc habcd.2.1.symm habcd.2.2.2.1.symm h hz.1)
        (fun h => H hd habcd.2.2.1.symm habcd.2.2.2.2.1.symm h hz.1)
    · obtain ⟨a, ha, b, hb, hab⟩ := two_of_card (by omega : 2 ≤ I.card)
      obtain ⟨c, hc, d, hd, habcd⟩ := pack_of_pair ha hb hab
      refine ⟨a, ha, b, hb, c, hc, d, hd, habcd, ∅, ?_, by simp, by simp⟩
      intro z hz
      simp only [mem_inter, mem_union] at hz
      exfalso
      rcases hz with ⟨h₁ | h₁, h₂ | h₂⟩
      · exact hs ⟨a, ha, c, hc, habcd.2.1, z, h₁, h₂⟩
      · exact hs ⟨a, ha, d, hd, habcd.2.2.1, z, h₁, h₂⟩
      · exact hs ⟨b, hb, c, hc, habcd.2.2.2.1, z, h₁, h₂⟩
      · exact hs ⟨b, hb, d, hd, habcd.2.2.2.2.1, z, h₁, h₂⟩

lemma packing_bound {I : Finset ι} {F : ι → Finset γ} {U : Finset γ} (t : ℕ)
    (hI : 5 ≤ I.card) (hf : NoPath I F) (hF : ∀ a ∈ I, F a ⊆ U)
    (hs : ∀ a ∈ I, (F a).card = 5)
    (hp : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (F a ∩ F b).card + 1 ≤ t) :
    20 ≤ U.card + 2 * t := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, habcd, T, hT, hcard, _⟩ := cross_packing hI hf
  have h₁ := card_union_add_card_inter (F a) (F b)
  have h₂ := card_union_add_card_inter (F c) (F d)
  have h₃ := card_union_add_card_inter (F a ∪ F b) (F c ∪ F d)
  have h₄ := card_le_card hT
  have h₅ := card_le_card (union_subset (union_subset (hF a ha) (hF b hb))
    (union_subset (hF c hc) (hF d hd)))
  have hab := hp a ha b hb habcd.1
  have hcd := hp c hc d hd habcd.2.2.2.2.2
  rw [hs a ha, hs b hb] at h₁
  rw [hs c hc, hs d hd] at h₂
  omega

/-- The equality case of the packing bound gives a forbidden path for five triples. -/
lemma five_triples {I : Finset ι} {F : ι → Finset γ} {U : Finset γ}
    (hI : 5 ≤ I.card) (hf : NoPath I F) (hF : ∀ a ∈ I, F a ⊆ U) (hU : U.card ≤ 6)
    (hs : ∀ a ∈ I, (F a).card = 3)
    (hp : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (F a ∩ F b).card ≤ 2)
    (hm : ∀ x : γ, (I.filter fun a => x ∈ F a).card ≤ 3) : False := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, habcd, T, hT, hcard, he'⟩ := cross_packing hI hf
  let X := F a ∪ F b
  let Y := F c ∪ F d
  have h₁ : X.card + (F a ∩ F b).card = 6 := by
    simpa [X, hs a ha, hs b hb] using card_union_add_card_inter (F a) (F b)
  have h₂ : Y.card + (F c ∩ F d).card = 6 := by
    simpa [Y, hs c hc, hs d hd] using card_union_add_card_inter (F c) (F d)
  have h₃ := card_union_add_card_inter X Y
  have h₄ : (X ∩ Y).card ≤ T.card := card_le_card hT
  have h₅ := card_le_card (union_subset (union_subset (hF a ha) (hF b hb))
    (union_subset (hF c hc) (hF d hd)))
  change (X ∪ Y).card ≤ U.card at h₅
  have hab := hp a ha b hb habcd.1
  have hcd := hp c hc d hd habcd.2.2.2.2.2
  have ht2 : T.card = 2 := by omega
  have heq : X ∩ Y = T := eq_of_subset_of_card_le hT (by omega)
  obtain ⟨e, he, hea, heb, hec, hed, hTe⟩ := he' ht2
  have H {j k l : ι} (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (hej : e ≠ j) (hek : e ≠ k) (hel : e ≠ l)
      {z : γ} (hzj : z ∈ F j) (hzk : z ∈ F k) (hzl : z ∈ F l) (hze : z ∈ F e) : False := by
    have hsub : ({j, k, l, e} : Finset ι) ⊆ I.filter fun i => z ∈ F i := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp_all
    have hbound := card_le_card hsub
    rw [four_card j k l e (by grind [Four])] at hbound
    have := hm z
    omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (F a ∩ F b).card by omega)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (F c ∩ F d).card by omega)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < T.card by omega)
  simp only [mem_inter] at hu hv
  have hBoth {w : γ} (hw : w ∈ T) :
      (w ∈ F a ∨ w ∈ F b) ∧ (w ∈ F c ∨ w ∈ F d) := by
    rw [← heq] at hw
    simpa [X, Y] using hw
  have huT : u ∉ T := by
    intro h
    rcases (hBoth h).2 with h' | h'
    · exact H ha hb hc habcd.1 habcd.2.1 habcd.2.2.2.1 hea heb hec hu.1 hu.2 h' (hTe h)
    · exact H ha hb hd habcd.1 habcd.2.2.1 habcd.2.2.2.2.1 hea heb hed hu.1 hu.2 h' (hTe h)
  have hvT : v ∉ T := by
    intro h
    rcases (hBoth h).1 with h' | h'
    · exact H ha hc hd habcd.2.1 habcd.2.2.1 habcd.2.2.2.2.2 hea hec hed h' hv.1 hv.2 (hTe h)
    · exact H hb hc hd habcd.2.2.2.1 habcd.2.2.2.2.1 habcd.2.2.2.2.2 heb hec hed h' hv.1 hv.2 (hTe h)
  have huv : u ≠ v := by
    rintro rfl
    apply huT
    rw [← heq]
    simp [X, Y, hu.1, hv.1]
  have huz : u ≠ z := by grind
  have hzv : z ≠ v := by grind
  rcases hBoth hz with ⟨hza | hzb, hzc | hzd⟩
  · exact hf hb ha hc hd (by grind [Four]) huz huv hzv hu.2 hu.1 hza hzc hv.1 hv.2
  · exact hf hb ha hd hc (by grind [Four]) huz huv hzv hu.2 hu.1 hza hzd hv.2 hv.1
  · exact hf ha hb hc hd (by grind [Four]) huz huv hzv hu.1 hu.2 hzb hzc hv.1 hv.2
  · exact hf ha hb hd hc (by grind [Four]) huz huv hzv hu.1 hu.2 hzb hzd hv.2 hv.1

end Packing

section High

structure Regular (R : α → β → Prop) [DecidableRel R] : Prop where
  left : ∀ a, (row R a).card = 6
  right : ∀ b, (col R b).card = 6

structure Bound (R : α → β → Prop) [DecidableRel R] (t : ℕ) : Prop where
  left : ∀ ⦃a b⦄, a ≠ b → (row R a ∩ row R b).card ≤ t
  right : ∀ ⦃a b⦄, a ≠ b → (col R a ∩ col R b).card ≤ t

omit [DecidableEq α] [DecidableEq β] in
lemma Regular.flip (h : Regular R) : Regular (flip R) := ⟨h.right, h.left⟩
lemma Bound.flip {t : ℕ} (h : Bound R t) : Bound (flip R) t := ⟨h.right, h.left⟩

omit [Fintype α] in
lemma inter_erase {s t : Finset α} {p : α} : s.erase p ∩ t.erase p = (s ∩ t).erase p := by
  ext z
  simp only [mem_inter, mem_erase]
  tauto

omit [Fintype β] in
lemma avoid_three {s : Finset β} (hs : 4 ≤ s.card) (x y z : β) :
    ∃ w ∈ s, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  by_contra! h
  have hsub : s ⊆ ({x, y, z} : Finset β) := by
    intro w hw
    have h1 := h w hw
    simpa only [mem_insert, mem_singleton] using (show w = x ∨ w = y ∨ w = z by tauto)
  have hle := card_le_card hsub
  have h123 := card_insert_le x ({y, z} : Finset β)
  have h23 : ({y, z} : Finset β).card ≤ 2 := card_le_two
  omega

omit [Fintype α] in
/-- Two rows with at least four common neighbors block any external four-step path
between distinct common neighbors. -/
lemma core_cut (h : Free R) {u v p q : α} {x y z : β} (huv : u ≠ v)
    (hs : 4 ≤ (row R u ∩ row R v).card) (hp : p ∉ ({u, v} : Finset α))
    (hq : q ∉ ({u, v} : Finset α)) (hpq : p ≠ q)
    (hx : x ∈ row R u ∩ row R v) (hz : z ∈ row R u ∩ row R v)
    (hxyz : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (e1 : R p x) (e2 : R p y) (e3 : R q y) (e4 : R q z) : False := by
  obtain ⟨w, hw, hwx, hwy, hwz⟩ := avoid_three hs x y z
  simp only [mem_inter, mem_row] at hx hz hw
  simp only [mem_insert, mem_singleton, not_or] at hp hq
  exact h (show Four u p q v by grind [Four]) (show Four x y z w by grind [Four])
    hx.1 e1 e2 e3 e4 hz.2 hw.2 hw.1

/- Branches from a largest common neighborhood force at least fifty rows. -/
set_option maxHeartbeats 1200000 in
lemma high_bound (hd : Regular R) (hc : Bound R t) (hf : Free R)
    (ht : 4 ≤ t) {u v : α} (huv : u ≠ v) (hS : (row R u ∩ row R v).card = t) :
    50 ≤ Fintype.card α := by
  classical
  let S := row R u ∩ row R v
  let K : Finset α := {u, v}
  let sup (p : α) := row R p ∩ S
  let Y (p : α) := row R p \ S
  let C (p : α) := (Y p).biUnion (col R)
  let B (p : α) := C p \ K
  let Bad := S.filter fun x => ¬ ∃ p, p ∉ K ∧ sup p = {x}
  let Good := S \ Bad
  let Q := univ.filter fun p => p ∉ K ∧ (sup p).card = 2
  have hSc : S.card = t := hS
  have hK : K.card = 2 := card_pair huv
  have hSu : S ⊆ row R u := inter_subset_left
  have hSv : S ⊆ row R v := inter_subset_right
  have ht6 : t ≤ 6 := by have := card_le_card hSu; rw [hSc, hd.left] at this; exact this
  have hKcol {x : β} (hx : x ∈ S) : K ⊆ col R x := by
    intro p hp
    simp only [K, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_col.mpr (mem_row.mp (hSu hx))
    · exact mem_col.mpr (mem_row.mp (hSv hx))
  have hOther {x : β} (hx : x ∈ S) : ((col R x) \ K).card = 4 := by
    rw [card_sdiff_of_subset (hKcol hx), hd.right, hK]
  have hBadSub : Bad ⊆ S := filter_subset _ _
  have hSize : Good.card + Bad.card = t := by
    dsimp [Good]
    rw [card_sdiff_of_subset hBadSub, hSc]
    have := card_le_card hBadSub
    omega
  have hbad {x : β} (hx : x ∈ Bad) {p : α} (hp : p ∈ col R x \ K) : p ∈ Q := by
    have hxS := hBadSub hx
    have hxnone := (mem_filter.mp hx).2
    have hpK := (mem_sdiff.mp hp).2
    have hMulti {q : α} (hq : q ∈ col R x \ K) : 2 ≤ (sup q).card := by
      have hmem : x ∈ sup q := mem_inter.mpr ⟨mem_row.mpr (mem_col.mp (mem_sdiff.mp hq).1), hxS⟩
      by_contra! hlt
      have he : ({x} : Finset β) = sup q := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr hmem) (by simpa using (show (sup q).card ≤ 1 by omega))
      exact hxnone ⟨q, (mem_sdiff.mp hq).2, he.symm⟩
    have hp2 := hMulti hp
    refine mem_filter.mpr ⟨mem_univ _, hpK, le_antisymm ?_ hp2⟩
    by_contra! hp3
    have hpqcard : 0 < (((col R x) \ K).erase p).card := by
      rw [card_erase_of_mem hp, hOther hxS]; decide
    obtain ⟨q, hq⟩ := card_pos.mp hpqcard
    obtain ⟨hqp, hq⟩ := mem_erase.mp hq
    have hxq : x ∈ sup q := mem_inter.mpr ⟨mem_row.mpr (mem_col.mp (mem_sdiff.mp hq).1), hxS⟩
    have hq2 := hMulti hq
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((sup q).erase x).card by rw [card_erase_of_mem hxq]; omega)
    obtain ⟨hzx, hz⟩ := mem_erase.mp hz
    have hxP : x ∈ sup p := mem_inter.mpr ⟨mem_row.mpr (mem_col.mp (mem_sdiff.mp hp).1), hxS⟩
    have hwCard : 0 < ((sup p \ {x, z})).card := by
      have h1 := card_sdiff_add_card_inter (sup p) ({x, z} : Finset β)
      have h2 := card_le_card (inter_subset_right : sup p ∩ {x, z} ⊆ {x, z})
      have h3 : ({x, z} : Finset β).card ≤ 2 := card_le_two
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hwCard
    obtain ⟨hw, hw'⟩ := mem_sdiff.mp hw
    simp only [mem_insert, mem_singleton, not_or] at hw'
    exact core_cut hf huv (by omega : 4 ≤ S.card) hpK (mem_sdiff.mp hq).2 hqp.symm
      (mem_inter.mp hw).2 (mem_inter.mp hz).2 ⟨hw'.1, hw'.2, hzx.symm⟩
      (mem_row.mp (mem_inter.mp hw).1) (mem_row.mp (mem_inter.mp hxP).1)
      (mem_row.mp (mem_inter.mp hxq).1) (mem_row.mp (mem_inter.mp hz).1)
  have hQcount : 2 * Bad.card ≤ Q.card := by
    have h : (Bad.sigma fun x => col R x \ K).card ≤ (Q.sigma sup).card := by
      apply card_le_card_of_injOn (fun z => ⟨z.2, z.1⟩)
      · intro z hz
        obtain ⟨hx, hp⟩ := mem_sigma.mp hz
        exact mem_sigma.mpr ⟨hbad hx hp, mem_inter.mpr
          ⟨mem_row.mpr (mem_col.mp (mem_sdiff.mp hp).1), hBadSub hx⟩⟩
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
        cases e
        rfl
    rw [card_sigma, card_sigma, sum_const_nat (fun x hx => hOther (hBadSub hx)),
      sum_const_nat (fun p hp => (mem_filter.mp hp).2.2)] at h
    omega
  have hpick : ∀ x : β, ∃ p, x ∈ Good → p ∉ K ∧ sup p = {x} := by
    intro x
    by_cases hx : x ∈ Good
    · obtain ⟨hxS, hxB⟩ := mem_sdiff.mp hx
      have h : ∃ p, p ∉ K ∧ sup p = {x} := by simpa [Bad, hxS] using hxB
      obtain ⟨p, hp⟩ := h
      exact ⟨p, fun _ => hp⟩
    · exact ⟨u, fun h => (hx h).elim⟩
  choose f hpick using hpick
  let P := Good.image f
  let L := P ∪ Q
  have hPcount : P.card = Good.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hEq := (hpick x hx).2.symm.trans (congrArg sup hxy |>.trans (hpick y hy).2)
    have hm : x ∈ ({y} : Finset β) := by rw [← hEq]; simp
    exact mem_singleton.mp hm
  have hP {p : α} (hp : p ∈ P) : p ∉ K ∧ ∃ x ∈ Good, f x = p ∧ sup p = {x} := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact ⟨(hpick x hx).1, x, hx, rfl, (hpick x hx).2⟩
  have hQ {p : α} (hp : p ∈ Q) : p ∉ K ∧ (sup p).card = 2 := (mem_filter.mp hp).2
  have hSing {p : α} (hp : p ∈ P) : (sup p).card = 1 := by
    obtain ⟨_, x, _, _, he⟩ := hP hp
    simp [he]
  have hsplit : Disjoint P Q := by
    apply disjoint_left.mpr
    intro p hp hq
    have h := hSing hp
    have h' := (hQ hq).2
    omega
  have hL {p : α} (hp : p ∈ L) : p ∉ K ∧ (sup p).Nonempty := by
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hpK, x, _, _, he⟩ := hP hp
      exact ⟨hpK, by simp [he]⟩
    · exact ⟨(hQ hp).1, card_pos.mp (by rw [(hQ hp).2]; decide)⟩
  have hpq {p q : α} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) :
      ∃ x ∈ sup p, ∃ z ∈ sup q, x ≠ z := by
    have H (s : Finset β) (hs : s.card = 2) (x : β) : ∃ z ∈ s, z ≠ x := by
      obtain ⟨a, ha, b, hb, hab⟩ := two_of_card (by omega : 2 ≤ s.card)
      by_cases h : a = x
      · exact ⟨b, hb, by grind⟩
      · exact ⟨a, ha, h⟩
    by_cases hqp : p ∈ Q
    · obtain ⟨z, hz⟩ := (hL hq).2
      obtain ⟨x, hx, h⟩ := H _ (hQ hqp).2 z
      exact ⟨x, hx, z, hz, h⟩
    by_cases hqq : q ∈ Q
    · obtain ⟨x, hx⟩ := (hL hp).2
      obtain ⟨z, hz, h⟩ := H _ (hQ hqq).2 x
      exact ⟨x, hx, z, hz, h.symm⟩
    obtain ⟨_, x, _, hx, he⟩ := hP ((mem_union.mp hp).resolve_right hqp)
    obtain ⟨_, z, _, hz, he'⟩ := hP ((mem_union.mp hq).resolve_right hqq)
    exact ⟨x, by simp [he], z, by simp [he'], by grind⟩
  have hYdis : (↑L : Set α).PairwiseDisjoint Y := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x, hx, z, hz, hxz⟩ := hpq hp hq hne
    obtain ⟨hpx, hxS⟩ := mem_inter.mp hx
    obtain ⟨hqz, hzS⟩ := mem_inter.mp hz
    obtain ⟨hpy, hyS⟩ := mem_sdiff.mp hy
    obtain ⟨hqy, _⟩ := mem_sdiff.mp hy'
    exact core_cut hf huv (by omega : 4 ≤ S.card) (hL hp).1 (hL hq).1 hne hxS hzS
      ⟨by grind, hxz, by grind⟩ (mem_row.mp hpx) (mem_row.mp hpy) (mem_row.mp hqy) (mem_row.mp hqz)
  have hBdis : (↑L : Set α).PairwiseDisjoint B := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hw, hwK⟩ := mem_sdiff.mp hw
    obtain ⟨hw', _⟩ := mem_sdiff.mp hw'
    obtain ⟨y, hy, hwy⟩ := mem_biUnion.mp hw
    obtain ⟨y', hy', hwy'⟩ := mem_biUnion.mp hw'
    have hD := disjoint_left.mp (hYdis hp hq hne)
    have hyy' : y ≠ y' := by rintro rfl; exact hD hy hy'
    have hwp : w ≠ p := by
      rintro rfl
      exact hD (mem_sdiff.mpr ⟨mem_row.mpr (mem_col.mp hwy'), (mem_sdiff.mp hy').2⟩) hy'
    have hwq : w ≠ q := by
      rintro rfl
      exact hD hy (mem_sdiff.mpr ⟨mem_row.mpr (mem_col.mp hwy), (mem_sdiff.mp hy).2⟩)
    obtain ⟨x, hx, z, hz, hxz⟩ := hpq hp hq hne
    obtain ⟨hpx, hxS⟩ := mem_inter.mp hx
    obtain ⟨hqz, hzS⟩ := mem_inter.mp hz
    have hpK := (hL hp).1
    have hqK := (hL hq).1
    simp only [K, mem_insert, mem_singleton, not_or] at hpK hqK hwK
    obtain ⟨hpy, hyS⟩ := mem_sdiff.mp hy
    obtain ⟨hqy, hyS'⟩ := mem_sdiff.mp hy'
    exact hf (show Four u p w q by grind [Four]) (show Four x y y' z by grind [Four])
      (mem_row.mp (hSu hxS)) (mem_row.mp hpx) (mem_row.mp hpy) (mem_col.mp hwy)
      (mem_col.mp hwy') (mem_row.mp hqy) (mem_row.mp hqz) (mem_row.mp (hSu hzS))
  have hYcount (p : α) : (Y p).card + (sup p).card = 6 := by
    rw [← hd.left p]
    exact card_sdiff_add_card_inter (row R p) S
  have hPbound {p : α} (hp : p ∈ P) : 21 ≤ (C p).card + 2 * t := by
    have hYc := hYcount p
    rw [hSing hp] at hYc
    let F (y : β) := (col R y).erase p
    have hsub : Y p ⊆ row R p := sdiff_subset
    have hpath : NoPath (Y p) F := noPath_common hf hsub (fun _ _ => Subset.rfl)
    have hmem {y : β} (hy : y ∈ Y p) : p ∈ col R y := mem_col.mpr (mem_row.mp (hsub hy))
    have hpack := packing_bound t (by omega : 5 ≤ (Y p).card) hpath
      (U := (C p).erase p) (fun y hy => by
        intro q hq
        exact mem_erase.mpr ⟨(mem_erase.mp hq).1, mem_biUnion.mpr ⟨y, hy, (mem_erase.mp hq).2⟩⟩)
      (fun y hy => by simp [F, card_erase_of_mem (hmem hy), hd.right])
      (fun y hy z hz hne => by
        have hpI : p ∈ col R y ∩ col R z := mem_inter.mpr ⟨hmem hy, hmem hz⟩
        simpa only [F, inter_erase, card_erase_add_one hpI] using hc.right hne)
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (Y p).card by omega)
    have hpc : p ∈ C p := mem_biUnion.mpr ⟨y, hy, hmem hy⟩
    have := card_erase_add_one hpc
    omega
  have hQbound {p : α} (hp : p ∈ Q) : 12 ≤ (C p).card + t := by
    have hYc := hYcount p
    rw [(hQ hp).2] at hYc
    obtain ⟨y, hy, z, hz, hne⟩ := two_of_card (by omega : 2 ≤ (Y p).card)
    have hn := card_union_add_card_inter (col R y) (col R z)
    rw [hd.right, hd.right] at hn
    have hi := hc.right hne
    have hu : col R y ∪ col R z ⊆ C p := by
      intro w hw
      rcases mem_union.mp hw with hw | hw
      · exact mem_biUnion.mpr ⟨y, hy, hw⟩
      · exact mem_biUnion.mpr ⟨z, hz, hw⟩
    have := card_le_card hu
    omega
  let occ (a : α) := L.filter fun p => a ∈ C p
  have hOcc (a : α) : (occ a).card ≤ (row R a \ S).card := by
    have hex : ∀ p : α, p ∈ occ a → ∃ y ∈ Y p, y ∈ row R a \ S := by
      intro p hp
      obtain ⟨y, hy, hay⟩ := mem_biUnion.mp (mem_filter.mp hp).2
      exact ⟨y, hy, mem_sdiff.mpr ⟨mem_row.mpr (mem_col.mp hay), (mem_sdiff.mp hy).2⟩⟩
    classical
    choose g hg hg' using (show ∀ p : α, ∃ y, p ∈ occ a → y ∈ Y p ∧ y ∈ row R a \ S by
      intro p
      by_cases hp : p ∈ occ a
      · obtain ⟨y, h1, h2⟩ := hex p hp
        exact ⟨y, fun _ => ⟨h1, h2⟩⟩
      · obtain ⟨y, _⟩ := card_pos.mp (show 0 < S.card by omega)
        exact ⟨y, fun h => (hp h).elim⟩)
    apply card_le_card_of_injOn g (fun p hp => hg' p hp)
    intro p hp q hq he
    by_contra hn
    have h1 := hg p hp
    have h2 := hg q hq
    rw [← he] at h2
    exact disjoint_left.mp (hYdis (mem_filter.mp hp).1 (mem_filter.mp hq).1 hn) h1 h2
  have hOccu := hOcc u
  have hOccv := hOcc v
  rw [card_sdiff_of_subset hSu, hd.left, hSc] at hOccu
  rw [card_sdiff_of_subset hSv, hd.left, hSc] at hOccv
  have hpen : ∑ p ∈ L, (C p ∩ K).card ≤ 2 * (6 - t) := by
    have he (p : α) : (C p ∩ K).card =
        (if u ∈ C p then 1 else 0) + (if v ∈ C p then 1 else 0) := by
      have hr : C p ∩ K = K.filter fun x => x ∈ C p := by ext; simp [and_comm]
      rw [hr]
      by_cases h1 : u ∈ C p <;> by_cases h2 : v ∈ C p <;>
        simp [K, filter_insert, filter_singleton, h1, h2, huv]
    simp_rw [he, sum_add_distrib]
    have hs (a : α) : (∑ p ∈ L, if a ∈ C p then 1 else 0) = (occ a).card := by
      rw [← sum_filter]
      simp [occ]
    rw [hs u, hs v]
    omega
  have hAll : (∑ p ∈ L, (C p).card) + 2 ≤ Fintype.card α + 2 * (6 - t) := by
    have hdis : Disjoint (L.biUnion B) K := by
      apply disjoint_left.mpr
      intro w hw hw'
      obtain ⟨p, _, hp⟩ := mem_biUnion.mp hw
      exact (mem_sdiff.mp hp).2 hw'
    have hcard := card_le_univ ((L.biUnion B) ∪ K)
    rw [card_union_of_disjoint hdis, card_biUnion hBdis, hK] at hcard
    have hsum : (∑ p ∈ L, (C p).card) =
        (∑ p ∈ L, (B p).card) + ∑ p ∈ L, (C p ∩ K).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun p _ => (card_sdiff_add_card_inter (C p) K).symm)
    omega
  have hgoodSum : P.card * (21 - 2 * t) ≤ ∑ p ∈ P, (C p).card := by
    calc
      _ = ∑ p ∈ P, (21 - 2 * t) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ _ := sum_le_sum fun p hp => by have := hPbound hp; omega
  have hpairSum : Q.card * (12 - t) ≤ ∑ p ∈ Q, (C p).card := by
    calc
      _ = ∑ p ∈ Q, (12 - t) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ _ := sum_le_sum fun p hp => by have := hQbound hp; omega
  change (∑ p ∈ P ∪ Q, (C p).card) + 2 ≤ _ at hAll
  rw [sum_union hsplit] at hAll
  rw [hPcount] at hgoodSum
  interval_cases t <;> omega

end High

section Paths

abbrev Triple (α β : Type*) := α × β × β

def IsPath (R : α → β → Prop) (a b : α) (p : Triple α β) : Prop :=
  p.1 ≠ a ∧ p.1 ≠ b ∧ p.2.1 ≠ p.2.2 ∧
    R a p.2.1 ∧ R p.1 p.2.1 ∧ R p.1 p.2.2 ∧ R b p.2.2

instance pathDec (a b : α) (p : Triple α β) : Decidable (IsPath R a b p) := by
  unfold IsPath
  infer_instance

def paths (R : α → β → Prop) [DecidableRel R] (a b : α) : Finset (Triple α β) :=
  univ.filter (IsPath R a b)

@[simp] lemma mem_paths {a b : α} {p : Triple α β} : p ∈ paths R a b ↔ IsPath R a b p := by
  simp [paths]

def rev (p : Triple α β) : Triple α β := (p.1, p.2.2, p.2.1)

lemma reverse_path {a b : α} {p : Triple α β} (hp : p ∈ paths R a b) : rev p ∈ paths R b a := by
  simp only [mem_paths, IsPath, rev] at hp ⊢
  grind

lemma reverse_le (a b : α) : (paths R a b).card ≤ (paths R b a).card := by
  apply card_le_card_of_injOn rev (fun _ h => reverse_path h)
  intro p _ q _ h
  have e := congrArg rev h
  simpa [rev] using e

lemma erase_indicator {γ : Type*} [DecidableEq γ] (s : Finset γ) (p : γ) :
    (s.erase p).card + (if p ∈ s then 1 else 0) = s.card := by
  by_cases hp : p ∈ s
  · simpa [hp] using card_erase_add_one hp
  · simp [hp]

lemma fib_sum {γ δ : Type*} [DecidableEq δ] (s : Finset γ) (I : Finset δ) (f : γ → δ)
    (h : ∀ p ∈ s, f p ∈ I) : s.card = ∑ j ∈ I, (s.filter fun p => f p = j).card := by
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext p
  simp only [mem_filter]
  exact ⟨fun hp => ⟨hp, h p hp⟩, And.left⟩

lemma cover2 {γ : Type*} [DecidableEq γ] {S A B : Finset γ} (h : S ⊆ A ∪ B) :
    S.card ≤ A.card + B.card := (card_le_card h).trans (card_union_le A B)

lemma mid_bound (hc : Bound R 3) {a b m : α} (hm₁ : m ≠ a) (hm₂ : m ≠ b) :
    ((paths R a b).filter fun p => p.1 = m).card ≤ 9 := by
  let A := row R m ∩ row R a
  let B := row R m ∩ row R b
  have h : ((paths R a b).filter fun p => p.1 = m).card ≤ (A ×ˢ B).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      have h := mem_paths.mp (mem_filter.mp hp).1
      have e := (mem_filter.mp hp).2
      simp only [A, B, mem_coe, mem_product, mem_inter, mem_row]
      grind [IsPath]
    · intro p hp q hq e
      have e₁ := (mem_filter.mp hp).2
      have e₂ := (mem_filter.mp hq).2
      exact Prod.ext (e₁.trans e₂.symm) e
  rw [card_product] at h
  exact h.trans (Nat.mul_le_mul (hc.left hm₁) (hc.left hm₂))

lemma star_exclusive (hd : Regular R) (hc : Bound R 3) (hf : Free R)
    {a b : α} {x : β} (hax : R a x) (hbx : ¬ R b x)
    (hstar : ∀ p ∈ paths R a b, p.2.1 = x) : (paths R a b).card ≤ 14 := by
  classical
  let I := (col R x).erase a
  let F (z : α) := row R z ∩ row R b
  have hI : I.card = 5 := by simp [I, card_erase_of_mem (mem_col.mpr hax), hd.right]
  have hSub {z : α} (hz : z ∈ I) : z ≠ a ∧ R z x := by simpa [I] using hz
  have hneq {z : α} (hz : z ∈ I) : z ≠ b := by intro e; exact hbx (e ▸ (hSub hz).2)
  have hF {z : α} (hz : z ∈ I) : (F z).card ≤ 3 := hc.left (hneq hz)
  have hlt : ∃ z ∈ I, (F z).card ≤ 2 := by
    by_contra! hall
    apply five_triples (I := I) (F := F) (U := row R b) (by omega)
    · exact noPath_common (R := flip R) hf.flip
        (fun z hz => mem_row.mpr (hSub hz).2) (fun z _ y hy => by
          obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
          exact mem_erase.mpr ⟨by intro e; exact hbx (e ▸ mem_row.mp hy₂),
            mem_col.mpr ((mem_row (R := R)).mp hy₁)⟩)
    · exact fun _ _ => inter_subset_right
    · rw [hd.left]
    · exact fun z hz => by have := hF hz; have := hall z hz; omega
    · intro z hz w hw hzw
      have hx : x ∈ row R z ∩ row R w := mem_inter.mpr
        ⟨mem_row.mpr (hSub hz).2, mem_row.mpr (hSub hw).2⟩
      have hsub : F z ∩ F w ⊆ (row R z ∩ row R w).erase x := by
        intro y hy
        have h := mem_inter.mp hy
        rcases mem_inter.mp h.1 with ⟨h₁,h₂⟩
        rcases mem_inter.mp h.2 with ⟨h₃,h₄⟩
        exact mem_erase.mpr ⟨by intro e; exact hbx (e ▸ mem_row.mp h₂), mem_inter.mpr ⟨h₁,h₃⟩⟩
      have hle := card_le_card hsub
      have hc' := hc.left hzw
      rw [card_erase_of_mem hx] at hle
      omega
    · intro y
      by_cases hy : y = x
      · subst y
        have hempty : (I.filter fun z => x ∈ F z) = ∅ := by
          ext z
          simp [F, hbx]
        simp [hempty]
      · apply (card_le_card ?_).trans (hc.right (Ne.symm hy))
        intro z hz
        obtain ⟨hz, hy⟩ := mem_filter.mp hz
        exact mem_inter.mpr ⟨mem_col.mpr (hSub hz).2, mem_col.mpr (mem_row.mp (mem_inter.mp hy).1)⟩
  have hmid {p : Triple α β} (hp : p ∈ paths R a b) : p.1 ∈ I := by
    have h := mem_paths.mp hp
    have e := hstar p hp
    simp only [I, mem_erase, mem_col]
    grind [IsPath]
  rw [fib_sum (paths R a b) I Prod.fst (fun _ => hmid)]
  have hl : ∀ z ∈ I, ((paths R a b).filter fun p => p.1 = z).card ≤ (F z).card := by
    intro z _
    apply card_le_card_of_injOn (fun p => p.2.2)
    · intro p hp
      obtain ⟨hp, e⟩ := mem_filter.mp hp
      have h := mem_paths.mp hp
      change p.2.2 ∈ F z
      simp only [F, mem_inter, mem_row]
      grind [IsPath]
    · intro p hp q hq e
      obtain ⟨hp, hpm⟩ := mem_filter.mp hp
      obtain ⟨hq, hqm⟩ := mem_filter.mp hq
      exact Prod.ext (hpm.trans hqm.symm) (Prod.ext ((hstar p hp).trans (hstar q hq).symm) e)
  refine (sum_le_sum hl).trans ?_
  obtain ⟨z, hz, hz'⟩ := hlt
  have he := sum_erase_add I (fun z => (F z).card) hz
  have hv : ∑ w ∈ I.erase z, (F w).card ≤ ∑ _w ∈ I.erase z, 3 :=
    sum_le_sum fun w hw => hF (mem_erase.mp hw).2
  simp [card_erase_of_mem hz, hI] at hv
  omega

lemma star_shared (hd : Regular R) (hc : Bound R 3) {a b : α} (hab : a ≠ b) {x : β}
    (hax : R a x) (hbx : R b x)
    (hstar : ∀ p ∈ paths R a b, p.2.1 = x ∨ p.2.2 = x) : (paths R a b).card ≤ 8 := by
  let I := ((col R x).erase a).erase b
  have hI {p : Triple α β} (hp : p ∈ paths R a b) : p.1 ∈ I := by
    have h := mem_paths.mp hp
    have e := hstar p hp
    simp only [I, mem_erase, mem_col]
    grind [IsPath]
  have hFib : ∀ m ∈ I, ((paths R a b).filter fun p => p.1 = m).card ≤ 2 := by
    intro m hm
    have hm' : m ≠ b ∧ m ≠ a ∧ R m x := by simpa [I] using hm
    let E := (row R m ∩ row R a).erase x
    let F := (row R m ∩ row R b).erase x
    have hxE : x ∈ row R m ∩ row R a := by simp [hm'.2.2, hax]
    have hxF : x ∈ row R m ∩ row R b := by simp [hm'.2.2, hbx]
    have he : E.card ≤ 2 := by
      dsimp [E]
      rw [card_erase_of_mem hxE]
      have := hc.left hm'.2.1
      omega
    have hf : F.card ≤ 2 := by
      dsimp [F]
      rw [card_erase_of_mem hxF]
      have := hc.left hm'.1
      omega
    have H : ∀ y ∈ E, ∀ z ∈ F, y = z := by
      intro y hy z hz
      have hy' : y ≠ x ∧ R m y ∧ R a y := by simpa [E] using hy
      have hz' : z ≠ x ∧ R m z ∧ R b z := by simpa [F] using hz
      by_contra hne
      have hp : (m, y, z) ∈ paths R a b := mem_paths.mpr
        ⟨hm'.2.1, hm'.1, hne, hy'.2.2, hy'.2.1, hz'.2.1, hz'.2.2⟩
      exact (hstar _ hp).elim hy'.1 hz'.1
    have hcard : E.card + F.card ≤ 2 := by
      by_cases hE : E.Nonempty
      · by_cases hF : F.Nonempty
        · obtain ⟨y, hy⟩ := hE
          obtain ⟨z, hz⟩ := hF
          have h1 := card_le_one.mpr (fun i hi j hj => (H i hi z hz).trans (H j hj z hz).symm)
          have h2 := card_le_one.mpr (fun i hi j hj => (H y hy i hi).symm.trans (H y hy j hj))
          omega
        · rw [not_nonempty_iff_eq_empty.mp hF, card_empty, add_zero]
          exact he
      · rw [not_nonempty_iff_eq_empty.mp hE, card_empty, zero_add]
        exact hf
    let fromE (y : β) : Triple α β := (m, y, x)
    let fromF (z : β) : Triple α β := (m, x, z)
    refine (cover2 (A := E.image fromE) (B := F.image fromF) ?_).trans
      ((Nat.add_le_add card_image_le card_image_le).trans hcard)
    rintro ⟨k, y, z⟩ hp
    obtain ⟨hp, hm⟩ := mem_filter.mp hp
    change k = m at hm
    subst k
    obtain hy | hz := hstar _ hp
    · change y = x at hy
      subst y
      apply mem_union.mpr
      right
      exact mem_image.mpr ⟨z, by have h := mem_paths.mp hp; simp [F]; grind [IsPath], rfl⟩
    · change z = x at hz
      subst z
      apply mem_union.mpr
      left
      exact mem_image.mpr ⟨y, by have h := mem_paths.mp hp; simp [E]; grind [IsPath], rfl⟩
  rw [fib_sum (paths R a b) I Prod.fst (fun _ => hI)]
  refine (sum_le_sum hFib).trans ?_
  have hx₁ : a ∈ col R x := mem_col.mpr hax
  have hx₂ : b ∈ (col R x).erase a := by simp [hab.symm, hbx]
  simp [I, card_erase_of_mem hx₁, card_erase_of_mem hx₂, hd.right]

end Paths

section Endpoint

def Pair (p : Triple α β) (x y : β) : Prop :=
  (p.2.1 = x ∧ p.2.2 = y) ∨ (p.2.1 = y ∧ p.2.2 = x)

instance pairDec (p : Triple α β) (x y : β) : Decidable (Pair p x y) := by
  unfold Pair
  infer_instance

def Hits (p q : Triple α β) : Prop :=
  p.2.1 = q.2.1 ∨ p.2.1 = q.2.2 ∨ p.2.2 = q.2.1 ∨ p.2.2 = q.2.2

lemma paths_hit (hf : Free R) {a b : α} (hab : a ≠ b) {p q : Triple α β}
    (hp : p ∈ paths R a b) (hq : q ∈ paths R a b) (hm : p.1 ≠ q.1) : Hits p q := by
  have h := mem_paths.mp hp
  have h' := mem_paths.mp hq
  by_contra hn
  exact hf (show Four a p.1 b q.1 by grind [Four, IsPath])
    (show Four p.2.1 p.2.2 q.2.2 q.2.1 by grind [Four, Hits, IsPath])
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
    h'.2.2.2.2.2.2 h'.2.2.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.1

/-- Count the two orientations of a column pair and the available middle rows. -/
lemma pair_budget (hc : Bound R 3) {a b : α} (hab : a ≠ b) {x y : β} (hxy : x ≠ y)
    {S : Finset (Triple α β)} (hS : S ⊆ paths R a b)
    (K : Finset α) (hK : K ⊆ col R x ∩ col R y) (ha : a ∉ K) (hb : b ∉ K)
    (havoid : ∀ p ∈ S, p.1 ∉ K) :
    (S.filter fun p => Pair p x y).card ≤
        ((if R a x ∧ R b y then 1 else 0) + (if R a y ∧ R b x then 1 else 0)) *
        (3 - K.card - (if R a x ∧ R a y then 1 else 0) - (if R b x ∧ R b y then 1 else 0)) := by
  let D := (col R x ∩ col R y) \ K
  let M := (D.erase a).erase b
  let O := ({x, y} : Finset β).filter fun z =>
    (z = x ∧ R a x ∧ R b y) ∨ (z = y ∧ R a y ∧ R b x)
  have hM : M.card ≤
      3 - K.card - (if R a x ∧ R a y then 1 else 0) - (if R b x ∧ R b y then 1 else 0) := by
    have h1 := erase_indicator D a
    have h2 := erase_indicator (D.erase a) b
    have h3 := hc.right hxy
    have h4 : D.card + K.card = (col R x ∩ col R y).card := by
      rw [card_sdiff_of_subset hK]
      have := card_le_card hK
      omega
    have e1 : (a ∈ D) ↔ R a x ∧ R a y := by simp [D, ha]
    have e2 : (b ∈ D.erase a) ↔ R b x ∧ R b y := by simp [D, hb, hab.symm]
    simp only [e1] at h1
    simp only [e2] at h2
    change ((D.erase a).erase b).card ≤ _
    omega
  have hO : O.card = (if R a x ∧ R b y then 1 else 0) + (if R a y ∧ R b x then 1 else 0) := by
    by_cases h₁ : R a x ∧ R b y <;> by_cases h₂ : R a y ∧ R b x <;>
      simp [O, filter_insert, filter_singleton, hxy, hxy.symm, h₁, h₂]
  have hmain : (S.filter fun p => Pair p x y).card ≤ (M ×ˢ O).card := by
    apply card_le_card_of_injOn (fun p => (p.1, p.2.1))
    · intro p hp
      obtain ⟨hp, hxy'⟩ := mem_filter.mp hp
      have h := mem_paths.mp (hS hp)
      have hk := havoid p hp
      simp only [mem_coe, mem_product, M, D, O, mem_filter, mem_erase, mem_sdiff, mem_inter,
        mem_col, mem_insert, mem_singleton]
      grind [Pair, IsPath]
    · intro p hp q hq he
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      change (p.1, p.2.1) = (q.1, q.2.1) at he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1 (Prod.ext he.2 (by grind [Pair]))
  rw [card_product, hO] at hmain
  exact hmain.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hM)

lemma pair_general (hc : Bound R 3) {a b : α} (hab : a ≠ b) {x y : β} (hxy : x ≠ y) :
    ((paths R a b).filter fun p => Pair p x y).card ≤ 3 := by
  have h := pair_budget hc hab hxy (S := paths R a b) Subset.rfl ∅ (empty_subset _) (by simp) (by simp)
    (by simp)
  by_cases h₁ : R a x <;> by_cases h₂ : R a y <;> by_cases h₃ : R b x <;> by_cases h₄ : R b y <;>
    simpa [h₁, h₂, h₃, h₄] using h.trans (by simp [h₁, h₂, h₃, h₄])

lemma pair_family {S : Finset (Triple α β)} (hn : S.Nonempty)
    (hp : ∀ p ∈ S, p.2.1 ≠ p.2.2) (h : ∀ p ∈ S, ∀ q ∈ S, Hits p q) :
    (∃ x, ∀ p ∈ S, p.2.1 = x ∨ p.2.2 = x) ∨
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ p ∈ S, Pair p x y ∨ Pair p x z ∨ Pair p y z := by
  classical
  by_cases hs : ∃ x, ∀ p ∈ S, p.2.1 = x ∨ p.2.2 = x
  · exact Or.inl hs
  right
  push Not at hs
  obtain ⟨p, hpS⟩ := hn
  let x := p.2.1
  let y := p.2.2
  have hxy : x ≠ y := hp p hpS
  obtain ⟨q, hqS, hq₁, hq₂⟩ := hs x
  obtain ⟨r, hrS, hr₁, hr₂⟩ := hs y
  have ht := h q hqS p hpS
  change q.2.1 = x ∨ q.2.1 = y ∨ q.2.2 = x ∨ q.2.2 = y at ht
  have ht' : q.2.1 = y ∨ q.2.2 = y := by tauto
  obtain ⟨z, hzx, hzy, hq⟩ : ∃ z, z ≠ x ∧ z ≠ y ∧ Pair q y z := by
    have hne := hp q hqS
    rcases ht' with ht' | ht'
    · exact ⟨q.2.2, hq₂, by grind, Or.inl ⟨ht', rfl⟩⟩
    · exact ⟨q.2.1, hq₁, by grind, Or.inr ⟨rfl, ht'⟩⟩
  have hrr := h r hrS p hpS
  change r.2.1 = x ∨ r.2.1 = y ∨ r.2.2 = x ∨ r.2.2 = y at hrr
  have hr : Pair r x z := by
    have hh := h r hrS q hqS
    have hrne := hp r hrS
    grind [Pair, Hits]
  refine ⟨x, y, z, hxy, hzx.symm, hzy.symm, ?_⟩
  intro s hs
  have hs' := hp s hs
  have hsp := h s hs p hpS
  change s.2.1 = x ∨ s.2.1 = y ∨ s.2.2 = x ∨ s.2.2 = y at hsp
  have hsq := h s hs q hqS
  have hsr := h s hs r hrS
  grind [Pair, Hits]

lemma triangle_bound (hc : Bound R 3) {a b : α} (hab : a ≠ b) {x y z : β}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ p ∈ paths R a b, Pair p x y ∨ Pair p x z ∨ Pair p y z) :
    (paths R a b).card ≤ 9 := by
  let A := (paths R a b).filter fun p => Pair p x y
  let B := (paths R a b).filter fun p => Pair p x z
  let C := (paths R a b).filter fun p => Pair p y z
  have hsub : paths R a b ⊆ (A ∪ B) ∪ C := by
    intro p hp
    have H := h p hp
    simp [A, B, C, hp]
    tauto
  have h1 : A.card ≤ 3 := pair_general hc hab hxy
  have h2 : B.card ≤ 3 := pair_general hc hab hxz
  have h3 : C.card ≤ 3 := pair_general hc hab hyz
  have h4 := cover2 hsub
  have h5 := card_union_le A B
  omega

/- A middle row with two disjoint column pairs limits the contribution of all other rows. -/
set_option maxHeartbeats 500000 in
lemma two_disjoint (hc : Bound R 3) (hf : Free R) {a b : α} (hab : a ≠ b)
    {p q : Triple α β} (hp : p ∈ paths R a b) (hq : q ∈ paths R a b)
    (hm : p.1 = q.1) (hn : ¬ Hits p q) : (paths R a b).card ≤ 13 := by
  classical
  let m := p.1
  let x := p.2.1
  let y := p.2.2
  let z := q.2.1
  let w := q.2.2
  have e : q.1 = m := hm.symm
  have hP := mem_paths.mp hp
  have hQ := mem_paths.mp hq
  have hma : m ≠ a := hP.1
  have hmb : m ≠ b := hP.2.1
  have hax : R a x := hP.2.2.2.1
  have hby : R b y := hP.2.2.2.2.2.2
  have haz : R a z := hQ.2.2.2.1
  have hbw : R b w := hQ.2.2.2.2.2.2
  have hmx : R m x := hP.2.2.2.2.1
  have hmy : R m y := hP.2.2.2.2.2.1
  have hmz : R m z := e ▸ hQ.2.2.2.2.1
  have hmw : R m w := e ▸ hQ.2.2.2.2.2.1
  have hxz : x ≠ z := by intro h; exact hn (Or.inl h)
  have hxw : x ≠ w := by intro h; exact hn (Or.inr (Or.inl h))
  have hyz : y ≠ z := by intro h; exact hn (Or.inr (Or.inr (Or.inl h)))
  have hyw : y ≠ w := by intro h; exact hn (Or.inr (Or.inr (Or.inr h)))
  let S := (paths R a b).filter fun r => r.1 ≠ m
  let P := (paths R a b).filter fun r => r.1 = m
  let A := S.filter fun r => Pair r x z
  let B := S.filter fun r => Pair r x w
  let C := S.filter fun r => Pair r y z
  let D := S.filter fun r => Pair r y w
  have hcover : S ⊆ ((A ∪ B) ∪ C) ∪ D := by
    intro r hr
    obtain ⟨hrp, hne⟩ := mem_filter.mp hr
    have h1 := paths_hit hf hab hrp hp hne
    have h2 := paths_hit hf hab hrp hq (by rwa [e])
    have h1' : r.2.1 = x ∨ r.2.1 = y ∨ r.2.2 = x ∨ r.2.2 = y := h1
    have h2' : r.2.1 = z ∨ r.2.1 = w ∨ r.2.2 = z ∨ r.2.2 = w := h2
    simp only [A, B, C, D, mem_union, mem_filter, hr, true_and]
    grind [Pair]
  have budget (s t : β) (hst : s ≠ t) (hs : R m s) (ht : R m t) :=
    pair_budget hc hab hst (S := S) (filter_subset _ _) {m}
      (singleton_subset_iff.mpr (by simp [hs, ht])) (by simp [hma.symm]) (by simp [hmb.symm])
      (fun r hr => by simpa using (mem_filter.mp hr).2)
  have h1 := budget x z hxz hmx hmz
  have h2 := budget x w hxw hmx hmw
  have h3 := budget y z hyz hmy hmz
  have h4 := budget y w hyw hmy hmw
  change A.card ≤ _ at h1
  change B.card ≤ _ at h2
  change C.card ≤ _ at h3
  change D.card ≤ _ at h4
  have hs : A.card + B.card + C.card + D.card ≤ 4 := by
    by_cases h₁ : R b x <;> by_cases h₂ : R a y <;> by_cases h₃ : R b z <;> by_cases h₄ : R a w <;>
      simp only [h₁, h₂, h₃, h₄, hax, hby, haz, hbw, card_singleton,
        and_true, and_false, if_true, if_false] at h1 h2 h3 h4 <;> omega
  have h5 := cover2 hcover
  have h6 := card_union_le (A ∪ B) C
  have h7 := card_union_le A B
  have h8 := mid_bound hc hma hmb
  have h9 : paths R a b ⊆ S ∪ P := by
    intro r hr
    by_cases h : r.1 = m <;> simp [S, P, hr, h]
  have h10 := cover2 h9
  change P.card ≤ 9 at h8
  omega

lemma endpoint_bound (hd : Regular R) (hc : Bound R 3) (hf : Free R) {a b : α} (hab : a ≠ b) :
    (paths R a b).card ≤ 14 := by
  classical
  let S := paths R a b
  by_cases hpair : ∃ p ∈ S, ∃ q ∈ S, p.1 = q.1 ∧ ¬ Hits p q
  · obtain ⟨p, hp, q, hq, hm, hn⟩ := hpair
    exact (two_disjoint hc hf hab hp hq hm hn).trans (by decide)
  have hh : ∀ p ∈ S, ∀ q ∈ S, Hits p q := by
    intro p hp q hq
    by_cases h : p.1 = q.1
    · by_contra! hn
      exact hpair ⟨p, hp, q, hq, h, hn⟩
    · exact paths_hit hf hab hp hq h
  by_cases hs : S.Nonempty
  · rcases pair_family hs (fun p hp => (mem_paths.mp hp).2.2.1) hh with hs | hs
    · obtain ⟨x, hx⟩ := hs
      by_cases ha : R a x <;> by_cases hb : R b x
      · exact (star_shared hd hc hab ha hb hx).trans (by decide)
      · apply star_exclusive hd hc hf ha hb
        intro p hp
        exact (hx p hp).resolve_right (fun h => hb (h ▸ (mem_paths.mp hp).2.2.2.2.2.2))
      · refine (reverse_le (R := R) a b).trans (star_exclusive hd hc hf hb ha ?_)
        intro p hp
        have h := hx (rev p) (reverse_path hp)
        simp only [rev] at h
        exact h.resolve_left (fun e => ha (e ▸ (mem_paths.mp hp).2.2.2.2.2.2))
      · obtain ⟨p, hp⟩ := ‹S.Nonempty›
        rcases hx p hp with h | h
        · exact (ha (h ▸ (mem_paths.mp hp).2.2.2.1)).elim
        · exact (hb (h ▸ (mem_paths.mp hp).2.2.2.2.2.2)).elim
    · obtain ⟨x, y, z, hxy, hxz, hyz, h⟩ := hs
      exact (triangle_bound hc hab hxy hxz hyz h).trans (by decide)
  · simp [show paths R a b = ∅ from not_nonempty_iff_eq_empty.mp hs]

end Endpoint

section Counting

/-- There are at least 690 simple four-step paths from any root when codegrees are at most three. -/
lemma low_bound (hd : Regular R) (hc : Bound R 3) (hf : Free R) (a : α) :
    51 ≤ Fintype.card α := by
  let N (y : β) (z : α) := ((col R y).erase z).erase a
  let L (x : β) (z : α) := ((row R z).erase x).sigma fun y => N y z
  let W := (row R a).sigma fun x => ((col R x).erase a).sigma fun z => L x z
  have hloc {x : β} (hx : x ∈ row R a) {z : α} (hz : z ∈ (col R x).erase a) : 23 ≤ (L x z).card := by
    obtain ⟨hne, hzx⟩ := mem_erase.mp hz
    have hzR := mem_col.mp hzx
    let H := (row R z).erase x
    have H5 : H.card = 5 := by simp [H, card_erase_of_mem (mem_row.mpr hzR), hd.left]
    have hOne (y : β) (hy : y ∈ H) : (N y z).card + (if R a y then 1 else 0) = 5 := by
      have hzy : z ∈ col R y := mem_col.mpr (mem_row.mp (mem_erase.mp hy).2)
      have he : (a ∈ (col R y).erase z) ↔ R a y := by simp [hne.symm]
      simpa only [N, he, card_erase_of_mem hzy, hd.right] using erase_indicator ((col R y).erase z) a
    have hc' : (H.filter (R a)).card ≤ 2 := by
      have he : H.filter (R a) = (row R z ∩ row R a).erase x := by
        ext y
        simp only [H, mem_filter, mem_erase, mem_inter, mem_row]
        tauto
      have hmem : x ∈ row R z ∩ row R a := mem_inter.mpr ⟨mem_row.mpr hzR, hx⟩
      have hbound := hc.left hne
      rw [he, card_erase_of_mem hmem]
      omega
    have hsum : (∑ y ∈ H, (N y z).card) + (H.filter (R a)).card = 25 := by
      have hfilter : (∑ y ∈ H, if R a y then 1 else 0) = (H.filter (R a)).card := by
        rw [← sum_filter]
        simp
      rw [← hfilter, ← sum_add_distrib, sum_const_nat hOne, H5]
    change 23 ≤ (H.sigma _).card
    rw [card_sigma]
    omega
  have hW : 690 ≤ W.card := by
    dsimp [W]
    rw [card_sigma]
    have hinner (x : β) (hx : x ∈ row R a) :
        115 ≤ (((col R x).erase a).sigma fun z => L x z).card := by
      rw [card_sigma]
      have h : (∑ _z ∈ (col R x).erase a, 23) ≤ ∑ z ∈ (col R x).erase a, (L x z).card :=
        sum_le_sum fun _ hz => hloc hx hz
      simpa [card_erase_of_mem (mem_col.mpr (mem_row.mp hx)), hd.right] using h
    have H : (∑ _x ∈ row R a, 115) ≤ ∑ x ∈ row R a, (((col R x).erase a).sigma fun z => L x z).card :=
      sum_le_sum hinner
    simpa [hd.left] using H
  let I := (univ : Finset α).erase a
  have hMap : W.card ≤ (I.sigma fun b => paths R a b).card := by
    apply card_le_card_of_injOn (fun p => ⟨p.2.2.2, (p.2.1, p.1, p.2.2.1)⟩)
    · rintro ⟨x, z, y, b⟩ hp
      simp only [mem_coe, W, L, N, mem_sigma, mem_erase, mem_col, mem_row] at hp
      simp only [mem_coe, mem_sigma, I, mem_erase, mem_univ, and_true, mem_paths, IsPath]
      grind
    · rintro ⟨x, z, y, b⟩ _ ⟨x', z', y', b'⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
  rw [card_sigma I (fun b => paths R a b)] at hMap
  have hUpper : (∑ b ∈ I, (paths R a b).card) ≤ ∑ _b ∈ I, 14 :=
    sum_le_sum fun b hb => endpoint_bound hd hc hf (mem_erase.mp hb).1.symm
  have hI : I.card = Fintype.card α - 1 := by simp [I, card_erase_of_mem]
  rw [sum_const_nat (fun _ _ => rfl), hI] at hUpper
  omega

lemma side_bound (hd : Regular R) (hf : Free R) (a : α) :
    50 ≤ Fintype.card α ∨ 50 ≤ Fintype.card β := by
  classical
  have h6 : Bound R 6 := ⟨fun {u v} _ => (card_le_card (inter_subset_left : _ ⊆ row R u)).trans_eq (hd.left u),
    fun {x y} _ => (card_le_card (inter_subset_left : _ ⊆ col R x)).trans_eq (hd.right x)⟩
  have hex : ∃ t, Bound R t := ⟨6, h6⟩
  let t := Nat.find hex
  have h : Bound R t := Nat.find_spec hex
  by_cases hl : t ≤ 3
  · exact Or.inl (le_trans (by decide) (low_bound hd
      ⟨fun {_ _} hne => (h.left hne).trans hl, fun {_ _} hne => (h.right hne).trans hl⟩ hf a))
  have hn : ¬ Bound R (t - 1) := by
    intro h'
    have hmin : t ≤ t - 1 := Nat.find_min' hex h'
    omega
  by_cases hleft : ∀ u v : α, u ≠ v → (row R u ∩ row R v).card ≤ t - 1
  · have hright : ¬ ∀ x y : β, x ≠ y → (col R x ∩ col R y).card ≤ t - 1 := by
      intro hr
      exact hn ⟨fun {u v} => hleft u v, fun {x y} => hr x y⟩
    push Not at hright
    obtain ⟨x, y, hne, hxy⟩ := hright
    have hc := h.right hne
    exact Or.inr (high_bound hd.flip h.flip hf.flip (by omega) hne (by change (col R x ∩ col R y).card = t; omega))
  · push Not at hleft
    obtain ⟨u, v, hne, huv⟩ := hleft
    have hc := h.left hne
    exact Or.inl (high_bound hd h hf (by omega) hne (by omega))

end Counting

section Graph

open OMA.S_mo_103442

lemma relation_free {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hnoc : ¬ ∃ c : Fin 8 ↪ Fin n, ∀ i : Fin 8, G.Adj (c i) (c (i + 1))) :
    Free (fun (a : ↥A) (b : ↥B) => G.Adj a.1 b.1) := by
  intro a b c d w x y z ha hb e1 e2 e3 e4 e5 e6 e7 e8
  have hcross (p : ↥A) (q : ↥B) : p.1 ≠ q.1 := by
    intro e
    exact disjoint_left.mp hAB p.2 (e.symm ▸ q.2)
  have hcross' (q : ↥B) (p : ↥A) : q.1 ≠ p.1 := Ne.symm (hcross p q)
  have hA : Four a.1 b.1 c.1 d.1 := by
    rcases ha with ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h), fun h => h3 (Subtype.ext h),
      fun h => h4 (Subtype.ext h), fun h => h5 (Subtype.ext h), fun h => h6 (Subtype.ext h)⟩
  have hB : Four w.1 x.1 y.1 z.1 := by
    rcases hb with ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h), fun h => h3 (Subtype.ext h),
      fun h => h4 (Subtype.ext h), fun h => h5 (Subtype.ext h), fun h => h6 (Subtype.ext h)⟩
  rcases hA with ⟨h1,h2,h3,h4,h5,h6⟩
  rcases hB with ⟨j1,j2,j3,j4,j5,j6⟩
  let f : Fin 8 → Fin n := ![a.1,w.1,b.1,x.1,c.1,y.1,d.1,z.1]
  have hi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; exact (hcross _ _) (by simpa [f] using h)) |
      (exfalso; exact (hcross' _ _) (by simpa [f] using h)) |
      (exfalso; simp [f] at h; grind)
  apply hnoc
  refine ⟨⟨f, hi⟩, ?_⟩
  intro i
  fin_cases i <;> first
  | exact e1 | exact SimpleGraph.Adj.symm e2 | exact e3 | exact SimpleGraph.Adj.symm e4
  | exact e5 | exact SimpleGraph.Adj.symm e6 | exact e7 | exact SimpleGraph.Adj.symm e8

lemma no_graph_below (n : ℕ) (hn : n < 100) : ¬ AdmitsGraph n := by
  classical
  rintro ⟨hnpos, G, hb, hdegree, hcycle⟩
  obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hb
  let A : Finset (Fin n) := univ.filter fun v => v ∈ s
  let B : Finset (Fin n) := univ.filter fun v => v ∈ t
  have hA : (↑A : Set (Fin n)) = s := by ext; simp [A]
  have hB : (↑B : Set (Fin n)) = t := by ext; simp [B]
  have hp : G.IsBipartiteWith (↑A) (↑B) := by rw [hA, hB]; exact hst
  have hAB : Disjoint A B := Finset.disjoint_coe.mp hp.disjoint
  let R (a : ↥A) (b : ↥B) : Prop := G.Adj a.1 b.1
  let _ : DecidableRel R := fun a b => Classical.propDecidable (R a b)
  have hreg : Regular R := by
    constructor
    · intro a
      let e : ↥B ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
      have he : (row R a).map e = G.neighborFinset a.1 := by
        ext v
        simp only [mem_map, mem_row, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨b, hab, rfl⟩
          exact hab
        · intro h
          exact ⟨⟨v, hp.mem_of_mem_adj a.2 h⟩, h, rfl⟩
      rw [← card_map e, he, SimpleGraph.card_neighborFinset_eq_degree, hdegree]
    · intro b
      let e : ↥A ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
      have he : (col R b).map e = G.neighborFinset b.1 := by
        ext v
        simp only [mem_map, mem_col, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨a, hab, rfl⟩
          exact SimpleGraph.Adj.symm hab
        · intro h
          exact ⟨⟨v, hp.symm.mem_of_mem_adj b.2 h⟩, SimpleGraph.Adj.symm h, rfl⟩
      rw [← card_map e, he, SimpleGraph.card_neighborFinset_eq_degree, hdegree]
  have hfree : Free R := relation_free hAB hcycle
  let v : Fin n := ⟨0, hnpos⟩
  have hcard : 0 < (G.neighborFinset v).card := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdegree]; decide
  obtain ⟨w, hw⟩ := card_pos.mp hcard
  have hw : G.Adj v w := by simpa only [SimpleGraph.mem_neighborFinset] using hw
  have ha : Nonempty ↥A := by
    rcases hp.mem_of_adj hw with h | h
    · exact ⟨⟨v, h.1⟩⟩
    · exact ⟨⟨w, h.2⟩⟩
  obtain ⟨a⟩ := ha
  have hlarge := side_bound hreg hfree a
  rw [Fintype.card_coe, Fintype.card_coe] at hlarge
  have hEq := SimpleGraph.isBipartiteWith_sum_degrees_eq hp
  simp only [hdegree, sum_const, smul_eq_mul] at hEq
  have hSum := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint hAB, Fintype.card_fin] at hSum
  omega

end Graph

end Mo103442

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103442.main) := by
  rintro ⟨n, hn, hlt⟩
  exact Mo103442.no_graph_below n hlt hn.1
