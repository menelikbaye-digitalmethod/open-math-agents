import OMAReductions.R_Erdos64_erdos_64_R3
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Reduction of the 2-connected half of the Erdős–Gyárfás problem.
Every pair of vertices joined by a walk of length at most 2 yields a 4-cycle
or an 8-cycle when the minimum degree is at least 3. The complementary
2-connected case, in which some pair has no such walk, stays open. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    ¬ (∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

variable {V : Type} {G : SimpleGraph V}

lemma exists_cycle4 {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (w : G.Walk a a), w.IsCycle ∧ w.length = 4 := by
  refine ⟨.cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · simp only [Walk.tail_cons]
      simp [Walk.support_cons, List.mem_cons,
        hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
    · simp only [Walk.length_cons, Walk.length_nil]; decide
  · rfl

lemma exists_cycle8 {a b c d e f g h : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfg : G.Adj f g) (hgh : G.Adj g h) (hha : G.Adj h a)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g) (hbh : b ≠ h)
    (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hdf : d ≠ f) (hdg : d ≠ g) (hdh : d ≠ h)
    (heg : e ≠ g) (heh : e ≠ h)
    (hfh : f ≠ h) :
    ∃ (w : G.Walk a a), w.IsCycle ∧ w.length = 8 := by
  refine ⟨.cons hab (.cons hbc (.cons hcd (.cons hde
    (.cons hef (.cons hfg (.cons hgh (.cons hha .nil))))))), ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · simp only [Walk.tail_cons]
      simp [Walk.support_cons, List.mem_cons,
        hab.ne.symm, hbc.ne, hcd.ne, hde.ne, hef.ne, hfg.ne, hgh.ne, hha.ne,
        hac.symm, had.symm, hae.symm, haf.symm, hag.symm,
        hbd, hbe, hbf, hbg, hbh, hce, hcf, hcg, hch, hdf, hdg, hdh, heg, heh, hfh]
    · simp only [Walk.length_cons, Walk.length_nil]; decide
  · rfl

variable [Fintype V] [DecidableRel G.Adj]

lemma witness_of_length {v : V} {w : G.Walk v v} (k : ℕ)
    (hk : 2 ≤ k) (hc : w.IsCycle) (hlen : w.length = 2 ^ k) :
    ∃ (k : ℕ) (u : V) (c : G.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  ⟨k, v, w, hk, hc, hlen⟩

lemma exists_other (hdeg : 3 ≤ G.minDegree) {v a : V} (ha : G.Adj v a) :
    ∃ b, G.Adj v b ∧ b ≠ a := by
  classical
  have : 3 ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact hdeg.trans (G.minDegree_le_degree v)
  have : 1 < (G.neighborFinset v).card := by omega
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne this a
  exact ⟨b, (G.mem_neighborFinset v b).mp hb, hba⟩

lemma exists_third (hdeg : 3 ≤ G.minDegree) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ c, G.Adj v c ∧ c ≠ a ∧ c ≠ b := by
  classical
  have : 3 ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact hdeg.trans (G.minDegree_le_degree v)
  have ha' : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr ha
  have hb' : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr hb
  have hb'' : b ∈ (G.neighborFinset v).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb'⟩
  have hone : 0 < (((G.neighborFinset v).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb'', Finset.card_erase_of_mem ha']
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hone
  have hc1 := Finset.mem_of_mem_erase hc
  have hc2 := Finset.mem_of_mem_erase hc1
  exact ⟨c, (G.mem_neighborFinset v c).mp hc2,
    (Finset.mem_erase.mp hc1).1, (Finset.mem_erase.mp hc).1⟩

lemma exists_two (hdeg : 3 ≤ G.minDegree) {v a : V} (ha : G.Adj v a) :
    ∃ b c, G.Adj v b ∧ G.Adj v c ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  obtain ⟨b, hb, hba⟩ := exists_other hdeg ha
  obtain ⟨c, hc, hca, hcb⟩ := exists_third hdeg ha hb hba.symm
  exact ⟨b, c, hb, hc, hba, hca, hcb.symm⟩

lemma exists_common
    (hshort : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj v w := by
  obtain ⟨p, hp⟩ := hshort u v
  cases p with
  | nil => exact (huv rfl).elim
  | cons h p =>
    cases p with
    | nil => exact (hnadj h).elim
    | cons h2 p2 =>
      cases p2 with
      | nil => exact ⟨_, h, h2.symm⟩
      | cons h3 p3 =>
        exfalso
        simp only [Walk.length_cons] at hp
        omega

lemma forbid
    (hfree : ¬ ∃ a b w1 w2 : V, w1 ≠ w2 ∧ a ≠ b ∧
      G.Adj a w1 ∧ G.Adj a w2 ∧ G.Adj b w1 ∧ G.Adj b w2)
    {a b w1 w2 : V} (hw : w1 ≠ w2) (hab : a ≠ b)
    (h1 : G.Adj a w1) (h2 : G.Adj a w2) (h3 : G.Adj b w1) (h4 : G.Adj b w2) : False :=
  hfree ⟨a, b, w1, w2, hw, hab, h1, h2, h3, h4⟩

lemma from_edge (hdeg : 3 ≤ G.minDegree)
    (hshort : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    (hfree : ¬ ∃ a b w1 w2 : V, w1 ≠ w2 ∧ a ≠ b ∧
      G.Adj a w1 ∧ G.Adj a w2 ∧ G.Adj b w1 ∧ G.Adj b w2)
    {p q : V} (hpq : G.Adj p q) :
    ∃ (k : ℕ) (u : V) (c : G.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases htri : ∃ t, G.Adj p t ∧ G.Adj q t
  · obtain ⟨t, hpt, hqt⟩ := htri
    obtain ⟨a, hpa, haq, hat⟩ := exists_third hdeg hpq hpt hqt.ne
    obtain ⟨c, hqc, hcp, hct⟩ := exists_third hdeg hpq.symm hqt hpt.ne
    have hac : a ≠ c := by
      intro h
      exact forbid hfree hat hpq.ne hpa hpt (h ▸ hqc) hqt
    have hnaq : ¬ G.Adj a q := by
      intro h
      exact forbid hfree hat hpq.ne hpa hpt h.symm hqt
    have hncp : ¬ G.Adj c p := by
      intro h
      exact forbid hfree hct hpq.ne h.symm hpt hqc hqt
    have hnac : ¬ G.Adj a c := by
      intro h
      exact forbid hfree haq.symm hcp.symm hpq hpa hqc.symm h.symm
    have hnct : ¬ G.Adj c t := by
      intro h
      exact forbid hfree hqt.ne hcp hqc.symm h hpq hpt
    have hnat : ¬ G.Adj a t := by
      intro h
      exact forbid hfree hpt.ne haq hpa.symm h hpq.symm hqt
    obtain ⟨x, hax, hcx⟩ := exists_common hshort hac hnac
    have x_ne_a : x ≠ a := hax.ne.symm
    have x_ne_c : x ≠ c := hcx.ne.symm
    have x_ne_q : x ≠ q := fun h => hnaq (h ▸ hax)
    have x_ne_p : x ≠ p := fun h => hncp (h ▸ hcx)
    have x_ne_t : x ≠ t := fun h => hnat (h ▸ hax)
    have hnpx : ¬ G.Adj p x := by
      intro h
      exact forbid hfree x_ne_q.symm hcp.symm hpq h hqc.symm hcx
    have hnqx : ¬ G.Adj q x := by
      intro h
      exact forbid hfree x_ne_p.symm haq.symm hpq.symm h hpa.symm hax
    have hntx : ¬ G.Adj t x := by
      intro h
      exact forbid hfree x_ne_p.symm hat.symm hpt.symm h hpa.symm hax
    obtain ⟨y, hty, hxy⟩ := exists_common hshort x_ne_t.symm hntx
    have y_ne_t : y ≠ t := hty.ne.symm
    have y_ne_x : y ≠ x := hxy.ne.symm
    have y_ne_p : y ≠ p := fun h => hnpx (h ▸ hxy).symm
    have y_ne_q : y ≠ q := fun h => hnqx (h ▸ hxy).symm
    have y_ne_a : y ≠ a := fun h => hnat (h ▸ hty).symm
    have y_ne_c : y ≠ c := fun h => hnct (h ▸ hty).symm
    have hnay : ¬ G.Adj a y := by
      intro h
      exact forbid hfree y_ne_p.symm hat hpa.symm h hpt.symm hty
    have hncy : ¬ G.Adj c y := by
      intro h
      exact forbid hfree y_ne_q.symm hct hqc.symm h hqt.symm hty
    have hnpy : ¬ G.Adj p y := by
      intro h
      exact forbid hfree y_ne_a.symm x_ne_p.symm hpa h hax.symm hxy
    have hnqy : ¬ G.Adj q y := by
      intro h
      exact forbid hfree y_ne_c.symm x_ne_q.symm hqc h hcx.symm hxy
    obtain ⟨r, hyr, r_ne_t, r_ne_x⟩ := exists_third hdeg hty.symm hxy.symm x_ne_t.symm
    have hnrp : ¬ G.Adj r p := by
      intro h
      exact forbid hfree y_ne_p.symm r_ne_t h hyr.symm hpt.symm hty
    have hnrq : ¬ G.Adj r q := by
      intro h
      exact forbid hfree y_ne_q.symm r_ne_t h hyr.symm hqt.symm hty
    have hnra : ¬ G.Adj r a := by
      intro h
      exact forbid hfree y_ne_a.symm r_ne_x h hyr.symm hax.symm hxy
    have hnrc : ¬ G.Adj r c := by
      intro h
      exact forbid hfree y_ne_c.symm r_ne_x h hyr.symm hcx.symm hxy
    have r_ne_p : r ≠ p := fun h => hnpy (h ▸ hyr).symm
    have r_ne_q : r ≠ q := fun h => hnqy (h ▸ hyr).symm
    have r_ne_a : r ≠ a := fun h => hnay (h ▸ hyr).symm
    have r_ne_c : r ≠ c := fun h => hncy (h ▸ hyr).symm
    have r_ne_y : r ≠ y := hyr.ne.symm
    obtain ⟨wq, hrw, hqw⟩ := exists_common hshort r_ne_q hnrq
    obtain ⟨wa, hrw2, haw⟩ := exists_common hshort r_ne_a hnra
    by_cases hmem : wq = p ∨ wq = q ∨ wq = t ∨ wq = a ∨ wq = c ∨ wq = x ∨ wq = y
    · have hwqt : wq = t := by
        rcases hmem with h | h | h | h | h | h | h
        · exact (hnrp (h ▸ hrw)).elim
        · exact (hqw.ne h.symm).elim
        · exact h
        · exact (hnaq (h ▸ hqw).symm).elim
        · exact (hnrc (h ▸ hrw)).elim
        · exact (hnqx (h ▸ hqw)).elim
        · exact (hnqy (h ▸ hqw)).elim
      have hrt : G.Adj r t := hwqt ▸ hrw
      have wa_ne_p : wa ≠ p := fun h => hnrp (h ▸ hrw2)
      have wa_ne_q : wa ≠ q := fun h => hnrq (h ▸ hrw2)
      have wa_ne_t : wa ≠ t := fun h => hnat (h ▸ haw)
      have wa_ne_a : wa ≠ a := haw.ne.symm
      have wa_ne_c : wa ≠ c := fun h => hnac (h ▸ haw)
      have wa_ne_y : wa ≠ y := fun h => hnay (h ▸ haw)
      have wa_ne_x : wa ≠ x := by
        intro h
        exact forbid hfree r_ne_y.symm x_ne_t.symm hty hrt.symm hxy (h ▸ hrw2).symm
      obtain ⟨cyc, hcyc, hlen⟩ := exists_cycle8 haw.symm hpa.symm hpq hqc hcx hxy hyr hrw2
        wa_ne_p wa_ne_q wa_ne_c wa_ne_x wa_ne_y
        haq hac x_ne_a.symm y_ne_a.symm r_ne_a.symm
        hcp.symm x_ne_p.symm y_ne_p.symm r_ne_p.symm
        x_ne_q.symm y_ne_q.symm r_ne_q.symm
        y_ne_c.symm r_ne_c.symm
        r_ne_x.symm
      exact witness_of_length 3 (by decide) hcyc (by rw [hlen]; decide)
    · have wq_ne_p : wq ≠ p := fun h => hmem (Or.inl h)
      have wq_ne_q : wq ≠ q := fun h => hmem (Or.inr (Or.inl h))
      have wq_ne_t : wq ≠ t := fun h => hmem (Or.inr (Or.inr (Or.inl h)))
      have wq_ne_a : wq ≠ a := fun h => hmem (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have wq_ne_x : wq ≠ x := fun h => hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      have wq_ne_y : wq ≠ y := fun h => hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      obtain ⟨cyc, hcyc, hlen⟩ := exists_cycle8 hqw.symm hqt hpt.symm hpa hax hxy hyr hrw
        wq_ne_t wq_ne_p wq_ne_a wq_ne_x wq_ne_y
        hpq.ne.symm haq.symm x_ne_q.symm y_ne_q.symm r_ne_q.symm
        hat.symm x_ne_t.symm y_ne_t.symm r_ne_t.symm
        x_ne_p.symm y_ne_p.symm r_ne_p.symm
        y_ne_a.symm r_ne_a.symm
        r_ne_x.symm
      exact witness_of_length 3 (by decide) hcyc (by rw [hlen]; decide)
  · obtain ⟨a, b, hpa, hpb, haq, hbq, hab⟩ := exists_two hdeg hpq
    obtain ⟨c, d, hqc, hqd, hcp, hdp, hcd⟩ := exists_two hdeg hpq.symm
    have hac : a ≠ c := fun h => htri ⟨a, hpa, h ▸ hqc⟩
    have had : a ≠ d := fun h => htri ⟨a, hpa, h ▸ hqd⟩
    have hbc : b ≠ c := fun h => htri ⟨b, hpb, h ▸ hqc⟩
    have hbd : b ≠ d := fun h => htri ⟨b, hpb, h ▸ hqd⟩
    have hnac : ¬ G.Adj a c := by
      intro h
      exact forbid hfree haq.symm hcp.symm hpq hpa hqc.symm h.symm
    have hnbd : ¬ G.Adj b d := by
      intro h
      exact forbid hfree hbq.symm hdp.symm hpq hpb hqd.symm h.symm
    obtain ⟨x, hax, hcx⟩ := exists_common hshort hac hnac
    obtain ⟨y, hby, hdy⟩ := exists_common hshort hbd hnbd
    have x_ne_p : x ≠ p := fun h => htri ⟨c, (h ▸ hcx).symm, hqc⟩
    have x_ne_q : x ≠ q := fun h => htri ⟨a, hpa, (h ▸ hax).symm⟩
    have x_ne_a : x ≠ a := hax.ne.symm
    have x_ne_c : x ≠ c := hcx.ne.symm
    have x_ne_b : x ≠ b := by
      intro h
      exact forbid hfree hbq.symm hcp.symm hpq hpb hqc.symm (h ▸ hcx)
    have x_ne_d : x ≠ d := by
      intro h
      exact forbid hfree hdp haq.symm hqd hpq.symm (h ▸ hax) hpa.symm
    have y_ne_p : y ≠ p := fun h => htri ⟨d, (h ▸ hdy).symm, hqd⟩
    have y_ne_q : y ≠ q := fun h => htri ⟨b, hpb, (h ▸ hby).symm⟩
    have y_ne_b : y ≠ b := hby.ne.symm
    have y_ne_d : y ≠ d := hdy.ne.symm
    have y_ne_a : y ≠ a := by
      intro h
      exact forbid hfree hdp haq.symm hqd hpq.symm (h ▸ hdy).symm hpa.symm
    have y_ne_c : y ≠ c := by
      intro h
      exact forbid hfree hbq.symm hcp.symm hpq hpb hqc.symm (h ▸ hby).symm
    have hxy : x ≠ y := by
      intro h
      exact forbid hfree x_ne_p.symm hab hpa.symm hax hpb.symm (h.symm ▸ hby)
    obtain ⟨cyc, hcyc, hlen⟩ := exists_cycle8 hax.symm hpa.symm hpb hby hdy.symm hqd.symm hqc hcx
      x_ne_p x_ne_b hxy x_ne_d x_ne_q
      hab y_ne_a.symm had haq hac
      y_ne_p.symm hdp.symm hpq.ne hcp.symm
      hbd hbq hbc
      y_ne_q y_ne_c
      hcd.symm
    exact witness_of_length 3 (by decide) hcyc (by rw [hlen]; decide)

theorem diameter_two (hdeg : 3 ≤ G.minDegree)
    (hshort : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases hc4 : ∃ a b w1 w2 : V, w1 ≠ w2 ∧ a ≠ b ∧
      G.Adj a w1 ∧ G.Adj a w2 ∧ G.Adj b w1 ∧ G.Adj b w2
  · obtain ⟨a, b, w1, w2, hw, hab, h1, h2, h3, h4⟩ := hc4
    obtain ⟨cyc, hcyc, hlen⟩ := exists_cycle4 h1 h3.symm h4 h2.symm hab hw
    exact witness_of_length 2 (by decide) hcyc (by rw [hlen]; decide)
  · have nonempty : Nonempty V := by
      by_contra hempty
      haveI : IsEmpty V := not_nonempty_iff.mp hempty
      haveI : Subsingleton V := ⟨fun u => isEmptyElim u⟩
      have : G.minDegree = 0 := G.minDegree_of_subsingleton
      omega
    obtain ⟨v0⟩ := nonempty
    have hpos : 0 < G.degree v0 := by
      have : 3 ≤ G.degree v0 := hdeg.trans (G.minDegree_le_degree v0)
      omega
    obtain ⟨v1, hv⟩ := (G.degree_pos_iff_exists_adj v0).mp hpos
    exact from_edge hdeg hshort hc4 hv

theorem short_walks : H1 := by
  intro V G _ _ hdeg hshort
  exact diameter_two hdeg hshort

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3.H1 := by
  intro short far V G _ _ hdeg hcut
  classical
  by_cases h : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2
  · exact short V G hdeg h
  · exact far V G hdeg hcut h

end OMA.R_Erdos64_erdos_64_R3_H1_R3
