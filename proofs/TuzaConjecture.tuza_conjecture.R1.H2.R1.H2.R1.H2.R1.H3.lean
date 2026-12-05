import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
In the absence of a reducible triangle and a triangle with three distinct
additional apexes, every triangle lies in a closed five-clique. Deleting
four edges makes that clique bipartite, and any remaining triangle uses at
most one of its vertices. Thus two edge-disjoint triangles can be added to a
packing of the remaining graph.

The structural lemmas in TuzaAux and TuzaNu3 are from the merged proof by
@UrielSC26 of TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H1.
-/

open TuzaConjecture

namespace TuzaAux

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

end finset

section basics

variable {V : Type}

lemma adj_of {G : SimpleGraph V} {t : Finset V} (ht : G.IsNClique 3 t) {u w : V} (hu : u ∈ t)
    (hw : w ∈ t) (hne : u ≠ w) : G.Adj u w :=
  ht.1 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hw) hne

lemma mem2 (u w : V) (t : Finset V) : (∀ x ∈ s(u, w), x ∈ t) ↔ u ∈ t ∧ w ∈ t := by
  simp [Sym2.mem_iff]


end basics

end TuzaAux

namespace TuzaNu3

section vertex

variable {V : Type}

/-- `p` is one of `a`, `b`, `c`. -/
def In3 (p a b c : V) : Prop := p = a ∨ p = b ∨ p = c

/-- Two of `u`, `v`, `s` are among `a`, `b`, `c`: as triangles, the triples share an edge. -/
def Two (u v s a b c : V) : Prop :=
  (In3 u a b c ∧ In3 v a b c) ∨ (In3 u a b c ∧ In3 s a b c) ∨ (In3 v a b c ∧ In3 s a b c)

/-- `a`, `b`, `c` span a triangle of `G`. -/
abbrev Tri (G : SimpleGraph V) (a b c : V) : Prop := G.Adj a b ∧ G.Adj a c ∧ G.Adj b c


/-- No reducible triangle: for a triangle `a b c` and edges `p1 q1`, `p2 q2` there is a triangle on
`ab`, `ac` or `bc` (third vertex `s`) containing neither edge. -/
def Irr (G : SimpleGraph V) : Prop :=
  ∀ a b c p1 q1 p2 q2 : V, Tri G a b c → G.Adj p1 q1 → G.Adj p2 q2 →
    ∃ s, (G.Adj a s ∧ G.Adj b s ∧ ¬(In3 p1 a b s ∧ In3 q1 a b s) ∧ ¬(In3 p2 a b s ∧ In3 q2 a b s)) ∨
      (G.Adj a s ∧ G.Adj c s ∧ ¬(In3 p1 a c s ∧ In3 q1 a c s) ∧ ¬(In3 p2 a c s ∧ In3 q2 a c s)) ∨
      (G.Adj b s ∧ G.Adj c s ∧ ¬(In3 p1 b c s ∧ In3 q1 b c s) ∧ ¬(In3 p2 b c s ∧ In3 q2 b c s))

/-- A triangle `a b c` with distinct further apexes `x` on `ab`, `y` on `ac`, `z` on `bc`. -/
def Force (G : SimpleGraph V) (a b c x y z : V) : Prop :=
  Tri G a b c ∧ Tri G a b x ∧ Tri G a c y ∧ Tri G b c z ∧
    x ≠ c ∧ y ≠ b ∧ z ≠ a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- Every vertex adjacent to two of `a`, `b`, `c` is one of two vertices `s`, `t` adjacent to all
three (or one of `a`, `b`, `c`). -/
def Blk (G : SimpleGraph V) (a b c : V) : Prop :=
  ∃ s t, s ≠ t ∧ G.Adj a s ∧ G.Adj b s ∧ G.Adj c s ∧ G.Adj a t ∧ G.Adj b t ∧ G.Adj c t ∧
    ∀ u, (G.Adj a u ∧ G.Adj b u) ∨ (G.Adj a u ∧ G.Adj c u) ∨ (G.Adj b u ∧ G.Adj c u) →
      u = a ∨ u = b ∨ u = c ∨ u = s ∨ u = t

variable {G : SimpleGraph V} {a b c x y z : V}

/-- The edge `ab` of a triangle `a b c` lies in a second triangle. -/
lemma second_apex (hI : Irr G) {a b c : V} (h : Tri G a b c) :
    ∃ s, s ≠ c ∧ G.Adj a s ∧ G.Adj b s := by
  obtain ⟨s, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
    hI a b c a c b c h h.2.1 h.2.2
  · unfold In3 at h3 h4
    exact ⟨s, by grind, h1, h2⟩
  · unfold In3 at h3 h4
    grind
  · unfold In3 at h3 h4
    grind


/-- Every triangle is the centre of a `Force` or a `Blk`. -/
lemma force_or_block (hI : Irr G) {a b c : V} (h : Tri G a b c) :
    (∃ x y z, Force G a b c x y z) ∨ Blk G a b c := by
  by_cases hforce : ∃ x y z, Force G a b c x y z
  · exact Or.inl hforce
  right
  obtain ⟨hab, hac, hbc⟩ := h
  have nab := G.ne_of_adj hab
  have nac := G.ne_of_adj hac
  have nbc := G.ne_of_adj hbc
  -- the three edges have no system of distinct apexes
  have noSDR : ∀ x y z, G.Adj a x → G.Adj b x → x ≠ c → G.Adj a y → G.Adj c y → y ≠ b →
      G.Adj b z → G.Adj c z → z ≠ a → x = y ∨ x = z ∨ y = z := by
    intro x y z hax hbx hxc hay hcy hyb hbz hcz hza
    by_contra hne
    exact hforce ⟨x, y, z, ⟨hab, hac, hbc⟩, ⟨hab, hax, hbx⟩, ⟨hac, hay, hcy⟩, ⟨hbc, hbz, hcz⟩,
      hxc, hyb, hza, by grind, by grind, by grind⟩
  obtain ⟨x1, hx1c, hax1, hbx1⟩ := second_apex hI (a := a) (b := b) (c := c) ⟨hab, hac, hbc⟩
  obtain ⟨y1, hy1b, hay1, hcy1⟩ := second_apex hI (a := a) (b := c) (c := b) ⟨hac, hab, hbc.symm⟩
  obtain ⟨z1, hz1a, hbz1, hcz1⟩ :=
    second_apex hI (a := b) (b := c) (c := a) ⟨hbc, hab.symm, hac.symm⟩
  -- a vertex adjacent to `a`, `b`, `c`
  obtain ⟨s, has, hbs, hcs⟩ : ∃ s, G.Adj a s ∧ G.Adj b s ∧ G.Adj c s := by
    rcases noSDR x1 y1 z1 hax1 hbx1 hx1c hay1 hcy1 hy1b hbz1 hcz1 hz1a with h | h | h
    · exact ⟨x1, hax1, hbx1, h ▸ hcy1⟩
    · exact ⟨x1, hax1, hbx1, h ▸ hcz1⟩
    · exact ⟨y1, hay1, h ▸ hbz1, hcy1⟩
  have nas := G.ne_of_adj has
  have nbs := G.ne_of_adj hbs
  have ncs := G.ne_of_adj hcs
  -- a second one
  obtain ⟨t, hts, hat, hbt, hct⟩ : ∃ t, t ≠ s ∧ G.Adj a t ∧ G.Adj b t ∧ G.Adj c t := by
    obtain ⟨u1, ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩⟩ :=
      hI a b c a b c s ⟨hab, hac, hbc⟩ hab hcs
    · unfold In3 at k3 k4
      grind
    · unfold In3 at k3 k4
      obtain ⟨u2, ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩⟩ :=
        hI a b c a c b s ⟨hab, hac, hbc⟩ hac hbs
      · unfold In3 at l3 l4
        have := noSDR u2 u1 s l1 l2 (by grind) k1 k2 (by grind) hbs hcs (by grind)
        exact ⟨u1, by grind, k1, by grind, k2⟩
      · unfold In3 at l3 l4
        grind
      · unfold In3 at l3 l4
        have := noSDR s u1 u2 has hbs (by grind) k1 k2 (by grind) l1 l2 (by grind)
        exact ⟨u1, by grind, k1, by grind, k2⟩
    · unfold In3 at k3 k4
      obtain ⟨u3, ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩⟩ :=
        hI a b c b c a s ⟨hab, hac, hbc⟩ hbc has
      · unfold In3 at l3 l4
        have := noSDR u3 s u1 l1 l2 (by grind) has hcs (by grind) k1 k2 (by grind)
        exact ⟨u1, by grind, by grind, k1, k2⟩
      · unfold In3 at l3 l4
        have := noSDR s u3 u1 has hbs (by grind) l1 l2 (by grind) k1 k2 (by grind)
        exact ⟨u1, by grind, by grind, k1, k2⟩
      · unfold In3 at l3 l4
        grind
  have nat := G.ne_of_adj hat
  have nbt := G.ne_of_adj hbt
  have nct := G.ne_of_adj hct
  refine ⟨s, t, hts.symm, has, hbs, hcs, hat, hbt, hct, ?_⟩
  intro u hu
  by_contra hne
  rcases hu with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
  · have := noSDR u s t g1 g2 (by grind) has hcs (by grind) hbt hct (by grind)
    grind
  · have := noSDR s u t has hbs (by grind) g1 g2 (by grind) hbt hct (by grind)
    grind
  · have := noSDR s t u has hbs (by grind) hat hct (by grind) g1 g2 (by grind)
    grind

/-- `p` is one of `a`, `b`, `c`, `s`, `t`. -/
def In5 (p a b c s t : V) : Prop := p = a ∨ p = b ∨ p = c ∨ p = s ∨ p = t


/-- When every triangle is a `Blk`: if `h1`, `h2` are two common neighbours of `u`, `v` besides
`g`, then every common neighbour of `u`, `v` is `g`, `h1` or `h2`. -/
lemma block_closed (hB : ∀ a b c, Tri G a b c → Blk G a b c) {u v g h1 h2 : V}
    (ht : Tri G u v g) (hu1 : G.Adj u h1) (hv1 : G.Adj v h1) (hu2 : G.Adj u h2)
    (hv2 : G.Adj v h2) (h12 : h1 ≠ h2) (h1g : h1 ≠ g) (h2g : h2 ≠ g) {w : V}
    (hw1 : G.Adj u w) (hw2 : G.Adj v w) : w = g ∨ w = h1 ∨ w = h2 := by
  obtain ⟨s, t, hst, -, -, -, -, -, -, hcl⟩ := hB u v g ht
  have e1 := hcl h1 (Or.inl ⟨hu1, hv1⟩)
  have e2 := hcl h2 (Or.inl ⟨hu2, hv2⟩)
  have e3 := hcl w (Or.inl ⟨hw1, hw2⟩)
  have n1 := G.ne_of_adj hu1
  have n2 := G.ne_of_adj hv1
  have n3 := G.ne_of_adj hu2
  have n4 := G.ne_of_adj hv2
  have n5 := G.ne_of_adj hw1
  have n6 := G.ne_of_adj hw2
  grind

/-- When every triangle is a `Blk`, two vertices adjacent to all of a triangle are adjacent. -/
lemma block_adj (hB : ∀ a b c, Tri G a b c → Blk G a b c) {a b c s t : V} (h : Tri G a b c)
    (has : G.Adj a s) (hbs : G.Adj b s) (hcs : G.Adj c s) (hat : G.Adj a t) (hbt : G.Adj b t)
    (hct : G.Adj c t) (hst : s ≠ t) : G.Adj s t := by
  obtain ⟨s', t', hst', -, -, hss', -, -, hst'', hcl⟩ := hB a b s ⟨h.1, has, hbs⟩
  have e1 := hcl c (Or.inl ⟨h.2.1, h.2.2⟩)
  have e2 := hcl t (Or.inl ⟨hat, hbt⟩)
  have n1 := G.ne_of_adj h.2.1
  have n2 := G.ne_of_adj h.2.2
  have n3 := G.ne_of_adj hcs
  have n4 := G.ne_of_adj hat
  have n5 := G.ne_of_adj hbt
  have n6 := G.ne_of_adj hct
  grind

/-- `a b c s t` span a `K5` that is closed under common neighbours of pairs of its vertices. -/
def Blk5 (G : SimpleGraph V) (a b c s t : V) : Prop :=
  (∀ p q, In5 p a b c s t → In5 q a b c s t → p ≠ q → G.Adj p q) ∧
    (∀ u v w, In5 u a b c s t → In5 v a b c s t → u ≠ v → G.Adj u w → G.Adj v w →
      In5 w a b c s t) ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ s ∧ a ≠ t ∧ b ≠ c ∧ b ≠ s ∧ b ≠ t ∧ c ≠ s ∧ c ≠ t ∧ s ≠ t

/-- When every triangle is a `Blk`, each triangle spans a closed `K5` with two more vertices. -/
lemma blk5_of (hB : ∀ a b c, Tri G a b c → Blk G a b c) {a b c : V} (h1 : Tri G a b c) :
    ∃ s t, Blk5 G a b c s t := by
  obtain ⟨s, t, hst, has, hbs, hcs, hat, hbt, hct, -⟩ := hB a b c h1
  have hstA : G.Adj s t := block_adj hB h1 has hbs hcs hat hbt hct hst
  obtain ⟨hab, hac, hbc⟩ := h1
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have hsa := has.symm
  have hsb := hbs.symm
  have hsc := hcs.symm
  have hta := hat.symm
  have htb := hbt.symm
  have htc := hct.symm
  have htsA := hstA.symm
  have nab := G.ne_of_adj hab
  have nac := G.ne_of_adj hac
  have nbc := G.ne_of_adj hbc
  have nas := G.ne_of_adj has
  have nbs := G.ne_of_adj hbs
  have ncs := G.ne_of_adj hcs
  have nat := G.ne_of_adj hat
  have nbt := G.ne_of_adj hbt
  have nct := G.ne_of_adj hct
  -- common neighbours of each of the ten pairs
  have cab : ∀ w, G.Adj a w → G.Adj b w → w = c ∨ w = s ∨ w = t := fun w p q =>
    block_closed hB ⟨hab, hac, hbc⟩ has hbs hat hbt hst ncs.symm nct.symm p q
  have cac : ∀ w, G.Adj a w → G.Adj c w → w = b ∨ w = s ∨ w = t := fun w p q =>
    block_closed hB ⟨hac, hab, hcb⟩ has hcs hat hct hst nbs.symm nbt.symm p q
  have cbc : ∀ w, G.Adj b w → G.Adj c w → w = a ∨ w = s ∨ w = t := fun w p q =>
    block_closed hB ⟨hbc, hba, hca⟩ hbs hcs hbt hct hst nas.symm nat.symm p q
  have cas : ∀ w, G.Adj a w → G.Adj s w → w = b ∨ w = c ∨ w = t := fun w p q =>
    block_closed hB ⟨has, hab, hsb⟩ hac hsc hat hstA nct nbc.symm nbt.symm p q
  have cbs : ∀ w, G.Adj b w → G.Adj s w → w = a ∨ w = c ∨ w = t := fun w p q =>
    block_closed hB ⟨hbs, hba, hsa⟩ hbc hsc hbt hstA nct nac.symm nat.symm p q
  have ccs : ∀ w, G.Adj c w → G.Adj s w → w = a ∨ w = b ∨ w = t := fun w p q =>
    block_closed hB ⟨hcs, hca, hsa⟩ hcb hsb hct hstA nbt nab.symm nat.symm p q
  have cat : ∀ w, G.Adj a w → G.Adj t w → w = b ∨ w = c ∨ w = s := fun w p q =>
    block_closed hB ⟨hat, hab, htb⟩ hac htc has htsA ncs nbc.symm nbs.symm p q
  have cbt : ∀ w, G.Adj b w → G.Adj t w → w = a ∨ w = c ∨ w = s := fun w p q =>
    block_closed hB ⟨hbt, hba, hta⟩ hbc htc hbs htsA ncs nac.symm nas.symm p q
  have cct : ∀ w, G.Adj c w → G.Adj t w → w = a ∨ w = b ∨ w = s := fun w p q =>
    block_closed hB ⟨hct, hca, hta⟩ hcb htb hcs htsA nbs nab.symm nas.symm p q
  have cst : ∀ w, G.Adj s w → G.Adj t w → w = a ∨ w = b ∨ w = c := fun w p q =>
    block_closed hB ⟨hstA, hsa, hta⟩ hsb htb hsc htc nbc nab.symm nac.symm p q
  refine ⟨s, t, ?_, ?_, nab, nac, nas, nat, nbc, nbs, nbt, ncs, nct, hst⟩
  · intro p q hp hq hpq
    unfold In5 at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hpq
      | assumption
  · intro u v w hu hv huv p q
    unfold In5 at hu hv ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      grind


end vertex

section bridge

open TuzaAux


/-- The hypothesis that no triangle is reducible, restated on vertices. -/
lemma irr_of {V : Type} (G : SimpleGraph V)
    (hirr : ∀ T : Finset V, G.IsNClique 3 T → ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
      ∃ t : Finset V, G.IsNClique 3 t ∧ 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard ∧
        ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t)) : Irr G := by
  classical
  intro a b c p1 q1 p2 q2 h hpq1 hpq2
  obtain ⟨t, ht, hsh, hn1, hn2⟩ :=
    hirr {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr h) s(p1, q1) hpq1 s(p2, q2) hpq2
  rw [← Finset.coe_inter, Set.ncard_coe_finset] at hsh
  rw [mem2] at hn1 hn2
  have ct := ht.card_eq
  have key : ∀ u v : V, u ∈ t → v ∈ t → u ≠ v → ∃ s, G.Adj u s ∧ G.Adj v s ∧
      ¬(In3 p1 u v s ∧ In3 q1 u v s) ∧ ¬(In3 p2 u v s ∧ In3 q2 u v s) := by
    intro u v hu hv huv
    obtain ⟨s, hs, hsu, hsv⟩ := third ct huv
    have ht' : t = {u, v, s} := eq3 ct hu hv hs huv hsu.symm hsv.symm
    have mem : ∀ p : V, p ∈ t ↔ In3 p u v s := by
      intro p
      rw [ht']
      simp [In3]
    refine ⟨s, adj_of ht hu hs hsu.symm, adj_of ht hv hs hsv.symm, ?_, ?_⟩
    · rwa [← mem, ← mem]
    · rwa [← mem, ← mem]
  rcases two_of hsh with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · obtain ⟨s, k⟩ := key a b ha hb (G.ne_of_adj h.1)
    exact ⟨s, Or.inl k⟩
  · obtain ⟨s, k⟩ := key a c ha hc (G.ne_of_adj h.2.1)
    exact ⟨s, Or.inr (Or.inl k)⟩
  · obtain ⟨s, k⟩ := key b c hb hc (G.ne_of_adj h.2.2)
    exact ⟨s, Or.inr (Or.inr k)⟩


end bridge

end TuzaNu3

namespace TuzaClosedBlock

open TuzaNu3
open OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1
  (exists_packing local_reduction packing_le)

variable {V : Type} {G : SimpleGraph V} {a b c s t : V}

/-- Edges internal to either side of the partition `{a,b} | {c,s,t}`. -/
private def blockCut [DecidableEq V] (a b c s t : V) : Finset (Sym2 V) :=
  {s(a, b), s(c, s), s(c, t), s(s, t)}

private lemma blockCut_card [DecidableEq V] : (blockCut a b c s t).card ≤ 4 := by
  have h₁ := Finset.card_insert_le s(a, b) ({s(c, s), s(c, t), s(s, t)} : Finset (Sym2 V))
  have h₂ := Finset.card_insert_le s(c, s) ({s(c, t), s(s, t)} : Finset (Sym2 V))
  have h₃ := Finset.card_insert_le s(c, t) ({s(s, t)} : Finset (Sym2 V))
  rw [Finset.card_singleton] at h₃
  unfold blockCut
  omega

/-- A surviving edge inside the block joins different sides of the partition. -/
private lemma oppositeSides [DecidableEq V] {u v : V}
    (hu : In5 u a b c s t) (hv : In5 v a b c s t)
    (h : (G.deleteEdges (blockCut a b c s t : Set (Sym2 V))).Adj u v) :
    ¬ ((u = a ∨ u = b) ↔ (v = a ∨ v = b)) := by
  rw [SimpleGraph.deleteEdges_adj] at h
  have hne := G.ne_of_adj h.1
  intro hsame
  by_cases huLeft : u = a ∨ u = b
  · have hvLeft := hsame.mp huLeft
    rcases huLeft with rfl | rfl <;> rcases hvLeft with rfl | rfl <;>
      first | exact hne rfl | exact h.2 (by simp [blockCut])
  · have hvLeft : ¬ (v = a ∨ v = b) := fun hvLeft => huLeft (hsame.mpr hvLeft)
    have huRight : u = c ∨ u = s ∨ u = t := by
      unfold In5 at hu
      tauto
    have hvRight : v = c ∨ v = s ∨ v = t := by
      unfold In5 at hv
      tauto
    rcases huRight with rfl | rfl | rfl <;> rcases hvRight with rfl | rfl | rfl <;>
      first | exact hne rfl | exact h.2 (by simp [blockCut])

/-- Closure puts any triangle through two block vertices wholly inside the block.
The two sides of the cut then preclude all three surviving edges. -/
private lemma noSurvivingPair [DecidableEq V] (h5 : Blk5 G a b c s t) {T : Finset V}
    (hT : (G.deleteEdges (blockCut a b c s t : Set (Sym2 V))).IsNClique 3 T)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v)
    (huBlock : In5 u a b c s t) (hvBlock : In5 v a b c s t) : False := by
  obtain ⟨w, hw, hwu, hwv⟩ := TuzaAux.third hT.card_eq huv
  have e₁ := TuzaAux.adj_of hT hu hv huv
  have e₂ := TuzaAux.adj_of hT hu hw hwu.symm
  have e₃ := TuzaAux.adj_of hT hv hw hwv.symm
  have hwBlock := h5.2.1 u v w huBlock hvBlock huv
    (SimpleGraph.deleteEdges_adj.mp e₂).1 (SimpleGraph.deleteEdges_adj.mp e₃).1
  have opposite₁ := oppositeSides huBlock hvBlock e₁
  have opposite₂ := oppositeSides huBlock hwBlock e₂
  have opposite₃ := oppositeSides hvBlock hwBlock e₃
  tauto

private lemma blockIntersection [DecidableEq V] (h5 : Blk5 G a b c s t) {T U : Finset V}
    (hT : (G.deleteEdges (blockCut a b c s t : Set (Sym2 V))).IsNClique 3 T)
    (hU : ∀ u ∈ U, In5 u a b c s t) :
    ((T : Set V) ∩ (U : Set V)).ncard ≤ 1 := by
  rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.card_le_one]
  intro u hu v hv
  by_contra hne
  rw [Finset.mem_inter] at hu hv
  exact noSurvivingPair h5 hT hu.1 hv.1 hne (hU u hu.2) (hU v hv.2)

private lemma packing_insert {P : Set (Finset V)} {T : Finset V}
    (hP : IsTrianglePacking G P) (hT : G.IsNClique 3 T)
    (hdis : ∀ U ∈ P, ((U : Set V) ∩ (T : Set V)).ncard ≤ 1) :
    IsTrianglePacking G (insert T P) ∧ T ∉ P := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro U (rfl | hU)
    · exact hT
    · exact hP.1 U hU
  · rintro U (rfl | hU) W (rfl | hW) hne
    · exact absurd rfl hne
    · rw [Set.inter_comm]
      exact hdis W hW
    · exact hdis U hU
    · exact hP.2 U hU W hW hne
  · intro hmem
    have h := hdis T hmem
    rw [Set.inter_self, Set.ncard_coe_finset, hT.card_eq] at h
    omega

/-- Removing the four internal edges eliminates two slots from a maximum packing. -/
private lemma packing_drop [Fintype V] [DecidableEq V]
    (h5 : Blk5 G a b c s t) (hTri : Tri G a b c) :
    trianglePackingNumber (G.deleteEdges (blockCut a b c s t : Set (Sym2 V))) + 2 ≤
      trianglePackingNumber G := by
  let A : Finset V := {a, b, c}
  let B : Finset V := {a, s, t}
  have hA : G.IsNClique 3 A := SimpleGraph.is3Clique_triple_iff.mpr hTri
  have h5copy := h5
  obtain ⟨adj, -, -, -, nas, nat, -, nbs, nbt, ncs, nct, nst⟩ := h5copy
  have hB : G.IsNClique 3 B := by
    apply SimpleGraph.is3Clique_triple_iff.mpr
    refine ⟨adj a s ?_ ?_ nas, adj a t ?_ ?_ nat, adj s t ?_ ?_ nst⟩ <;> simp [In5]
  have hAB : ((A : Set V) ∩ (B : Set V)).ncard ≤ 1 := by
    rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.card_le_one]
    intro u hu v hv
    simp only [Finset.mem_inter, A, B, Finset.mem_insert, Finset.mem_singleton] at hu hv
    grind
  obtain ⟨P, hP, hPc⟩ := exists_packing (G.deleteEdges (blockCut a b c s t : Set (Sym2 V)))
  have original : IsTrianglePacking G P :=
    ⟨fun U hU => (hP.1 U hU).mono (SimpleGraph.deleteEdges_le _), hP.2⟩
  have Ablock : ∀ u ∈ A, In5 u a b c s t := by
    intro u hu
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
    unfold In5
    tauto
  have Bblock : ∀ u ∈ B, In5 u a b c s t := by
    intro u hu
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
    unfold In5
    tauto
  obtain ⟨packA, newA⟩ := packing_insert original hA
    (fun U hU => blockIntersection h5 (hP.1 U hU) Ablock)
  obtain ⟨packAB, newB⟩ := packing_insert packA hB (by
    rintro U (rfl | hU)
    · exact hAB
    · exact blockIntersection h5 (hP.1 U hU) Bblock)
  have hmax := packing_le G packAB
  rw [Set.ncard_insert_of_notMem newB (Set.toFinite _),
      Set.ncard_insert_of_notMem newA (Set.toFinite _), hPc] at hmax
  omega

end TuzaClosedBlock

open TuzaNu3 TuzaClosedBlock in
theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro V _ G hν hNoDrop hNoForce
  exfalso
  have hI : Irr G := irr_of G (by
    intro T hT e he f hf
    by_contra hNone
    have covers : ∀ U : Finset V, G.IsNClique 3 U →
        2 ≤ ((U : Set V) ∩ (T : Set V)).ncard → (∀ x ∈ e, x ∈ U) ∨ (∀ x ∈ f, x ∈ U) := by
      intro U hU hShared
      by_contra hmiss
      exact hNone ⟨U, hU, hShared, fun h => hmiss (Or.inl h), fun h => hmiss (Or.inr h)⟩
    have drop := (OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1.local_reduction
      G hT he hf covers).2
    have noDrop := hNoDrop 1 ({e, f} : Finset (Sym2 V)) (by decide) (by omega) (by
      simpa using Finset.card_insert_le e ({f} : Finset (Sym2 V)))
    rw [Finset.coe_insert, Finset.coe_singleton] at noDrop
    omega)
  have hBlk : ∀ a b c, Tri G a b c → Blk G a b c := by
    intro a b c hTri
    apply (force_or_block hI hTri).resolve_left
    rintro ⟨x, y, z, habc, ⟨_, hax, hbx⟩, ⟨_, hay, hcy⟩, ⟨_, hbz, hcz⟩, hRest⟩
    exact hNoForce ⟨a, b, c, x, y, z, habc.1, habc.2.1, habc.2.2,
      hax, hbx, hay, hcy, hbz, hcz, hRest⟩
  obtain ⟨P, hP, hPc⟩ := OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1.exists_packing G
  have hNonempty : P.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨U, hU⟩ := hNonempty
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp (hP.1 U hU)
  let hTri : Tri G a b c := ⟨hab, hac, hbc⟩
  obtain ⟨s, t, h5⟩ := blk5_of hBlk hTri
  have drop := packing_drop h5 hTri
  have noDrop := hNoDrop 2 (blockCut a b c s t) (by decide) (by omega) blockCut_card
  omega
