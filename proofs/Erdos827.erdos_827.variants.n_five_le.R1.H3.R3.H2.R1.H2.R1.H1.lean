import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1
-- Credit: @bnb9001
-- Reused code: the count of n_five_le.R1.H3.R3 (vertex budget, shadow budget, ordered pairs), which
-- reuses @ivillar (#4882), @Genbox (#1550), Marcus Buffett (#4926) and @lettucrisp (#25886).

/-! # The count with four-cycle components

Fix a vertex `a`. Triangles through `a` of one colour are the edges of a link graph of maximum
degree two. A link edge `h` is good when its two neighbours are disjoint link edges `w`, `q`;
then `(w, q)` is a pair at distance two with middle `h`. A pair at distance two has at most two
middles, and two middles `h ≠ h'` close the four-cycle `w h q h'`, whose four vertices form a fan
four-cycle at `a` (`two_middles`). Counting ordered pairs at distance two exactly therefore gives
`2 good ≤ W + #(pairs with two middles)`, and the pairs with two middles over one four-set number
at most four, because one colour class covers at most four of its six pairs (`class_le_four`,
`big_le_four`). This is `vertex_bound4`:
`2 E_a + 3 A_a ≤ S_a + 1260 + 2 tri_a + 4 I_a`.

Summing over the vertices, together with the old vertex budget, the shadow budget, the bound
`EX ≤ 37 * 864` (one dense radius per vertex), and the ordered count over bad four-sets
`A ≥ 2 D + 2 M + 2 d₃` (`adj_lower4`), gives `50 M ≤ 8658` and `4 I ≥ 13320 + 50 M` unless a
rainbow five-set exists (`rainbow4`). -/

namespace OMA.FanCount
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- A fan four-cycle at `a` in terms of a colouring of triangles. -/
def cycC (c : Finset α → ℝ) (a : α) (Q : Finset α) : Prop :=
  ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α, Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
    c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r

/-- The triangles of `X` through `a`. -/
abbrev Lt (X : Finset α) (a : α) : Finset (Finset α) := (X.powersetCard 3).filter (fun g => a ∈ g)

/-- Triangles through `a` sharing two vertices `w` with `g`, of the same colour. -/
abbrev Pw (a : α) (c : Finset α → ℝ) (g : Finset α) : Finset α → Prop :=
  fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2

/-- Degree count: at most four pairs of a four-set complete `a` to triangles of one colour. -/
lemma class_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) (r : ℝ) :
    ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card ≤ 4 := by
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have dbl := exchange Q ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)) (fun u e => u ∈ e)
  have rhs : ∀ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r),
      (Q.filter (fun u => u ∈ e)).card = 2 := by
    intro e he
    obtain ⟨eQ, e2⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    have : Q.filter (fun u => u ∈ e) = e := by
      ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨eQ h, h⟩⟩
    rw [this, e2]
  have lhs : ∀ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 2 := by
    intro u hu
    have uX : u ∈ X := erase_subset a X (QX hu)
    have au : a ≠ u := fun h => by rw [← h] at hu; exact notMem_erase a X (QX hu)
    have B2 : ({a, u} : Finset α).card = 2 := card_pair au
    have BX : ({a, u} : Finset α) ⊆ X := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [mem_singleton.mp hx]; exact uX
    have fib := edge_fiber X {a, u} c r B2 (edges _ BX B2 r)
    refine le_trans (card_le_card_of_injOn (fun e => insert a e) ?_ ?_) fib
    · intro e he
      obtain ⟨he, ue⟩ := mem_filter.mp he
      obtain ⟨he, col⟩ := mem_filter.mp he
      obtain ⟨eQ, e2⟩ := mem_powersetCard.mp he
      have ae : a ∉ e := fun h => notMem_erase a X (QX (eQ h))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, col⟩
      · exact insert_subset ha (eQ.trans (QX.trans (erase_subset a X)))
      · rw [card_insert_of_notMem ae, e2]
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · rw [mem_singleton.mp hx]; exact mem_insert_of_mem ue
    · intro e he e' he' h
      have ae : a ∉ e := fun k => notMem_erase a X
        (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).1).1).1 k))
      have ae' : a ∉ e' := fun k => notMem_erase a X
        (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he').1).1).1 k))
      have h' : insert a e = insert a e' := h
      rw [← erase_insert ae, h', erase_insert ae']
  have := sum_le_sum lhs
  rw [dbl, sum_congr rfl rhs, sum_const, smul_eq_mul, sum_const, smul_eq_mul, Q4] at this
  omega

/-- Only one colour class can have four of the six pairs of a four-set, so the pairs lying in a
class of size at least four number at most four. -/
lemma big_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)).card ≤ 4 := by
  have Q4 := (mem_powersetCard.mp hQ).2
  by_cases h : ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)) = ∅
  · rw [h, card_empty]; omega
  obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨-, h4₀⟩ := mem_filter.mp he₀
  have sub : ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)) ⊆
      (Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀)) := by
    intro e he
    obtain ⟨heQ, h4⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨heQ, ?_⟩
    by_contra hne
    have empty : ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))) ∩
        ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀))) = ∅ := by
      ext x
      simp only [mem_inter, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
      exact hne (h1.symm.trans h2)
    have u := card_union_add_card_inter
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e)))
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀)))
    rw [empty, card_empty] at u
    have le := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))) ∪
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀))) ⊆ Q.powersetCard 2)
    rw [card_powersetCard, Q4] at le
    have : Nat.choose 4 2 = 6 := by decide
    omega
  exact (card_le_card sub).trans (class_le_four X c edges ha hQ _)

/-- The second triangle of an edge-disjoint pair is recovered from the first and the union. -/
lemma recover {w q : Finset α} {a : α} (wq : w ∩ q = {a}) (aq : a ∈ q) :
    q = insert a (((w ∪ q).erase a) \ w) := by
  ext z
  simp only [mem_insert, mem_sdiff, mem_erase, mem_union]
  constructor
  · intro hz
    by_cases za : z = a
    · exact Or.inl za
    · refine Or.inr ⟨⟨za, Or.inr hz⟩, fun zw => za ?_⟩
      have : z ∈ w ∩ q := mem_inter.mpr ⟨zw, hz⟩
      rw [wq] at this
      exact mem_singleton.mp this
  · rintro (rfl | ⟨⟨-, zw | zq⟩, nw⟩)
    · exact aq
    · exact absurd zw nw
    · exact zq

/-- Three distinct triangles of one colour never share an edge. -/
lemma no_three (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a u : α} (ua : u ≠ a) {t₁ t₂ t₃ : Finset α} (h1 : t₁ ∈ X.powersetCard 3)
    (h2 : t₂ ∈ X.powersetCard 3) (h3 : t₃ ∈ X.powersetCard 3)
    (a1 : a ∈ t₁) (u1 : u ∈ t₁) (a2 : a ∈ t₂) (u2 : u ∈ t₂) (a3 : a ∈ t₃) (u3 : u ∈ t₃)
    (c2 : c t₂ = c t₁) (c3 : c t₃ = c t₁) (n12 : t₁ ≠ t₂) (n13 : t₁ ≠ t₃) (n23 : t₂ ≠ t₃) :
    False := by
  have B2 : ({a, u} : Finset α).card = 2 := card_pair (Ne.symm ua)
  have psub (t : Finset α) (at_ : a ∈ t) (ut : u ∈ t) : ({a, u} : Finset α) ⊆ t := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact at_
    · rw [mem_singleton.mp hz]; exact ut
  have BX : ({a, u} : Finset α) ⊆ X := (psub t₁ a1 u1).trans (mem_powersetCard.mp h1).1
  have fib := edge_fiber X {a, u} c (c t₁) B2 (edges _ BX B2 _)
  have sub : ({t₁, t₂, t₃} : Finset (Finset α)) ⊆
      ((X.powersetCard 3).filter (({a, u} : Finset α) ⊆ ·)).filter (fun T => c T = c t₁) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1, psub _ a1 u1⟩, rfl⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h2, psub _ a2 u2⟩, c2⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3, psub _ a3 u3⟩, c3⟩
  have := card_le_card sub
  rw [card_eq_three.mpr ⟨_, _, _, n12, n13, n23, rfl⟩] at this
  omega

/-- Two middles: if the triangles `h ≠ h'` both share an edge with `w` and with `q`, all four of
one colour, and `w`, `q` meet only in `a`, then `(w ∪ q) \ {a}` is a fan four-cycle at `a` and
the pair `w \ {a}` lies in a colour class of at least four of its pairs. -/
lemma two_middles (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} {w q h h' : Finset α}
    (w3 : w ∈ X.powersetCard 3) (q3 : q ∈ X.powersetCard 3) (h3 : h ∈ X.powersetCard 3)
    (h3' : h' ∈ X.powersetCard 3)
    (hw : a ∈ h ∧ a ∈ w ∧ h ≠ w ∧ c h = c w ∧ (h ∩ w).card = 2)
    (hq : a ∈ h ∧ a ∈ q ∧ h ≠ q ∧ c h = c q ∧ (h ∩ q).card = 2)
    (hw' : a ∈ h' ∧ a ∈ w ∧ h' ≠ w ∧ c h' = c w ∧ (h' ∩ w).card = 2)
    (hq' : a ∈ h' ∧ a ∈ q ∧ h' ≠ q ∧ c h' = c q ∧ (h' ∩ q).card = 2)
    (wq : w ≠ q) (iwq : (w ∩ q).card ≠ 2) (hh : h ≠ h') :
    w ∩ q = {a} ∧ (w ∪ q).erase a ∈ (X.erase a).powersetCard 4 ∧ cycC c a ((w ∪ q).erase a) ∧
    w.erase a ∈ ((((w ∪ q).erase a).powersetCard 2).filter (fun e => 4 ≤
      ((((w ∪ q).erase a).powersetCard 2).filter
        (fun e' => c (insert a e') = c (insert a e))).card)) := by
  obtain ⟨wX, wc⟩ := mem_powersetCard.mp w3
  obtain ⟨qX, qc⟩ := mem_powersetCard.mp q3
  obtain ⟨-, hc⟩ := mem_powersetCard.mp h3
  obtain ⟨-, hc'⟩ := mem_powersetCard.mp h3'
  have aw := hw.2.1
  have aq := hq.2.1
  have ah := hw.1
  have ah' := hw'.1
  have wq1 : w ∩ q = {a} := by
    have le : (w ∩ q).card ≤ 3 := wc ▸ card_le_card inter_subset_left
    have ne3 : (w ∩ q).card ≠ 3 := by
      intro k
      exact wq ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have pos : a ∈ w ∩ q := mem_inter.mpr ⟨aw, aq⟩
    have c1 : (w ∩ q).card = 1 := by have := card_pos.mpr ⟨a, pos⟩; omega
    obtain ⟨z, hz⟩ := card_eq_one.mp c1
    rw [hz] at pos ⊢
    rw [mem_singleton.mp pos]
  have only (z : α) (zw : z ∈ w) (zq : z ∈ q) : z = a := by
    have : z ∈ w ∩ q := mem_inter.mpr ⟨zw, zq⟩
    rw [wq1] at this
    exact mem_singleton.mp this
  have sub_union (t : Finset α) (tc : t.card = 3) (tw : (t ∩ w).card = 2)
      (tq : (t ∩ q).card = 2) : t ⊆ w ∪ q := by
    have i1 : (t ∩ w) ∩ (t ∩ q) ⊆ w ∩ q := fun z hz => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hz).1).2, (mem_inter.mp (mem_inter.mp hz).2).2⟩
    have i2 := card_le_card i1
    rw [wq1, card_singleton] at i2
    have uu := card_union_add_card_inter (t ∩ w) (t ∩ q)
    have e : (t ∩ w) ∪ (t ∩ q) = t :=
      eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) (by omega)
    intro z hz
    rw [← e] at hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_union_left _ (mem_inter.mp hz).2
    · exact mem_union_right _ (mem_inter.mp hz).2
  have hs := sub_union h hc hw.2.2.2.2 hq.2.2.2.2
  have hs' := sub_union h' hc' hw'.2.2.2.2 hq'.2.2.2.2
  have hh1 : ∀ u ∈ h, u ∈ h' → u = a := by
    intro u uh uh'
    by_contra ua
    rcases mem_union.mp (hs uh) with uw | uq
    · exact no_three X c edges ua w3 h3 h3' aw uw ah uh ah' uh' hw.2.2.2.1 hw'.2.2.2.1
        hw.2.2.1.symm hw'.2.2.1.symm hh
    · exact no_three X c edges ua q3 h3 h3' aq uq ah uh ah' uh' hq.2.2.2.1 hq'.2.2.2.1
        hq.2.2.1.symm hq'.2.2.1.symm hh
  -- the labels
  have one (s : Finset α) (hs2 : s.card = 2) (as : a ∈ s) : ∃ b, s.erase a = {b} :=
    card_eq_one.mp (by rw [card_erase_of_mem as, hs2])
  obtain ⟨b, hb⟩ := one (h ∩ w) hw.2.2.2.2 (mem_inter.mpr ⟨ah, aw⟩)
  obtain ⟨k, hk⟩ := one (h ∩ q) hq.2.2.2.2 (mem_inter.mpr ⟨ah, aq⟩)
  have bmem : b ∈ (h ∩ w).erase a := by rw [hb]; exact mem_singleton_self b
  have kmem : k ∈ (h ∩ q).erase a := by rw [hk]; exact mem_singleton_self k
  obtain ⟨ba, bhw⟩ := mem_erase.mp bmem
  obtain ⟨bh, bw⟩ := mem_inter.mp bhw
  obtain ⟨ka, khq⟩ := mem_erase.mp kmem
  obtain ⟨kh, kq⟩ := mem_inter.mp khq
  have two (s : Finset α) (hs3 : s.card = 3) (as : a ∈ s) (v : α) (vs : v ∈ s) (va : v ≠ a) :
      ∃ x, (s.erase a).erase v = {x} :=
    card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨va, vs⟩), card_erase_of_mem as, hs3])
  obtain ⟨x, hx⟩ := two w wc aw b bw ba
  obtain ⟨y, hy⟩ := two q qc aq k kq ka
  have xmem : x ∈ (w.erase a).erase b := by rw [hx]; exact mem_singleton_self x
  have ymem : y ∈ (q.erase a).erase k := by rw [hy]; exact mem_singleton_self y
  obtain ⟨xb, xwa⟩ := mem_erase.mp xmem
  obtain ⟨xa, xw⟩ := mem_erase.mp xwa
  obtain ⟨yk, yqa⟩ := mem_erase.mp ymem
  obtain ⟨ya, yq⟩ := mem_erase.mp yqa
  have bk : b ≠ k := fun e => ba (only b bw (e ▸ kq))
  have xk : x ≠ k := fun e => xa (only x xw (e ▸ kq))
  have xy : x ≠ y := fun e => xa (only x xw (e ▸ yq))
  have by' : b ≠ y := fun e => ba (only b bw (e ▸ yq))
  have tri3 (s : Finset α) (sc : s.card = 3) (p₁ p₂ p₃ : α) (m1 : p₁ ∈ s) (m2 : p₂ ∈ s)
      (m3 : p₃ ∈ s) (n12 : p₁ ≠ p₂) (n13 : p₁ ≠ p₃) (n23 : p₂ ≠ p₃) : s = {p₁, p₂, p₃} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [sc, card_eq_three.mpr ⟨p₁, p₂, p₃, n12, n13, n23, rfl⟩]
  have wE : w = {a, x, b} := tri3 w wc a x b aw xw bw (Ne.symm xa) (Ne.symm ba) xb
  have hE : h = {a, b, k} := tri3 h hc a b k ah bh kh (Ne.symm ba) (Ne.symm ka) bk
  have qE : q = {a, k, y} := tri3 q qc a k y aq kq yq (Ne.symm ka) (Ne.symm ya) (Ne.symm yk)
  have avoid (z : α) (hz : z ∈ h') : z = a ∨ z = x ∨ z = y := by
    have zb : z ≠ b := fun e => ba (hh1 b bh (e ▸ hz))
    have zk : z ≠ k := fun e => ka (hh1 k kh (e ▸ hz))
    rcases mem_union.mp (hs' hz) with zw | zq
    · rw [wE] at zw
      simp only [mem_insert, mem_singleton] at zw
      rcases zw with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd e zb
    · rw [qE] at zq
      simp only [mem_insert, mem_singleton] at zq
      rcases zq with e | e | e
      · exact Or.inl e
      · exact absurd e zk
      · exact Or.inr (Or.inr e)
  have hE' : h' = {a, y, x} := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton]
      rcases avoid z hz with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)
    · rw [hc']; exact card_le_three
  have QE : (w ∪ q).erase a = {x, b, k, y} := by
    rw [wE, qE]
    ext z
    simp only [mem_erase, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨za, (e | e | e) | (e | e | e)⟩
      · exact absurd e za
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd e za
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    · rintro (e | e | e | e)
      · exact ⟨e ▸ xa, Or.inl (Or.inr (Or.inl e))⟩
      · exact ⟨e ▸ ba, Or.inl (Or.inr (Or.inr e))⟩
      · exact ⟨e ▸ ka, Or.inr (Or.inr (Or.inl e))⟩
      · exact ⟨e ▸ ya, Or.inr (Or.inr (Or.inr e))⟩
  have Q4 : ((w ∪ q).erase a).card = 4 := by
    rw [QE, card_insert_of_notMem (by simp [xb, xk, xy]),
      card_insert_of_notMem (by simp [bk, by']), card_pair yk.symm]
  have cwq : c q = c w := hq.2.2.2.1.symm.trans hw.2.2.2.1
  refine ⟨wq1, mem_powersetCard.mpr ⟨erase_subset_erase a (union_subset wX qX), Q4⟩, ?_, ?_⟩
  · refine ⟨c w, x, b, k, y, QE, ?_, ?_, ?_, ?_⟩
    · rw [← wE]
    · rw [← hE]; exact hw.2.2.2.1
    · rw [← qE]; exact cwq
    · rw [← hE']; exact hw'.2.2.2.1
  · have ew : (w.erase a).card = 2 := by rw [card_erase_of_mem aw, wc]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase a subset_union_left, ew⟩, ?_⟩
    have n_wh : w ≠ h := hw.2.2.1.symm
    have n_wh' : w ≠ h' := hw'.2.2.1.symm
    have n_hq : h ≠ q := hq.2.2.1
    have n_qh' : q ≠ h' := hq'.2.2.1.symm
    have c4 : ({w, h, q, h'} : Finset (Finset α)).card = 4 := by
      rw [card_insert_of_notMem (by simp [n_wh, wq, n_wh']),
        card_insert_of_notMem (by simp [n_hq, hh]), card_pair n_qh']
    have facts : ∀ t ∈ ({w, h, q, h'} : Finset (Finset α)), a ∈ t ∧ t ⊆ w ∪ q ∧ t.card = 3 ∧
        c t = c w := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨aw, subset_union_left, wc, rfl⟩
      · exact ⟨ah, hs, hc, hw.2.2.2.1⟩
      · exact ⟨aq, subset_union_right, qc, cwq⟩
      · exact ⟨ah', hs', hc', hw'.2.2.2.1⟩
    rw [← c4]
    apply card_le_card_of_injOn (fun t => t.erase a)
    · intro t ht
      obtain ⟨at_, ts, tc, ct⟩ := facts t ht
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase a ts, ?_⟩, ?_⟩
      · rw [card_erase_of_mem at_, tc]
      · change c (insert a (t.erase a)) = c (insert a (w.erase a))
        rw [insert_erase at_, insert_erase aw, ct]
    · intro t ht t' ht' e
      have e' : t.erase a = t'.erase a := e
      rw [← insert_erase (facts t ht).1, e', insert_erase (facts t' ht').1]

/-- The refined vertex budget: the distance-two pairs of link edges are counted exactly, and
the only loss comes from four-cycle components, which are fan four-cycles. -/
lemma vertex_bound4 (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (hE : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧ c (p Y) = c (q Y) ∧
       p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
       (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    2 * Ea.card + 3 * ∑ g ∈ (Lt X a), (((Lt X a)).filter (Pw a c g)).card ≤
      ∑ g ∈ (Lt X a), ((((Lt X a)).filter (fun q => c q = c g)).card - 1) + 1260 +
      2 * (((Lt X a)).filter (fun g => 2 ≤ (((Lt X a)).filter (Pw a c g)).card ∧ ¬ (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card +
      4 * (((X.erase a).powersetCard 4).filter (fun Q => OMA.FanCount.cycC c a Q)).card := by
  set G := (Lt X a) with hG
  have G3 : ∀ g ∈ G, g ∈ X.powersetCard 3 ∧ a ∈ g := fun g hg => mem_filter.mp hg
  have Gcard : G.card = 630 := by
    have e : G = (X.powersetCard 3).filter ({a} ⊆ ·) := by
      rw [hG]; exact filter_congr (fun T _ => singleton_subset_iff.symm)
    rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
      card_singleton]; decide
  have Ale : ∀ g ∈ G, ((((Lt X a)).filter (Pw a c g))).card ≤ 2 := by
    intro g hg
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (partner_le X c edges (G3 g hg).1 (G3 g hg).2)
  let N (g : Finset α) := (G.filter (fun q => c q = c g)).erase g
  let W (g : Finset α) := (N g).filter (fun q => (g ∩ q).card ≠ 2 ∧
    ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
  let Eg (g : Finset α) := Ea.filter (fun Y => p Y = g ∨ q Y = g)
  have aE : ∀ Y ∈ Ea, a ∈ p Y ∧ a ∈ q Y := by
    intro Y hY
    have : a ∈ p Y ∩ q Y := by rw [(hE Y hY).2.2.2.1]; exact mem_singleton_self a
    exact mem_inter.mp this
  -- step 1: three disjoint kinds of partners
  have step1 : ∀ g ∈ G, (Eg g).card + (W g).card + ((((Lt X a)).filter (Pw a c g))).card ≤ (N g).card := by
    intro g hg
    obtain ⟨g3, ag⟩ := G3 g hg
    have splitN := card_filter_add_card_filter_not (s := N g) (fun q => (g ∩ q).card = 2)
    have splitM := card_filter_add_card_filter_not
      (s := (N g).filter (fun q => ¬ (g ∩ q).card = 2))
      (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
    have hA : ((((Lt X a)).filter (Pw a c g))).card ≤ ((N g).filter (fun q => (g ∩ q).card = 2)).card := by
      apply card_le_card
      intro q hq
      obtain ⟨hqG, adj⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨adj.2.2.1.symm, mem_filter.mpr ⟨hqG, adj.2.2.2.1.symm⟩⟩,
        adj.2.2.2.2⟩
    have hW : W g = ((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2)) := by
      simp only [W, filter_filter]
    let other (Y : Finset α) := if p Y = g then q Y else p Y
    have key : ∀ Y ∈ Eg g, other Y ∈ X.powersetCard 3 ∧ c (other Y) = c g ∧
        g ∩ other Y = {a} ∧ g ∪ other Y = Y := by
      intro Y hY
      obtain ⟨hYE, hg'⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, int, un⟩ := hE Y hYE
      by_cases e : p Y = g
      · simp only [other, if_pos e]
        refine ⟨q3, ?_, ?_, ?_⟩ <;> rw [← e]
        · exact col.symm
        · exact int
        · exact un
      · have e2 : q Y = g := hg'.resolve_left e
        simp only [other, if_neg e]
        refine ⟨p3, ?_, ?_, ?_⟩ <;> rw [← e2]
        · exact col
        · rw [inter_comm]; exact int
        · rw [union_comm]; exact un
    have hEle : (Eg g).card ≤ (((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ¬ ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))).card := by
      apply card_le_card_of_injOn other
      · intro Y hY
        obtain ⟨o3, oc, oi, ou⟩ := key Y hY
        have hYE := (mem_filter.mp hY).1
        have ao : a ∈ other Y := by
          have : a ∈ g ∩ other Y := by rw [oi]; exact mem_singleton_self a
          exact (mem_inter.mp this).2
        have ne : other Y ≠ g := by
          intro h
          rw [h, inter_self] at oi
          have := (mem_powersetCard.mp g3).2
          rw [oi, card_singleton] at this
          omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_filter.mpr
          ⟨mem_filter.mpr ⟨o3, ao⟩, oc⟩⟩, by rw [oi, card_singleton]; omega⟩, ?_⟩
        exact no_middle g3 oi ou (clean Y hYE)
      · intro Y hY Z hZ e
        rw [← (key Y hY).2.2.2, ← (key Z hZ).2.2.2]
        exact congrArg (g ∪ ·) e
    rw [hW]
    omega
  -- step 2: each E-set is counted at both of its triangles
  have step2 : 2 * Ea.card ≤ ∑ g ∈ G, (Eg g).card := by
    rw [exchange G Ea (fun g Y => p Y = g ∨ q Y = g)]
    calc 2 * Ea.card = ∑ Y ∈ Ea, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum (fun Y hY => by
          obtain ⟨p3, q3, -, int, -⟩ := hE Y hY
          have ne : p Y ≠ q Y := by
            intro h
            rw [h, inter_self] at int
            have := (mem_powersetCard.mp q3).2
            rw [int, card_singleton] at this
            omega
          have sub : ({p Y, q Y} : Finset (Finset α)) ⊆ G.filter (fun g => p Y = g ∨ q Y = g) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_filter.mpr ⟨mem_filter.mpr ⟨p3, (aE Y hY).1⟩, Or.inl rfl⟩
            · rw [mem_singleton.mp hz]
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨q3, (aE Y hY).2⟩, Or.inr rfl⟩
          have := card_le_card sub
          rw [card_pair ne] at this
          exact this)
  -- step 4': exact count of distance-two pairs, losing only at four-cycle components
  have pair2 : ∀ (s : Finset (Finset α)), s.card ≤ 2 → ∀ u ∈ s, ∀ v ∈ s, ∀ u' ∈ s, ∀ v' ∈ s,
      u ≠ v → u' ≠ v' → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
    intro s hs u hu v hv u' hu' v' hv' huv huv'
    have mem2 : ∀ z ∈ s, z = u' ∨ z = v' := by
      intro z hz
      by_contra hne
      push Not at hne
      have sub : ({z, u', v'} : Finset (Finset α)) ⊆ s := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have := card_le_card sub
      rw [card_eq_three.mpr ⟨z, u', v', hne.1, hne.2, huv', rfl⟩] at this
      omega
    rcases mem2 u hu with e1 | e1 <;> rcases mem2 v hv with e2 | e2
    · exact absurd (e1.trans e2.symm) huv
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · exact absurd (e1.trans e2.symm) huv
  have goodpair : ∀ h ∈ G, ∀ w ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)),
      ∀ v ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w ≠ v →
      (∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) →
      (w ∩ v).card ≠ 2 := by
    intro h hh w hw v hv wv ⟨w₁, h1, w₂, h2, n12, i12⟩
    rcases pair2 _ (Ale h hh) w hw v hv w₁ h1 w₂ h2 wv n12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact i12
    · rw [e1, e2, inter_comm]; exact i12
  have T1 : 2 * (G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card ≤
      ∑ h ∈ G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2),
        (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag.card := by
    calc _ = ∑ h ∈ G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2), 2 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          apply sum_le_sum
          intro h hh
          obtain ⟨-, w₁, h1, w₂, h2, ne, -⟩ := mem_filter.mp hh
          have sub : ({(w₁, w₂), (w₂, w₁)} : Finset (Finset α × Finset α)) ⊆
              (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag := by
            intro y hy
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mem_offDiag.mpr ⟨h1, h2, ne⟩
            · exact mem_offDiag.mpr ⟨h2, h1, ne.symm⟩
          have := card_le_card sub
          rw [card_pair (fun e => ne (Prod.mk.inj e).1)] at this
          exact this
  have T2 : ∑ h ∈ G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2),
        (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag.card =
      ∑ y ∈ G ×ˢ G, ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card := by
    refine (sum_congr rfl (fun h _ => ?_)).trans (exchange _ (G ×ˢ G) (fun h y => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag))
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · intro hy
      exact ⟨mem_product.mpr ⟨(mem_filter.mp (mem_offDiag.mp hy).1).1,
        (mem_filter.mp (mem_offDiag.mp hy).2.1).1⟩, hy⟩
    · exact fun k => k.2
  have fib_le : ∀ y ∈ G ×ˢ G, ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card ≤
      (if y.2 ∈ W y.1 then 1 else 0) + (if 2 ≤ ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card then 1 else 0) := by
    intro y hy
    obtain ⟨y1G, -⟩ := mem_product.mp hy
    have le2 : ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card ≤ 2 := by
      refine (card_le_card ?_).trans (Ale y.1 y1G)
      intro h hh
      obtain ⟨hgood, hy'⟩ := mem_filter.mp hh
      obtain ⟨hG', -⟩ := mem_filter.mp hgood
      exact mem_filter.mpr ⟨hG', adjR_symm (mem_filter.mp (mem_offDiag.mp hy').1).2⟩
    by_cases pos : ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card = 0
    · rw [pos]; exact Nat.zero_le _
    · obtain ⟨h, hh⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨hgood, hy'⟩ := mem_filter.mp hh
      obtain ⟨hG', gd⟩ := mem_filter.mp hgood
      obtain ⟨m1, m2, ne⟩ := mem_offDiag.mp hy'
      have a1 := (mem_filter.mp m1).2
      have a2 := (mem_filter.mp m2).2
      have inW : y.2 ∈ W y.1 := by
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm ne, mem_filter.mpr ⟨(mem_filter.mp m2).1,
          a2.2.2.2.1.symm.trans a1.2.2.2.1⟩⟩, goodpair h hG' y.1 m1 y.2 m2 ne gd, h,
          (G3 h hG').1, adjR_symm a1, adjR_symm a2⟩
      rw [if_pos inW]
      split_ifs <;> omega
  have T3 := sum_le_sum fib_le
  rw [sum_add_distrib, ← card_filter, ← card_filter,
    card_filter_prod G G (fun g q => q ∈ W g)] at T3
  have Wsub : ∀ g ∈ G, G.filter (fun q => q ∈ W g) = W g := by
    intro g _
    ext q
    simp only [mem_filter]
    exact ⟨fun k => k.2, fun k => ⟨(mem_filter.mp (mem_erase.mp (mem_filter.mp k).1).2).1, k⟩⟩
  rw [show (∑ g ∈ G, (G.filter (fun q => q ∈ W g)).card) = ∑ g ∈ G, (W g).card from
    sum_congr rfl (fun g hg => by rw [Wsub g hg])] at T3
  have key : ∀ y ∈ (G ×ˢ G).filter (fun y => 2 ≤ ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card),
      a ∈ y.1 ∧ a ∈ y.2 ∧ y.1 ∩ y.2 = {a} ∧ (y.1 ∪ y.2).erase a ∈ (X.erase a).powersetCard 4 ∧
      OMA.FanCount.cycC c a ((y.1 ∪ y.2).erase a) ∧
      y.1.erase a ∈ ((((y.1 ∪ y.2).erase a).powersetCard 2).filter (fun e => 4 ≤
        ((((y.1 ∪ y.2).erase a).powersetCard 2).filter
          (fun e' => c (insert a e') = c (insert a e))).card)) := by
    intro y hy
    obtain ⟨hy, two⟩ := mem_filter.mp hy
    obtain ⟨y1G, y2G⟩ := mem_product.mp hy
    obtain ⟨h, hh, h', hh', hne⟩ := one_lt_card.mp (show 1 < ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card by omega)
    obtain ⟨hgood, hy1⟩ := mem_filter.mp hh
    obtain ⟨hG1, gd⟩ := mem_filter.mp hgood
    obtain ⟨hgood', hy2⟩ := mem_filter.mp hh'
    obtain ⟨hG2, -⟩ := mem_filter.mp hgood'
    obtain ⟨m1, m2, ne⟩ := mem_offDiag.mp hy1
    obtain ⟨m1', m2', -⟩ := mem_offDiag.mp hy2
    have r := OMA.FanCount.two_middles X c edges (G3 y.1 y1G).1 (G3 y.2 y2G).1 (G3 h hG1).1
      (G3 h' hG2).1 (mem_filter.mp m1).2 (mem_filter.mp m2).2 (mem_filter.mp m1').2
      (mem_filter.mp m2').2 ne (goodpair h hG1 y.1 m1 y.2 m2 ne gd) hne
    exact ⟨(G3 y.1 y1G).2, (G3 y.2 y2G).2, r⟩
  have T4 : ((G ×ˢ G).filter (fun y => 2 ≤ ((G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).filter
        (fun h => y ∈ (G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2))).offDiag)).card)).card ≤
      4 * (((X.erase a).powersetCard 4).filter (fun Q => OMA.FanCount.cycC c a Q)).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun y => (y.1 ∪ y.2).erase a)
    · intro y hy
      obtain ⟨-, -, -, hQ, cyc, -⟩ := key y hy
      exact mem_filter.mpr ⟨hQ, cyc⟩
    · intro Q hQ
      refine le_trans ?_ (OMA.FanCount.big_le_four X c edges ha (mem_filter.mp hQ).1)
      apply card_le_card_of_injOn (fun y => y.1.erase a)
      · intro y hy
        obtain ⟨hy, e⟩ := mem_filter.mp hy
        obtain ⟨-, -, -, -, -, big⟩ := key y hy
        have e' : (y.1 ∪ y.2).erase a = Q := e
        rw [e'] at big
        exact big
      · intro y hy y' hy' e
        obtain ⟨hy, ey⟩ := mem_filter.mp hy
        obtain ⟨hy', ey'⟩ := mem_filter.mp hy'
        obtain ⟨a1, a2, i12, -⟩ := key y hy
        obtain ⟨a1', a2', i12', -⟩ := key y' hy'
        have e1 : y.1 = y'.1 := by
          have e0 : y.1.erase a = y'.1.erase a := e
          rw [← insert_erase a1, e0, insert_erase a1']
        have ey0 : (y.1 ∪ y.2).erase a = Q := ey
        have ey0' : (y'.1 ∪ y'.2).erase a = Q := ey'
        have e2 : y.2 = y'.2 := by
          rw [OMA.FanCount.recover i12 a2, OMA.FanCount.recover i12' a2', ey0, ey0', e1]
        exact Prod.ext e1 e2
  -- step 5: per-edge inequality
  have step5' : ∀ g ∈ G, ((((Lt X a)).filter (Pw a c g))).card ≤ 1 + (if (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) +
      (if 2 ≤ ((((Lt X a)).filter (Pw a c g))).card ∧ ¬ (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) := by
    intro g hg
    have := Ale g hg
    by_cases hg2 : (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
    · rw [if_pos hg2, if_neg (fun h => h.2 hg2)]; omega
    · rw [if_neg hg2]
      by_cases h2 : 2 ≤ ((((Lt X a)).filter (Pw a c g))).card
      · rw [if_pos ⟨h2, hg2⟩]; omega
      · rw [if_neg (fun h => h2 h.1)]; omega
  have s5 := sum_le_sum step5'
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, Gcard] at s5
  have htri : (∑ g ∈ G, if 2 ≤ ((((Lt X a)).filter (Pw a c g))).card ∧ ¬ (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) =
      (G.filter (fun g => 2 ≤ ((((Lt X a)).filter (Pw a c g))).card ∧ ¬ (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := (card_filter _ _).symm
  have s1 := sum_le_sum step1
  simp only [sum_add_distrib] at s1
  have hN : ∀ g ∈ G, (N g).card = (G.filter (fun q => c q = c g)).card - 1 := by
    intro g hg
    exact card_erase_of_mem (mem_filter.mpr ⟨hg, rfl⟩ : g ∈ G.filter (fun q => c q = c g))
  rw [sum_congr rfl hN] at s1
  simp only [← hG] at *
  have hgood : (∑ g ∈ G, if (∃ w₁ ∈ G.filter (Pw a c g), ∃ w₂ ∈ G.filter (Pw a c g), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) =
      (G.filter (fun h => ∃ w₁ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ h ∧ a ∈ w₀ ∧ h ≠ w₀ ∧ c h = c w₀ ∧ (h ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card := (card_filter _ _).symm
  omega

lemma adj_lower4 (X : Finset α) (c : Finset α → ℝ) :
    2 * ((X.powersetCard 4).filter (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))).card
      + 2 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card
      + 2 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card := by
  have maps : ∀ x ∈ ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)), x.1 ∪ x.2 ∈ X.powersetCard 4 := by
    intro x hx
    obtain ⟨hx, -, -, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    have u := card_union_add_card_inter x.1 x.2
    exact mem_powersetCard.mpr ⟨union_subset s1 s2, by omega⟩
  rw [card_eq_sum_card_fiberwise maps, card_filter, card_filter, card_filter, mul_sum, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨qx, q4⟩ := mem_powersetCard.mp hQ
  have fp : ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) ⊆
      (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x => x.1 ∪ x.2 = Q) := by
    intro x hx
    obtain ⟨hx, ne, col⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    obtain ⟨int, un⟩ := two_faces q4 s1 s2 c1 c2 (Ne.symm ne)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨s1.trans qx, c1⟩,
      mem_powersetCard.mpr ⟨s2.trans qx, c2⟩⟩, ne, col, int⟩, un⟩
  have fpc := card_le_card fp
  by_cases six : 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x => x.1 ∪ x.2 = Q)).card
  · rw [if_pos six]; split_ifs <;> omega
  · rw [if_neg six]
    by_cases hM : 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
    · rw [if_pos hM]; split_ifs <;> omega
    rw [if_neg hM]
    by_cases bad : ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))
    · rw [if_pos bad]
      simp only [Set.InjOn, not_forall] at bad
      obtain ⟨p, hp, q, hq, col, ne⟩ := bad
      have hp' := mem_powersetCard.mp (mem_coe.mp hp)
      have hq' := mem_powersetCard.mp (mem_coe.mp hq)
      obtain ⟨int, un⟩ := two_faces q4 hp'.1 hq'.1 hp'.2 hq'.2 ne
      have p3 : p ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hp'.1.trans qx, hp'.2⟩
      have q3 : q ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hq'.1.trans qx, hq'.2⟩
      have sub : ({(p,q),(q,p)} : Finset (Finset α × Finset α)) ⊆
          (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x => x.1 ∪ x.2 = Q) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨p3, q3⟩, Ne.symm ne, col.symm,
            int⟩, un⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨q3, p3⟩, ne, col,
            by rw [inter_comm]; exact int⟩, by rw [union_comm]; exact un⟩
      have two : ({(p,q),(q,p)} : Finset (Finset α × Finset α)).card = 2 :=
        card_pair (fun h => ne (Prod.mk.inj h).1)
      have := card_le_card sub
      omega
    · rw [if_neg bad]; omega

/-- The count with four-cycle components: unless a rainbow five-set exists, `50 M ≤ 8658` and
`13320 + 50 M ≤ 4 I`, where `I` counts pairs (vertex, fan four-cycle). -/
theorem rainbow4 (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (exb : ∑ a ∈ X, ∑ g ∈ (Lt X a), ((((Lt X a)).filter (fun q => c q = c g)).card - 12) ≤ 31968) :
    (∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) ∨
    (50 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card ≤ 8658 ∧
     13320 + 50 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card ≤
      4 * ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => OMA.FanCount.cycC c a Q)).card) := by
  by_cases ex : ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  · exact Or.inl ex
  right
  have no : ∀ Y ⊆ X, Y.card = 5 → ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) :=
    fun Y h1 h2 h3 => ex ⟨Y, h1, h2, h3⟩
  set D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) with hD
  set E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D, d⊆Y with hEdef
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    refine ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩, mem_powersetCard.mpr ⟨qy.trans yx, sq⟩,
      col, by omega, eq_of_subset_of_card_le un (by omega)⟩
  choose! p q pair using pick
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have clean : ∀ Y ∈ E, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col c4 sub
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    apply nod
    refine ⟨g ∪ h, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (mem_powersetCard.mp hY5).1, c4⟩, ?_⟩, sub⟩
    intro inj
    exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hg).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hh).2⟩) col)
  have vb : ∀ a ∈ X, 2 * (Ea a).card + 2 * ∑ g ∈ (Lt X a), ((((Lt X a)).filter (Pw a c g))).card ≤
      ∑ g ∈ (Lt X a), ((((Lt X a)).filter (fun q => c q = c g)).card - 1) + 630 +
      (((Lt X a)).filter (fun g => 2 ≤ ((((Lt X a)).filter (Pw a c g))).card ∧ ¬ (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
    intro a ha
    apply vertex_bound X c hX edges ha (Ea a) p q
    · intro Y hY
      obtain ⟨hYE, aI⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
      obtain ⟨b, hb⟩ := card_eq_one.mp i1
      rw [hb, mem_singleton] at aI
      rw [← aI] at hb
      exact ⟨p3, q3, col, hb, un⟩
    · intro Y hY
      exact clean Y (mem_filter.mp hY).1
  have vb4 : ∀ a ∈ X, 2 * (Ea a).card + 3 * ∑ g ∈ (Lt X a), (((Lt X a)).filter (Pw a c g)).card ≤
      ∑ g ∈ (Lt X a), ((((Lt X a)).filter (fun q => c q = c g)).card - 1) + 1260 +
      2 * (((Lt X a)).filter (fun g => 2 ≤ (((Lt X a)).filter (Pw a c g)).card ∧ ¬ (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card +
      4 * (((X.erase a).powersetCard 4).filter (fun Q => OMA.FanCount.cycC c a Q)).card := by
    intro a ha
    apply vertex_bound4 X c hX edges ha (Ea a) p q
    · intro Y hY
      obtain ⟨hYE, aI⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
      obtain ⟨b, hb⟩ := card_eq_one.mp i1
      rw [hb, mem_singleton] at aI
      rw [← aI] at hb
      exact ⟨p3, q3, col, hb, un⟩
    · intro Y hY
      exact clean Y (mem_filter.mp hY).1
  -- summing over vertices
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = _
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y)]
    rw [card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := pair Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have sumA : 2 * (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card ≤ ∑ a ∈ X, ∑ g ∈ (Lt X a), ((((Lt X a)).filter (Pw a c g))).card := by
    have step (a : α) : ∑ g ∈ (Lt X a), ((((Lt X a)).filter (Pw a c g))).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3) ((fun v2ₑ v3ₑ => (a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)))]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter ((fun v3ₑ => (a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)))).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3) (fun a x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))]
    rw [card_eq_sum_ones, mul_sum]
    have hsub : (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2) ⊆
        X.powersetCard 3 ×ˢ X.powersetCard 3 := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    apply sum_le_sum
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, -⟩ := mem_product.mp hx
    have : X.filter (fun a => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)) = x.1 ∩ x.2 := by
      ext z
      simp only [mem_filter, mem_inter]
      constructor
      · intro h; exact ⟨h.2.1, h.2.2.1⟩
      · intro h
        exact ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩
    rw [this, int]
    omega
  have sumN : ∑ a ∈ X, ∑ g ∈ (Lt X a), ((((Lt X a)).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ (Lt X a), ((((Lt X a)).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ (Lt X a), ((((Lt X a)).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ (Lt X a), ((((Lt X a)).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ (Lt X a), (11 + ((((Lt X a)).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ (Lt X a), ((((Lt X a)).filter (fun q => c q = c g)).card - 12)) :=
          sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, (((Lt X a)).filter (fun g => 2 ≤ ((((Lt X a)).filter (Pw a c g))).card ∧ ¬ (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      ≤ 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ ((((Lt X a)).filter (Pw a c g))).card ∧ ¬ (∃ w₁ ∈ (((Lt X a)).filter (Pw a c g)), ∃ w₂ ∈ (((Lt X a)).filter (Pw a c g)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
    apply sum_congr rfl
    intro a _
    rw [filter_filter]
  have total := sum_le_sum vb
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, hX,
    smul_eq_mul, sumE] at total
  have total4 := sum_le_sum vb4
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hX] at total4
  rw [sumE] at total4
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D, d⊆Y)
  rw [← hEdef, card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower4 X c
  rw [← hD] at low
  have up := OMA.DenseManyDef.adj_upper_def X c hX edges
  constructor <;> omega

theorem distinct4 {b₁ b₂ b₃ b₄ : α} (h : ({b₁, b₂, b₃, b₄} : Finset α).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : α) : ({x, y, z} : Finset α).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset α) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

end OMA.FanCount

open scoped Classical in
open Finset EuclideanGeometry Erdos827 OMA.FanCount in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1.H1 := by
  intro X size gp uniq
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have colors : ∀ v ∈ X, ∀ s : ℝ,
      (((X.erase v).powersetCard 2).filter (fun B => OnCircleOfRadius (insert v B) s)).card =
      (((X.erase v).powersetCard 2).filter (fun B => c (insert v B) = s)).card := by
    intro v hv s
    congr 1
    apply filter_congr
    intro B hB
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB
    have an : v ∉ B := fun h => notMem_erase v X (sub h)
    exact (track _ (insert_subset hv (sub.trans (erase_subset ..))) (by simp [an, sz]) s).symm
  have per : ∀ v ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (v ∈ ·)),
      (((((X.powersetCard 3).filter (v ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤
      864 * (if ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert v B) r)).card then 1 else 0) := by
    intro v hv
    by_cases hd : ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert v B) r)).card
    · rw [if_pos hd]
      obtain ⟨r0, h0⟩ := hd
      have e := OMA.DenseMany.ex_vertex_le X c size cap hv {r0} (fun r hr => by
        have : ¬ 13 ≤ (((X.erase v).powersetCard 2).filter
            (fun B => OnCircleOfRadius (insert v B) r)).card :=
          fun h => hr (mem_singleton.mpr (uniq v hv r r0 h h0))
        rw [← colors v hv r]
        omega)
      rw [card_singleton] at e
      exact e
    · rw [if_neg hd]
      have e := OMA.DenseMany.ex_vertex_le X c size cap hv ∅ (fun r _ => by
        have : ¬ 13 ≤ (((X.erase v).powersetCard 2).filter
            (fun B => OnCircleOfRadius (insert v B) r)).card := fun h => hd ⟨r, h⟩
        rw [← colors v hv r]
        omega)
      rw [card_empty] at e
      exact e
  have tot := sum_le_sum per
  have cap37 : (∑ v ∈ X, 864 * (if ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert v B) r)).card then 1 else 0)) ≤ 31968 := by
    calc _ ≤ ∑ v ∈ X, 864 := sum_le_sum (fun v _ => by split_ifs <;> omega)
      _ = 31968 := by rw [sum_const, size, smul_eq_mul]
  have exb := tot.trans cap37
  rcases rainbow4 X c size cap exb with ⟨Y, yx, sy, injective⟩ | ⟨hM, hI⟩
  · left
    refine ⟨Y, yx, sy, ?_⟩
    intro T ty U uy st su ne s hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty, st⟩) (mem_powersetCard.mpr ⟨uy, su⟩)
      (((track T (Subset.trans ty yx) st s).mpr hr).trans
        ((track U (Subset.trans uy yx) su s).mpr hs).symm)
  · right
    have Meq : ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card =
        ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card := by
      congr 1
      apply filter_congr
      intro Q hQ
      have qx := (mem_powersetCard.mp hQ).1
      have e : ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
          (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) =
          ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) := by
        apply filter_congr
        intro x hx
        obtain ⟨h1, h2⟩ := mem_product.mp hx
        obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
        obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
        rw [same x.1 (mem_powersetCard.mpr ⟨s1.trans qx, c1⟩) x.2 (mem_powersetCard.mpr ⟨s2.trans qx, c2⟩)]
      rw [e]
    have Ieq : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
        Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
        OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card) =
        ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => cycC c a Q)).card := by
      apply sum_congr rfl
      intro a ha
      congr 1
      apply filter_congr
      intro Q hQ
      obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
      have tri : ∀ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} → ∀ x y : ℝ²,
          x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²) → y ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²) → x ≠ y →
          ∀ r, (OnCircleOfRadius {a, x, y} r ↔ c {a, x, y} = r) := by
        intro b₁ b₂ b₃ b₄ hQe x y hx hy xy r
        rw [← hQe] at hx hy
        have ax : a ≠ x := fun e => notMem_erase a X (e ▸ QX hx)
        have ay : a ≠ y := fun e => notMem_erase a X (e ▸ QX hy)
        have T3 : ({a, x, y} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨a, x, y, ax, ay, xy, rfl⟩
        have TX : ({a, x, y} : Finset ℝ²) ⊆ X := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ha
          · exact erase_subset a X (QX hx)
          · exact erase_subset a X (QX hy)
        exact (track _ TX T3 r).symm
      constructor
      · rintro ⟨r, b₁, b₂, b₃, b₄, hQe, h1, h2, h3, h4⟩
        obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ Q4)
        exact ⟨r, b₁, b₂, b₃, b₄, hQe, (tri _ _ _ _ hQe _ _ (by simp) (by simp) d12 r).mp h1,
          (tri _ _ _ _ hQe _ _ (by simp) (by simp) d23 r).mp h2,
          (tri _ _ _ _ hQe _ _ (by simp) (by simp) d34 r).mp h3,
          (tri _ _ _ _ hQe _ _ (by simp) (by simp) d14.symm r).mp h4⟩
      · rintro ⟨r, b₁, b₂, b₃, b₄, hQe, h1, h2, h3, h4⟩
        obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ Q4)
        exact ⟨r, b₁, b₂, b₃, b₄, hQe, (tri _ _ _ _ hQe _ _ (by simp) (by simp) d12 r).mpr h1,
          (tri _ _ _ _ hQe _ _ (by simp) (by simp) d23 r).mpr h2,
          (tri _ _ _ _ hQe _ _ (by simp) (by simp) d34 r).mpr h3,
          (tri _ _ _ _ hQe _ _ (by simp) (by simp) d14.symm r).mpr h4⟩
    rw [Meq, Ieq]
    exact ⟨hM, hI⟩
