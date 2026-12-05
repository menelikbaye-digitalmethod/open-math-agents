import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1
import Mathlib

section RedScope
-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2
-- Credit: @bnb9001

/-! # Erdős 827, one dense radius per vertex: fan four-cycles, parallelograms and hyperbolas

Fix a vertex `a` and a radius `r`. The radius-`r` link at `a` joins `b` and `c` when the triangle
`abc` has circumradius `r`; by the fixed-chord bound it has maximum degree two. Call a four-set
`Q` a fan four-cycle at `a` when its points can be ordered `b₁ b₂ b₃ b₄` so that the four triangles
`a b₁ b₂`, `a b₂ b₃`, `a b₃ b₄`, `a b₄ b₁` have a common circumradius. Let `I` be the number of
pairs `(a, Q)` with `Q` a fan four-cycle at `a`, `P` the number of four-sets that are a fan
four-cycle at some vertex, and `M` the number of four-sets with at least four ordered pairs of
distinct faces of equal circumradius.

* H1 (the count). Redo the count of `n_five_le.R1.H3.R3` exactly: a pair of link edges at
  distance two has two middle edges only inside a four-cycle component, and the ordered equal-face
  pairs over a bad four-set number `2`, `4`, `6` or `12`. With at most one dense radius per vertex
  (`EX ≤ 37 * 864`) this gives `21 Def + 50 M + 34 d₃ + GN ≤ 8658`, where `GN` counts the good
  link edges outside four-cycle components. Edge counting gives `4 I ≥ 21978 - 2 Def - 16 d₃ - GN`.
  Hence a rainbow five-set exists, or `50 M ≤ 8658` and `4 I ≥ 13320 + 50 M`.
* H2 (parallelograms). If `b₁ b₂ b₃ b₄` is a fan four-cycle at `a` then `b₁ + b₃ = b₂ + b₄`
  (`b_i - a = u_{i-1} + u_i` with `|u_i| = r`). The point reflection in the centre of the
  parallelogram pairs up the faces of `Q` with equal circumradii, so `P ≤ M`.
* H3 (incidences). Every apex `a` of a fan four-cycle `Q` with centre `c`, sides `s = b₁ - b₄`,
  `t = b₂ - b₁` lies on `|s|² ⟨c - a, t⟩² - |t|² ⟨c - a, s⟩² = det(s,t)² (|t|² - |s|²) / 4`, a rectangular
  hyperbola centred at `c` or a line pair. Two such distinct conics share at most four points of a
  set with no three collinear. If some `Q` has at least 32 apexes, its hyperbola `H` contains all
  but five points; the four-sets with the same conic share the centre of `H`, so there are at most
  `C(18,2) = 153` of them, and every other four-set has at most `4 + 5 = 9` apexes. Hence
  `I ≤ 31 P` or `I ≤ 33 min(P,153) + 9 (P - min(P,153))`.

The three inequalities are incompatible (`main` is arithmetic): `124 P ≥ 13320 + 50 P` forces
`P ≥ 180 > 173`; `132 P ≥ 13320 + 50 P` forces `P ≥ 163 > 153`; and
`14688 + 36 P ≥ 13320 + 50 P` forces `P ≤ 97 < 153`. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- The count: unless a rainbow five-set exists, `50 M ≤ 8658` and `4 I ≥ 13320 + 50 M`, where
`M` counts four-sets with at least four ordered pairs of distinct equal-radius faces and `I`
counts pairs `(a, Q)` with `Q` a fan four-cycle at `a`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ a ∈ X, ∀ r s : ℝ,
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card →
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card →
    r = s) →
  (∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
  (50 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card ≤ 8658 ∧
   13320 + 50 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card ≤
    4 * ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card)

/-- Parallelograms: every four-set that is a fan four-cycle at some vertex has at least four
ordered pairs of distinct faces with equal circumradius. -/
def H2 : Prop := ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
  ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card

/-- Incidences: with `P` fan four-cycles and `I` pairs `(apex, fan four-cycle)`, either
`I ≤ 31 P` or `I ≤ 33 min(P,153) + 9 (P - min(P,153))`. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
    31 * ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ∨
  ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
    33 * min ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card 153 +
    9 * (((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card - 153)

theorem main : H1 → H2 → H3 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1.H2 := by
  intro count para inc X size gp _ uniq _ _ _
  rcases count X size gp uniq with h | ⟨hM, hI⟩
  · exact h
  · have hP := para X gp
    exfalso
    rcases inc X size gp with h | h <;> omega

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1
end RedScope

namespace ChildH1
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
    2 * Ea.card + 3 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 1260 +
      2 * ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card +
      4 * (((X.erase a).powersetCard 4).filter (fun Q => OMA.FanCount.cycC c a Q)).card := by
  set G := ((X.powersetCard 3).filter (a ∈ ·)) with hG
  have G3 : ∀ g ∈ G, g ∈ X.powersetCard 3 ∧ a ∈ g := fun g hg => mem_filter.mp hg
  have Gcard : G.card = 630 := by
    have e : G = (X.powersetCard 3).filter ({a} ⊆ ·) := by
      rw [hG]; exact filter_congr (fun T _ => singleton_subset_iff.symm)
    rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
      card_singleton]; decide
  have Ale : ∀ g ∈ G, (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ 2 := by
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
  have step1 : ∀ g ∈ G, (Eg g).card + (W g).card + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ (N g).card := by
    intro g hg
    obtain ⟨g3, ag⟩ := G3 g hg
    have splitN := card_filter_add_card_filter_not (s := N g) (fun q => (g ∩ q).card = 2)
    have splitM := card_filter_add_card_filter_not
      (s := (N g).filter (fun q => ¬ (g ∩ q).card = 2))
      (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
    have hA : (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ ((N g).filter (fun q => (g ∩ q).card = 2)).card := by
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
  have step5' : ∀ g ∈ G, (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ 1 + (if (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) +
      (if 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) := by
    intro g hg
    have := Ale g hg
    by_cases hg2 : (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
    · rw [if_pos hg2, if_neg (fun h => h.2 hg2)]; omega
    · rw [if_neg hg2]
      by_cases h2 : 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card
      · rw [if_pos ⟨h2, hg2⟩]; omega
      · rw [if_neg (fun h => h2 h.1)]; omega
  have s5 := sum_le_sum step5'
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, Gcard] at s5
  have htri : (∑ g ∈ G, if 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) =
      (G.filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := (card_filter _ _).symm
  have s1 := sum_le_sum step1
  simp only [sum_add_distrib] at s1
  have hN : ∀ g ∈ G, (N g).card = (G.filter (fun q => c q = c g)).card - 1 := by
    intro g hg
    exact card_erase_of_mem (mem_filter.mpr ⟨hg, rfl⟩ : g ∈ G.filter (fun q => c q = c g))
  rw [sum_congr rfl hN] at s1
  simp only [← hG] at *
  have hgood : (∑ g ∈ G, if (∃ w₁ ∈ G.filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)), ∃ w₂ ∈ G.filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) =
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
    (exb : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤ 31968) :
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
  have vb : ∀ a ∈ X, 2 * (Ea a).card + 2 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 630 +
      ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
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
  have vb4 : ∀ a ∈ X, 2 * (Ea a).card + 3 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 1260 +
      2 * ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card +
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
  have sumA : 2 * (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card ≤ ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card := by
    have step (a : α) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card =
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
  have sumN : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (11 + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
          sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      ≤ 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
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
theorem solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1.H1 := by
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
end ChildH1

namespace ChildH2
-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1
-- Credit: @bnb9001
-- Reused code: chord_sum is copied from the n_five_le.R1.H3.R1 reduction; the radius colouring
-- comes from n_five_le.R1.H3.R3 (@ivillar #4882, @Genbox #1550).

/-! # A fan four-cycle is a parallelogram

If the triangles `a b₁ b₂`, `a b₂ b₃`, `a b₃ b₄`, `a b₄ b₁` have a common circumradius `r`, write
`oᵢ` for their centres. Two circles of radius `r` through `a` and `bᵢ` are swapped by the point
reflection in the midpoint of `a bᵢ`, so the sum of their centres is `a + bᵢ` (`chord_sum`).
Adding the four relations gives `b₁ + b₃ = b₂ + b₄`. The point reflection `y ↦ b₁ + b₃ - y` then
maps the face `b₁ b₂ b₃` onto `b₃ b₄ b₁` and `b₂ b₃ b₄` onto `b₄ b₁ b₂`, so these two pairs of faces
have equal circumradii. General position supplies the four circumcircles and keeps the four
centres apart (two equal centres would put four points on a circle). -/

namespace OMA.FanCycleH2
open Finset EuclideanGeometry Erdos827
open scoped Classical

theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

theorem reflect_circle (p q : ℝ²) {S S' : Finset ℝ²} (hS : ∀ y ∈ S', p + q - y ∈ S) (s : ℝ) :
    OnCircleOfRadius S s → OnCircleOfRadius S' s := by
  rintro ⟨o, ho⟩
  refine ⟨p + q - o, fun y hy => ?_⟩
  have := ho _ (hS y hy)
  rw [← this, dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1
  abel

theorem distinct4 {b₁ b₂ b₃ b₄ : ℝ²} (h : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : ℝ²) : ({x, y, z} : Finset ℝ²).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

/-- Two circles of the same radius through three common points of a set in general position,
together with a fourth point, would put four points on a circle. -/
theorem centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

theorem fan_parallelogram {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  -- o₁ (a b₁ b₂) vs o₂ (a b₄ b₁): points a b₂ b₁ b₄
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  -- o₁ (a b₁ b₂) vs o₃ (a b₂ b₃)
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  -- o₂ (a b₄ b₁) vs o₄ (a b₃ b₄)
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  -- o₃ (a b₂ b₃) vs o₄ (a b₃ b₄)
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
    rw [hb, hc, hd, he]; abel
  have k := congrArg (fun z => z - (a + a)) this
  have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
  have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
  change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
  rw [l, m] at k
  exact k

end OMA.FanCycleH2

open Finset EuclideanGeometry Erdos827 OMA.FanCycleH2 in
theorem solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1.H2 := by
  classical
  intro X gp
  obtain ⟨c, track, -⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have hNF := gp.2
  apply card_le_card
  intro Q hQ
  obtain ⟨hQ4, a, ha, haQ, r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := mem_filter.mp hQ
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
  refine mem_filter.mpr ⟨hQ4, ?_⟩
  have d := distinct4 Q4
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  have par := fan_parallelogram hNF ha h₁ h₂ h₃ h₄ a1 a2 a3 a4
    ⟨d12, d13, d14, d23, d24, d34⟩ c12 c23 c34 c41
  obtain ⟨F1, hF1⟩ : ∃ F : Finset ℝ², F = {b₁, b₂, b₃} := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : Finset ℝ², F = {b₂, b₃, b₄} := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F : Finset ℝ², F = {b₃, b₄, b₁} := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F : Finset ℝ², F = {b₄, b₁, b₂} := ⟨_, rfl⟩
  have face (F : Finset ℝ²) (x y z : ℝ²) (hF : F = {x, y, z}) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) (hx : x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²))
      (hy : y ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²)) (hz : z ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²)) :
      F ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3 ∧ OnCircleOfRadius F (c F) := by
    have sub : F ⊆ {b₁, b₂, b₃, b₄} := by
      rw [hF]; intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have c3 : F.card = 3 := by rw [hF]; exact card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
    exact ⟨mem_powersetCard.mpr ⟨sub, c3⟩, (track F (sub.trans QX) c3 (c F)).mp rfl⟩
  obtain ⟨m1, o1⟩ := face F1 b₁ b₂ b₃ hF1 d12 d13 d23 (by simp) (by simp) (by simp)
  obtain ⟨m2, o2⟩ := face F2 b₂ b₃ b₄ hF2 d23 d24 d34 (by simp) (by simp) (by simp)
  obtain ⟨m3, -⟩ := face F3 b₃ b₄ b₁ hF3 d34 d13.symm d14.symm (by simp) (by simp) (by simp)
  obtain ⟨m4, -⟩ := face F4 b₄ b₁ b₂ hF4 d14.symm d24.symm d12 (by simp) (by simp) (by simp)
  have e2 : b₁ + b₃ - b₂ = b₄ := by rw [par]; abel
  have e4 : b₁ + b₃ - b₄ = b₂ := by rw [par]; abel
  have e1 : b₁ + b₃ - b₁ = b₃ := by abel
  have e3 : b₁ + b₃ - b₃ = b₁ := by abel
  have o3 : OnCircleOfRadius F3 (c F1) := by
    apply reflect_circle b₁ b₃ _ _ o1
    intro y hy
    rw [hF3] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e3]; simp [hF1]
    · rw [e4]; simp [hF1]
    · rw [e1]; simp [hF1]
  have o4 : OnCircleOfRadius F4 (c F2) := by
    apply reflect_circle b₁ b₃ _ _ o2
    intro y hy
    rw [hF4] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e4]; simp [hF2]
    · rw [e1]; simp [hF2]
    · rw [e2]; simp [hF2]
  have n12 : F1 ≠ F2 := fun e => by
    have : b₁ ∈ F2 := by rw [← e, hF1]; simp
    rw [hF2] at this; simp only [mem_insert, mem_singleton] at this; tauto
  have n13 : F1 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e, hF1]; simp
    rw [hF3] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d23 h
    · exact d24 h
    · exact d12 h.symm
  have n14 : F1 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e, hF1]; simp
    rw [hF4] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d34 h
    · exact d13 h.symm
    · exact d23 h.symm
  have n23 : F2 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e, hF2]; simp
    rw [hF3] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d23 h
    · exact d24 h
    · exact d12 h.symm
  have n24 : F2 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e, hF2]; simp
    rw [hF4] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d34 h
    · exact d13 h.symm
    · exact d23 h.symm
  have n34 : F3 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e, hF3]; simp
    rw [hF4] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d34 h
    · exact d13 h.symm
    · exact d23 h.symm
  have sub : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)) ⊆
      ((({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3 ×ˢ
        ({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m1, m3⟩, n13.symm, c F1, o1, o3⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m3, m1⟩, n13, c F1, o3, o1⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m2, m4⟩, n24.symm, c F2, o2, o4⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m4, m2⟩, n24, c F2, o4, o2⟩
  have c4 : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · intro h; exact n24 (Prod.ext_iff.mp h).1
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n23 h.1.symm, fun h => n34 h.1⟩
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n13 h.1, fun h => n12 h.1, fun h => n14 h.1⟩
  have := card_le_card sub
  omega
end ChildH2

namespace ChildH3
-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1
-- Credit: @bnb9001
-- Reused code: chord_sum and reflected_dist are copied from the n_five_le.R1.H3.R1 reduction;
-- distinct4, centres_ne and the centre bookkeeping follow the H2 step of the same reduction.

/-! # Incidences of fan four-cycles: every apex lies on the rectangular hyperbola through `Q`

Let `Q = {b₁, b₂, b₃, b₄}` be a fan four-cycle at `a` and `M = b₁ + b₂ + b₃ + b₄`. With centres
`oᵢ` of the four circles, `chord_sum` gives `bᵢ = o_{i-1} + o_i - a`, hence `b₁ + b₃ = b₂ + b₄`, and
a single `linear_combination` of the relations `|oᵢ - a|² = r²` shows that the complex squares of
`4a - M`, `4b₁ - M`, `4b₂ - M` are collinear (`apex_geom`). So `a` lies on the conic `cf` (the
rectangular hyperbola through the four vertices, centred at `M / 4`), and so do the vertices.

* `conic_unique`: five points with no three collinear lie on at most one conic up to scaling
  (a conic through three points of a line and three non-collinear points off it is zero).
* `same_centre`: proportional hyperbola conics have the same centre.
* `key`: if `Q₀` has at least `32` apexes then all but one point of the set lies on its conic, so a
  fan four-cycle `Q` with at least `10` apexes shares five points with it and has the same centre.
* `centre_count`: the four-cycles with a given centre are unions of two of the at most `18`
  disjoint pairs with that midpoint, so there are at most `C(18,2) = 153` of them.

Hence `I ≤ 31 P`, or `I ≤ 33 * min(P,153) + 9 * (P - min(P,153))`. -/

namespace OMA.FanHyperbola
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

theorem distinct4 {b₁ b₂ b₃ b₄ : ℝ²} (h : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : ℝ²) : ({x, y, z} : Finset ℝ²).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

theorem centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma coord_of_sum {a b p q : ℝ²} (h : a + b = p + q) (i : Fin 2) : b i = p i + q i - a i := by
  have := congrArg (fun z : ℝ² => z i) h
  simp only [PiLp.add_apply] at this
  linarith

/-- First coordinate of the complex square of `4 x - M`. -/
noncomputable def sqx (M x : ℝ²) : ℝ := (4 * x 0 - M 0) ^ 2 - (4 * x 1 - M 1) ^ 2
/-- Second coordinate of the complex square of `4 x - M`. -/
noncomputable def sqy (M x : ℝ²) : ℝ := 2 * (4 * x 0 - M 0) * (4 * x 1 - M 1)
/-- Collinearity of the squares of `4a - M`, `4x - M`, `4y - M`. -/
noncomputable def colz (M a x y : ℝ²) : ℝ :=
  (sqx M x - sqx M a) * (sqy M y - sqy M a) - (sqy M x - sqy M a) * (sqx M y - sqx M a)

theorem core (a0 a1 p1 p2 p3 p4 q1 q2 q3 q4 r : ℝ)
    (h1 : (p1 - a0) ^ 2 + (q1 - a1) ^ 2 = r ^ 2)
    (h2 : (p2 - a0) ^ 2 + (q2 - a1) ^ 2 = r ^ 2)
    (h3 : (p3 - a0) ^ 2 + (q3 - a1) ^ 2 = r ^ 2)
    (h4 : (p4 - a0) ^ 2 + (q4 - a1) ^ 2 = r ^ 2) (M0 M1 : ℝ)
    (hM0 : M0 = (p1 + p2 - a0) + (p1 + p3 - a0) + (p3 + p4 - a0) + (p2 + p4 - a0))
    (hM1 : M1 = (q1 + q2 - a1) + (q1 + q3 - a1) + (q3 + q4 - a1) + (q2 + q4 - a1)) :
    (((4 * (p1 + p2 - a0) - M0) ^ 2 - (4 * (q1 + q2 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) *
      (2 * (4 * (p1 + p3 - a0) - M0) * (4 * (q1 + q3 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) -
    (2 * (4 * (p1 + p2 - a0) - M0) * (4 * (q1 + q2 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) *
      (((4 * (p1 + p3 - a0) - M0) ^ 2 - (4 * (q1 + q3 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) = 0 := by
  subst hM0 hM1
  linear_combination
    (-256 * (2*a0*q2 - 2*a0*q3 - 2*a1*p2 + 2*a1*p3 + p2*q3 + p2*q4 - p3*q2 - p3*q4
      - p4*q2 + p4*q3)) * h1
    + (-256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q3 + p1*q4 - p3*q1 + p3*q4
      - p4*q1 - p4*q3)) * h2
    + (256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q2 + p1*q4 - p2*q1 + p2*q4
      - p4*q1 - p4*q2)) * h3
    + (-256 * (-2*a0*q2 + 2*a0*q3 + 2*a1*p2 - 2*a1*p3 + p1*q2 - p1*q3 - p2*q1 - p2*q3
      + p3*q1 + p3*q2)) * h4

/-- A fan four-cycle `b₁ b₂ b₃ b₄` at `a` is a parallelogram, and `a` lies on its rectangular
hyperbola: with `M = b₁ + b₂ + b₃ + b₄`, the squares of `4a - M`, `4b₁ - M`, `4b₂ - M` are
collinear. -/
theorem apex_geom {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ ∧ colz (b₁ + b₂ + b₃ + b₄) a b₁ b₂ = 0 := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  refine ⟨?_, ?_⟩
  · have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
      rw [hb, hc, hd, he]; abel
    have k := congrArg (fun z => z - (a + a)) this
    have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
    have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
    change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
    rw [l, m] at k
    exact k
  · have sq (o : ℝ²) (h : dist a o = r) : (o 0 - a 0) ^ 2 + (o 1 - a 1) ^ 2 = r ^ 2 := by
      rw [← h, dist_comm, dist_sq]
    have K := core (a 0) (a 1) (o₁ 0) (o₂ 0) (o₃ 0) (o₄ 0) (o₁ 1) (o₂ 1) (o₃ 1) (o₄ 1) r
      (sq o₁ (k₁ a (by simp))) (sq o₂ (k₂ a (by simp))) (sq o₃ (k₃ a (by simp)))
      (sq o₄ (k₄ a (by simp))) ((b₁ + b₂ + b₃ + b₄) 0) ((b₁ + b₂ + b₃ + b₄) 1)
      (by simp only [PiLp.add_apply]; rw [coord_of_sum hb 0, coord_of_sum hc 0,
        coord_of_sum he 0, coord_of_sum hd 0])
      (by simp only [PiLp.add_apply]; rw [coord_of_sum hb 1, coord_of_sum hc 1,
        coord_of_sum he 1, coord_of_sum hd 1])
    simp only [colz, sqx, sqy]
    rw [coord_of_sum hb 0, coord_of_sum hb 1, coord_of_sum hc 0, coord_of_sum hc 1]
    linear_combination K


/-- Collinearity determinant of three planar points. -/
def col3 (Z0 Z1 U0 U1 W0 W1 : ℝ) : ℝ := (U0 - Z0) * (W1 - Z1) - (U1 - Z1) * (W0 - Z0)

lemma col3_rep {Z0 Z1 U0 U1 W0 W1 X0 X1 Y0 Y1 : ℝ} (h : col3 Z0 Z1 U0 U1 W0 W1 = 0)
    (hX : (X0 = U0 ∧ X1 = U1) ∨ (X0 = W0 ∧ X1 = W1))
    (hY : (Y0 = U0 ∧ Y1 = U1) ∨ (Y0 = W0 ∧ Y1 = W1)) : col3 Z0 Z1 X0 X1 Y0 Y1 = 0 := by
  simp only [col3] at h ⊢
  rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ring
  · exact h
  · linear_combination -h
  · ring

lemma col3_vert {U0 U1 W0 W1 Z0 Z1 X0 X1 Y0 Y1 : ℝ}
    (hZ : (Z0 = U0 ∧ Z1 = U1) ∨ (Z0 = W0 ∧ Z1 = W1))
    (hX : (X0 = U0 ∧ X1 = U1) ∨ (X0 = W0 ∧ X1 = W1))
    (hY : (Y0 = U0 ∧ Y1 = U1) ∨ (Y0 = W0 ∧ Y1 = W1)) : col3 Z0 Z1 X0 X1 Y0 Y1 = 0 := by
  simp only [col3]
  rcases hZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

lemma colz_eq (M a x y : ℝ²) :
    colz M a x y = col3 (sqx M a) (sqy M a) (sqx M x) (sqy M x) (sqx M y) (sqy M y) := by
  simp only [colz, col3]

/-- In a parallelogram the four vertices have only two squares. -/
lemma sq_rep {b₁ b₂ b₃ b₄ : ℝ²} (par : b₁ + b₃ = b₂ + b₄) :
    ∀ x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²),
      (sqx (b₁ + b₂ + b₃ + b₄) x = sqx (b₁ + b₂ + b₃ + b₄) b₁ ∧
        sqy (b₁ + b₂ + b₃ + b₄) x = sqy (b₁ + b₂ + b₃ + b₄) b₁) ∨
      (sqx (b₁ + b₂ + b₃ + b₄) x = sqx (b₁ + b₂ + b₃ + b₄) b₂ ∧
        sqy (b₁ + b₂ + b₃ + b₄) x = sqy (b₁ + b₂ + b₃ + b₄) b₂) := by
  have p0 := congrArg (fun z : ℝ² => z 0) par
  have p1 := congrArg (fun z : ℝ² => z 1) par
  simp only [PiLp.add_apply] at p0 p1
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  simp only [sqx, sqy, PiLp.add_apply]
  rcases hx with rfl | rfl | rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · left
    have e0 : 4 * x 0 - (b₁ 0 + b₂ 0 + x 0 + b₄ 0) = -(4 * b₁ 0 - (b₁ 0 + b₂ 0 + x 0 + b₄ 0)) := by
      linarith
    have e1 : 4 * x 1 - (b₁ 1 + b₂ 1 + x 1 + b₄ 1) = -(4 * b₁ 1 - (b₁ 1 + b₂ 1 + x 1 + b₄ 1)) := by
      linarith
    rw [e0, e1]; constructor <;> ring
  · right
    have e0 : 4 * x 0 - (b₁ 0 + b₂ 0 + b₃ 0 + x 0) = -(4 * b₂ 0 - (b₁ 0 + b₂ 0 + b₃ 0 + x 0)) := by
      linarith
    have e1 : 4 * x 1 - (b₁ 1 + b₂ 1 + b₃ 1 + x 1) = -(4 * b₂ 1 - (b₁ 1 + b₂ 1 + b₃ 1 + x 1)) := by
      linarith
    rw [e0, e1]; constructor <;> ring

lemma sum4 {b₁ b₂ b₃ b₄ : ℝ²} (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄) :
    ∑ z ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²), z = b₁ + b₂ + b₃ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  rw [sum_insert (by simp [d12, d13, d14]), sum_insert (by simp [d23, d24]),
    sum_pair d34]
  abel

/-- Apexes and vertices of a fan four-cycle lie on its hyperbola, in label-free form. -/
theorem on_hyp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) {a : ℝ²} (ha : a ∈ X) (haQ : a ∉ Q)
    (hc : ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧
      OnCircleOfRadius {a, b₂, b₃} r ∧ OnCircleOfRadius {a, b₃, b₄} r ∧
      OnCircleOfRadius {a, b₄, b₁} r) :
    (∀ x ∈ Q, ∀ y ∈ Q, colz (∑ z ∈ Q, z) a x y = 0) ∧
    (∀ v ∈ Q, ∀ x ∈ Q, ∀ y ∈ Q, colz (∑ z ∈ Q, z) v x y = 0) := by
  obtain ⟨r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := hc
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, col⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  rw [sum4 d]
  have rep := sq_rep par
  refine ⟨fun x hx y hy => ?_, fun v hv x hx y hy => ?_⟩
  · rw [colz_eq] at col ⊢
    exact col3_rep col (rep x hx) (rep y hy)
  · rw [colz_eq]
    exact col3_vert (rep v hv) (rep x hx) (rep y hy)

/-- Value of the conic with coefficients `h` at `(x, y)`. -/
def ev (h : Fin 6 → ℝ) (x y : ℝ) : ℝ :=
  h 0 * x ^ 2 + h 1 * x * y + h 2 * y ^ 2 + h 3 * x + h 4 * y + h 5

lemma coeffs_zero (h : Fin 6 → ℝ) (H : ∀ x y, ev h x y = 0) : ∀ i, h i = 0 := by
  have e00 := H 0 0
  have e10 := H 1 0
  have em0 := H (-1) 0
  have e01 := H 0 1
  have e0m := H 0 (-1)
  have e11 := H 1 1
  simp only [ev] at e00 e10 em0 e01 e0m e11
  intro i
  fin_cases i <;> simp <;> nlinarith

/-- A conic through three points of a line (`p`, `p + d`, `p + 2 d`) and through three
non-collinear points off that line is the zero conic. -/
theorem line_kill (h : Fin 6 → ℝ) (p0 p1 d0 d1 : ℝ) (hd : d0 ^ 2 + d1 ^ 2 ≠ 0)
    (e0 : ev h p0 p1 = 0) (e1 : ev h (p0 + d0) (p1 + d1) = 0)
    (e2 : ev h (p0 + 2 * d0) (p1 + 2 * d1) = 0)
    (u0 u1 v0 v1 w0 w1 : ℝ)
    (lu : d0 * (u1 - p1) - d1 * (u0 - p0) ≠ 0) (lv : d0 * (v1 - p1) - d1 * (v0 - p0) ≠ 0)
    (lw : d0 * (w1 - p1) - d1 * (w0 - p0) ≠ 0)
    (hu : ev h u0 u1 = 0) (hv : ev h v0 v1 = 0) (hw : ev h w0 w1 = 0)
    (ncol : (v0 - u0) * (w1 - u1) - (v1 - u1) * (w0 - u0) ≠ 0) : ∀ i, h i = 0 := by
  set L := (2 * h 0 * p0 + h 1 * p1 + h 3) * d0 + (h 1 * p0 + 2 * h 2 * p1 + h 4) * d1 with hL
  set K := h 0 * d0 ^ 2 + h 1 * d0 * d1 + h 2 * d1 ^ 2 with hK
  have i1 : ev h (p0 + d0) (p1 + d1) = ev h p0 p1 + L + K := by simp only [ev, hL, hK]; ring
  have i2 : ev h (p0 + 2 * d0) (p1 + 2 * d1) = ev h p0 p1 + 2 * L + 4 * K := by
    simp only [ev, hL, hK]; ring
  have L0 : L = 0 := by linarith
  have K0 : K = 0 := by linarith
  set M0 := (2 * h 0 * p0 + h 1 * p1 + h 3) * (-d1) + (h 1 * p0 + 2 * h 2 * p1 + h 4) * d0
  set M1 := -2 * h 0 * d0 * d1 + h 1 * (d0 ^ 2 - d1 ^ 2) + 2 * h 2 * d0 * d1
  set M2 := h 0 * d1 ^ 2 - h 1 * d0 * d1 + h 2 * d0 ^ 2
  set N := d0 ^ 2 + d1 ^ 2 with hN
  have ident : ∀ z0 z1 : ℝ, N ^ 2 * ev h z0 z1 = N ^ 2 * ev h p0 p1 +
      N * ((z0 - p0) * d0 + (z1 - p1) * d1) * L + ((z0 - p0) * d0 + (z1 - p1) * d1) ^ 2 * K +
      (d0 * (z1 - p1) - d1 * (z0 - p0)) *
        (N * M0 + M1 * ((z0 - p0) * d0 + (z1 - p1) * d1) + M2 * (d0 * (z1 - p1) - d1 * (z0 - p0))) := by
    intro z0 z1
    simp only [ev, hL, hK, hN, M0, M1, M2]
    ring
  set c1 := M1 * d0 - M2 * d1
  set c2 := M1 * d1 + M2 * d0
  set c0 := N * M0 - M1 * (p0 * d0 + p1 * d1) + M2 * (d1 * p0 - d0 * p1)
  have mform : ∀ z0 z1 : ℝ, N * M0 + M1 * ((z0 - p0) * d0 + (z1 - p1) * d1) +
      M2 * (d0 * (z1 - p1) - d1 * (z0 - p0)) = c0 + c1 * z0 + c2 * z1 := by
    intro z0 z1; simp only [c0, c1, c2]; ring
  have mz : ∀ z0 z1 : ℝ, ev h z0 z1 = 0 → d0 * (z1 - p1) - d1 * (z0 - p0) ≠ 0 →
      c0 + c1 * z0 + c2 * z1 = 0 := by
    intro z0 z1 hz hl
    have := ident z0 z1
    rw [hz, e0, L0, K0, mform] at this
    have : (d0 * (z1 - p1) - d1 * (z0 - p0)) * (c0 + c1 * z0 + c2 * z1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hl
    · exact h'
  have mu := mz u0 u1 hu lu
  have mv := mz v0 v1 hv lv
  have mw := mz w0 w1 hw lw
  have c1z : c1 = 0 := by
    have : c1 * ((v0 - u0) * (w1 - u1) - (v1 - u1) * (w0 - u0)) = 0 := by
      linear_combination (w1 - u1) * mv - (v1 - u1) * mw + (v1 - w1) * mu
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' ncol
  have c2z : c2 = 0 := by
    have : c2 * ((v0 - u0) * (w1 - u1) - (v1 - u1) * (w0 - u0)) = 0 := by
      linear_combination -(w0 - u0) * mv + (v0 - u0) * mw + (w0 - v0) * mu
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' ncol
  have c0z : c0 = 0 := by rw [c1z, c2z] at mu; linarith
  apply coeffs_zero
  intro z0 z1
  have := ident z0 z1
  rw [e0, L0, K0, mform, c0z, c1z, c2z] at this
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have : N ^ 2 * ev h z0 z1 = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hN2
  · exact h'

/-- Collinearity determinant of three planar points. -/
def cr3 (a0 a1 b0 b1 c0 c1 : ℝ) : ℝ := (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)

/-- Five points with no three collinear lie on at most one conic (up to scaling). -/
theorem conic_unique (f g : Fin 6 → ℝ) (hf : ∃ i, f i ≠ 0)
    (x : Fin 5 → ℝ) (y : Fin 5 → ℝ)
    (ncol : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → cr3 (x i) (y i) (x j) (y j) (x k) (y k) ≠ 0)
    (fz : ∀ i, ev f (x i) (y i) = 0) (gz : ∀ i, ev g (x i) (y i) = 0) :
    ∃ l : ℝ, ∀ i, g i = l * f i := by
  have nc (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) := ncol i j k hij hik hjk
  have d0 : (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 ≠ 0 := by
    intro h
    have hx : x 1 - x 0 = 0 := by nlinarith [sq_nonneg (x 1 - x 0), sq_nonneg (y 1 - y 0)]
    have hy : y 1 - y 0 = 0 := by nlinarith [sq_nonneg (x 1 - x 0), sq_nonneg (y 1 - y 0)]
    apply nc 0 1 2 (by decide) (by decide) (by decide)
    simp only [cr3]; rw [hx, hy]; ring
  have off (k : Fin 5) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
      (x 1 - x 0) * (y k - y 0) - (y 1 - y 0) * (x k - x 0) ≠ 0 := by
    have := nc 0 1 k (by decide) (Ne.symm hk0) (Ne.symm hk1)
    simpa [cr3] using this
  have n234 := nc 2 3 4 (by decide) (by decide) (by decide)
  simp only [cr3] at n234
  have e1 (h : Fin 6 → ℝ) (hz : ev h (x 1) (y 1) = 0) :
      ev h (x 0 + (x 1 - x 0)) (y 0 + (y 1 - y 0)) = 0 := by
    rw [show x 0 + (x 1 - x 0) = x 1 by ring, show y 0 + (y 1 - y 0) = y 1 by ring]; exact hz
  by_cases hs : ev f (x 0 + 2 * (x 1 - x 0)) (y 0 + 2 * (y 1 - y 0)) = 0
  · exfalso
    obtain ⟨i, hi⟩ := hf
    exact hi (line_kill f (x 0) (y 0) (x 1 - x 0) (y 1 - y 0) d0 (fz 0) (e1 f (fz 1)) hs
      (x 2) (y 2) (x 3) (y 3) (x 4) (y 4) (off 2 (by decide) (by decide))
      (off 3 (by decide) (by decide)) (off 4 (by decide) (by decide)) (fz 2) (fz 3) (fz 4)
      n234 i)
  · set sf := ev f (x 0 + 2 * (x 1 - x 0)) (y 0 + 2 * (y 1 - y 0))
    set sg := ev g (x 0 + 2 * (x 1 - x 0)) (y 0 + 2 * (y 1 - y 0))
    let h : Fin 6 → ℝ := fun i => sf * g i - sg * f i
    have evh : ∀ a b, ev h a b = sf * ev g a b - sg * ev f a b := by
      intro a b; simp only [ev, h]; ring
    have hz : ∀ i, ev h (x i) (y i) = 0 := by intro i; rw [evh, fz, gz]; ring
    have hs2 : ev h (x 0 + 2 * (x 1 - x 0)) (y 0 + 2 * (y 1 - y 0)) = 0 := by
      rw [evh]; simp only [sf, sg]; ring
    have K := line_kill h (x 0) (y 0) (x 1 - x 0) (y 1 - y 0) d0 (hz 0) (e1 h (hz 1)) hs2
      (x 2) (y 2) (x 3) (y 3) (x 4) (y 4) (off 2 (by decide) (by decide))
      (off 3 (by decide) (by decide)) (off 4 (by decide) (by decide)) (hz 2) (hz 3) (hz 4) n234
    refine ⟨sg / sf, fun i => ?_⟩
    have := K i
    simp only [h] at this
    field_simp
    linarith


/-- Coefficients of the hyperbola `col3 (sq a) U W = 0` as a conic in `a`. -/
noncomputable def cf (M : ℝ²) (U0 U1 W0 W1 : ℝ) : Fin 6 → ℝ :=
  ![16 * (U1 - W1), 32 * (W0 - U0), -16 * (U1 - W1),
    -8 * (U1 - W1) * M 0 - 8 * (W0 - U0) * M 1, 8 * (U1 - W1) * M 1 - 8 * (W0 - U0) * M 0,
    (U0 * W1 - U1 * W0) + (U1 - W1) * (M 0 ^ 2 - M 1 ^ 2) + 2 * (W0 - U0) * M 0 * M 1]

lemma ev_cf (M a : ℝ²) (U0 U1 W0 W1 : ℝ) :
    ev (cf M U0 U1 W0 W1) (a 0) (a 1) = col3 (sqx M a) (sqy M a) U0 U1 W0 W1 := by
  simp [ev, cf, col3, sqx, sqy]
  ring

/-- The hyperbola of a parallelogram is a genuine conic. -/
lemma nondeg {b₁ b₂ b₃ b₄ : ℝ²} (par : b₁ + b₃ = b₂ + b₄) (d12 : b₁ ≠ b₂) (d23 : b₂ ≠ b₃) :
    (sqy (b₁ + b₂ + b₃ + b₄) b₁ - sqy (b₁ + b₂ + b₃ + b₄) b₂) ^ 2 +
      (sqx (b₁ + b₂ + b₃ + b₄) b₂ - sqx (b₁ + b₂ + b₃ + b₄) b₁) ^ 2 ≠ 0 := by
  have p0 := congrArg (fun z : ℝ² => z 0) par
  have p1 := congrArg (fun z : ℝ² => z 1) par
  simp only [PiLp.add_apply] at p0 p1
  have e4 : b₄ 0 = b₁ 0 + b₃ 0 - b₂ 0 := by linarith
  have f4 : b₄ 1 = b₁ 1 + b₃ 1 - b₂ 1 := by linarith
  have iden : (sqy (b₁ + b₂ + b₃ + b₄) b₁ - sqy (b₁ + b₂ + b₃ + b₄) b₂) ^ 2 +
      (sqx (b₁ + b₂ + b₃ + b₄) b₂ - sqx (b₁ + b₂ + b₃ + b₄) b₁) ^ 2 =
      256 * ((b₁ 0 - b₂ 0) ^ 2 + (b₁ 1 - b₂ 1) ^ 2) * ((b₂ 0 - b₃ 0) ^ 2 + (b₂ 1 - b₃ 1) ^ 2) := by
    simp only [sqx, sqy, PiLp.add_apply]
    rw [e4, f4]
    ring
  rw [iden]
  have n1 : (b₁ 0 - b₂ 0) ^ 2 + (b₁ 1 - b₂ 1) ^ 2 ≠ 0 := by
    intro h
    apply d12
    apply ext2
    · nlinarith [sq_nonneg (b₁ 0 - b₂ 0), sq_nonneg (b₁ 1 - b₂ 1)]
    · nlinarith [sq_nonneg (b₁ 0 - b₂ 0), sq_nonneg (b₁ 1 - b₂ 1)]
  have n2 : (b₂ 0 - b₃ 0) ^ 2 + (b₂ 1 - b₃ 1) ^ 2 ≠ 0 := by
    intro h
    apply d23
    apply ext2
    · nlinarith [sq_nonneg (b₂ 0 - b₃ 0), sq_nonneg (b₂ 1 - b₃ 1)]
    · nlinarith [sq_nonneg (b₂ 0 - b₃ 0), sq_nonneg (b₂ 1 - b₃ 1)]
  positivity

/-- Proportional hyperbola conics have the same centre. -/
lemma same_centre (M N : ℝ²) (U0 U1 W0 W1 U0' U1' W0' W1' l : ℝ)
    (hp : ∀ i, cf N U0' U1' W0' W1' i = l * cf M U0 U1 W0 W1 i)
    (nd : (U1 - W1) ^ 2 + (W0 - U0) ^ 2 ≠ 0) (nd' : (U1' - W1') ^ 2 + (W0' - U0') ^ 2 ≠ 0) :
    N = M := by
  have e0 := hp 0
  have e1 := hp 1
  have e3 := hp 3
  have e4 := hp 4
  simp [cf] at e0 e1 e3 e4
  set α := U1 - W1
  set β := W0 - U0
  have hα : U1' - W1' = l * α := by linarith
  have hβ : W0' - U0' = l * β := by linarith
  have hl : l ≠ 0 := by
    intro h; apply nd'; rw [hα, hβ, h]; ring
  have A : l * (α * (N 0 - M 0) + β * (N 1 - M 1)) = 0 := by
    rw [hα, hβ] at e3; linear_combination (-1/8) * e3
  have B : l * (α * (N 1 - M 1) - β * (N 0 - M 0)) = 0 := by
    rw [hα, hβ] at e4; linear_combination (1/8) * e4
  have A' : α * (N 0 - M 0) + β * (N 1 - M 1) = 0 := by
    rcases mul_eq_zero.mp A with h | h
    · exact absurd h hl
    · exact h
  have B' : α * (N 1 - M 1) - β * (N 0 - M 0) = 0 := by
    rcases mul_eq_zero.mp B with h | h
    · exact absurd h hl
    · exact h
  have C0 : (α ^ 2 + β ^ 2) * (N 0 - M 0) = 0 := by linear_combination α * A' - β * B'
  have C1 : (α ^ 2 + β ^ 2) * (N 1 - M 1) = 0 := by linear_combination β * A' + α * B'
  apply ext2
  · rcases mul_eq_zero.mp C0 with h | h
    · exact absurd h nd
    · linarith
  · rcases mul_eq_zero.mp C1 with h | h
    · exact absurd h nd
    · linarith


lemma collinear_of_cr3 {v w x : ℝ²} (hvw : v ≠ w)
    (h : (w 0 - v 0) * (x 1 - v 1) - (w 1 - v 1) * (x 0 - v 0) = 0) :
    Collinear ℝ ({v, w, x} : Set ℝ²) := by
  rw [collinear_iff_of_mem (p₀ := v) (by simp)]
  refine ⟨w - v, ?_⟩
  have A : 0 < (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 := by
    rcases eq_or_ne (w 0 - v 0) 0 with h0 | h0
    · have h1 : w 1 - v 1 ≠ 0 := fun h1 => hvw (ext2 (by linarith) (by linarith)).symm
      positivity
    · positivity
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · set N := (p 0 - v 0) * (w 0 - v 0) + (p 1 - v 1) * (w 1 - v 1) with hN
    set A' := (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 with hA'
    have key0 : (p 0 - v 0) * A' = N * (w 0 - v 0) := by
      rw [hN, hA']; linear_combination (-(w 1 - v 1)) * h
    have key1 : (p 1 - v 1) * A' = N * (w 1 - v 1) := by
      rw [hN, hA']; linear_combination (w 0 - v 0) * h
    refine ⟨N / A', ?_⟩
    apply ext2
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have : N / A' * (w 0 - v 0) = p 0 - v 0 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key0]
      linarith
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have : N / A' * (w 1 - v 1) = p 1 - v 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key1]
      linarith

/-- `Q` is a fan four-cycle at `a`. -/
def cycP (a : ℝ²) (Q : Finset ℝ²) : Prop :=
  ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧
    OnCircleOfRadius {a, b₂, b₃} r ∧ OnCircleOfRadius {a, b₃, b₄} r ∧
    OnCircleOfRadius {a, b₄, b₁} r

/-- Labelled data of a fan four-cycle: a parallelogram whose hyperbola is a genuine conic. -/
lemma label {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) (w : ∃ a ∈ X, a ∉ Q ∧ cycP a Q) :
    ∃ b₁ b₂ : ℝ², b₁ ∈ Q ∧ b₂ ∈ Q ∧
      (sqy (∑ z ∈ Q, z) b₁ - sqy (∑ z ∈ Q, z) b₂) ^ 2 +
        (sqx (∑ z ∈ Q, z) b₂ - sqx (∑ z ∈ Q, z) b₁) ^ 2 ≠ 0 := by
  obtain ⟨a, ha, haQ, r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := w
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, -⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  refine ⟨b₁, b₂, by simp, by simp, ?_⟩
  rw [sum4 d]
  exact nondeg par d.1 d.2.2.2.1

/-- If `Q₀` has at least `32` apexes and `Q` at least `10`, they have the same centre. -/
theorem key {X : Finset ℝ²} (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    {Q Q₀ : Finset ℝ²} (hQ : Q ∈ X.powersetCard 4) (hQ₀ : Q₀ ∈ X.powersetCard 4)
    (w : ∃ a ∈ X, a ∉ Q ∧ cycP a Q) (w₀ : ∃ a ∈ X, a ∉ Q₀ ∧ cycP a Q₀)
    (big₀ : 32 ≤ (X.filter (fun a => a ∉ Q₀ ∧ cycP a Q₀)).card)
    (big : 10 ≤ (X.filter (fun a => a ∉ Q ∧ cycP a Q)).card) :
    ∑ z ∈ Q, z = ∑ z ∈ Q₀, z := by
  obtain ⟨b₁, b₂, hb₁, hb₂, nd₀⟩ := label gp hQ₀ w₀
  obtain ⟨c₁, c₂, hc₁, hc₂, nd⟩ := label gp hQ w
  obtain ⟨Q₀X, Q₀4⟩ := mem_powersetCard.mp hQ₀
  set M₀ := ∑ z ∈ Q₀, z
  set M := ∑ z ∈ Q, z
  set A₀ := X.filter (fun a => a ∉ Q₀ ∧ cycP a Q₀)
  set A := X.filter (fun a => a ∉ Q ∧ cycP a Q)
  have disj : Disjoint A₀ Q₀ := by
    rw [Finset.disjoint_left]; intro x hx; exact (mem_filter.mp hx).2.1
  have cU : (A₀ ∪ Q₀).card = A₀.card + 4 := by rw [card_union_of_disjoint disj, Q₀4]
  have sub : A ∪ (A₀ ∪ Q₀) ⊆ X := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).1
    · rcases mem_union.mp h with h' | h'
      · exact (mem_filter.mp h').1
      · exact Q₀X h'
  have cT : 5 ≤ (A ∩ (A₀ ∪ Q₀)).card := by
    have := card_union_add_card_inter A (A₀ ∪ Q₀)
    have := card_le_card sub
    omega
  obtain ⟨T, hT, T5⟩ := exists_subset_card_eq cT
  set e := T.equivFin.symm
  let pt : Fin 5 → ℝ² := fun i => ((e (Fin.cast T5.symm i)) : ℝ²)
  have ptT : ∀ i, pt i ∈ T := fun i => (e (Fin.cast T5.symm i)).2
  have ptA : ∀ i, pt i ∈ A := fun i => (mem_inter.mp (hT (ptT i))).1
  have ptB : ∀ i, pt i ∈ A₀ ∪ Q₀ := fun i => (mem_inter.mp (hT (ptT i))).2
  have ptX : ∀ i, pt i ∈ X := fun i => (mem_filter.mp (ptA i)).1
  have ptinj : ∀ i j, i ≠ j → pt i ≠ pt j := by
    intro i j hij h
    apply hij
    have h' : e (Fin.cast T5.symm i) = e (Fin.cast T5.symm j) := Subtype.ext h
    have := e.injective h'
    exact Fin.cast_injective _ this
  let f := cf M₀ (sqx M₀ b₁) (sqy M₀ b₁) (sqx M₀ b₂) (sqy M₀ b₂)
  let g := cf M (sqx M c₁) (sqy M c₁) (sqx M c₂) (sqy M c₂)
  have hf : ∃ i, f i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    simp [f, cf] at h0 h1
    apply nd₀
    have u : sqy M₀ b₁ - sqy M₀ b₂ = 0 := by linarith
    have v : sqx M₀ b₂ - sqx M₀ b₁ = 0 := by linarith
    rw [u, v]; ring
  have ncol : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      cr3 (pt i 0) (pt i 1) (pt j 0) (pt j 1) (pt k 0) (pt k 1) ≠ 0 := by
    intro i j k hij hik hjk h
    have col := collinear_of_cr3 (ptinj i j hij) (by simpa [cr3] using h)
    exact gp.1 (show pt i ∈ (X : Set ℝ²) from ptX i) (show pt j ∈ (X : Set ℝ²) from ptX j)
      (show pt k ∈ (X : Set ℝ²) from ptX k) (ptinj i j hij) (ptinj j k hjk) (ptinj i k hik) col
  have fz : ∀ i, ev f (pt i 0) (pt i 1) = 0 := by
    intro i
    simp only [f]
    rw [ev_cf, ← colz_eq]
    rcases mem_union.mp (ptB i) with h | h
    · obtain ⟨hx, hn, hc⟩ := mem_filter.mp h
      exact (on_hyp gp hQ₀ hx hn hc).1 b₁ hb₁ b₂ hb₂
    · obtain ⟨a, ha, haQ, hc⟩ := w₀
      exact (on_hyp gp hQ₀ ha haQ hc).2 (pt i) h b₁ hb₁ b₂ hb₂
  have gz : ∀ i, ev g (pt i 0) (pt i 1) = 0 := by
    intro i
    simp only [g]
    rw [ev_cf, ← colz_eq]
    obtain ⟨hx, hn, hc⟩ := mem_filter.mp (ptA i)
    exact (on_hyp gp hQ hx hn hc).1 c₁ hc₁ c₂ hc₂
  obtain ⟨l, hl⟩ := conic_unique f g hf (fun i => pt i 0) (fun i => pt i 1) ncol fz gz
  exact same_centre M₀ M _ _ _ _ _ _ _ _ l hl nd₀ nd


lemma par_label {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) (w : ∃ a ∈ X, a ∉ Q ∧ cycP a Q) :
    ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
      (b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄) ∧ b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨a, ha, haQ, r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := w
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, -⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  exact ⟨b₁, b₂, b₃, b₄, rfl, d, par⟩

lemma half_eq {u v : ℝ²} (h : u + u = v + v) : u = v := by
  have h0 := congrArg (fun z : ℝ² => z 0) h
  have h1 := congrArg (fun z : ℝ² => z 1) h
  simp only [PiLp.add_apply] at h0 h1
  exact ext2 (by linarith) (by linarith)

lemma pairs_disjoint {X : Finset ℝ²} (M₀ : ℝ²) :
    ∀ e ∈ (X.powersetCard 2).filter (fun e => ∑ z ∈ e, z + ∑ z ∈ e, z = M₀),
    ∀ e' ∈ (X.powersetCard 2).filter (fun e => ∑ z ∈ e, z + ∑ z ∈ e, z = M₀),
    e ≠ e' → Disjoint e e' := by
  intro e he e' he' hne
  obtain ⟨he2, hs⟩ := mem_filter.mp he
  obtain ⟨he2', hs'⟩ := mem_filter.mp he'
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he2).2
  obtain ⟨x', y', hxy', rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he2').2
  rw [sum_pair hxy] at hs
  rw [sum_pair hxy'] at hs'
  have S : x + y = x' + y' := half_eq (hs.trans hs'.symm)
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [mem_insert, mem_singleton] at hz hz'
  apply hne
  rcases hz with rfl | rfl <;> rcases hz' with h | h
  · subst h
    have : y = y' := by
      have := congrArg (fun t => t - z) S; simp only [add_sub_cancel_left] at this; exact this
    rw [this]
  · subst h
    have : y = x' := by
      have := congrArg (fun t => t - z) S
      simp only [add_sub_cancel_left, add_sub_cancel_right] at this; exact this
    rw [this, pair_comm]
  · subst h
    have : x = y' := by
      have := congrArg (fun t => t - z) S
      simp only [add_sub_cancel_left, add_sub_cancel_right] at this; exact this
    rw [this, pair_comm]
  · subst h
    have : x = x' := by
      have := congrArg (fun t => t - z) S
      simp only [add_sub_cancel_right] at this; exact this
    rw [this]

lemma card_union_pairs {s : Finset (Finset ℝ²)} (hs : ∀ e ∈ s, e.card = 2)
    (hd : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → Disjoint e e') : (s.biUnion id).card = 2 * s.card := by
  rw [card_biUnion (t := id) (fun e he e' he' h => hd e he e' he' h)]
  simp only [id]
  rw [sum_congr rfl (fun e he => hs e he), sum_const, smul_eq_mul, mul_comm]

/-- At most `C(18,2) = 153` fan four-cycles share a centre. -/
theorem centre_count {X : Finset ℝ²} (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (M₀ : ℝ²) :
    ((X.powersetCard 4).filter (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧ ∑ z ∈ Q, z = M₀)).card
      ≤ 153 := by
  set Pi := (X.powersetCard 2).filter (fun e => ∑ z ∈ e, z + ∑ z ∈ e, z = M₀) with hPi
  have hd := pairs_disjoint (X := X) M₀
  have two : ∀ e ∈ Pi, e.card = 2 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
  have Pi18 : Pi.card ≤ 18 := by
    have h := card_union_pairs two hd
    have sub : Pi.biUnion id ⊆ X := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (mem_filter.mp he).1).1 hxe
    have := card_le_card sub
    omega
  let φ : Finset ℝ² → Finset (Finset ℝ²) := fun Q => Pi.filter (fun e => e ⊆ Q)
  have cover : ∀ Q ∈ (X.powersetCard 4).filter (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧
      ∑ z ∈ Q, z = M₀), (φ Q).biUnion id = Q := by
    intro Q hQ
    obtain ⟨hQ4, w, hsum⟩ := mem_filter.mp hQ
    obtain ⟨b₁, b₂, b₃, b₄, rfl, d, par⟩ := par_label gp hQ4 w
    obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
    have QX := (mem_powersetCard.mp hQ4).1
    apply Subset.antisymm
    · intro x hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp he).2 hxe
    · have s4 := sum4 ⟨d12, d13, d14, d23, d24, d34⟩
      have mem13 : ({b₁, b₃} : Finset ℝ²) ∈ φ ({b₁, b₂, b₃, b₄} : Finset ℝ²) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair d13⟩, ?_⟩, ?_⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact QX (by simp)
        · rw [sum_pair d13, ← hsum, s4]
          have : b₁ + b₂ + b₃ + b₄ = (b₁ + b₃) + (b₂ + b₄) := by abel
          rw [this, ← par]
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp
      have mem24 : ({b₂, b₄} : Finset ℝ²) ∈ φ ({b₁, b₂, b₃, b₄} : Finset ℝ²) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair d24⟩, ?_⟩, ?_⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact QX (by simp)
        · rw [sum_pair d24, ← hsum, s4]
          have : b₁ + b₂ + b₃ + b₄ = (b₁ + b₃) + (b₂ + b₄) := by abel
          rw [this, par]
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨_, mem13, by simp⟩
      · exact mem_biUnion.mpr ⟨_, mem24, by simp⟩
      · exact mem_biUnion.mpr ⟨_, mem13, by simp⟩
      · exact mem_biUnion.mpr ⟨_, mem24, by simp⟩
  have maps : ∀ Q ∈ (X.powersetCard 4).filter (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧
      ∑ z ∈ Q, z = M₀), φ Q ∈ Pi.powersetCard 2 := by
    intro Q hQ
    have sub : φ Q ⊆ Pi := filter_subset _ _
    have h := card_union_pairs (s := φ Q) (fun e he => two e (sub he))
      (fun e he e' he' h => hd e (sub he) e' (sub he') h)
    rw [cover Q hQ, (mem_powersetCard.mp (mem_filter.mp hQ).1).2] at h
    exact mem_powersetCard.mpr ⟨sub, by omega⟩
  have inj : Set.InjOn φ ((X.powersetCard 4).filter (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧
      ∑ z ∈ Q, z = M₀) : Set (Finset ℝ²)) := by
    intro Q hQ Q' hQ' h
    rw [← cover Q hQ, ← cover Q' hQ', h]
  have le := card_le_card_of_injOn φ maps inj
  rw [card_powersetCard] at le
  have : Pi.card.choose 2 ≤ Nat.choose 18 2 := Nat.choose_le_choose 2 Pi18
  have c : Nat.choose 18 2 = 153 := by decide
  omega


/-- Counting pairs `(apex, four-cycle)` by four-cycles. -/
lemma swap_sum (X : Finset ℝ²) :
    ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => cycP a Q)).card =
    ∑ Q ∈ (X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q),
      (X.filter (fun a => a ∉ Q ∧ cycP a Q)).card := by
  have e1 : ∀ a ∈ X, ((X.erase a).powersetCard 4).filter (fun Q => cycP a Q) =
      (X.powersetCard 4).filter (fun Q => a ∉ Q ∧ cycP a Q) := by
    intro a ha
    ext Q
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hs, hc⟩, hy⟩
      refine ⟨⟨hs.trans (erase_subset a X), hc⟩, fun h => ?_, hy⟩
      have := hs h
      simp at this
    · rintro ⟨⟨hs, hc⟩, hn, hy⟩
      refine ⟨⟨fun x hx => mem_erase.mpr ⟨fun e => hn (e ▸ hx), hs hx⟩, hc⟩, hy⟩
  rw [sum_congr rfl (fun a ha => by rw [e1 a ha])]
  simp only [card_filter]
  rw [sum_comm]
  symm
  apply sum_filter_of_ne
  intro Q _ hne
  obtain ⟨a, ha, hh⟩ : ∃ a ∈ X, a ∉ Q ∧ cycP a Q := by
    by_contra hcon
    apply hne
    apply sum_eq_zero
    intro a ha
    rw [if_neg]
    intro h
    exact hcon ⟨a, ha, h⟩
  exact ⟨a, ha, hh⟩

theorem main_ineq (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => cycP a Q)).card ≤
      31 * ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q)).card ∨
    ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => cycP a Q)).card ≤
      33 * min ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q)).card 153 +
      9 * (((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q)).card - 153) := by
  rw [swap_sum X]
  set P := (X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q) with hP
  set ap : Finset ℝ² → ℕ := fun Q => (X.filter (fun a => a ∉ Q ∧ cycP a Q)).card with hap
  have ap33 : ∀ Q ∈ P, ap Q ≤ 33 := by
    intro Q hQ
    have hQ4 := (mem_filter.mp hQ).1
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
    have sub : X.filter (fun a => a ∉ Q ∧ cycP a Q) ⊆ X \ Q := by
      intro a ha
      obtain ⟨hx, hn, -⟩ := mem_filter.mp ha
      exact mem_sdiff.mpr ⟨hx, hn⟩
    have := card_le_card sub
    rw [card_sdiff_of_subset QX, hX, Q4] at this
    simp only [hap]
    omega
  by_cases hA : ∀ Q ∈ P, ap Q ≤ 31
  · left
    have := sum_le_card_nsmul P ap 31 hA
    simp only [smul_eq_mul] at this
    linarith
  · right
    push Not at hA
    obtain ⟨Q₀, hQ₀, big₀⟩ := hA
    set S := P.filter (fun Q => ∑ z ∈ Q, z = ∑ z ∈ Q₀, z) with hS
    have bound : ∀ Q ∈ P, ap Q ≤ if ∑ z ∈ Q, z = ∑ z ∈ Q₀, z then 33 else 9 := by
      intro Q hQ
      by_cases h10 : 10 ≤ ap Q
      · have hc := key hX gp (mem_filter.mp hQ).1 (mem_filter.mp hQ₀).1 (mem_filter.mp hQ).2
          (mem_filter.mp hQ₀).2 (by simp only [hap] at big₀; omega) h10
        rw [if_pos hc]
        exact ap33 Q hQ
      · split_ifs
        · exact ap33 Q hQ
        · omega
    obtain ⟨s, hs⟩ : ∃ s, s = (P.filter (fun Q => ∑ z ∈ Q, z = ∑ z ∈ Q₀, z)).card := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = (P.filter (fun Q => ¬ ∑ z ∈ Q, z = ∑ z ∈ Q₀, z)).card := ⟨_, rfl⟩
    have h1 : P.sum ap ≤ 33 * s + 9 * t := by
      rw [hs, ht]
      refine (sum_le_sum bound).trans_eq ?_
      rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : s + t = P.card := by
      rw [hs, ht]
      exact card_filter_add_card_filter_not _
    have h3 : s ≤ 153 := by
      rw [hs]
      have sub : P.filter (fun Q => ∑ z ∈ Q, z = ∑ z ∈ Q₀, z) ⊆ (X.powersetCard 4).filter
          (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧ ∑ z ∈ Q, z = ∑ z ∈ Q₀, z) := by
        intro Q hQ
        obtain ⟨hQP, hs⟩ := mem_filter.mp hQ
        obtain ⟨hQ4, hw⟩ := mem_filter.mp hQP
        exact mem_filter.mpr ⟨hQ4, hw, hs⟩
      exact (card_le_card sub).trans (centre_count hX gp _)
    show P.sum ap ≤ 33 * min P.card 153 + 9 * (P.card - 153)
    omega

end OMA.FanHyperbola

open Finset EuclideanGeometry Erdos827 OMA.FanHyperbola in
theorem solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1.H3 := by
  intro X hX gp
  exact main_ineq X hX gp
end ChildH3

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1.H2 :=
  OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1.main ChildH1.solution ChildH2.solution ChildH3.solution
