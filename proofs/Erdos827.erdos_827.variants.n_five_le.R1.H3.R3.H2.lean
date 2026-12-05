import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3
import Mathlib

/-!
# Exact Erdős 827 R3.H2: local submission candidate

Independent proof candidate. Compilation status is recorded against the exact
commit in PR16. H2 already has a compositional proof on fork main. The
independent lower bound on dense vertex–radius pairs is the mathematical
interest of this proof.
The original ordinary proof and modular source were independently reviewed.
This diagnostic revises the source in response to the compiler. The SHA256
labels on module boundaries identify inputs to the original assembly.
The original R1 geometry credits @ivillar and @Genbox; the original
R3 counting credits @bnb9001 and its cited predecessors.
Full provenance and SHA256 hashes are in SUBMISSION_MANIFEST.json.
The exact registered target remains the final declaration.
-/

/- Original R1 geometry: byte-exact namespace blocks one and three. -/
namespace Erdos827Fan
open EuclideanGeometry Erdos827 Finset
open scoped Classical

private theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- Two distinct intersections of two distinct circles of the same radius are
interchanged by the central reflection that interchanges the centers. -/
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

/-- A center and the vertex not on its chord determine the only candidate for the
fourth vertex when three faces have the given radius. -/
theorem third_face_forces_fourth {a b c d o p q : ℝ²} {r : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hop : o ≠ p) (hoq : o ≠ q) (hpq : p ≠ q)
    (ao : dist a o = r) (bo : dist b o = r) (co : dist c o = r)
    (ap : dist a p = r) (bp : dist b p = r) (dp : dist d p = r)
    (aq : dist a q = r) (cq : dist c q = r) (dq : dist d q = r) :
    d = a + b + c - (o + o) ∧ OnCircleOfRadius {b,c,d} r := by
  have ab := chord_sum hab hop ao ap bo bp
  have ac := chord_sum hac hoq ao aq co cq
  have ad := chord_sum had hpq ap aq dp dq
  have P : p = a+b-o := by rw [ab]; abel
  have Q : q = a+c-o := by rw [ac]; abel
  have D : d = a+b+c-(o+o) := by
    calc d = (a+d)-a := by abel
         _ = _ := by rw [ad,P,Q]; abel
  refine ⟨D, b+c-o, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx <;> subst x
  · rw [dist_comm, reflected_dist, dist_comm, co]
  · rw [dist_comm, add_comm b c, reflected_dist, dist_comm, bo]
  · rw [D, dist_eq_norm]
    convert ao using 1
    rw [dist_eq_norm]; congr 1; abel

end Erdos827Fan

namespace Erdos827Fan
open EuclideanGeometry Erdos827 Finset
open scoped Classical

private theorem intersecting_triple {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (sz : ∀ e ∈ F, e.card = 2) (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    {e f g : Finset α} (he : e ∈ F) (hf : f ∈ F) (hg : g ∈ F)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (i : ¬ Disjoint e f) (j : ¬ Disjoint e g) (k : ¬ Disjoint f g) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ {x,y} ∈ F ∧ {x,z} ∈ F ∧ {y,z} ∈ F := by
  obtain ⟨x,xe,xf⟩ := Finset.not_disjoint_iff.mp i
  obtain ⟨y,ye,yg⟩ := Finset.not_disjoint_iff.mp j
  obtain ⟨z,zf,zg⟩ := Finset.not_disjoint_iff.mp k
  have no (t : α) (te : t ∈ e) (tf : t ∈ f) (tg : t ∈ g) : False := by
    have h : 2 < (F.filter (t ∈ ·)).card := Finset.two_lt_card_iff.mpr
      ⟨e,f,g,mem_filter.mpr ⟨he,te⟩,mem_filter.mpr ⟨hf,tf⟩,mem_filter.mpr ⟨hg,tg⟩,ef,eg,fg⟩
    exact (Nat.not_lt_of_ge (deg t)) h
  have xy : x ≠ y := fun h => no y ye (h ▸ xf) yg
  have xz : x ≠ z := fun h => no z (h ▸ xe) zf zg
  have yz : y ≠ z := fun h => no z (h ▸ ye) zf zg
  have identify {u v : α} {E : Finset α} (ne : u ≠ v) (uE : u ∈ E) (vE : v ∈ E)
      (hE : E ∈ F) : ({u,v} : Finset α) ∈ F := by
    have eq : ({u,v} : Finset α) = E := eq_of_subset_of_card_le
      (insert_subset uE (singleton_subset_iff.mpr vE)) (by rw [card_pair ne, sz E hE])
    exact eq.symm ▸ hE
  exact ⟨x,y,z,xy,xz,yz,identify xy xe ye he,identify xz xf zf hf,identify yz yg zg hg⟩

private theorem four_not_on_one {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (o : ℝ²) (r : ℝ) (ao : dist a o = r) (bo : dist b o = r)
    (co : dist c o = r) (do' : dist d o = r) : False := by
  apply gp.2 (({a,b,c,d} : Finset ℝ²) : Set ℝ²) m
  · simp [ab,ac,ad,bc,bd,cd]
  · refine ⟨o,r,?_⟩
    intro x hx
    simp only [mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption

/-- A triangle in the link completes to four equal-radius faces. -/
theorem complete_block {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (abd : OnCircleOfRadius {a,b,d} r) (acd : OnCircleOfRadius {a,c,d} r) :
    OnCircleOfRadius {b,c,d} r := by
  obtain ⟨o,ho⟩ := abc
  obtain ⟨p,hp⟩ := abd
  obtain ⟨q,hq⟩ := acd
  have ao := ho a (by simp); have bo := ho b (by simp); have co := ho c (by simp)
  have ap := hp a (by simp); have bp := hp b (by simp); have dp := hp d (by simp)
  have aq := hq a (by simp); have cq := hq c (by simp); have dq := hq d (by simp)
  have distinct := four_not_on_one gp m ab ac ad bc bd cd
  have op : o ≠ p := fun h => distinct o r ao bo co (h ▸ dp)
  have oq : o ≠ q := fun h => distinct o r ao bo co (h ▸ dq)
  have pq : p ≠ q := fun h => distinct p r ap bp (h ▸ cq) dp
  exact (third_face_forces_fourth ab ac ad op oq pq ao bo co ap bp dp aq cq dq).2

end Erdos827Fan

/- Proved alias to the original R3 radius-coloring theorem. -/
/-
Local single-file assembly bridge; UNCOMPILED. The R3 radius-coloring theorem
has the same exact geometric statement as the R1 theorem used by the frozen
four-cycle module. This proved alias avoids a second reduction import in the
official checker format. It changes none of the frozen module sources.
-/
namespace Erdos827Fan
open EuclideanGeometry Erdos827 Finset
open scoped Classical

theorem radius_coloring : ∀ X : Finset ℝ², InGeneralPosition (X : Set ℝ²) →
    ∃ c : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) ∧
      ∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2 := by
  intro X gp
  exact Erdos827RefinedGeo.radius_coloring X gp

end Erdos827Fan

/- BEGIN frozen module FiniteGraphSlack; SHA256 2482d38210eb38743e08f3d84bb29a2767e825209529ba8f26decccaf8a3a3fc -/
/-
# Component-free exact slack for finite graphs of maximum degree two

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
Every count below is a finite set cardinality. The proof counts actual ordered
length-two paths twice, then uses the four possible vertex degree classes.
It assumes no component classification, incidence identity, or slack budget.
-/
namespace W08GraphSlack
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def neighbors (V : Finset α) (R : α → α → Prop) (v : α) : Finset α :=
  V.filter (R v)

def IsOpenMiddle (V : Finset α) (R : α → α → Prop) (v : α) : Prop :=
  ∃ u ∈ neighbors V R v, ∃ w ∈ neighbors V R v, u ≠ w ∧ ¬ R u w

noncomputable def middleVertices (V : Finset α) (R : α → α → Prop) : Finset α :=
  V.filter (IsOpenMiddle V R)

noncomputable def isolatedVertices (V : Finset α) (R : α → α → Prop) : Finset α :=
  V.filter (fun v => (neighbors V R v).card = 0)

noncomputable def degreeOneVertices (V : Finset α) (R : α → α → Prop) : Finset α :=
  V.filter (fun v => (neighbors V R v).card = 1)

/-- Under degree at most two, these are exactly the vertices with two
adjacent neighbors. The predicate matches the original source flag guard. -/
noncomputable def triangleVertices (V : Finset α) (R : α → α → Prop) : Finset α :=
  V.filter (fun v => 2 ≤ (neighbors V R v).card ∧ ¬ IsOpenMiddle V R v)

noncomputable def commonNeighbors (V : Finset α) (R : α → α → Prop)
    (u w : α) : Finset α :=
  V.filter (fun v => R u v ∧ R w v)

def TwoStep (V : Finset α) (R : α → α → Prop) (u w : α) : Prop :=
  u ≠ w ∧ ¬ R u w ∧ ∃ v ∈ V, R u v ∧ R w v

noncomputable def twoStepRow (V : Finset α) (R : α → α → Prop) (u : α) :
    Finset α :=
  V.filter (TwoStep V R u)

noncomputable def twoStepPairs (V : Finset α) (R : α → α → Prop) : Finset (α × α) :=
  (V ×ˢ V).filter (fun uw => TwoStep V R uw.1 uw.2)

/-- Ordered nonadjacent endpoint pairs with exactly two common neighbors. -/
noncomputable def doubleCommonPairs (V : Finset α) (R : α → α → Prop) :
    Finset (α × α) :=
  (twoStepPairs V R).filter (fun uw => (commonNeighbors V R uw.1 uw.2).card = 2)

noncomputable def neighborPairs (V : Finset α) (R : α → α → Prop) (v : α) :
    Finset (α × α) :=
  (neighbors V R v ×ˢ neighbors V R v).filter (fun uw => uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2)

/-- The first coordinate is the middle; the last two are ordered endpoints. -/
noncomputable def orderedLengthTwoPaths (V : Finset α) (R : α → α → Prop) :
    Finset (α × (α × α)) :=
  (V ×ˢ (V ×ˢ V)).filter (fun z =>
    R z.1 z.2.1 ∧ R z.1 z.2.2 ∧ z.2.1 ≠ z.2.2 ∧ ¬ R z.2.1 z.2.2)

noncomputable def degreeMass (V : Finset α) (R : α → α → Prop) : ℕ :=
  ∑ v ∈ V, (neighbors V R v).card

noncomputable def phi (V : Finset α) (R : α → α → Prop) : ℕ :=
  (twoStepPairs V R).card - (middleVertices V R).card + (isolatedVertices V R).card

private lemma card_filter_product {β γ : Type*} (S : Finset β) (T : Finset γ)
    (P : β → γ → Prop) [∀ u v, Decidable (P u v)] :
    ((S ×ˢ T).filter (fun z => P z.1 z.2)).card =
      ∑ u ∈ S, (T.filter (P u)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

private lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ)
    (P : β → γ → Prop) [∀ u v, Decidable (P u v)] :
    (∑ u ∈ S, (T.filter (P u)).card) =
      ∑ v ∈ T, (S.filter (fun u => P u v)).card := by
  simp only [card_filter]
  exact sum_comm

private lemma indicator_sum {β : Type*} [DecidableEq β]
    (S T : Finset β) (hT : T ⊆ S) :
    (∑ x ∈ S, if x ∈ T then 1 else 0) = T.card := by
  have hfilter : S.filter (fun x => x ∈ T) = T := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right, fun hx => ⟨hT hx, hx⟩⟩
  rw [← card_filter, hfilter]

lemma common_pos_iff (V : Finset α) (R : α → α → Prop) (u w : α) :
    0 < (commonNeighbors V R u w).card ↔ ∃ v ∈ V, R u v ∧ R w v := by
  simp only [commonNeighbors, card_pos, filter_nonempty_iff]

lemma common_card_le (V : Finset α) (R : α → α → Prop) (u w : α) :
    (commonNeighbors V R u w).card ≤ (neighbors V R u).card := by
  apply card_le_card
  intro v hv
  obtain ⟨hvV, huv, _⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hvV, huv⟩

lemma middle_degree_two (V : Finset α) (R : α → α → Prop) (v : α)
    (cap : (neighbors V R v).card ≤ 2) (h : IsOpenMiddle V R v) :
    (neighbors V R v).card = 2 := by
  obtain ⟨u, hu, w, hw, ne, _⟩ := h
  have sub : ({u, w} : Finset α) ⊆ neighbors V R v := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hu
    · rw [mem_singleton.mp hx]
      exact hw
  have low := card_le_card sub
  rw [card_pair ne] at low
  omega

lemma neighborPairs_card (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (v : α) (cap : (neighbors V R v).card ≤ 2) :
    (neighborPairs V R v).card = if IsOpenMiddle V R v then 2 else 0 := by
  by_cases hm : IsOpenMiddle V R v
  · rw [if_pos hm]
    obtain ⟨u, hu, w, hw, ne, nonadj⟩ := hm
    have sub : ({u, w} : Finset α) ⊆ neighbors V R v := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [mem_singleton.mp hx]
        exact hw
    have hN : neighbors V R v = {u, w} :=
      (eq_of_subset_of_card_le sub (by rw [card_pair ne]; exact cap)).symm
    have reverse_nonadj : ¬ R w u := fun h => nonadj (symm h)
    have hpairs : neighborPairs V R v = {(u, w), (w, u)} := by
      ext z
      rcases z with ⟨x, y⟩
      simp only [neighborPairs, hN, mem_filter, mem_product, mem_insert,
        mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy, _⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hxy rfl)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, ne, nonadj⟩
        · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, ne.symm, reverse_nonadj⟩
    have pair_ne : (u, w) ≠ (w, u) := fun h => ne (congrArg Prod.fst h)
    rw [hpairs, card_pair pair_ne]
  · rw [if_neg hm]
    have empty : neighborPairs V R v = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro uw huw hp
      exact hm ⟨uw.1, (mem_product.mp huw).1, uw.2, (mem_product.mp huw).2, hp⟩
    rw [empty, card_empty]

private lemma ordered_paths_by_first (V : Finset α) (R : α → α → Prop) :
    (orderedLengthTwoPaths V R).card =
      ∑ v ∈ V, ((V ×ˢ V).filter (fun uw =>
        R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2)).card := by
  unfold orderedLengthTwoPaths
  simp only [card_filter, sum_product]

private lemma ordered_paths_by_pair (V : Finset α) (R : α → α → Prop) :
    (orderedLengthTwoPaths V R).card =
      ∑ uw ∈ V ×ˢ V, (V.filter (fun v =>
        R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2)).card := by
  rw [ordered_paths_by_first]
  simp only [card_filter]
  exact sum_comm

theorem paths_by_middle (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    (orderedLengthTwoPaths V R).card = 2 * (middleVertices V R).card := by
  rw [ordered_paths_by_first]
  calc
    _ = ∑ v ∈ V, (neighborPairs V R v).card := by
      apply sum_congr rfl
      intro v _
      congr 1
      ext uw
      simp only [neighborPairs, neighbors, mem_filter, mem_product]
      tauto
    _ = ∑ v ∈ V, (if IsOpenMiddle V R v then 2 else 0) := by
      apply sum_congr rfl
      intro v hv
      exact neighborPairs_card V R symm v (cap v hv)
    _ = 2 * (middleVertices V R).card := by
      unfold middleVertices
      rw [card_filter, mul_sum]
      apply sum_congr rfl
      intro v _
      split_ifs <;> simp

theorem paths_by_endpoints (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    (orderedLengthTwoPaths V R).card =
      (twoStepPairs V R).card + (doubleCommonPairs V R).card := by
  have per (uw : α × α) (huw : uw ∈ V ×ˢ V) :
      (V.filter (fun v =>
        R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2)).card =
      (if uw ∈ twoStepPairs V R then 1 else 0) +
        (if uw ∈ doubleCommonPairs V R then 1 else 0) := by
    have hk : (commonNeighbors V R uw.1 uw.2).card ≤ 2 :=
      (common_card_le V R uw.1 uw.2).trans (cap uw.1 (mem_product.mp huw).1)
    by_cases guard : uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2
    · have hfilter : V.filter (fun v =>
          R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2) =
          commonNeighbors V R uw.1 uw.2 := by
        ext v
        simp only [mem_filter, commonNeighbors]
        constructor
        · rintro ⟨hv, hvu, hvw, _, _⟩
          exact ⟨hv, symm hvu, symm hvw⟩
        · rintro ⟨hv, huv, hwv⟩
          exact ⟨hv, symm huv, symm hwv, guard.1, guard.2⟩
      rw [hfilter]
      have hw : uw ∈ twoStepPairs V R ↔ 0 < (commonNeighbors V R uw.1 uw.2).card := by
        have hm : uw ∈ twoStepPairs V R ↔
            uw ∈ V ×ˢ V ∧ TwoStep V R uw.1 uw.2 := mem_filter
        rw [hm]
        constructor
        · intro h
          exact (common_pos_iff V R uw.1 uw.2).mpr h.2.2.2
        · intro h
          exact ⟨huw, guard.1, guard.2, (common_pos_iff V R uw.1 uw.2).mp h⟩
      have hb : uw ∈ doubleCommonPairs V R ↔
          (commonNeighbors V R uw.1 uw.2).card = 2 := by
        simp only [doubleCommonPairs, mem_filter, hw]
        exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
      have cases : (commonNeighbors V R uw.1 uw.2).card = 0 ∨
          (commonNeighbors V R uw.1 uw.2).card = 1 ∨
          (commonNeighbors V R uw.1 uw.2).card = 2 := by omega
      rcases cases with h | h | h <;> simp [hw, hb, h]
    · have empty : V.filter (fun v =>
          R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro v _ hv
        exact guard ⟨hv.2.2.1, hv.2.2.2⟩
      have hw : uw ∉ twoStepPairs V R := by
        intro h
        have h' := (mem_filter.mp h).2
        exact guard ⟨h'.1, h'.2.1⟩
      have hb : uw ∉ doubleCommonPairs V R := fun h => hw (mem_filter.mp h).1
      rw [empty, card_empty, if_neg hw, if_neg hb]
  rw [ordered_paths_by_pair]
  calc
    _ = ∑ uw ∈ V ×ˢ V, ((if uw ∈ twoStepPairs V R then 1 else 0) +
        (if uw ∈ doubleCommonPairs V R then 1 else 0)) := sum_congr rfl per
    _ = (twoStepPairs V R).card + (doubleCommonPairs V R).card := by
      rw [sum_add_distrib,
        indicator_sum (V ×ˢ V) (twoStepPairs V R) (filter_subset _ _),
        indicator_sum (V ×ˢ V) (doubleCommonPairs V R)
          ((filter_subset _ _).trans (filter_subset _ _))]

/-- Count actual ordered length-two paths by middles and by endpoints. -/
theorem incidence_identity (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    2 * (middleVertices V R).card =
      (twoStepPairs V R).card + (doubleCommonPairs V R).card := by
  exact (paths_by_middle V R symm cap).symm.trans (paths_by_endpoints V R symm cap)

theorem middle_le_pairs (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    (middleVertices V R).card ≤ (twoStepPairs V R).card := by
  have count := incidence_identity V R symm cap
  have sub : (doubleCommonPairs V R).card ≤ (twoStepPairs V R).card :=
    card_le_card (filter_subset _ _)
  omega

private lemma vertex_flags (V : Finset α) (R : α → α → Prop) (v : α)
    (cap : (neighbors V R v).card ≤ 2) :
    (if (neighbors V R v).card = 0 then 1 else 0) +
        (if (neighbors V R v).card = 1 then 1 else 0) +
        (if IsOpenMiddle V R v then 1 else 0) +
        (if 2 ≤ (neighbors V R v).card ∧ ¬ IsOpenMiddle V R v then 1 else 0) = 1 ∧
    (neighbors V R v).card + (if (neighbors V R v).card = 0 then 1 else 0) =
      1 + (if IsOpenMiddle V R v then 1 else 0) +
        (if 2 ≤ (neighbors V R v).card ∧ ¬ IsOpenMiddle V R v then 1 else 0) := by
  by_cases hm : IsOpenMiddle V R v
  · have hd := middle_degree_two V R v cap hm
    simp [hd, hm]
  · have cases : (neighbors V R v).card = 0 ∨ (neighbors V R v).card = 1 ∨
        (neighbors V R v).card = 2 := by omega
    rcases cases with h | h | h <;> simp [h, hm]

theorem vertex_partition (V : Finset α) (R : α → α → Prop)
    (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    (isolatedVertices V R).card + (degreeOneVertices V R).card +
        (middleVertices V R).card + (triangleVertices V R).card = V.card := by
  have h := sum_congr rfl (fun v hv => (vertex_flags V R v (cap v hv)).1)
  simpa only [isolatedVertices, degreeOneVertices, middleVertices, triangleVertices,
    card_filter, sum_add_distrib, sum_const, smul_eq_mul, mul_one] using h

theorem degree_identity (V : Finset α) (R : α → α → Prop)
    (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    degreeMass V R + (isolatedVertices V R).card =
      V.card + (middleVertices V R).card + (triangleVertices V R).card := by
  have h := sum_congr rfl (fun v hv => (vertex_flags V R v (cap v hv)).2)
  simpa only [degreeMass, isolatedVertices, middleVertices, triangleVertices,
    card_filter, sum_add_distrib, sum_const, smul_eq_mul, mul_one] using h

theorem phi_add_middle (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    phi V R + (middleVertices V R).card =
      (twoStepPairs V R).card + (isolatedVertices V R).card := by
  have h := middle_le_pairs V R symm cap
  unfold phi
  omega

/-- The requested exact component-free slack identity. -/
theorem phi_partition (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    phi V R + (degreeOneVertices V R).card + (triangleVertices V R).card +
      (doubleCommonPairs V R).card = V.card := by
  have paths := incidence_identity V R symm cap
  have vertices := vertex_partition V R cap
  have slack := phi_add_middle V R symm cap
  omega

/-- This form substitutes directly into the original source's partner bound. -/
theorem degreeMass_add_phi (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    degreeMass V R + phi V R =
      V.card + (triangleVertices V R).card + (twoStepPairs V R).card := by
  have degree := degree_identity V R cap
  have slack := phi_add_middle V R symm cap
  omega

omit [DecidableEq α] in
theorem twoStepPairs_card_eq_sum_rows (V : Finset α) (R : α → α → Prop) :
    (twoStepPairs V R).card = ∑ u ∈ V, (twoStepRow V R u).card := by
  exact card_filter_product V V (TwoStep V R)

/-- An actual double-common-neighbor pair determines an induced four-cycle.
The cyclic order is u,v,w,z; all six inequalities and both missing diagonals
are supplied explicitly for the geometric triangle-labeling application. -/
theorem doubleCommonPairs_cycle (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (irr : (∀ u, ¬ R u u))
    (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2)
    {u w : α} (huw : (u, w) ∈ doubleCommonPairs V R) :
    ∃ v ∈ V, ∃ z ∈ V,
      u ∈ V ∧ w ∈ V ∧
      u ≠ w ∧ u ≠ v ∧ u ≠ z ∧ w ≠ v ∧ w ≠ z ∧ v ≠ z ∧
      R u v ∧ R v w ∧ R w z ∧ R z u ∧ ¬ R u w ∧ ¬ R v z := by
  obtain ⟨hpair, htwo⟩ := mem_filter.mp huw
  obtain ⟨hprod, ne_uw, nonadj_uw, _⟩ := mem_filter.mp hpair
  obtain ⟨huV, hwV⟩ := mem_product.mp hprod
  obtain ⟨v, z, ne_vz, hset⟩ := card_eq_two.mp htwo
  have hv : v ∈ commonNeighbors V R u w := by rw [hset]; simp
  have hz : z ∈ commonNeighbors V R u w := by rw [hset]; simp
  obtain ⟨hvV, huv, hwv⟩ := mem_filter.mp hv
  obtain ⟨hzV, huz, hwz⟩ := mem_filter.mp hz
  have ne_uv : u ≠ v := by rintro rfl; exact irr _ huv
  have ne_uz : u ≠ z := by rintro rfl; exact irr _ huz
  have ne_wv : w ≠ v := by rintro rfl; exact irr _ hwv
  have ne_wz : w ≠ z := by rintro rfl; exact irr _ hwz
  have sub : ({u, w} : Finset α) ⊆ neighbors V R v := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨huV, symm huv⟩
    · rw [mem_singleton.mp hx]
      exact mem_filter.mpr ⟨hwV, symm hwv⟩
  have hNv : neighbors V R v = {u, w} :=
    (eq_of_subset_of_card_le sub (by rw [card_pair ne_uw]; exact cap v hvV)).symm
  have nonadj_vz : ¬ R v z := by
    intro hvz
    have hzN : z ∈ neighbors V R v := mem_filter.mpr ⟨hzV, hvz⟩
    rw [hNv] at hzN
    rcases mem_insert.mp hzN with hzu | hzw
    · exact ne_uz hzu.symm
    · exact ne_wz (mem_singleton.mp hzw).symm
  exact ⟨v, hvV, z, hzV, huV, hwV,
    ne_uw, ne_uv, ne_uz, ne_wv, ne_wz, ne_vz,
    huv, symm hwv, hwz, symm huz, nonadj_uw, nonadj_vz⟩

/-- All graph assumptions requested by the application, with actual counts.
Irreflexivity makes the relation a simple graph; the incidence proof itself
uses only symmetry and the degree cap. -/
theorem simple_graph_slack (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (_irr : (∀ u, ¬ R u u))
    (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    2 * (middleVertices V R).card =
      (twoStepPairs V R).card + (doubleCommonPairs V R).card ∧
    (doubleCommonPairs V R).card ≤ (twoStepPairs V R).card ∧
    (middleVertices V R).card ≤ (twoStepPairs V R).card ∧
    0 ≤ phi V R ∧
    phi V R + (degreeOneVertices V R).card + (triangleVertices V R).card +
      (doubleCommonPairs V R).card = V.card := by
  exact ⟨incidence_identity V R symm cap, card_le_card (filter_subset _ _),
    middle_le_pairs V R symm cap, Nat.zero_le _, phi_partition V R symm cap⟩

end W08GraphSlack
/- END frozen module FiniteGraphSlack -/

/- BEGIN frozen module TriBound12; SHA256 e3a1e7000ef32744d8e21c668dec87a91c043a199d2f9acfee77b20d0b5e1f7f -/
/-
Local mathematical continuation for w08.  Complete source; UNCOMPILED.
The import is the unmodified fork reduction with blob
c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3.

This preserves every original hypothesis and the original flag predicate.
Only the concluding constant improves from 16 to 12.
The original tri_bound proof is credited to @bnb9001; inherited fixed-chord
and counting inputs retain the credits in the imported source.
-/
namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Count incident vertex/subset flags by their subset.  This includes the
empty and oversized-subset cases, with no cardinality assumptions on `Q`. -/
lemma incident_flags_card (Q : Finset α) (k : ℕ) :
    ((Q ×ˢ Q.powersetCard k).filter (fun z => z.1 ∈ z.2)).card =
      k * Q.card.choose k := by
  classical
  calc
    _ = ∑ a ∈ Q, ((Q.powersetCard k).filter (fun T => a ∈ T)).card :=
      card_filter_prod Q (Q.powersetCard k) (fun a T => a ∈ T)
    _ = ∑ T ∈ Q.powersetCard k, (Q.filter (fun a => a ∈ T)).card :=
      exchange Q (Q.powersetCard k) (fun a T => a ∈ T)
    _ = ∑ _T ∈ Q.powersetCard k, k := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨hTQ, hTk⟩ := mem_powersetCard.mp hT
      have hfilter : Q.filter (fun a => a ∈ T) = T := by
        ext a
        simp only [mem_filter]
        exact ⟨And.right, fun ha => ⟨hTQ ha, ha⟩⟩
      rw [hfilter, hTk]
    _ = k * Q.card.choose k := by
      rw [sum_const, smul_eq_mul, card_powersetCard, mul_comm]

lemma tri_bound12 (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ((X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤ 12 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
  have sub : (X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)) ⊆ (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).biUnion (fun Q => (Q ×ˢ Q.powersetCard 3).filter (fun z => z.1 ∈ z.2)) := by
    intro x hx
    obtain ⟨hx, ag, two, ng⟩ := mem_filter.mp hx
    obtain ⟨-, hg⟩ := mem_product.mp hx
    obtain ⟨gx, g3⟩ := mem_powersetCard.mp hg
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp (show 1 < (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card by omega)
    have pqi : (p ∩ q).card = 2 := by
      by_contra h; exact ng ⟨p, hp, q, hq, pq, h⟩
    obtain ⟨hpG, adp⟩ := mem_filter.mp hp
    obtain ⟨hqG, adq⟩ := mem_filter.mp hq
    obtain ⟨hp3, -⟩ := mem_filter.mp hpG
    obtain ⟨hq3, -⟩ := mem_filter.mp hqG
    obtain ⟨px, p3⟩ := mem_powersetCard.mp hp3
    obtain ⟨qx, q3⟩ := mem_powersetCard.mp hq3
    obtain ⟨-, -, gp, cgp, igp⟩ := adp
    obtain ⟨-, -, gq, cgq, igq⟩ := adq
    -- q lies in g ∪ p
    have qsub : q ⊆ x.2 ∪ p := by
      by_contra hn
      have lt : (q ∩ (x.2 ∪ p)).card < 3 := by
        by_contra h
        have e := eq_of_subset_of_card_le (inter_subset_left : q ∩ (x.2 ∪ p) ⊆ q)
          (by omega : q.card ≤ (q ∩ (x.2 ∪ p)).card)
        exact hn (by rw [← e]; exact inter_subset_right)
      rw [inter_union_distrib_left] at lt
      have u := card_union_add_card_inter (q ∩ x.2) (q ∩ p)
      rw [inter_comm q x.2, inter_comm q p] at u lt
      have e : (x.2 ∩ q) ∩ (p ∩ q) = x.2 ∩ p := eq_of_subset_of_card_le
        (fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1,
          (mem_inter.mp (mem_inter.mp hz).2).1⟩) (by omega)
      have Bq : x.2 ∩ p ⊆ q := fun z hz => by
        rw [← e] at hz; exact (mem_inter.mp (mem_inter.mp hz).1).2
      have BX : x.2 ∩ p ⊆ X := inter_subset_left.trans gx
      have fib := edge_fiber X (x.2 ∩ p) c (c x.2) igp (edges _ BX igp _)
      have three : ({x.2, p, q} : Finset (Finset α)) ⊆
          ((X.powersetCard 3).filter ((x.2 ∩ p) ⊆ ·)).filter (fun T => c T = c x.2) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg, inter_subset_left⟩, rfl⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp3, inter_subset_right⟩, cgp.symm⟩
        · rw [mem_singleton.mp hz]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq3, Bq⟩, cgq.symm⟩
      have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
        card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
      have := card_le_card three
      omega
    have Q4 : (x.2 ∪ p).card = 4 := by have := card_union_add_card_inter x.2 p; omega
    set Q := x.2 ∪ p with hQ
    have QX : Q ⊆ X := union_subset gx px
    have facts : ∀ u ∈ ({x.2, p, q} : Finset (Finset α)),
        u ∈ X.powersetCard 3 ∧ u ⊆ Q ∧ c u = c x.2 := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hg, subset_union_left, rfl⟩
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hp3, subset_union_right, cgp.symm⟩
      · rw [mem_singleton.mp hu]; exact ⟨hq3, qsub, cgq.symm⟩
    have off : ({x.2, p, q} : Finset (Finset α)).offDiag ⊆
        (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun y => y.1 ∪ y.2 = Q) := by
      intro y hy
      obtain ⟨h1, h2, ne⟩ := mem_offDiag.mp hy
      obtain ⟨u3, uQ, cu⟩ := facts _ h1
      obtain ⟨v3, vQ, cv⟩ := facts _ h2
      obtain ⟨int, un⟩ := two_faces Q4 uQ vQ (mem_powersetCard.mp u3).2
        (mem_powersetCard.mp v3).2 ne
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨u3, v3⟩, Ne.symm ne,
        cv.trans cu.symm, int⟩, un⟩
    have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
    have six := card_le_card off
    rw [offDiag_card, c3] at six
    refine mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨QX, Q4⟩, by omega⟩, ?_⟩
    exact mem_filter.mpr
      ⟨mem_product.mpr ⟨subset_union_left ag,
        mem_powersetCard.mpr ⟨subset_union_left, g3⟩⟩, ag⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ Q ∈ ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)), 12 := sum_le_sum (fun Q hQ => by
          have q4 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
          rw [incident_flags_card, q4]; decide)
    _ = 12 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by rw [sum_const, smul_eq_mul, mul_comm]

end OMA.DenseMany
/- END frozen module TriBound12 -/

/- BEGIN frozen module CollisionFibers; SHA256 54e1c5472401163b9d35ef60e82ca2152a42265e5c6bed7606915f812e5c48ba -/
/-
The actual source collision relation, partitioned by the four-point union.
Complete source, UNCOMPILED. Definitions mirror the source predicates exactly.

This file does not assume the collision identity as a hypothesis. It proves
the fiber decomposition and identifies each fiber with ordered equal-color
pairs of distinct faces of its four-set.
-/
namespace W08CollisionFibers
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def collisionPairs (X : Finset α) (col : Finset α → ℝ) :
    Finset (Finset α × Finset α) :=
  (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
    (fun uv => uv.2 ≠ uv.1 ∧ col uv.2 = col uv.1 ∧
      (uv.1 ∩ uv.2).card = 2)

noncomputable def collisionFiber (X : Finset α) (col : Finset α → ℝ) (Q : Finset α) :
    Finset (Finset α × Finset α) :=
  (collisionPairs X col).filter (fun uv => uv.1 ∪ uv.2 = Q)

noncomputable def facePairs (Q : Finset α) (col : Finset α → ℝ) :
    Finset (Finset α × Finset α) :=
  (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
    (fun uv => uv.1 ≠ uv.2 ∧ col uv.1 = col uv.2)

noncomputable def badFourSets (X : Finset α) (col : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn col (Q.powersetCard 3 : Set (Finset α)))

/-- This count is the source's d3, before using geometry to identify it with d4. -/
noncomputable def denseFourSets (X : Finset α) (col : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 4).filter (fun Q => 6 ≤ (collisionFiber X col Q).card)

noncomputable def twoPairFourSets (X : Finset α) (col : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 4).filter (fun Q => (collisionFiber X col Q).card = 4)

noncomputable def monoFourSets (X : Finset α) (col : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 4).filter
    (fun Q => ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, col T = col U)

theorem total_eq_sum_fibers (X : Finset α) (col : Finset α → ℝ) :
    (collisionPairs X col).card =
      ∑ Q ∈ X.powersetCard 4, (collisionFiber X col Q).card := by
  classical
  have maps : ∀ uv ∈ collisionPairs X col, uv.1 ∪ uv.2 ∈ X.powersetCard 4 := by
    intro uv huv
    obtain ⟨hprod, _, _, hint⟩ := mem_filter.mp huv
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    have hu := card_union_add_card_inter uv.1 uv.2
    exact mem_powersetCard.mpr ⟨union_subset s1 s2, by omega⟩
  simpa only [collisionFiber] using (card_eq_sum_card_fiberwise maps)

/-- The four-point fiber is exactly the finite pair relation on its four faces. -/
theorem fiber_eq_facePairs (X Q : Finset α) (col : Finset α → ℝ)
    (hQX : Q ⊆ X) (hQ4 : Q.card = 4) :
    collisionFiber X col Q = facePairs Q col := by
  classical
  ext uv
  constructor
  · intro h
    obtain ⟨hp, hu⟩ := mem_filter.mp h
    obtain ⟨hprod, hne, hcol, _⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    obtain ⟨_, h13⟩ := mem_powersetCard.mp h1
    obtain ⟨_, h23⟩ := mem_powersetCard.mp h2
    have s1 : uv.1 ⊆ Q := by rw [← hu]; exact subset_union_left
    have s2 : uv.2 ⊆ Q := by rw [← hu]; exact subset_union_right
    exact mem_filter.mpr
      ⟨mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨s1, h13⟩,
          mem_powersetCard.mpr ⟨s2, h23⟩⟩, hne.symm, hcol.symm⟩
  · intro h
    obtain ⟨hprod, hne, hcol⟩ := mem_filter.mp h
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    obtain ⟨s1, h13⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, h23⟩ := mem_powersetCard.mp h2
    obtain ⟨hint, hu⟩ := OMA.DenseMany.two_faces hQ4 s1 s2 h13 h23 hne
    exact mem_filter.mpr
      ⟨mem_filter.mpr
        ⟨mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨s1.trans hQX, h13⟩,
            mem_powersetCard.mpr ⟨s2.trans hQX, h23⟩⟩,
          hne.symm, hcol.symm, hint⟩, hu⟩

omit [DecidableEq α] in
theorem four_faces_card (Q : Finset α) (hQ : Q.card = 4) :
    (Q.powersetCard 3).card = 4 := by
  rw [card_powersetCard, hQ]
  decide

end W08CollisionFibers
/- END frozen module CollisionFibers -/

/- BEGIN frozen module ExcessCounting; SHA256 88749fc2dc0a0ca4e96971be9dfad04e3e5d1ead34e8a3a181beddb744e2081a -/
/-
# Actual no-rainbow shadow and vertex budgets, with the sharp incident count

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
This extracts the actual witness construction and finite counting argument from
`OMA.DenseMany.rainbow_refined` in the immutable fork source
`reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean`, Git blob
`c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`, branch head
`9022c04362ddea54f83818720ab39cf3251986c7`.

Original source credit: @bnb9001; inherited fixed-chord/radius coloring by
@ivillar and @Genbox, and shadow/link counts by Marcus Buffett and @lettucrisp.
The extraction uses the existing proved `shadow_budget`, `vertex_bound`, and
`adj_upper`, and substitutes the local `tri_bound12` for `tri_bound`.

The conclusions below are counts of explicitly defined finite sets. No shadow,
vertex, adjacency, or excess budget is assumed. The slack identity retains the
term discarded in the original `sumN` estimate.
-/
namespace W08ExcessCounting
open Finset OMA.DenseMany W08CollisionFibers
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def vertexTriangles (X : Finset α) (a : α) : Finset (Finset α) :=
  (X.powersetCard 3).filter (a ∈ ·)

noncomputable def fiberMultiplicity (X : Finset α) (c : Finset α → ℝ)
    (a : α) (g : Finset α) : ℕ :=
  ((vertexTriangles X a).filter (fun q => c q = c g)).card

/-- The exact dense-excess expression in the original R3 reduction. -/
noncomputable def excess (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, ∑ g ∈ vertexTriangles X a, (fiberMultiplicity X c a g - 12)

/-- Each nonempty color fiber of size `m` contributes `m * (12 - m)`.
Natural subtraction makes the contribution zero when `m ≥ 12`. -/
noncomputable def fiberSlack (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, ∑ g ∈ vertexTriangles X a, (12 - fiberMultiplicity X c a g)

/-- The sum of same-color neighbors other than the triangle itself. -/
noncomputable def neighborMass (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, ∑ g ∈ vertexTriangles X a, (fiberMultiplicity X c a g - 1)

/-- Five-sets that contain no bad four-set. Under the no-rainbow hypothesis,
every such set has a same-color triangle pair meeting in exactly one vertex. -/
noncomputable def cleanFiveSets (X : Finset α) (c : Finset α → ℝ) :
    Finset (Finset α) :=
  (X.powersetCard 5).filter (fun Y => ¬ ∃ d ∈ badFourSets X c, d ⊆ Y)

lemma fiberMultiplicity_pos (X : Finset α) (c : Finset α → ℝ)
    (a : α) (g : Finset α) (hg : g ∈ vertexTriangles X a) :
    1 ≤ fiberMultiplicity X c a g := by
  have hp : 0 < ((vertexTriangles X a).filter (fun q => c q = c g)).card :=
    card_pos.mpr ⟨g, mem_filter.mpr ⟨hg, rfl⟩⟩
  exact hp

/-- Exact replacement for the source's lossy `sumN` inequality. No no-rainbow,
fixed-chord, or geometric assumption is required for this identity. -/
theorem neighborMass_add_slack (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37) :
    neighborMass X c + fiberSlack X c = 256410 + excess X c := by
  have per (a : α) (ha : a ∈ X) :
      (∑ g ∈ vertexTriangles X a, (fiberMultiplicity X c a g - 1)) +
        (∑ g ∈ vertexTriangles X a, (12 - fiberMultiplicity X c a g)) =
      6930 + ∑ g ∈ vertexTriangles X a, (fiberMultiplicity X c a g - 12) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ g ∈ vertexTriangles X a, (11 + (fiberMultiplicity X c a g - 12)) := by
        apply sum_congr rfl
        intro g hg
        have hm := fiberMultiplicity_pos X c a g hg
        omega
      _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
        have hcard : (vertexTriangles X a).card = 630 := Gv_card X hX ha
        rw [hcard]
  unfold neighborMass fiberSlack excess
  rw [← sum_add_distrib]
  calc
    _ = ∑ a ∈ X, (6930 + ∑ g ∈ vertexTriangles X a,
        (fiberMultiplicity X c a g - 12)) := sum_congr rfl per
    _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]

end W08ExcessCounting
/- END frozen module ExcessCounting -/

/- BEGIN frozen module SourceGraphSlack; SHA256 f7b6c72f3e73643dd1251694319ab299f36a37c2e03988ecea310d85450f288f -/
/-
# Retain the exact finite-graph slack in the original vertex budget

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
The adjacency, middle, triangle-flag and W-row predicates below reproduce
the original R3 vertex proof. Their relation to the generic graph counts is
proved explicitly. The final theorem copies original steps 1 and 2 and uses
the proved degree/slack identity instead of the lossy steps 4 and 5.

Original source: Git blob c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3, credited
to @bnb9001 with its inherited @ivillar, @Genbox, Marcus Buffett and
@lettucrisp fixed-chord and counting inputs. No original source is modified.
-/
namespace W08SourceGraphSlack
open Finset OMA.DenseMany W08ExcessCounting
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- The exact original source adjacency guard. -/
def Adj (c : Finset α → ℝ) (a : α) (g h : Finset α) : Prop :=
  a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2

noncomputable def adjacentTriangles (X : Finset α) (c : Finset α → ℝ)
    (a : α) (g : Finset α) : Finset (Finset α) :=
  (vertexTriangles X a).filter (Adj c a g)

lemma adjacentTriangles_explicit (X : Finset α) (c : Finset α → ℝ) (a : α)
    (g : Finset α) : adjacentTriangles X c a g =
      ((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun h => a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) := by
  ext h
  simp only [adjacentTriangles, vertexTriangles, Adj, mem_filter]

/-- The exact existential middle predicate in original steps 4 and 5. -/
def Middle (X : Finset α) (c : Finset α → ℝ) (a : α) (g : Finset α) : Prop :=
  ∃ u ∈ adjacentTriangles X c a g, ∃ v ∈ adjacentTriangles X c a g,
    u ≠ v ∧ (u ∩ v).card ≠ 2

noncomputable def middleFlags (X : Finset α) (c : Finset α → ℝ) (a : α) :
    Finset (Finset α) :=
  (vertexTriangles X a).filter (Middle X c a)

/-- This preserves the original 2≤degree and negated-middle flag guard. -/
noncomputable def triangleFlags (X : Finset α) (c : Finset α → ℝ) (a : α) :
    Finset (Finset α) :=
  (vertexTriangles X a).filter (fun g =>
    2 ≤ (adjacentTriangles X c a g).card ∧ ¬ Middle X c a g)

/-- The actual W row in the original vertex proof, including its color-fiber
erase, non-edge intersection guard, and unrestricted triangle witness domain. -/
noncomputable def WRow (X : Finset α) (c : Finset α → ℝ) (a : α)
    (g : Finset α) : Finset (Finset α) :=
  (((vertexTriangles X a).filter (fun q => c q = c g)).erase g).filter (fun q =>
    (g ∩ q).card ≠ 2 ∧
      ∃ h ∈ X.powersetCard 3, Adj c a g h ∧ Adj c a q h)

noncomputable def adjacencyMass (X : Finset α) (c : Finset α → ℝ) (a : α) : ℕ :=
  ∑ g ∈ vertexTriangles X a, (adjacentTriangles X c a g).card

noncomputable def vertexNeighborMass (X : Finset α) (c : Finset α → ℝ) (a : α) : ℕ :=
  ∑ g ∈ vertexTriangles X a,
    (((vertexTriangles X a).filter (fun q => c q = c g)).card - 1)

noncomputable def Phi (X : Finset α) (c : Finset α → ℝ) (a : α) : ℕ :=
  W08GraphSlack.phi (vertexTriangles X a) (Adj c a)

lemma adj_symmetric (c : Finset α → ℝ) (a : α) : ∀ ⦃g h⦄, Adj c a g h → Adj c a h g := by
  intro g h hgh
  exact OMA.DenseMany.adjR_symm hgh

lemma adj_irreflexive (c : Finset α → ℝ) (a : α) : ∀ g, ¬ Adj c a g g := by
  intro g h
  exact h.2.2.1 rfl

lemma graph_middle_iff (X : Finset α) (c : Finset α → ℝ) (a : α) (g : Finset α) :
    W08GraphSlack.IsOpenMiddle (vertexTriangles X a) (Adj c a) g ↔
      Middle X c a g := by
  constructor
  · rintro ⟨u, hu, v, hv, ne, nonadj⟩
    have hgu : Adj c a g u := (mem_filter.mp hu).2
    have hgv : Adj c a g v := (mem_filter.mp hv).2
    refine ⟨u, hu, v, hv, ne, ?_⟩
    intro hi
    exact nonadj ⟨hgu.2.1, hgv.2.1, ne,
      hgu.2.2.2.1.symm.trans hgv.2.2.2.1, hi⟩
  · rintro ⟨u, hu, v, hv, ne, hi⟩
    exact ⟨u, hu, v, hv, ne, fun h => hi h.2.2.2.2⟩

lemma graph_middleFlags_eq (X : Finset α) (c : Finset α → ℝ) (a : α) :
    W08GraphSlack.middleVertices (vertexTriangles X a) (Adj c a) = middleFlags X c a := by
  apply filter_congr
  intro g _
  exact graph_middle_iff X c a g

lemma graph_triangleFlags_eq (X : Finset α) (c : Finset α → ℝ) (a : α) :
    W08GraphSlack.triangleVertices (vertexTriangles X a) (Adj c a) =
      triangleFlags X c a := by
  apply filter_congr
  intro g _
  change (2 ≤ (adjacentTriangles X c a g).card ∧
      ¬ W08GraphSlack.IsOpenMiddle (vertexTriangles X a) (Adj c a) g) ↔
    (2 ≤ (adjacentTriangles X c a g).card ∧ ¬ Middle X c a g)
  rw [graph_middle_iff X c a g]

/-- Common adjacency forces equal colors; on such endpoints, nonadjacency
is exactly the source intersection-cardinality guard. -/
lemma twoStepRow_eq_WRow (X : Finset α) (c : Finset α → ℝ) (a : α)
    (g : Finset α) :
    W08GraphSlack.twoStepRow (vertexTriangles X a) (Adj c a) g = WRow X c a g := by
  ext q
  constructor
  · intro hq
    obtain ⟨hqG, ne, nonadj, h, hhG, hgh, hqh⟩ := mem_filter.mp hq
    have color : c q = c g := hqh.2.2.2.1.trans hgh.2.2.2.1.symm
    have inter : (g ∩ q).card ≠ 2 := by
      intro h2
      exact nonadj ⟨hgh.1, hqh.1, ne, color.symm, h2⟩
    exact mem_filter.mpr
      ⟨mem_erase.mpr ⟨ne.symm, mem_filter.mpr ⟨hqG, color⟩⟩,
        inter, h, (mem_filter.mp hhG).1, hgh, hqh⟩
  · intro hq
    obtain ⟨hqN, inter, h, hh3, hgh, hqh⟩ := mem_filter.mp hq
    obtain ⟨ne, hqC⟩ := mem_erase.mp hqN
    obtain ⟨hqG, _⟩ := mem_filter.mp hqC
    exact mem_filter.mpr ⟨hqG, ne.symm, (fun hgq => inter hgq.2.2.2.2),
      h, mem_filter.mpr ⟨hh3, hgh.2.1⟩, hgh, hqh⟩

lemma twoStepPairs_card_eq_source_sum (X : Finset α) (c : Finset α → ℝ) (a : α) :
    (W08GraphSlack.twoStepPairs (vertexTriangles X a) (Adj c a)).card =
      ∑ g ∈ vertexTriangles X a, (WRow X c a g).card := by
  rw [W08GraphSlack.twoStepPairs_card_eq_sum_rows]
  apply sum_congr rfl
  intro g _
  rw [twoStepRow_eq_WRow]

lemma degree_cap (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (a : α) (g : Finset α) (hg : g ∈ vertexTriangles X a) :
    (W08GraphSlack.neighbors (vertexTriangles X a) (Adj c a) g).card ≤ 2 := by
  obtain ⟨hg3, ag⟩ := mem_filter.mp hg
  refine le_trans (card_le_card ?_) (partner_le X c edges hg3 ag)
  intro h hh
  simp only [W08GraphSlack.neighbors, vertexTriangles, mem_filter, Adj] at hh ⊢
  exact ⟨hh.1.1, hh.2⟩

theorem source_incidence_identity (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (a : α) :
    2 * (middleFlags X c a).card =
      (∑ g ∈ vertexTriangles X a, (WRow X c a g).card) +
        (W08GraphSlack.doubleCommonPairs (vertexTriangles X a) (Adj c a)).card := by
  have h := W08GraphSlack.incidence_identity (vertexTriangles X a) (Adj c a)
    (adj_symmetric c a) (degree_cap X c edges a)
  rw [graph_middleFlags_eq, twoStepPairs_card_eq_source_sum] at h
  exact h

theorem source_phi_partition (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (a : α) :
    Phi X c a +
        (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card +
        (triangleFlags X c a).card +
        (W08GraphSlack.doubleCommonPairs (vertexTriangles X a) (Adj c a)).card =
      (vertexTriangles X a).card := by
  have h := W08GraphSlack.phi_partition (vertexTriangles X a) (Adj c a)
    (adj_symmetric c a) (degree_cap X c edges a)
  rw [graph_triangleFlags_eq] at h
  exact h

/-- The exact degree/slack identity, in the original source's W-row notation. -/
theorem source_degree_identity (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (a : α) :
    adjacencyMass X c a + Phi X c a =
      (vertexTriangles X a).card + (triangleFlags X c a).card +
        ∑ g ∈ vertexTriangles X a, (WRow X c a g).card := by
  have h := W08GraphSlack.degreeMass_add_phi (vertexTriangles X a) (Adj c a)
    (adj_symmetric c a) (degree_cap X c edges a)
  rw [graph_triangleFlags_eq, twoStepPairs_card_eq_source_sum] at h
  exact h

/- The original vertex budget with its exact nonnegative graph slack retained.
The original configuration, witness and cleanliness hypotheses are unchanged. -/
set_option maxHeartbeats 2400000 in
theorem vertex_bound_with_graph_slack (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (hE : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧ c (p Y) = c (q Y) ∧
       p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
       (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    2 * Ea.card + 2 * adjacencyMass X c a + Phi X c a ≤
      vertexNeighborMass X c a + 630 + (triangleFlags X c a).card := by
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
  have s1 := sum_le_sum step1
  simp only [sum_add_distrib] at s1
  have hN : ∀ g ∈ G, (N g).card = (G.filter (fun q => c q = c g)).card - 1 := by
    intro g hg
    exact card_erase_of_mem (mem_filter.mpr ⟨hg, rfl⟩ : g ∈ G.filter (fun q => c q = c g))
  rw [sum_congr rfl hN] at s1
  have row_agrees (g : Finset α) : W g = WRow X c a g := by
    ext z
    constructor <;> intro hz <;>
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
  have partners : (∑ g ∈ G, (Eg g).card) +
      (∑ g ∈ vertexTriangles X a, (WRow X c a g).card) +
      adjacencyMass X c a ≤ vertexNeighborMass X c a := by
    simpa only [row_agrees, hG, adjacencyMass, adjacentTriangles_explicit,
      vertexNeighborMass, vertexTriangles] using s1
  have degree := source_degree_identity X c edges a
  have size : (vertexTriangles X a).card = 630 := Gcard
  rw [size] at degree
  have finish (e ne nw na ph nt total : ℕ)
      (h1 : 2 * e ≤ ne) (h2 : ne + nw + na ≤ total)
      (h3 : na + ph = 630 + nt + nw) :
      2 * e + 2 * na + ph ≤ total + 630 + nt := by omega
  exact finish _ _ _ _ _ _ _ step2 partners degree

end W08SourceGraphSlack
/- END frozen module SourceGraphSlack -/

/- BEGIN frozen module NoRainbowGraphBudget; SHA256 584f99d237ccdcf4e1c8796f0d67bada52b0c9248724ae599fb601781b68285c -/
/-
# Actual global no-rainbow budget with the finite-graph slack retained

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
The clean-five witnesses, their assignment to a vertex, ordered adjacency
count, and exceptional-flag count are extracted from the pinned original
R3 argument. The new vertex theorem retains Phi in that same construction.
The graph-profile lower bound is derived from actual degree and flag counts.
No geometric bound on double-common-neighbor pairs is assumed in this file.
-/
namespace W08NoRainbowGraph
open Finset OMA.DenseMany W08ExcessCounting W08CollisionFibers W08SourceGraphSlack
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def phiTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, Phi X c a

noncomputable def adjacencyTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, adjacencyMass X c a

noncomputable def degreeOneTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card

noncomputable def triangleTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, (triangleFlags X c a).card

noncomputable def doublePairTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, (W08GraphSlack.doubleCommonPairs (vertexTriangles X a) (Adj c a)).card

/-- Every ordered edge-sharing collision appears at its two common vertices.
This is the exact original sumA proof, with its conclusion named. -/
theorem adjacency_total_ge (X : Finset α) (c : Finset α → ℝ) :
    2 * (collisionPairs X c).card ≤ adjacencyTotal X c := by
  simp only [collisionPairs, adjacencyTotal, adjacencyMass, adjacentTriangles_explicit,
    vertexTriangles]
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


/-- Sum the actual exceptional source flags using the frozen sharp12 theorem. -/
theorem triangle_total_le (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    triangleTotal X c ≤ 12 * (denseFourSets X c).card := by
  simp only [triangleTotal, denseFourSets, collisionFiber, collisionPairs]
  refine le_trans (le_of_eq ?_) (tri_bound12 X c edges)
  rw [card_filter_prod X (X.powersetCard 3)
    (fun a g => a ∈ g ∧ 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
  apply sum_congr rfl
  intro a _
  congr 1
  ext g
  simp only [triangleFlags, vertexTriangles, Middle, adjacentTriangles_explicit, mem_filter]
  tauto


/-- Sum the exact component-free vertex partition over the actual triangles. -/
theorem graph_partition_total (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    phiTotal X c + degreeOneTotal X c + triangleTotal X c + doublePairTotal X c = 23310 := by
  have per (a : α) (ha : a ∈ X) :
      Phi X c a +
        (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card +
        (triangleFlags X c a).card +
        (W08GraphSlack.doubleCommonPairs (vertexTriangles X a) (Adj c a)).card = 630 := by
    have h := source_phi_partition X c edges a
    have size : (vertexTriangles X a).card = 630 := Gv_card X hX ha
    rw [size] at h
    exact h
  have h := sum_congr rfl per
  simpa only [phiTotal, degreeOneTotal, triangleTotal, doublePairTotal,
    sum_add_distrib, sum_const, hX, smul_eq_mul] using h

/-- Degree-one vertices plus all degrees are at most twice the vertex count.
Combined with the actual ordered-collision incidence this yields the needed
global degree-one bound. -/
theorem degreeOne_add_two_collisions_le (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    degreeOneTotal X c + 2 * (collisionPairs X c).card ≤ 46620 := by
  have per (a : α) (ha : a ∈ X) :
      (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card +
        adjacencyMass X c a ≤ 1260 := by
    have partition := W08GraphSlack.vertex_partition (vertexTriangles X a) (Adj c a)
      (degree_cap X c edges a)
    have degree := W08GraphSlack.degree_identity (vertexTriangles X a) (Adj c a)
      (degree_cap X c edges a)
    have size : (vertexTriangles X a).card = 630 := Gv_card X hX ha
    change (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card +
      W08GraphSlack.degreeMass (vertexTriangles X a) (Adj c a) ≤ 1260
    omega
  have summed := sum_le_sum per
  have bound : degreeOneTotal X c + adjacencyTotal X c ≤ 46620 := by
    simpa only [degreeOneTotal, adjacencyTotal, sum_add_distrib,
      sum_const, hX, smul_eq_mul] using summed
  have incidence := adjacency_total_ge X c
  omega

/-- The lower bound for actual total graph slack before any geometric
double-common-neighbor estimate. It is independent of no-rainbow. -/
theorem phi_lower_bound (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    21978 ≤ phiTotal X c + 2 * (22644 - (collisionPairs X c).card) +
      12 * (denseFourSets X c).card + doublePairTotal X c := by
  have partition := graph_partition_total X c hX edges
  have one := degreeOne_add_two_collisions_le X c hX edges
  have triangles := triangle_total_le X c edges
  have cap : (collisionPairs X c).card ≤ 22644 := adj_upper X c hX edges
  have delta : 22644 - (collisionPairs X c).card + (collisionPairs X c).card = 22644 :=
    Nat.sub_add_cancel cap
  omega

/-- Actual clean-five witnesses, shadow count, and refined vertex sum.
The original no-rainbow hypothesis is the only source of the witnesses. -/
theorem no_rainbow_raw_budget (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    389277 ≤ (cleanFiveSets X c).card + 25 * (badFourSets X c).card ∧
    2 * (cleanFiveSets X c).card + 4 * (collisionPairs X c).card + phiTotal X c ≤
      neighborMass X c + 23310 + 12 * (denseFourSets X c).card ∧
    (collisionPairs X c).card ≤ 22644 := by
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
  have vb : ∀ a ∈ X,
      2 * (Ea a).card + 2 * adjacencyMass X c a + Phi X c a ≤
        vertexNeighborMass X c a + 630 + (triangleFlags X c a).card := by
    intro a ha
    apply vertex_bound_with_graph_slack X c hX edges ha (Ea a) p q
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
  have sumA := adjacency_total_ge X c
  have sumT := triangle_total_le X c edges
  have total := sum_le_sum vb
  simp only [sum_add_distrib, ← mul_sum, sum_const, hX, smul_eq_mul, sumE] at total
  change 2 * E.card + 2 * adjacencyTotal X c + phiTotal X c ≤
    neighborMass X c + 23310 + triangleTotal X c at total
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5)
    (fun Y => ∃ d ∈ D, d ⊆ Y)
  rw [← hEdef, card_powersetCard, hX,
    show Nat.choose 37 5 = 435897 by decide] at parts
  refine ⟨?_, ?_, ?_⟩
  · change 389277 ≤ E.card + 25 * D.card
    omega
  · change 2 * E.card + 4 * (collisionPairs X c).card + phiTotal X c ≤
      neighborMass X c + 23310 + 12 * (denseFourSets X c).card
    omega
  · exact adj_upper X c hX edges


/-- Bundle the actual raw no-rainbow budget with the actual graph-profile
lower bound for downstream geometric and packing composition. -/
theorem no_rainbow_graph_budgets (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    389277 ≤ (cleanFiveSets X c).card + 25 * (badFourSets X c).card ∧
    2 * (cleanFiveSets X c).card + 4 * (collisionPairs X c).card + phiTotal X c ≤
      neighborMass X c + 23310 + 12 * (denseFourSets X c).card ∧
    (collisionPairs X c).card ≤ 22644 ∧
    degreeOneTotal X c + 2 * (collisionPairs X c).card ≤ 46620 ∧
    21978 ≤ phiTotal X c + 2 * (22644 - (collisionPairs X c).card) +
      12 * (denseFourSets X c).card + doublePairTotal X c := by
  obtain ⟨shadow, vertex, cap⟩ := no_rainbow_raw_budget X c hX edges no
  exact ⟨shadow, vertex, cap, degreeOne_add_two_collisions_le X c hX edges,
    phi_lower_bound X c hX edges⟩

end W08NoRainbowGraph
/- END frozen module NoRainbowGraphBudget -/

/- BEGIN frozen module FourCycleLabels; SHA256 adfa7876ecb1f1e9913894b1c5326e34faa7646dca76e446aee9be29776df4fe -/
/-
Finite-set bridge from four adjacent triangles to four distinct ring vertices.
The abstract cycle consists of two-element sets after deleting a common apex.
No radius, geometric classification, or cardinal bound is assumed here.
Complete source candidate, UNCOMPILED.
-/

namespace W08FourCycleLabels
open Finset

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
lemma separated_ne {S T : Finset α} (h : Disjoint S T)
    {x y : α} (hx : x ∈ S) (hy : y ∈ T) : x ≠ y := by
  rintro rfl
  exact (disjoint_left.mp h) hx hy

lemma pair_eq_of_card_two {S : Finset α} (hS : S.card = 2)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    S = {x, y} := by
  have hsub : ({x, y} : Finset α) ⊆ S := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [mem_singleton.mp hz]
      exact hy
  apply (eq_of_subset_of_card_le hsub ?_).symm
  rw [hS, card_pair hne]

theorem four_cycle_labels (E0 E1 E2 E3 : Finset α)
    (c0 : E0.card = 2) (c1 : E1.card = 2)
    (c2 : E2.card = 2) (c3 : E3.card = 2)
    (d02 : Disjoint E0 E2) (d13 : Disjoint E1 E3)
    (n01 : (E0 ∩ E1).Nonempty) (n12 : (E1 ∩ E2).Nonempty)
    (n23 : (E2 ∩ E3).Nonempty) (n30 : (E3 ∩ E0).Nonempty) :
    ∃ b0 b1 b2 b3 : α,
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧
      b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      E0 = {b0, b1} ∧ E1 = {b1, b2} ∧
      E2 = {b2, b3} ∧ E3 = {b3, b0} := by
  obtain ⟨b1, hb1⟩ := n01
  obtain ⟨b2, hb2⟩ := n12
  obtain ⟨b3, hb3⟩ := n23
  obtain ⟨b0, hb0⟩ := n30
  obtain ⟨b10, b11⟩ := mem_inter.mp hb1
  obtain ⟨b21, b22⟩ := mem_inter.mp hb2
  obtain ⟨b32, b33⟩ := mem_inter.mp hb3
  obtain ⟨b03, b00⟩ := mem_inter.mp hb0
  have e01 : b0 ≠ b1 := separated_ne d13.symm b03 b11
  have e02 : b0 ≠ b2 := separated_ne d02 b00 b22
  have e03 : b0 ≠ b3 := separated_ne d02 b00 b32
  have e12 : b1 ≠ b2 := separated_ne d02 b10 b22
  have e13 : b1 ≠ b3 := separated_ne d13 b11 b33
  have e23 : b2 ≠ b3 := separated_ne d13 b21 b33
  exact ⟨b0, b1, b2, b3, e01, e02, e03, e12, e13, e23,
    pair_eq_of_card_two c0 b00 b10 e01,
    pair_eq_of_card_two c1 b11 b21 e12,
    pair_eq_of_card_two c2 b22 b32 e23,
    pair_eq_of_card_two c3 b33 b03 e03.symm⟩

lemma erase_inter_eq (a : α) (S T : Finset α) :
    S.erase a ∩ T.erase a = (S ∩ T).erase a := by
  ext x
  simp only [mem_inter, mem_erase]
  tauto

lemma erase_adjacent_nonempty {a : α} {S T : Finset α}
    (haS : a ∈ S) (haT : a ∈ T) (hcard : (S ∩ T).card = 2) :
    (S.erase a ∩ T.erase a).Nonempty := by
  apply card_pos.mp
  rw [erase_inter_eq, card_erase_of_mem (mem_inter.mpr ⟨haS, haT⟩), hcard]
  decide

lemma erase_opposite_disjoint {a : α} {S T : Finset α}
    (cS : S.card = 3) (cT : T.card = 3)
    (haS : a ∈ S) (haT : a ∈ T)
    (hne : S ≠ T) (hnot : (S ∩ T).card ≠ 2) :
    Disjoint (S.erase a) (T.erase a) := by
  have hpos : 0 < (S ∩ T).card := card_pos.mpr ⟨a, mem_inter.mpr ⟨haS, haT⟩⟩
  have hle := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
  have hlt : (S ∩ T).card < 3 := by
    by_contra hn
    have hge : 3 ≤ (S ∩ T).card := by omega
    have hS : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hT : S ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (hS.symm.trans hT)
  have hone : (S ∩ T).card = 1 := by omega
  have hzero : (S.erase a ∩ T.erase a).card = 0 := by
    rw [erase_inter_eq, card_erase_of_mem (mem_inter.mpr ⟨haS, haT⟩), hone]
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hzero)

theorem triangle_cycle_labels (a : α) (T0 T1 T2 T3 : Finset α)
    (c0 : T0.card = 3) (c1 : T1.card = 3)
    (c2 : T2.card = 3) (c3 : T3.card = 3)
    (a0 : a ∈ T0) (a1 : a ∈ T1) (a2 : a ∈ T2) (a3 : a ∈ T3)
    (d02 : T0 ≠ T2) (d13 : T1 ≠ T3)
    (i02 : (T0 ∩ T2).card ≠ 2) (i13 : (T1 ∩ T3).card ≠ 2)
    (i01 : (T0 ∩ T1).card = 2) (i12 : (T1 ∩ T2).card = 2)
    (i23 : (T2 ∩ T3).card = 2) (i30 : (T3 ∩ T0).card = 2) :
    ∃ b0 b1 b2 b3 : α,
      a ≠ b0 ∧ a ≠ b1 ∧ a ≠ b2 ∧ a ≠ b3 ∧
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧
      b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      T0 = {a, b0, b1} ∧ T1 = {a, b1, b2} ∧
      T2 = {a, b2, b3} ∧ T3 = {a, b3, b0} := by
  have e0 : (T0.erase a).card = 2 := by rw [card_erase_of_mem a0, c0]
  have e1 : (T1.erase a).card = 2 := by rw [card_erase_of_mem a1, c1]
  have e2 : (T2.erase a).card = 2 := by rw [card_erase_of_mem a2, c2]
  have e3 : (T3.erase a).card = 2 := by rw [card_erase_of_mem a3, c3]
  obtain ⟨b0, b1, b2, b3, n01, n02, n03, n12, n13, n23, h0, h1, h2, h3⟩ :=
    four_cycle_labels (T0.erase a) (T1.erase a) (T2.erase a) (T3.erase a)
      e0 e1 e2 e3
      (erase_opposite_disjoint c0 c2 a0 a2 d02 i02)
      (erase_opposite_disjoint c1 c3 a1 a3 d13 i13)
      (erase_adjacent_nonempty a0 a1 i01) (erase_adjacent_nonempty a1 a2 i12)
      (erase_adjacent_nonempty a2 a3 i23) (erase_adjacent_nonempty a3 a0 i30)
  have b0m : b0 ∈ T0.erase a := by rw [h0]; simp
  have b1m : b1 ∈ T0.erase a := by rw [h0]; simp
  have b2m : b2 ∈ T2.erase a := by rw [h2]; simp
  have b3m : b3 ∈ T2.erase a := by rw [h2]; simp
  refine ⟨b0, b1, b2, b3, (mem_erase.mp b0m).1.symm,
    (mem_erase.mp b1m).1.symm, (mem_erase.mp b2m).1.symm,
    (mem_erase.mp b3m).1.symm, n01, n02, n03, n12, n13, n23, ?_, ?_, ?_, ?_⟩
  · exact (insert_erase a0).symm.trans (congrArg (insert a) h0)
  · exact (insert_erase a1).symm.trans (congrArg (insert a) h1)
  · exact (insert_erase a2).symm.trans (congrArg (insert a) h2)
  · exact (insert_erase a3).symm.trans (congrArg (insert a) h3)

end W08FourCycleLabels
/- END frozen module FourCycleLabels -/

/- BEGIN frozen module ComplementaryPairs; SHA256 7a4ba9040d04d37236144b64a178bbc4040d5c74d6d0a7eedfa1c44cd99e6f2b -/
/-
Finite fiber bound for the four-cycle continuation.

On a four-set there are six ordered complementary two-set partitions.
If one complementary pair has equal weight, that pair and its reversal
exclude two choices, leaving at most four unequal-weight ordered pairs.

The weight is arbitrary. The geometric application uses the sum of the two
point vectors. The existence and interpretation of the geometric witness
must be proved separately; this file does not assume a desired cardinal
bound or a desired Erdős theorem.

Complete proof candidate, UNCOMPILED in this workspace.
-/

namespace W08ComplementaryPairs
open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α]

noncomputable def equalSides (Q : Finset α) (weight : Finset α → β) :
    Finset (Finset α) := by
  classical
  exact (Q.powersetCard 2).filter fun B => weight B = weight (Q \ B)

noncomputable def unequalSides (Q : Finset α) (weight : Finset α → β) :
    Finset (Finset α) := by
  classical
  exact (Q.powersetCard 2).filter fun B => weight B ≠ weight (Q \ B)

noncomputable def orderedUnequalPairs (Q : Finset α) (weight : Finset α → β) :
    Finset (Finset α × Finset α) := by
  classical
  exact ((Q.powersetCard 2) ×ˢ (Q.powersetCard 2)).filter fun p =>
    p.1 ∩ p.2 = ∅ ∧ p.1 ∪ p.2 = Q ∧ weight p.1 ≠ weight p.2

lemma complement_twice {Q B : Finset α} (hB : B ⊆ Q) :
    Q \ (Q \ B) = B := by
  classical
  ext x
  simp only [mem_sdiff]
  constructor
  · intro hx
    by_contra hn
    exact hx.2 ⟨hx.1, hn⟩
  · intro hx
    exact ⟨hB hx, fun hy => hy.2 hx⟩

lemma complement_card_two {Q B : Finset α}
    (hQ : Q.card = 4) (hB : B ∈ Q.powersetCard 2) :
    Q \ B ∈ Q.powersetCard 2 := by
  obtain ⟨hBQ, hB2⟩ := mem_powersetCard.mp hB
  refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
  rw [card_sdiff_of_subset hBQ, hQ, hB2]

lemma side_ne_complement {Q B : Finset α} (hB : B.card = 2) :
    B ≠ Q \ B := by
  intro heq
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < B.card by omega)
  have hx' : x ∈ Q \ B := by rw [← heq]; exact hx
  exact (mem_sdiff.mp hx').2 hx

lemma complement_of_partition {Q B C : Finset α}
    (hdis : B ∩ C = ∅) (hun : B ∪ C = Q) :
    C = Q \ B := by
  classical
  have apart : ∀ x, x ∈ B → x ∈ C → False := by
    intro x hxB hxC
    have hx : x ∈ B ∩ C := mem_inter.mpr ⟨hxB, hxC⟩
    rw [hdis] at hx
    simp at hx
  ext x
  constructor
  · intro hx
    apply mem_sdiff.mpr
    constructor
    · rw [← hun]
      exact mem_union_right _ hx
    · exact fun hxB => apart x hxB hx
  · intro hx
    obtain ⟨hxQ, hxB⟩ := mem_sdiff.mp hx
    rw [← hun] at hxQ
    exact (mem_union.mp hxQ).resolve_left hxB

theorem unequalSides_card_le_four (Q : Finset α) (weight : Finset α → β)
    (hQ : Q.card = 4)
    (witness : ∃ B ∈ Q.powersetCard 2, weight B = weight (Q \ B)) :
    (unequalSides Q weight).card ≤ 4 := by
  classical
  obtain ⟨B, hB, hweight⟩ := witness
  have hC := complement_card_two hQ hB
  have hBQ := (mem_powersetCard.mp hB).1
  have hB2 := (mem_powersetCard.mp hB).2
  have hBC : B ≠ Q \ B := side_ne_complement hB2
  have hBeq : B ∈ equalSides Q weight :=
    mem_filter.mpr ⟨hB, hweight⟩
  have hCeq : Q \ B ∈ equalSides Q weight := by
    apply mem_filter.mpr
    refine ⟨hC, ?_⟩
    rw [complement_twice hBQ]
    exact hweight.symm
  have hpair : ({B, Q \ B} : Finset (Finset α)) ⊆ equalSides Q weight := by
    intro C hC'
    rcases mem_insert.mp hC' with rfl | hC'
    · exact hBeq
    · rw [mem_singleton.mp hC']
      exact hCeq
  have hlow := card_le_card hpair
  rw [card_pair hBC] at hlow
  have htotal : (Q.powersetCard 2).card = 6 := by
    rw [card_powersetCard, hQ]
    decide
  have hsplit : (equalSides Q weight).card + (unequalSides Q weight).card = 6 := by
    simpa only [equalSides, unequalSides, ne_eq, htotal] using
      (card_filter_add_card_filter_not (s := Q.powersetCard 2)
        (fun C => weight C = weight (Q \ C)))
  omega

theorem orderedUnequalPairs_card_le_four (Q : Finset α) (weight : Finset α → β)
    (hQ : Q.card = 4)
    (witness : ∃ B ∈ Q.powersetCard 2, weight B = weight (Q \ B)) :
    (orderedUnequalPairs Q weight).card ≤ 4 := by
  classical
  apply le_trans ?_ (unequalSides_card_le_four Q weight hQ witness)
  apply card_le_card_of_injOn (fun p : Finset α × Finset α => p.1)
  · intro p hp
    obtain ⟨hprod, hdis, hun, hweight⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨(mem_product.mp hprod).1, ?_⟩
    rw [← complement_of_partition hdis hun]
    exact hweight
  · intro p hp q hq heq
    obtain ⟨_, hpdis, hpun, _⟩ := mem_filter.mp hp
    obtain ⟨_, hqdis, hqun, _⟩ := mem_filter.mp hq
    apply Prod.ext heq
    calc
      p.2 = Q \ p.1 := complement_of_partition hpdis hpun
      _ = Q \ q.1 := congrArg (fun B => Q \ B) heq
      _ = q.2 := (complement_of_partition hqdis hqun).symm

end W08ComplementaryPairs
/- END frozen module ComplementaryPairs -/

/- BEGIN frozen module FourCycleFiberCount; SHA256 c4f6c8b621e82bd32d2a117d7023d9ff6948c487bed553508973a5c72411b0b4 -/
/-
Actual finite fiber counting for the four-cycle correction.

A flag is an apex and an ordered pair of triangles. Removing the apex gives
an ordered complementary two-set partition of a four-set. The geometric
application must establish the pointwise `Admissible` fields: unequal sums
on the two opposite boundary edges and an equal-sum diagonal partition.
This module proves the cardinal bound from those pointwise data; it does
not assume a cardinal inequality or claim to finish the geometric bridge.

Complete proof candidate, UNCOMPILED in this workspace.
-/

namespace W08FourCycleFiberCount
open Finset
open scoped Classical
open W08ComplementaryPairs

variable {α β : Type*} [DecidableEq α]

private lemma card_filter_product {γ δ : Type*} (S : Finset γ) (T : Finset δ)
    (P : γ → δ → Prop) [∀ u v, Decidable (P u v)] :
    ((S ×ˢ T).filter (fun z => P z.1 z.2)).card =
      ∑ u ∈ S, (T.filter (P u)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

abbrev Flag (α : Type*) := α × (Finset α × Finset α)

def ring (f : Flag α) : Finset α := (f.2.1 ∪ f.2.2).erase f.1

noncomputable def keys (X : Finset α) (C : Finset (Finset α)) :
    Finset (Finset α × α) := by
  classical
  exact (C ×ˢ X).filter fun qa => qa.2 ∉ qa.1

/-- Pointwise geometric interfaces, not assumptions about total cardinality. -/
structure Admissible (X : Finset α) (C : Finset (Finset α))
    (weight : Finset α → β) (f : Flag α) : Prop where
  apex_mem : f.1 ∈ X
  left_apex : f.1 ∈ f.2.1
  right_apex : f.1 ∈ f.2.2
  ring_mem : ring f ∈ C
  pair_mem : (f.2.1.erase f.1, f.2.2.erase f.1) ∈
    orderedUnequalPairs (ring f) weight
  equal_witness : ∃ B ∈ (ring f).powersetCard 2,
    weight B = weight (ring f \ B)

lemma keys_card (X : Finset α) (C : Finset (Finset α))
    (hC : C ⊆ X.powersetCard 4) :
    (keys X C).card = (X.card - 4) * C.card := by
  classical
  change ((C ×ˢ X).filter (fun qa => qa.2 ∉ qa.1)).card = _
  rw [card_filter_product C X (fun Q a => a ∉ Q)]
  have each (Q : Finset α) (hQ : Q ∈ C) :
      (X.filter (fun a => a ∉ Q)).card = X.card - 4 := by
    obtain ⟨hQX, hQ4⟩ := mem_powersetCard.mp (hC hQ)
    have heq : X.filter (fun a => a ∉ Q) = X \ Q := by
      ext a
      simp only [mem_filter, mem_sdiff]
    rw [heq, card_sdiff_of_subset hQX, hQ4]
  rw [sum_congr rfl each, sum_const, smul_eq_mul, mul_comm]

theorem card_le_four_times_keys (X : Finset α) (C : Finset (Finset α))
    (weight : Finset α → β) (F : Finset (Flag α))
    (hC : C ⊆ X.powersetCard 4)
    (data : ∀ f ∈ F, Admissible X C weight f) :
    F.card ≤ 4 * (keys X C).card := by
  classical
  let key : Flag α → Finset α × α := fun f => (ring f, f.1)
  have maps : ∀ f ∈ F, key f ∈ keys X C := by
    intro f hf
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨(data f hf).ring_mem, (data f hf).apex_mem⟩, ?_⟩
    simp [key, ring]
  have fiber_bound (qa : Finset α × α) (hqa : qa ∈ keys X C) :
      (F.filter (fun f => key f = qa)).card ≤ 4 := by
    by_cases hempty : F.filter (fun f => key f = qa) = ∅
    · rw [hempty, card_empty]
      omega
    obtain ⟨f0, hf0⟩ := nonempty_iff_ne_empty.mpr hempty
    obtain ⟨hf0F, hf0key⟩ := mem_filter.mp hf0
    have hQ0 : ring f0 = qa.1 := congrArg Prod.fst hf0key
    have hQ : qa.1 ∈ C := (mem_product.mp (mem_filter.mp hqa).1).1
    have hQ4 : qa.1.card = 4 := (mem_powersetCard.mp (hC hQ)).2
    have witness : ∃ B ∈ qa.1.powersetCard 2,
        weight B = weight (qa.1 \ B) := by
      simpa only [hQ0] using (data f0 hf0F).equal_witness
    apply le_trans ?_ (orderedUnequalPairs_card_le_four qa.1 weight hQ4 witness)
    apply card_le_card_of_injOn
      (fun f : Flag α => (f.2.1.erase f.1, f.2.2.erase f.1))
    · intro f hf
      obtain ⟨hfF, hfkey⟩ := mem_filter.mp hf
      have hQf : ring f = qa.1 := congrArg Prod.fst hfkey
      change (f.2.1.erase f.1, f.2.2.erase f.1) ∈ orderedUnequalPairs qa.1 weight
      rw [← hQf]
      exact (data f hfF).pair_mem
    · intro f hf g hg heq
      obtain ⟨hfF, hfkey⟩ := mem_filter.mp hf
      obtain ⟨hgF, hgkey⟩ := mem_filter.mp hg
      have hapex : f.1 = g.1 :=
        (congrArg Prod.snd hfkey).trans (congrArg Prod.snd hgkey).symm
      have hleft := congrArg Prod.fst heq
      have hright := congrArg Prod.snd heq
      apply Prod.ext hapex
      apply Prod.ext
      · exact (insert_erase (data f hfF).left_apex).symm.trans
          ((congrArg₂ (fun a s => insert a s) hapex hleft).trans
            (insert_erase (data g hgF).left_apex))
      · exact (insert_erase (data f hfF).right_apex).symm.trans
          ((congrArg₂ (fun a s => insert a s) hapex hright).trans
            (insert_erase (data g hgF).right_apex))
  calc
    F.card = ∑ qa ∈ keys X C, (F.filter (fun f => key f = qa)).card :=
      card_eq_sum_card_fiberwise maps
    _ ≤ ∑ qa ∈ keys X C, 4 := sum_le_sum fiber_bound
    _ = 4 * (keys X C).card := by
      rw [sum_const, smul_eq_mul, mul_comm]

theorem card_le_four_times_complements (X : Finset α) (C : Finset (Finset α))
    (weight : Finset α → β) (F : Finset (Flag α))
    (hC : C ⊆ X.powersetCard 4)
    (data : ∀ f ∈ F, Admissible X C weight f) :
    F.card ≤ 4 * (X.card - 4) * C.card := by
  have h := card_le_four_times_keys X C weight F hC data
  rw [keys_card X C hC] at h
  simpa only [Nat.mul_assoc] using h

theorem card_le_132 (X : Finset α) (C : Finset (Finset α))
    (weight : Finset α → β) (F : Finset (Flag α))
    (hX : X.card = 37) (hC : C ⊆ X.powersetCard 4)
    (data : ∀ f ∈ F, Admissible X C weight f) :
    F.card ≤ 132 * C.card := by
  have h := card_le_four_times_complements X C weight F hC data
  norm_num only [hX] at h
  exact h

end W08FourCycleFiberCount
/- END frozen module FourCycleFiberCount -/

/- BEGIN frozen module FourCycleGeometry; SHA256 7120ea9003c37268b790f040f008abae2c8f655b2dee3618dfe55986a3d53314 -/
/-
# Actual equal-radius fan four-cycles and their two-pair ring geometry

Complete intended local proof source, UNCOMPILED. No Lean runtime or checker is
available in this workspace. No declaration here is an accepted catalog proof.

All geometric predicates and the two central-reflection inputs are the actual
ones from the authorized fork's R1 reduction at commit
9022c04362ddea54f83818720ab39cf3251986c7, Git blob
e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f:
  Erdos827Fan.chord_sum
  Erdos827Fan.third_face_forces_fourth
  Erdos827Fan.radius_coloring

The original R1 credits @ivillar and @Genbox for fixed-chord/radius coloring.
The small `four_not_on_one` proof below reproduces R1's private helper in this
new namespace. The remaining arguments are the present local continuation.

The first main lemma starts from five distinct actual points and four actual
OnCircleOfRadius fan faces. A parallelogram identity or two-pair assertion is
not an input to that lemma. The separate parallelogram lemmas expose reusable
geometric intermediate results. The final certificate composes all of them.
-/

namespace W08FourCycleGeometry
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Exact local copy of the original private R1 four-point exclusion. -/
lemma four_not_on_one {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (o : ℝ²) (r : ℝ) (ao : dist a o = r) (bo : dist b o = r)
    (co : dist c o = r) (do' : dist d o = r) : False := by
  apply gp.2 (({a,b,c,d} : Finset ℝ²) : Set ℝ²) m
  · simp [ab,ac,ad,bc,bd,cd]
  · refine ⟨o,r,?_⟩
    intro x hx
    simp only [mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption

/-- Reflecting both the point and center preserves distance. -/
lemma half_turn_dist (k x o : ℝ²) :
    dist (k - x) (k - o) = dist x o := by
  rw [dist_comm x o, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- The actual circle predicate is preserved by a half-turn of the point set. -/
lemma onCircle_half_turn {T : Finset ℝ²} {r : ℝ}
    (k : ℝ²) (h : OnCircleOfRadius T r) :
    OnCircleOfRadius (T.image (fun x => k - x)) r := by
  obtain ⟨o, ho⟩ := h
  refine ⟨k - o, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (half_turn_dist k x o).trans (ho x hx)

/-- In the labeling `a+d=b+c`, reflection pairs faces `abc` and `bcd`. -/
lemma parallelogram_first_pair {a b c d : ℝ²}
    (para : a + d = b + c) {r : ℝ}
    (abc : OnCircleOfRadius {a,b,c} r) :
    OnCircleOfRadius {b,c,d} r := by
  have ha : a + d - a = d := by abel
  have hb : a + d - b = c := by rw [para]; abel
  have hc : a + d - c = b := by rw [para]; abel
  have himage : ({a,b,c} : Finset ℝ²).image (fun x => a + d - x) = {b,c,d} := by
    rw [image_insert, image_insert, image_singleton, ha, hb, hc]
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  rw [← himage]
  exact onCircle_half_turn (a + d) abc

/-- In the same labeling, reflection pairs faces `abd` and `acd`. -/
lemma parallelogram_second_pair {a b c d : ℝ²}
    (para : a + d = b + c) {r : ℝ}
    (abd : OnCircleOfRadius {a,b,d} r) :
    OnCircleOfRadius {a,c,d} r := by
  have ha : a + d - a = d := by abel
  have hb : a + d - b = c := by rw [para]; abel
  have hd : a + d - d = a := by abel
  have himage : ({a,b,d} : Finset ℝ²).image (fun x => a + d - x) = {a,c,d} := by
    rw [image_insert, image_insert, image_singleton, ha, hb, hd]
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  rw [← himage]
  exact onCircle_half_turn (a + d) abd

/-- A general-position parallelogram cannot have three equal-radius faces.
This uses the actual center identity, with no circumradius/area formula. -/
theorem parallelogram_not_three_equal {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (para : a + d = b + c) {r : ℝ}
    (abc : OnCircleOfRadius {a,b,c} r)
    (abd : OnCircleOfRadius {a,b,d} r)
    (acd : OnCircleOfRadius {a,c,d} r) : False := by
  obtain ⟨o, ho⟩ := abc
  obtain ⟨p, hp⟩ := abd
  obtain ⟨q, hq⟩ := acd
  have ao := ho a (by simp)
  have bo := ho b (by simp)
  have co := ho c (by simp)
  have ap := hp a (by simp)
  have bp := hp b (by simp)
  have dp := hp d (by simp)
  have aq := hq a (by simp)
  have cq := hq c (by simp)
  have dq := hq d (by simp)
  have distinct := four_not_on_one gp m ab ac ad bc bd cd
  have op : o ≠ p := by
    intro h
    exact distinct o r ao bo co (by simpa only [h] using dp)
  have oq : o ≠ q := by
    intro h
    exact distinct o r ao bo co (by simpa only [h] using dq)
  have pq : p ≠ q := by
    intro h
    exact distinct p r ap bp (by simpa only [h] using cq) dp
  have center_identity :=
    (Erdos827Fan.third_face_forces_fourth ab ac ad op oq pq
      ao bo co ap bp dp aq cq dq).1
  have oa : o = a := by
    ext i
    have h := congrArg (fun z : ℝ² => z i) center_identity
    have k := congrArg (fun z : ℝ² => z i) para
    change d i = a i + b i + c i - (o i + o i) at h
    change a i + d i = b i + c i at k
    linarith
  have rzero : r = 0 := by
    rw [oa, dist_self] at ao
    exact ao.symm
  have ba : b = a := dist_eq_zero.mp (by simpa only [oa, rzero] using bo)
  exact ab ba.symm

/-- Every general-position parallelogram has exactly two distinct face radii,
each attained on the indicated pair of opposite faces. Existence comes from
the original actual radius coloring; neither radius is supplied as a premise. -/
theorem parallelogram_radius_pairs {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (para : a + d = b + c) :
    ∃ r s : ℝ, r ≠ s ∧
      OnCircleOfRadius {a,b,c} r ∧ OnCircleOfRadius {b,c,d} r ∧
      OnCircleOfRadius {a,b,d} s ∧ OnCircleOfRadius {a,c,d} s := by
  obtain ⟨col, track, _⟩ := Erdos827Fan.radius_coloring X gp
  have ha : a ∈ X := m (by simp)
  have hb : b ∈ X := m (by simp)
  have hc : c ∈ X := m (by simp)
  have hd : d ∈ X := m (by simp)
  have sabc : ({a,b,c} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have sabd : ({a,b,d} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
  have nABC : ({a,b,c} : Finset ℝ²).card = 3 := by simp [ab, ac, bc]
  have nABD : ({a,b,d} : Finset ℝ²).card = 3 := by simp [ab, ad, bd]
  have hABC : OnCircleOfRadius {a,b,c} (col {a,b,c}) :=
    (track {a,b,c} sabc nABC (col {a,b,c})).mp rfl
  have hABD : OnCircleOfRadius {a,b,d} (col {a,b,d}) :=
    (track {a,b,d} sabd nABD (col {a,b,d})).mp rfl
  have hBCD := parallelogram_first_pair para hABC
  have hACD := parallelogram_second_pair para hABD
  refine ⟨col {a,b,c}, col {a,b,d}, ?_, hABC, hBCD, hABD, hACD⟩
  intro h
  exact parallelogram_not_three_equal gp m ab ac ad bc bd cd para hABC
    (by simpa only [h] using hABD) (by simpa only [h] using hACD)

/-- Four consecutive equal-radius fan faces force an actual parallelogram on
the four ring vertices. The assumptions are actual GP, membership, distinctness,
and circle-radius predicates; the center identities are derived internally. -/
theorem four_cycle_parallelogram {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d e : ℝ²} (m : ({a,b,c,d,e} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (acd : OnCircleOfRadius {a,c,d} r)
    (ade : OnCircleOfRadius {a,d,e} r)
    (aeb : OnCircleOfRadius {a,e,b} r) :
    b + d = c + e := by
  obtain ⟨o, ho⟩ := abc
  obtain ⟨p, hp⟩ := acd
  obtain ⟨q, hq⟩ := ade
  obtain ⟨s, hs⟩ := aeb
  have ao := ho a (by simp)
  have bo := ho b (by simp)
  have co := ho c (by simp)
  have ap := hp a (by simp)
  have cp := hp c (by simp)
  have dp := hp d (by simp)
  have aq := hq a (by simp)
  have dq := hq d (by simp)
  have eq' := hq e (by simp)
  have as' := hs a (by simp)
  have es := hs e (by simp)
  have bs := hs b (by simp)
  have ha : a ∈ X := m (by simp)
  have hb : b ∈ X := m (by simp)
  have hc : c ∈ X := m (by simp)
  have hd : d ∈ X := m (by simp)
  have he : e ∈ X := m (by simp)
  have mabcd : ({a,b,c,d} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have mabce : ({a,b,c,e} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr he)))
  have macde : ({a,c,d,e} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hc (insert_subset hd (singleton_subset_iff.mpr he)))
  have mabde : ({a,b,d,e} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (insert_subset hd (singleton_subset_iff.mpr he)))
  have op : o ≠ p := by
    intro h
    exact four_not_on_one gp mabcd ab ac ad bc bd cd o r ao bo co
      (by simpa only [h] using dp)
  have os : o ≠ s := by
    intro h
    exact four_not_on_one gp mabce ab ac ae bc be ce o r ao bo co
      (by simpa only [h] using es)
  have pq : p ≠ q := by
    intro h
    exact four_not_on_one gp macde ac ad ae cd ce de p r ap cp dp
      (by simpa only [h] using eq')
  have qs : q ≠ s := by
    intro h
    exact four_not_on_one gp mabde ab ad ae bd be de q r aq
      (by simpa only [h] using bs) dq eq'
  have hAB := Erdos827Fan.chord_sum ab os ao as' bo bs
  have hAC := Erdos827Fan.chord_sum ac op ao ap co cp
  have hAD := Erdos827Fan.chord_sum ad pq ap aq dp dq
  have hAE := Erdos827Fan.chord_sum ae qs aq as' eq' es
  ext i
  have h0 := congrArg (fun z : ℝ² => z i) hAB
  have h1 := congrArg (fun z : ℝ² => z i) hAC
  have h2 := congrArg (fun z : ℝ² => z i) hAD
  have h3 := congrArg (fun z : ℝ² => z i) hAE
  change a i + b i = o i + s i at h0
  change a i + c i = o i + p i at h1
  change a i + d i = p i + q i at h2
  change a i + e i = q i + s i at h3
  change b i + d i = c i + e i
  linarith

/-- The complementary boundary edges have unequal sums, even though the
diagonal complementary pair has equal sums. -/
lemma parallelogram_boundary_sums_ne {b c d e : ℝ²}
    (para : b + d = c + e) (cd : c ≠ d) :
    b + c ≠ d + e := by
  intro h
  apply cd
  ext i
  have p := congrArg (fun z : ℝ² => z i) para
  have q := congrArg (fun z : ℝ² => z i) h
  change b i + d i = c i + e i at p
  change b i + c i = d i + e i at q
  linarith

/-- Actual ring certificate, including both boundary-pair exclusions and the
two distinct face radii. This is intended for the ordered bad-pair fiber map. -/
theorem four_cycle_certificate {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d e : ℝ²} (m : ({a,b,c,d,e} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (acd : OnCircleOfRadius {a,c,d} r)
    (ade : OnCircleOfRadius {a,d,e} r)
    (aeb : OnCircleOfRadius {a,e,b} r) :
    b + d = c + e ∧ b + c ≠ d + e ∧ c + d ≠ e + b ∧
      ∃ u v : ℝ, u ≠ v ∧
        OnCircleOfRadius {b,c,e} u ∧ OnCircleOfRadius {c,e,d} u ∧
        OnCircleOfRadius {b,c,d} v ∧ OnCircleOfRadius {b,e,d} v := by
  have para := four_cycle_parallelogram gp m ab ac ad ae bc bd be cd ce de
    abc acd ade aeb
  have first := parallelogram_boundary_sums_ne para cd
  have para' : c + e = d + b := by simpa only [add_comm b d] using para.symm
  have second := parallelogram_boundary_sums_ne para' de
  have ring : ({b,c,e,d} : Finset ℝ²) ⊆ X := by
    intro x hx
    apply m
    simp only [mem_insert, mem_singleton] at hx ⊢
    tauto
  refine ⟨para, first, second, ?_⟩
  exact parallelogram_radius_pairs gp ring bc be bd ce cd de.symm para

end W08FourCycleGeometry
/- END frozen module FourCycleGeometry -/

/- BEGIN frozen module FourFaceClassification; SHA256 48c7c41893b578ac7f6f205db0d7dddaf9a7b22c82d171d22226039d59ff0334 -/
/-
Exact finite four-color classification and summed collision identities.
Complete proof source, UNCOMPILED in this workspace.

The assumptions are equality closure of three distinct faces, not the desired
arithmetic identities. The geometric source of this closure is complete_block;
see GeometricFaceClosure.lean and COLLISION_INTEGRATION.md.

No admission, added axiom, native_decide, or kernel-verification claim.
-/
namespace W08FourFaces
open Finset
open scoped Classical

variable {β : Type*} [DecidableEq β]

/-- Ordered distinct index pairs with equal colors. -/
def equalPairs (f : Fin 4 → β) : Finset (Fin 4 × Fin 4) :=
  (univ ×ˢ univ).filter (fun ij => ij.1 ≠ ij.2 ∧ f ij.1 = f ij.2)

def pairCount (f : Fin 4 → β) : ℕ := (equalPairs f).card

abbrev HasCollision (f : Fin 4 → β) : Prop :=
  f 0 = f 1 ∨ f 0 = f 2 ∨ f 0 = f 3 ∨
  f 1 = f 2 ∨ f 1 = f 3 ∨ f 2 = f 3

/-- Exactly two color classes, each containing two indices. -/
abbrev TwoPairs (f : Fin 4 → β) : Prop :=
  (f 0 = f 1 ∧ f 2 = f 3 ∧ f 0 ≠ f 2) ∨
  (f 0 = f 2 ∧ f 1 = f 3 ∧ f 0 ≠ f 1) ∨
  (f 0 = f 3 ∧ f 1 = f 2 ∧ f 0 ≠ f 1)

abbrev AllFour (f : Fin 4 → β) : Prop :=
  f 0 = f 1 ∧ f 0 = f 2 ∧ f 0 = f 3

/-- Any three equal colors force the fourth. -/
abbrev NoThreeOne (f : Fin 4 → β) : Prop :=
  (f 0 = f 1 → f 0 = f 2 → f 0 = f 3) ∧
  (f 0 = f 1 → f 0 = f 3 → f 0 = f 2) ∧
  (f 0 = f 2 → f 0 = f 3 → f 0 = f 1) ∧
  (f 1 = f 2 → f 1 = f 3 → f 1 = f 0)

omit [DecidableEq β] in
theorem hasCollision_iff_not_injective (f : Fin 4 → β) :
    HasCollision f ↔ ¬ Function.Injective f := by
  classical
  constructor
  · intro h hi
    rcases h with h | h | h | h | h | h
    all_goals
      have hindices := congrArg Fin.val (hi h)
      norm_num at hindices
  · intro hn
    by_contra hno
    apply hn
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [HasCollision, eq_comm]

omit [DecidableEq β] in
theorem allFour_iff_constant (f : Fin 4 → β) :
    AllFour f ↔ ∀ i, f i = f 0 := by
  constructor
  · rintro ⟨h01, h02, h03⟩ i
    fin_cases i <;> simp_all
  · intro h
    exact ⟨(h 1).symm, (h 2).symm, (h 3).symm⟩

/- Exact classification of the four actual finite index colors.
The forbidden (3,1) pattern is ruled out by NoThreeOne, not assumed away
as an arithmetic bound. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem four_color_classification (f : Fin 4 → β) (h : NoThreeOne f) :
    pairCount f =
      2 * (if HasCollision f then 1 else 0) +
      2 * (if TwoPairs f then 1 else 0) +
      10 * (if AllFour f then 1 else 0) ∧
    (6 ≤ pairCount f ↔ AllFour f) ∧
    (pairCount f = 4 ↔ TwoPairs f) ∧
    (0 < pairCount f ↔ HasCollision f) := by
  have table : ∀ a b c d : Fin 4,
      let g : Fin 4 → Fin 4 := ![a,b,c,d]
      NoThreeOne g →
        pairCount g =
          2 * (if HasCollision g then 1 else 0) +
          2 * (if TwoPairs g then 1 else 0) +
          10 * (if AllFour g then 1 else 0) ∧
        (6 ≤ pairCount g ↔ AllFour g) ∧
        (pairCount g = 4 ↔ TwoPairs g) ∧
        (0 < pairCount g ↔ HasCollision g) := by
    decide
  let rank (x : β) : Fin 4 :=
    if x = f 0 then 0 else if x = f 1 then 1 else if x = f 2 then 2 else 3
  let g : Fin 4 → Fin 4 := fun i => rank (f i)
  have lift (i : Fin 4) : f (g i) = f i := by
    dsimp only [g, rank]
    split_ifs with h0 h1 h2
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · fin_cases i
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
      · rfl
  have eqv (i j : Fin 4) : g i = g j ↔ f i = f j := by
    constructor
    · intro e
      exact (lift i).symm.trans ((congrArg f e).trans (lift j))
    · exact congrArg rank
  have vector_eq : (![g 0, g 1, g 2, g 3] : Fin 4 → Fin 4) = g := by
    funext i
    fin_cases i <;> rfl
  have no_three : NoThreeOne g := by
    simpa only [NoThreeOne, eqv] using h
  have checked := table (g 0) (g 1) (g 2) (g 3)
  dsimp only at checked
  rw [vector_eq] at checked
  have result := checked no_three
  have count : pairCount g = pairCount f := by
    unfold pairCount
    apply congrArg Finset.card
    ext ij
    simp only [equalPairs, mem_filter, eqv]
  simpa only [count, HasCollision, TwoPairs, AllFour, ne_eq, eqv] using result

/-- Sum the exact local classification over any finite family of four-faces.
All counts are defined by finite color predicates. -/
theorem indexed_collision_identity {ι : Type*} [DecidableEq ι]
    (Qs : Finset ι) (color : ι → Fin 4 → β)
    (closed : ∀ Q ∈ Qs, NoThreeOne (color Q)) :
    (∑ Q ∈ Qs, pairCount (color Q)) =
      2 * (Qs.filter (fun Q => ¬ Function.Injective (color Q))).card +
      2 * (Qs.filter (fun Q => TwoPairs (color Q))).card +
      10 * (Qs.filter (fun Q => AllFour (color Q))).card ∧
    (Qs.filter (fun Q => 6 ≤ pairCount (color Q))).card =
      (Qs.filter (fun Q => AllFour (color Q))).card := by
  classical
  constructor
  · calc
      _ = ∑ Q ∈ Qs,
          (2 * (if ¬ Function.Injective (color Q) then 1 else 0) +
           2 * (if TwoPairs (color Q) then 1 else 0) +
           10 * (if AllFour (color Q) then 1 else 0)) := by
        apply sum_congr rfl
        intro Q hQ
        simpa only [hasCollision_iff_not_injective] using
          (four_color_classification (color Q) (closed Q hQ)).1
      _ = _ := by
        simp only [card_filter, mul_sum, sum_add_distrib]
  · congr 1
    exact filter_congr (fun Q hQ =>
      (four_color_classification (color Q) (closed Q hQ)).2.1)

end W08FourFaces
/- END frozen module FourFaceClassification -/

/- BEGIN frozen module GeometricFaceClosureNormalized; SHA256 5650dd28eedb0a679cca8329d214b3eed59ad9697b6ea06a6f82b7e94f218bf9 -/
/-
Actual geometric input for the finite four-face classification.
Normalization companion of the frozen GeometricFaceClosure.lean: all mathematical
statements and geometric proof steps are unchanged; unordered-set normalization
now includes pair_comm explicitly. The frozen file is preserved byte-for-byte.
Complete source, UNCOMPILED. FourFaceClassification.lean must be available
on the same Lean module search path.

The source of the closure theorem is the existing Erdos827Fan.complete_block.
This file converts its circle-radius conclusion through the actual
Erdos827RefinedGeo.radius_coloring interface.
-/
namespace W08GeometricFaces
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- The existing geometric closure expressed in the source's radius coloring. -/
theorem fourth_face_color {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {r : ℝ} (abc : col {a,b,c} = r)
    (abd : col {a,b,d} = r) (acd : col {a,c,d} = r) :
    col {b,c,d} = r := by
  classical
  have ha : a ∈ X := m (by simp)
  have hb : b ∈ X := m (by simp)
  have hc : c ∈ X := m (by simp)
  have hd : d ∈ X := m (by simp)
  have sabc : ({a,b,c} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have sabd : ({a,b,d} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
  have sacd : ({a,c,d} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hc (singleton_subset_iff.mpr hd))
  have sbcd : ({b,c,d} : Finset ℝ²) ⊆ X :=
    insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd))
  have nABC : ({a,b,c} : Finset ℝ²).card = 3 := by simp [ab, ac, bc]
  have nABD : ({a,b,d} : Finset ℝ²).card = 3 := by simp [ab, ad, bd]
  have nACD : ({a,c,d} : Finset ℝ²).card = 3 := by simp [ac, ad, cd]
  have nBCD : ({b,c,d} : Finset ℝ²).card = 3 := by simp [bc, bd, cd]
  apply (track {b,c,d} sbcd nBCD r).mpr
  exact Erdos827Fan.complete_block gp m ab ac ad bc bd cd
    ((track {a,b,c} sabc nABC r).mp abc)
    ((track {a,b,d} sabd nABD r).mp abd)
    ((track {a,c,d} sacd nACD r).mp acd)

noncomputable def faceColors (col : Finset ℝ² → ℝ) (a b c d : ℝ²) : Fin 4 → ℝ :=
  ![col {a,b,c}, col {a,b,d}, col {a,c,d}, col {b,c,d}]

/-- All four implications excluding a three-plus-one radius pattern follow
from complete_block with the common vertex chosen appropriately. -/
theorem no_three_one {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    W08FourFaces.NoThreeOne (faceColors col a b c d) := by
  classical
  change
    (col {a,b,c} = col {a,b,d} → col {a,b,c} = col {a,c,d} →
      col {a,b,c} = col {b,c,d}) ∧
    (col {a,b,c} = col {a,b,d} → col {a,b,c} = col {b,c,d} →
      col {a,b,c} = col {a,c,d}) ∧
    (col {a,b,c} = col {a,c,d} → col {a,b,c} = col {b,c,d} →
      col {a,b,c} = col {a,b,d}) ∧
    (col {a,b,d} = col {a,c,d} → col {a,b,d} = col {b,c,d} →
      col {a,b,d} = col {a,b,c})
  have swap (i j k : ℝ²) : col {i,j,k} = col {j,i,k} := by
    apply congrArg col
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have rotate (i j k : ℝ²) : col {i,j,k} = col {j,k,i} := by
    apply congrArg col
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h01 h02
    exact (fourth_face_color gp col track m ab ac ad bc bd cd
      rfl h01.symm h02.symm).symm
  · intro h01 h03
    have mb : ({b,a,c,d} : Finset ℝ²) ⊆ X := by
      intro x hx
      apply m
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    exact (fourth_face_color gp col track mb ab.symm bc bd ac ad cd
      (r := col {a,b,c}) (swap b a c) ((swap b a d).trans h01.symm)
      h03.symm).symm
  · intro h02 h03
    have mc : ({c,a,b,d} : Finset ℝ²) ⊆ X := by
      intro x hx
      apply m
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    exact (fourth_face_color gp col track mc ac.symm bc.symm cd ab ad bd
      (r := col {a,b,c}) (rotate c a b) ((swap c a d).trans h02.symm)
      ((swap c b d).trans h03.symm)).symm
  · intro h12 h13
    have md : ({d,a,b,c} : Finset ℝ²) ⊆ X := by
      intro x hx
      apply m
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    exact (fourth_face_color gp col track md ad.symm bd.symm cd.symm ab ac bc
      (r := col {a,b,d}) (rotate d a b) ((rotate d a c).trans h12.symm)
      ((rotate d b c).trans h13.symm)).symm

/-- Complete local classification for four actual points, using the original
geometric general-position hypothesis and the original coloring interface. -/
theorem geometric_four_face_count {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    let f := faceColors col a b c d
    W08FourFaces.pairCount f =
      2 * (if W08FourFaces.HasCollision f then 1 else 0) +
      2 * (if W08FourFaces.TwoPairs f then 1 else 0) +
      10 * (if W08FourFaces.AllFour f then 1 else 0) ∧
    (6 ≤ W08FourFaces.pairCount f ↔ W08FourFaces.AllFour f) ∧
    (W08FourFaces.pairCount f = 4 ↔ W08FourFaces.TwoPairs f) ∧
    (0 < W08FourFaces.pairCount f ↔ W08FourFaces.HasCollision f) :=
  W08FourFaces.four_color_classification _ (no_three_one gp col track m ab ac ad bc bd cd)

end W08GeometricFaces
/- END frozen module GeometricFaceClosureNormalized -/

/- BEGIN frozen module GlobalCollisionIdentity; SHA256 b14d363b00290c12c075e5bf4c1303d6a120bf99212e7e1acbce333813e58e5c -/
/-
Global geometric collision identity from the actual source counts.

This file completes the previously missing unlabeled enumeration and
cardinality transport. Every mathematical assumption is geometric:
general position and the existing radius-coloring tracking property.
The desired arithmetic identity is not an input.

Complete source, UNCOMPILED: no Lean or official checker is available here.
The imported local workbench modules must be on the Lean module path.
The geometric normalization companion only makes unordered-set rewrites
explicit. The previously reviewed files are not modified.
-/
namespace W08GlobalCollision
open Finset EuclideanGeometry Erdos827
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Choose the four vertices, using only the exact cardinality of Q. -/
noncomputable def vertexEquiv (Q : Finset α) (hQ : Q.card = 4) :
    Fin 4 ≃ {a : α // a ∈ Q} :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans hQ)).symm

/-- A vertex of a four-set corresponds to the face omitting that vertex. -/
noncomputable def eraseEquivFaces (Q : Finset α) (hQ : Q.card = 4) :
    {a : α // a ∈ Q} ≃ {T : Finset α // T ∈ Q.powersetCard 3} :=
  Equiv.ofBijective
    (fun x : {a : α // a ∈ Q} =>
      (⟨Q.erase x.val, mem_powersetCard.mpr
        ⟨by intro y hy; exact (mem_erase.mp hy).2,
          by rw [card_erase_of_mem x.property, hQ]⟩⟩ :
        {T : Finset α // T ∈ Q.powersetCard 3}))
    (by
      constructor
      · intro x y h
        apply Subtype.ext
        by_contra hxy
        have hsets : Q.erase x.val = Q.erase y.val := congrArg Subtype.val h
        have hx : x.val ∈ Q.erase y.val :=
          mem_erase.mpr ⟨hxy, x.property⟩
        rw [← hsets] at hx
        exact (mem_erase.mp hx).1 rfl
      · intro T
        obtain ⟨hTQ, hT3⟩ := mem_powersetCard.mp T.property
        have hdiff : (Q \ T.val).card = 1 := by
          rw [card_sdiff_of_subset hTQ, hQ, hT3]
        obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
        have hxmem : x ∈ Q \ T.val := by rw [hx]; simp
        obtain ⟨hxQ, hxT⟩ := mem_sdiff.mp hxmem
        have hsub : T.val ⊆ Q.erase x := by
          intro y hy
          exact mem_erase.mpr
            ⟨fun hyx => hxT (hyx ▸ hy), hTQ hy⟩
        have hEQ : T.val = Q.erase x :=
          eq_of_subset_of_card_le hsub
            (by rw [card_erase_of_mem hxQ, hQ, hT3])
        exact ⟨⟨x, hxQ⟩, Subtype.ext hEQ.symm⟩)

/-- The actual face enumeration, in omitted-vertex order. -/
noncomputable def faceEquiv (Q : Finset α) (hQ : Q.card = 4) :
    Fin 4 ≃ {T : Finset α // T ∈ Q.powersetCard 3} :=
  (vertexEquiv Q hQ).trans (eraseEquivFaces Q hQ)

theorem faceEquiv_val (Q : Finset α) (hQ : Q.card = 4) (i : Fin 4) :
    (faceEquiv Q hQ i).val = Q.erase (vertexEquiv Q hQ i).val := rfl

theorem vertex_enumeration (Q : Finset α) (hQ : Q.card = 4) :
    Q = {(vertexEquiv Q hQ 0).val, (vertexEquiv Q hQ 1).val,
      (vertexEquiv Q hQ 2).val, (vertexEquiv Q hQ 3).val} := by
  classical
  let e := vertexEquiv Q hQ
  let v : Fin 4 → α := fun i => (e i).val
  have himage : (univ : Finset (Fin 4)).image v = Q := by
    ext a
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro ha
      obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have huniv : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext i
    fin_cases i <;> simp
  simpa only [huniv, image_insert, image_singleton, v, e] using himage.symm

/-- Total indexing function: the irrelevant non-four-set branch is zero. -/
noncomputable def fourColors (Q : Finset α) (col : Finset α → ℝ) :
    Fin 4 → ℝ :=
  if hQ : Q.card = 4 then fun i => col (faceEquiv Q hQ i).val
  else fun _ => 0

/-- Transport the actual filtered ordered-pair relation along a finite bijection. -/
theorem equalPairs_card_transport {γ : Type*} [DecidableEq γ]
    (F : Finset γ) (col : γ → ℝ) (e : Fin 4 ≃ {x : γ // x ∈ F}) :
    W08FourFaces.pairCount (fun i => col (e i).val) =
      ((F ×ˢ F).filter (fun xy => xy.1 ≠ xy.2 ∧ col xy.1 = col xy.2)).card := by
  classical
  unfold W08FourFaces.pairCount
  refine card_bij (fun ij _ => ((e ij.1).val, (e ij.2).val)) ?_ ?_ ?_
  · intro ij hij
    obtain ⟨_, hne, hcol⟩ := mem_filter.mp hij
    refine mem_filter.mpr
      ⟨mem_product.mpr ⟨(e ij.1).property, (e ij.2).property⟩, ?_, hcol⟩
    intro h
    exact hne (e.injective (Subtype.ext h))
  · intro ij hij kl hkl h
    apply Prod.ext
    · apply e.injective
      exact Subtype.ext (congrArg Prod.fst h)
    · apply e.injective
      exact Subtype.ext (congrArg Prod.snd h)
  · intro xy hxy
    obtain ⟨hprod, hne, hcol⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hprod
    let i : Fin 4 := e.symm ⟨xy.1, hx⟩
    let j : Fin 4 := e.symm ⟨xy.2, hy⟩
    have hi : (e i).val = xy.1 := by simp [i]
    have hj : (e j).val = xy.2 := by simp [j]
    refine ⟨(i,j), ?_, Prod.ext hi hj⟩
    apply mem_filter.mpr
    refine ⟨by simp, ?_, ?_⟩
    · intro he
      apply hne
      have hv := congrArg (fun k => (e k).val) he
      simpa only [hi, hj] using hv
    · simpa only [hi, hj] using hcol

/-- Injectivity of indexed colors is exactly injectivity on the actual face set. -/
theorem injective_colors_transport {γ : Type*} [DecidableEq γ]
    (F : Finset γ) (col : γ → ℝ) (e : Fin 4 ≃ {x : γ // x ∈ F}) :
    Function.Injective (fun i => col (e i).val) ↔
      Set.InjOn col (F : Set γ) := by
  constructor
  · intro hinj a ha b hb hab
    have hij : e.symm ⟨a, ha⟩ = e.symm ⟨b, hb⟩ :=
      hinj (by simpa using hab)
    have hv := congrArg (fun i => (e i).val) hij
    simpa using hv
  · intro hinj i j hij
    apply e.injective
    apply Subtype.ext
    exact hinj (e i).property (e j).property hij

/-- All four indexed colors agree exactly when all actual face colors agree. -/
theorem allFour_colors_transport {γ : Type*} [DecidableEq γ]
    (F : Finset γ) (col : γ → ℝ) (e : Fin 4 ≃ {x : γ // x ∈ F}) :
    W08FourFaces.AllFour (fun i => col (e i).val) ↔
      ∀ a ∈ F, ∀ b ∈ F, col a = col b := by
  rw [W08FourFaces.allFour_iff_constant]
  constructor
  · intro h a ha b hb
    have ha0 := h (e.symm ⟨a, ha⟩)
    have hb0 := h (e.symm ⟨b, hb⟩)
    simpa using ha0.trans hb0.symm
  · intro h i
    exact h (e i).val (e i).property (e 0).val (e 0).property

theorem fourColors_injective_iff (Q : Finset α) (col : Finset α → ℝ)
    (hQ : Q.card = 4) :
    Function.Injective (fourColors Q col) ↔
      Set.InjOn col (Q.powersetCard 3 : Set (Finset α)) := by
  rw [fourColors, dif_pos hQ]
  exact injective_colors_transport (Q.powersetCard 3) col (faceEquiv Q hQ)

theorem fourColors_allFour_iff (Q : Finset α) (col : Finset α → ℝ)
    (hQ : Q.card = 4) :
    W08FourFaces.AllFour (fourColors Q col) ↔
      ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, col T = col U := by
  rw [fourColors, dif_pos hQ]
  exact allFour_colors_transport (Q.powersetCard 3) col (faceEquiv Q hQ)

theorem pairCount_eq_source_fiber (X Q : Finset α) (col : Finset α → ℝ)
    (hQ : Q ∈ X.powersetCard 4) :
    W08FourFaces.pairCount (fourColors Q col) =
      (W08CollisionFibers.collisionFiber X col Q).card := by
  obtain ⟨hQX, hQ4⟩ := mem_powersetCard.mp hQ
  rw [fourColors, dif_pos hQ4,
    W08CollisionFibers.fiber_eq_facePairs X Q col hQX hQ4]
  simpa only [W08CollisionFibers.facePairs] using
    equalPairs_card_transport (Q.powersetCard 3) col (faceEquiv Q hQ4)

private theorem fourColors_eq_omissions (Q : Finset α) (col : Finset α → ℝ)
    (hQ : Q.card = 4) : fourColors Q col =
      fun i => col (Q.erase (vertexEquiv Q hQ i).val) := by
  funext i
  rw [fourColors, dif_pos hQ, faceEquiv_val]

private theorem erase_of_four_members (Q : Finset α)
    (u b c d : α) (ub : u ≠ b) (uc : u ≠ c) (ud : u ≠ d)
    (order : ∀ x, x ∈ Q ↔ x = u ∨ x = b ∨ x = c ∨ x = d) :
    Q.erase u = {b,c,d} := by
  ext x
  simp only [mem_erase, order, mem_insert, mem_singleton]
  constructor
  · rintro ⟨n, hu | rest⟩
    · exact False.elim (n hu)
    · exact rest
  · intro rest
    refine ⟨?_, Or.inr rest⟩
    rintro rfl
    exact rest.elim ub (fun h => h.elim uc ud)

/- The omitted-vertex table is a finite-set identity for arbitrary points. -/
set_option maxHeartbeats 4000000 in
private theorem omissions_colors (Q : Finset α) (v : Fin 4 → α)
    (vinj : Function.Injective v) (henum : Q = {v 0, v 1, v 2, v 3})
    (col : Finset α → ℝ) :
    (fun i => col (Q.erase (v i))) =
      ![col {v 3,v 2,v 1}, col {v 3,v 2,v 0},
        col {v 3,v 1,v 0}, col {v 2,v 1,v 0}] := by
  have n01 : v 0 ≠ v 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (vinj h)
  have n02 : v 0 ≠ v 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (vinj h)
  have n03 : v 0 ≠ v 3 := fun h => (by decide : (0 : Fin 4) ≠ 3) (vinj h)
  have n12 : v 1 ≠ v 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (vinj h)
  have n13 : v 1 ≠ v 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (vinj h)
  have n23 : v 2 ≠ v 3 := fun h => (by decide : (2 : Fin 4) ≠ 3) (vinj h)
  have hpoint (x : α) : x ∈ Q ↔
      x = v 0 ∨ x = v 1 ∨ x = v 2 ∨ x = v 3 := by
    rw [henum]
    simp only [mem_insert, mem_singleton]
  have e0 := erase_of_four_members Q (v 0) (v 3) (v 2) (v 1) n03 n02 n01
    (fun x => by rw [hpoint]; tauto)
  have e1 := erase_of_four_members Q (v 1) (v 3) (v 2) (v 0) n13 n12 n01.symm
    (fun x => by rw [hpoint]; tauto)
  have e2 := erase_of_four_members Q (v 2) (v 3) (v 1) (v 0) n23 n12.symm n02.symm
    (fun x => by rw [hpoint]; tauto)
  have e3 := erase_of_four_members Q (v 3) (v 2) (v 1) (v 0) n23.symm n13.symm n03.symm
    (fun x => by rw [hpoint]; tauto)
  funext i
  fin_cases i
  · exact congrArg col e0
  · exact congrArg col e1
  · exact congrArg col e2
  · exact congrArg col e3

private theorem transfer_noThreeOne (f g : Fin 4 → ℝ) (hfg : f = g)
    (hg : W08FourFaces.NoThreeOne g) : W08FourFaces.NoThreeOne f := by
  subst f
  exact hg

set_option maxHeartbeats 4000000 in
private theorem noThreeOne_omissions (X Q : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²)) (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    (hQX : Q ⊆ X) (v : Fin 4 → ℝ²) (vinj : Function.Injective v)
    (henum : Q = {v 0, v 1, v 2, v 3}) :
    W08FourFaces.NoThreeOne (fun i => col (Q.erase (v i))) := by
  classical
  have hmem : ({v 3,v 2,v 1,v 0} : Finset ℝ²) ⊆ X := by
    intro x hx
    apply hQX
    rw [henum]
    simp only [mem_insert, mem_singleton] at hx ⊢
    tauto
  apply transfer_noThreeOne _ (W08GeometricFaces.faceColors col (v 3) (v 2) (v 1) (v 0))
  · exact omissions_colors Q v vinj henum col
  · have ne (i j : Fin 4) (hij : i ≠ j) : v i ≠ v j := fun e => hij (vinj e)
    exact W08GeometricFaces.no_three_one (a := v 3) (b := v 2) (c := v 1) (d := v 0)
      gp col track hmem (ne 3 2 (by decide)) (ne 3 1 (by decide)) (ne 3 0 (by decide))
        (ne 2 1 (by decide)) (ne 2 0 (by decide)) (ne 1 0 (by decide))

theorem fourColors_noThreeOne (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    (Q : Finset ℝ²) (hQ : Q ∈ X.powersetCard 4) :
    W08FourFaces.NoThreeOne (fourColors Q col) := by
  classical
  obtain ⟨hQX, hQ4⟩ := mem_powersetCard.mp hQ
  have vinj : Function.Injective (fun i : Fin 4 => (vertexEquiv Q hQ4 i).val) :=
    Subtype.val_injective.comp (vertexEquiv Q hQ4).injective
  exact Eq.mpr (congrArg (fun f : Fin 4 → ℝ => W08FourFaces.NoThreeOne f)
    (fourColors_eq_omissions Q col hQ4))
    (noThreeOne_omissions X Q gp col track hQX _ vinj (vertex_enumeration Q hQ4))

/-- The exact global geometric collision identity and the source d3=d4 set equality.

No size-37 or no-rainbow assumption is needed here. The only premises are
the original general-position hypothesis and the radius-color tracking
property supplied by Erdos827RefinedGeo.radius_coloring.
-/
theorem geometric_collision_identity (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r) :
    (W08CollisionFibers.collisionPairs X col).card =
      2 * (W08CollisionFibers.badFourSets X col).card +
      2 * (W08CollisionFibers.twoPairFourSets X col).card +
      10 * (W08CollisionFibers.monoFourSets X col).card ∧
    W08CollisionFibers.denseFourSets X col =
      W08CollisionFibers.monoFourSets X col := by
  classical
  let Qs := X.powersetCard 4
  have closed : ∀ Q ∈ Qs, W08FourFaces.NoThreeOne (fourColors Q col) :=
    fun Q hQ => fourColors_noThreeOne X gp col track Q hQ
  have indexed :=
    W08FourFaces.indexed_collision_identity Qs (fun Q => fourColors Q col) closed
  have hbad : (Qs.filter (fun Q => ¬ Function.Injective (fourColors Q col))) =
      W08CollisionFibers.badFourSets X col := by
    change (X.powersetCard 4).filter
      (fun Q => ¬ Function.Injective (fourColors Q col)) =
      (X.powersetCard 4).filter
        (fun Q => ¬ Set.InjOn col (Q.powersetCard 3 : Set (Finset ℝ²)))
    apply filter_congr
    intro Q hQ
    exact not_congr (fourColors_injective_iff Q col (mem_powersetCard.mp hQ).2)
  have hmono : (Qs.filter (fun Q => W08FourFaces.AllFour (fourColors Q col))) =
      W08CollisionFibers.monoFourSets X col := by
    change (X.powersetCard 4).filter
      (fun Q => W08FourFaces.AllFour (fourColors Q col)) =
      (X.powersetCard 4).filter
        (fun Q => ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, col T = col U)
    apply filter_congr
    intro Q hQ
    exact fourColors_allFour_iff Q col (mem_powersetCard.mp hQ).2
  have htwo : (Qs.filter (fun Q => W08FourFaces.TwoPairs (fourColors Q col))) =
      W08CollisionFibers.twoPairFourSets X col := by
    change (X.powersetCard 4).filter
      (fun Q => W08FourFaces.TwoPairs (fourColors Q col)) =
      (X.powersetCard 4).filter
        (fun Q => (W08CollisionFibers.collisionFiber X col Q).card = 4)
    apply filter_congr
    intro Q hQ
    have hfour :=
      (W08FourFaces.four_color_classification (fourColors Q col) (closed Q hQ)).2.2.1
    rw [pairCount_eq_source_fiber X Q col hQ] at hfour
    exact hfour.symm
  constructor
  · calc
      _ = ∑ Q ∈ Qs, (W08CollisionFibers.collisionFiber X col Q).card :=
        W08CollisionFibers.total_eq_sum_fibers X col
      _ = ∑ Q ∈ Qs, W08FourFaces.pairCount (fourColors Q col) := by
        apply sum_congr rfl
        intro Q hQ
        exact (pairCount_eq_source_fiber X Q col hQ).symm
      _ = _ := by
        simpa only [hbad, htwo, hmono] using indexed.1
  · change (X.powersetCard 4).filter
      (fun Q => 6 ≤ (W08CollisionFibers.collisionFiber X col Q).card) =
      (X.powersetCard 4).filter
        (fun Q => ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, col T = col U)
    apply filter_congr
    intro Q hQ
    have hsix :=
      (W08FourFaces.four_color_classification (fourColors Q col) (closed Q hQ)).2.1
    rw [pairCount_eq_source_fiber X Q col hQ] at hsix
    exact hsix.trans (fourColors_allFour_iff Q col (mem_powersetCard.mp hQ).2)

/-- Instantiate the existing geometric radius coloring: the collision counts
satisfy the global identity for some coloring with the exact tracking property. -/
theorem exists_geometric_collision_identity (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²)) :
    ∃ col : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r, col T = r ↔ OnCircleOfRadius T r) ∧
      (W08CollisionFibers.collisionPairs X col).card =
        2 * (W08CollisionFibers.badFourSets X col).card +
        2 * (W08CollisionFibers.twoPairFourSets X col).card +
        10 * (W08CollisionFibers.monoFourSets X col).card ∧
      W08CollisionFibers.denseFourSets X col =
        W08CollisionFibers.monoFourSets X col := by
  obtain ⟨col, track, _⟩ := Erdos827RefinedGeo.radius_coloring X gp
  exact ⟨col, track, geometric_collision_identity X gp col track⟩

end W08GlobalCollision
/- END frozen module GlobalCollisionIdentity -/

/- BEGIN frozen module FourCycleTransport; SHA256 2b198120aabf512208ae2dfa6304100e703c264b84645eac57d9fb3950cd9f4a -/
/-
# Transport the actual four-cycle geometry to the finite counting predicates

Complete intended local source, UNCOMPILED. The imported local global-collision
and complementary-pair sources are also uncompiled. No kernel or checker result
is claimed. This file uses the normalized geometric dependency chain only.

The geometric main theorem derives membership in the actual `twoPairFourSets`.
It does not assume that the ring is a two-pair set, nor a bound on its collision
fiber. The final weight helpers use the literal sum of the two endpoint vectors.
-/

namespace W08FourCycleGeometry
open Finset EuclideanGeometry Erdos827
open W08CollisionFibers W08GlobalCollision W08ComplementaryPairs
open scoped Classical

/-- Two different color classes, each containing two specified distinct items,
give four ordered equal-color pairs in the actual filtered product. -/
lemma four_ordered_equal_pairs {α : Type*} [DecidableEq α]
    (F : Finset α) (col : α → ℝ) {u0 u1 v0 v1 : α}
    (hu0 : u0 ∈ F) (hu1 : u1 ∈ F) (hv0 : v0 ∈ F) (hv1 : v1 ∈ F)
    (hu : u0 ≠ u1) (hv : v0 ≠ v1)
    (cu : col u0 = col u1) (cv : col v0 = col v1)
    (different : col u0 ≠ col v0) :
    4 ≤ ((F ×ˢ F).filter (fun uv => uv.1 ≠ uv.2 ∧ col uv.1 = col uv.2)).card := by
  have n00 : u0 ≠ v0 := fun h => different (congrArg col h)
  have n01 : u0 ≠ v1 := by
    intro h
    exact different ((congrArg col h).trans cv.symm)
  have n10 : u1 ≠ v0 := by
    intro h
    exact different (cu.trans (congrArg col h))
  have n11 : u1 ≠ v1 := by
    intro h
    exact different (cu.trans ((congrArg col h).trans cv.symm))
  have p01 : (u0,u1) ≠ (u1,u0) := fun h => hu (congrArg Prod.fst h)
  have p02 : (u0,u1) ≠ (v0,v1) := fun h => n00 (congrArg Prod.fst h)
  have p03 : (u0,u1) ≠ (v1,v0) := fun h => n01 (congrArg Prod.fst h)
  have p12 : (u1,u0) ≠ (v0,v1) := fun h => n10 (congrArg Prod.fst h)
  have p13 : (u1,u0) ≠ (v1,v0) := fun h => n11 (congrArg Prod.fst h)
  have p23 : (v0,v1) ≠ (v1,v0) := fun h => hv (congrArg Prod.fst h)
  let P : Finset (α × α) := {(u0,u1),(u1,u0),(v0,v1),(v1,v0)}
  have hP : P.card = 4 := by
    simp [P, p01, p02, p03, p12, p13, p23]
  have hsub : P ⊆ (F ×ˢ F).filter
      (fun uv => uv.1 ≠ uv.2 ∧ col uv.1 = col uv.2) := by
    intro uv huv
    simp only [P, mem_insert, mem_singleton] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu0, hu1⟩, hu, cu⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu1, hu0⟩, hu.symm, cu.symm⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hv0, hv1⟩, hv, cv⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hv1, hv0⟩, hv.symm, cv.symm⟩
  have h := card_le_card hsub
  rw [hP] at h
  exact h

/-- A general-position parallelogram belongs to the actual source's two-pair
four-set family. The proof derives its fiber cardinality four from actual
radius pairs and the previously proved global four-face classification. -/
theorem parallelogram_mem_twoPairFourSets {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (para : a + d = b + c) :
    ({a,b,c,d} : Finset ℝ²) ∈ twoPairFourSets X col := by
  let Q : Finset ℝ² := {a,b,c,d}
  have hQ4 : Q.card = 4 := by simp [Q, ab, ac, ad, bc, bd, cd]
  have hQX : Q ⊆ X := m
  have hQ : Q ∈ X.powersetCard 4 := mem_powersetCard.mpr ⟨hQX, hQ4⟩
  have f0 : ({a,b,c} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Q, mem_insert, mem_singleton] at hx ⊢
      tauto
    · simp [ab, ac, bc]
  have f1 : ({a,b,d} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Q, mem_insert, mem_singleton] at hx ⊢
      tauto
    · simp [ab, ad, bd]
  have f2 : ({a,c,d} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Q, mem_insert, mem_singleton] at hx ⊢
      tauto
    · simp [ac, ad, cd]
  have f3 : ({b,c,d} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Q, mem_insert, mem_singleton] at hx ⊢
      tauto
    · simp [bc, bd, cd]
  have circle_to_color : ∀ T ∈ Q.powersetCard 3, ∀ r,
      OnCircleOfRadius T r → col T = r := by
    intro T hT r hr
    obtain ⟨tQ, t3⟩ := mem_powersetCard.mp hT
    exact (track T (tQ.trans hQX) t3 r).mpr hr
  obtain ⟨r, s, different, hABC, hBCD, hABD, hACD⟩ :=
    parallelogram_radius_pairs gp m ab ac ad bc bd cd para
  have c0 := circle_to_color _ f0 r hABC
  have c3 := circle_to_color _ f3 r hBCD
  have c1 := circle_to_color _ f1 s hABD
  have c2 := circle_to_color _ f2 s hACD
  have c01 : col {a,b,c} ≠ col {a,b,d} := by
    intro h
    exact different (c0.symm.trans (h.trans c1))
  have n03 : ({a,b,c} : Finset ℝ²) ≠ {b,c,d} := by
    intro h
    have ha : a ∈ ({b,c,d} : Finset ℝ²) := by rw [← h]; simp
    simp [ab, ac, ad] at ha
  have n12 : ({a,b,d} : Finset ℝ²) ≠ {a,c,d} := by
    intro h
    have hb : b ∈ ({a,c,d} : Finset ℝ²) := by rw [← h]; simp
    simp [ab.symm, bc, bd] at hb
  have lower : 4 ≤ (collisionFiber X col Q).card := by
    rw [fiber_eq_facePairs X Q col hQX hQ4]
    exact four_ordered_equal_pairs (Q.powersetCard 3) col f0 f3 f1 f2
      n03 n12 (c0.trans c3.symm) (c1.trans c2.symm) c01
  have noall : ¬ W08FourFaces.AllFour (fourColors Q col) := by
    intro h
    have same := (fourColors_allFour_iff Q col hQ4).mp h
    exact c01 (same _ f0 _ f1)
  have classified := W08FourFaces.four_color_classification (fourColors Q col)
    (fourColors_noThreeOne X gp col track Q hQ)
  have upper : W08FourFaces.pairCount (fourColors Q col) ≤ 4 := by
    have identity := classified.1
    rw [if_neg noall] at identity
    have hcollision : (if W08FourFaces.HasCollision (fourColors Q col)
        then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    have htwo : (if W08FourFaces.TwoPairs (fourColors Q col)
        then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  rw [pairCount_eq_source_fiber X Q col hQ] at upper
  have hc : (collisionFiber X col Q).card = 4 := Nat.le_antisymm upper lower
  simpa only [twoPairFourSets, mem_filter] using And.intro hQ hc

/-- The actual ring of an equal-radius fan four-cycle is in the source's d22
family. No color partition or collision cardinality is an input. -/
theorem four_cycle_ring_mem_twoPairFourSets {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d e : ℝ²} (m : ({a,b,c,d,e} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (acd : OnCircleOfRadius {a,c,d} r)
    (ade : OnCircleOfRadius {a,d,e} r)
    (aeb : OnCircleOfRadius {a,e,b} r) :
    ({b,c,d,e} : Finset ℝ²) ∈ twoPairFourSets X col := by
  have para := four_cycle_parallelogram gp m ab ac ad ae bc bd be cd ce de
    abc acd ade aeb
  have ring : ({b,c,e,d} : Finset ℝ²) ⊆ X := by
    intro x hx
    apply m
    simp only [mem_insert, mem_singleton] at hx ⊢
    tauto
  have h := parallelogram_mem_twoPairFourSets gp col track ring
    bc be bd ce cd de.symm para
  have reorder : ({b,c,e,d} : Finset ℝ²) = {b,c,d,e} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  simpa only [reorder] using h

/-- The literal geometric weight used by the complementary-pair count. -/
noncomputable def pointSum (B : Finset ℝ²) : ℝ² := ∑ x ∈ B, x

lemma pointSum_pair {b c : ℝ²} (bc : b ≠ c) :
    pointSum {b,c} = b + c := by
  simp [pointSum, bc]

/-- Actual four distinct points give the two complementary boundary sides. -/
lemma boundary_pair_partition {b c d e : ℝ²}
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    ({b,c} : Finset ℝ²) ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2 ∧
    ({d,e} : Finset ℝ²) ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2 ∧
    ({b,c} : Finset ℝ²) ∩ {d,e} = ∅ ∧
    ({b,c} : Finset ℝ²) ∪ {d,e} = {b,c,d,e} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    · exact card_pair bc
  · apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    · exact card_pair de
  · ext x
    constructor
    · intro hx
      obtain ⟨hB, hC⟩ := mem_inter.mp hx
      simp only [mem_insert, mem_singleton] at hB hC
      have bad : False := by
        rcases hB with rfl | rfl
        · rcases hC with h | h
          · exact bd h
          · exact be h
        · rcases hC with h | h
          · exact cd h
          · exact ce h
      exact bad.elim
    · intro hx
      simp at hx
  · ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto

/-- The diagonal pair supplies the actual equal-complement witness required
by `orderedUnequalPairs_card_le_four`. -/
theorem parallelogram_equal_complement {b c d e : ℝ²}
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (para : b + d = c + e) :
    ∃ B ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2,
      pointSum B = pointSum (({b,c,d,e} : Finset ℝ²) \ B) := by
  have data := boundary_pair_partition bd bc be cd.symm de ce
  have reorder : ({b,d,c,e} : Finset ℝ²) = {b,c,d,e} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have diag : ({b,d} : Finset ℝ²) ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2 := by
    simpa only [reorder] using data.1
  have hun : ({b,d} : Finset ℝ²) ∪ {c,e} = {b,c,d,e} := by
    simpa only [reorder] using data.2.2.2
  have complement : ({c,e} : Finset ℝ²) = ({b,c,d,e} : Finset ℝ²) \ {b,d} :=
    complement_of_partition data.2.2.1 hun
  refine ⟨{b,d}, diag, ?_⟩
  rw [← complement, pointSum_pair bd, pointSum_pair ce]
  exact para

/-- The original ordered boundary sides are actual members of the finite
unequal-weight relation; the parallelogram relation excludes the diagonals. -/
theorem parallelogram_boundary_mem_orderedUnequalPairs {b c d e : ℝ²}
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (para : b + d = c + e) :
    (({b,c} : Finset ℝ²), ({d,e} : Finset ℝ²)) ∈
      orderedUnequalPairs {b,c,d,e} pointSum := by
  have data := boundary_pair_partition bc bd be cd ce de
  simp only [orderedUnequalPairs, mem_filter, mem_product]
  refine ⟨⟨data.1, data.2.1⟩, data.2.2.1, data.2.2.2, ?_⟩
  rw [pointSum_pair bc, pointSum_pair de]
  exact parallelogram_boundary_sums_ne para cd

/-- Literal deletion/union identities for the two opposite labeled fan faces. -/
lemma labelled_opposite_erasure {a b c d e : ℝ²}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) :
    ({a,b,c} : Finset ℝ²).erase a = {b,c} ∧
    ({a,d,e} : Finset ℝ²).erase a = {d,e} ∧
    (({a,b,c} : Finset ℝ²) ∪ {a,d,e}).erase a = {b,c,d,e} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [erase_insert (show a ∉ ({b,c} : Finset ℝ²) by simp [ab, ac])]
  · rw [erase_insert (show a ∉ ({d,e} : Finset ℝ²) by simp [ad, ae])]
  · have hun : ({a,b,c} : Finset ℝ²) ∪ {a,d,e} = insert a {b,c,d,e} := by
      ext x
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    rw [hun, erase_insert (show a ∉ ({b,c,d,e} : Finset ℝ²) by
      simp [ab, ac, ad, ae])]

/-- The pointwise data consumed by the actual ordered bad-pair fiber count.
The caller supplies only the original geometric inputs for a fan four-cycle. -/
theorem four_cycle_counting_data {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d e : ℝ²} (m : ({a,b,c,d,e} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (acd : OnCircleOfRadius {a,c,d} r)
    (ade : OnCircleOfRadius {a,d,e} r)
    (aeb : OnCircleOfRadius {a,e,b} r) :
    ({b,c,d,e} : Finset ℝ²) ∈ twoPairFourSets X col ∧
    (({b,c} : Finset ℝ²), ({d,e} : Finset ℝ²)) ∈
      orderedUnequalPairs {b,c,d,e} pointSum ∧
    ∃ B ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2,
      pointSum B = pointSum (({b,c,d,e} : Finset ℝ²) \ B) := by
  have para := four_cycle_parallelogram gp m ab ac ad ae bc bd be cd ce de
    abc acd ade aeb
  exact ⟨four_cycle_ring_mem_twoPairFourSets gp col track m
      ab ac ad ae bc bd be cd ce de abc acd ade aeb,
    parallelogram_boundary_mem_orderedUnequalPairs bc bd be cd ce de para,
    parallelogram_equal_complement bc bd be cd ce de para⟩

end W08FourCycleGeometry
/- END frozen module FourCycleTransport -/

/- BEGIN frozen module GeometricBadPairs; SHA256 8248a5665aa3f62ab541c12de5519d1dc4d93d22f9bf270db44b78cf08b90cb8 -/
/-
# Bound the actual double-common-neighbor correction by 132 d22

Complete local proof-source candidate, UNCOMPILED. No cardinal correction
bound is assumed. An actual pair in the source graph first gives an induced
four-cycle. Its four triangles are then labeled by four distinct ring points.
The fixed-radius geometry proves that the ring is an actual two-pair four-set,
that the two boundary sides have unequal sums, and that its diagonal sides
have equal sums. The finite complementary-pair injection supplies the factor
four, and the remaining 33 possible apices supply the factor 132.
-/

namespace W08GeometricBadPairs
open Finset EuclideanGeometry Erdos827
open W08ExcessCounting W08CollisionFibers W08SourceGraphSlack
open W08GraphSlack W08NoRainbowGraph W08FourCycleLabels
open W08FourCycleFiberCount W08FourCycleGeometry W08ComplementaryPairs
open scoped Classical

variable {α : Type*} [DecidableEq α]

private lemma card_filter_product {γ δ : Type*} (S : Finset γ) (T : Finset δ)
    (P : γ → δ → Prop) [∀ u v, Decidable (P u v)] :
    ((S ×ˢ T).filter (fun z => P z.1 z.2)).card =
      ∑ u ∈ S, (T.filter (P u)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- The actual global family counted by the graph correction. -/
noncomputable def doubleFlags (X : Finset α) (c : Finset α → ℝ) :
    Finset (Flag α) :=
  (X ×ˢ (X.powersetCard 3 ×ˢ X.powersetCard 3)).filter
    (fun f => f.2 ∈ doubleCommonPairs (vertexTriangles X f.1) (Adj c f.1))

/-- Count the same flags first by apex. -/
theorem doubleFlags_card (X : Finset α) (c : Finset α → ℝ) :
    (doubleFlags X c).card = doublePairTotal X c := by
  unfold doubleFlags doublePairTotal
  have row (a : α) :
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun p => p ∈ doubleCommonPairs (vertexTriangles X a) (Adj c a))) =
        doubleCommonPairs (vertexTriangles X a) (Adj c a) := by
    ext p
    simp only [mem_filter]
    constructor
    · exact And.right
    · intro h
      have hbase := (mem_filter.mp (mem_filter.mp h).1).1
      obtain ⟨hleft, hright⟩ := mem_product.mp hbase
      exact ⟨mem_product.mpr ⟨(mem_filter.mp hleft).1, (mem_filter.mp hright).1⟩, h⟩
  calc
    _ = ∑ a ∈ X, ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun p => p ∈ doubleCommonPairs (vertexTriangles X a) (Adj c a))).card := by
      simp only [card_filter, sum_product]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [row]

/-- An actual graph flag satisfies every pointwise field of the finite
counting injection. Both nonadjacent-intersection exclusions are derived
using the common colors, rather than inferred from nonadjacency alone. -/
theorem doubleFlag_admissible (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (gp : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {f : Flag ℝ²} (hf : f ∈ doubleFlags X c) :
    Admissible X (twoPairFourSets X c) pointSum f := by
  rcases f with ⟨a, T0, T2⟩
  simp only [doubleFlags, mem_filter] at hf
  obtain ⟨hbase, hpair⟩ := hf
  have ha : a ∈ X := (mem_product.mp hbase).1
  obtain ⟨T1, h1, T3, h3, h0, h2,
      n02, _n01, _n03, _n21, _n23, n13,
      e01, e12, e23, e30, not02, not13⟩ :=
    doubleCommonPairs_cycle (vertexTriangles X a) (Adj c a)
      (adj_symmetric c a) (adj_irreflexive c a)
      (degree_cap X c edges a) hpair
  obtain ⟨h03, a0⟩ := mem_filter.mp h0
  obtain ⟨h13, a1⟩ := mem_filter.mp h1
  obtain ⟨h23, a2⟩ := mem_filter.mp h2
  obtain ⟨h33, a3⟩ := mem_filter.mp h3
  obtain ⟨s0, c0⟩ := mem_powersetCard.mp h03
  obtain ⟨s1, c1⟩ := mem_powersetCard.mp h13
  obtain ⟨s2, c2⟩ := mem_powersetCard.mp h23
  obtain ⟨s3, c3⟩ := mem_powersetCard.mp h33
  have col02 : c T0 = c T2 := e01.2.2.2.1.trans e12.2.2.2.1
  have col13 : c T1 = c T3 := e12.2.2.2.1.trans e23.2.2.2.1
  have i02 : (T0 ∩ T2).card ≠ 2 := by
    intro hi
    exact not02 ⟨a0, a2, n02, col02, hi⟩
  have i13 : (T1 ∩ T3).card ≠ 2 := by
    intro hi
    exact not13 ⟨a1, a3, n13, col13, hi⟩
  obtain ⟨b, d₁, d₂, e,
      ab, ac, ad, ae, bc, bd, be, cd, ce, de, eq0, eq1, eq2, eq3⟩ :=
    triangle_cycle_labels a T0 T1 T2 T3 c0 c1 c2 c3 a0 a1 a2 a3
      n02 n13 i02 i13
      e01.2.2.2.2 e12.2.2.2.2 e23.2.2.2.2 e30.2.2.2.2
  have members : ({a,b,d₁,d₂,e} : Finset ℝ²) ⊆ X := by
    intro x hx
    apply (union_subset s0 s2)
    rw [eq0, eq2]
    simp only [mem_union, mem_insert, mem_singleton] at hx ⊢
    tauto
  have circ0 : OnCircleOfRadius T0 (c T0) :=
    (track T0 s0 c0 (c T0)).mp rfl
  have circ1 : OnCircleOfRadius T1 (c T0) :=
    (track T1 s1 c1 (c T0)).mp e01.2.2.2.1.symm
  have circ2 : OnCircleOfRadius T2 (c T0) :=
    (track T2 s2 c2 (c T0)).mp col02.symm
  have circ3 : OnCircleOfRadius T3 (c T0) :=
    (track T3 s3 c3 (c T0)).mp e30.2.2.2.1
  have data := four_cycle_counting_data (r := c T0) gp c track members
    ab ac ad ae bc bd be cd ce de
    (by simpa only [eq0] using circ0)
    (by simpa only [eq1] using circ1)
    (by simpa only [eq2] using circ2)
    (by simpa only [eq3] using circ3)
  have deletion := labelled_opposite_erasure ab ac ad ae
  have ringeq : W08FourCycleFiberCount.ring (a, (T0, T2)) =
      ({b,d₁,d₂,e} : Finset ℝ²) := by
    dsimp only [W08FourCycleFiberCount.ring]
    rw [eq0, eq2]
    exact deletion.2.2
  have left : T0.erase a = {b,d₁} := by
    rw [eq0]
    exact deletion.1
  have right : T2.erase a = {d₂,e} := by
    rw [eq2]
    exact deletion.2.1
  refine ⟨ha, a0, a2, ?_, ?_, ?_⟩
  · rw [ringeq]
    exact data.1
  · change (T0.erase a, T2.erase a) ∈
      orderedUnequalPairs (W08FourCycleFiberCount.ring (a, (T0, T2))) pointSum
    rw [ringeq, left, right]
    exact data.2.1
  · rw [ringeq]
    exact data.2.2

/-- The actual source-graph correction has at most four flags per ring/apex
key and 33 apices per actual two-pair four-set. -/
theorem doublePairTotal_le_132 (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    doublePairTotal X c ≤ 132 * (twoPairFourSets X c).card := by
  have hC : twoPairFourSets X c ⊆ X.powersetCard 4 := filter_subset _ _
  have bound := card_le_132 X (twoPairFourSets X c) pointSum
    (doubleFlags X c) hX hC
    (fun f hf => doubleFlag_admissible X c gp track edges hf)
  rw [doubleFlags_card] at bound
  exact bound

end W08GeometricBadPairs
/- END frozen module GeometricBadPairs -/

/- BEGIN frozen module FiniteFiberPacking; SHA256 2907bb97ee807f8058b9a3a7e228e43b9f46338796362e1c9adb2d2d9e73f5e3 -/
/-
# Sharp finite packing for the Erdős 827 radius fibers

AUTHOR-PREPARED DRAFT. UNCOMPILED.
No Lean elaboration, kernel verification, or axiom audit has run here.

The ordinary proof is in ../residual/PARTITION.md, frozen SHA256
f0491e554f6147e00f907265b54c29895e7f4c63ee9152e4d6113ce82ea54333.

The conclusions below concern actual finite sums and actual color fibers.
The desired packing inequality is never an input hypothesis. The only
numerical fiber hypotheses are total mass 630 and the individual cap 36.
No restriction is imposed on the number of fibers larger than 12.

All finite arithmetic uses ordinary proof-producing tactics. There is no
`sorry`, `axiom`, `unsafe`, or `native_decide` declaration or invocation.
-/

namespace Round2Packing

open Finset
open scoped BigOperators

section Numerical

variable {ι : Type*} [DecidableEq ι]

/-- The local loss: thin-fiber slack or dense-fiber unused capacity. -/
def gap12 (m : ℕ) : ℕ :=
  if m ≤ 12 then m * (12 - m) else 864 - m * (m - 12)

/-- The two-residue step behind the sharp thin-fiber partition bound. -/
private lemma thin_merge12 {x y : ℕ} (hx : x < 12) (hy : y ≤ 12) :
    ((x + y) % 12) * (12 - (x + y) % 12) ≤
      x * (12 - x) + y * (12 - y) := by
  interval_cases x <;> interval_cases y <;> norm_num

/-- The exact residue obstruction for any finite collection of thin fibers.
The ordinary sharpness/equality proof is given in PARTITION.md. -/
theorem thin_deficit_mod (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, m i ≤ 12) :
    ((∑ i ∈ s, m i) % 12) * (12 - (∑ i ∈ s, m i) % 12) ≤
      ∑ i ∈ s, m i * (12 - m i) := by
  classical
  revert hm
  induction s using Finset.induction_on with
  | empty =>
      intro hm
      simp
  | @insert a s ha ih =>
      intro hm
      have hma : m a ≤ 12 := hm a (Finset.mem_insert_self a s)
      have hms : ∀ i ∈ s, m i ≤ 12 := by
        intro i hi
        exact hm i (Finset.mem_insert_of_mem hi)
      have hrec := ih hms
      have hmerge := thin_merge12
        (x := (∑ i ∈ s, m i) % 12) (y := m a)
        (Nat.mod_lt _ (by norm_num)) hma
      have hmod : (m a + ∑ i ∈ s, m i) % 12 =
          ((∑ i ∈ s, m i) % 12 + m a) % 12 := by
        omega
      simp only [Finset.sum_insert ha]
      rw [hmod]
      omega

private lemma thin_cell_identity {m : ℕ} (hm : m ≤ 12) :
    m * (m - 1) + m * (12 - m) = 11 * m := by
  interval_cases m <;> norm_num

/-- The sharp upper bound for the quadratic partner sum of thin fibers.
The remainder is retained rather than discarded. -/
theorem thin_partner_bound (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, m i ≤ 12) :
    (∑ i ∈ s, m i * (m i - 1)) ≤
      132 * ((∑ i ∈ s, m i) / 12) +
        ((∑ i ∈ s, m i) % 12) * (((∑ i ∈ s, m i) % 12) - 1) := by
  classical
  let M := ∑ i ∈ s, m i
  have hsum :
      (∑ i ∈ s, m i * (m i - 1)) +
        (∑ i ∈ s, m i * (12 - m i)) = 11 * M := by
    calc
      _ = ∑ i ∈ s, (m i * (m i - 1) + m i * (12 - m i)) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ i ∈ s, 11 * m i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact thin_cell_identity (hm i hi)
      _ = 11 * M := by rw [← Finset.mul_sum]
  have hdef := thin_deficit_mod s m hm
  change M % 12 * (12 - M % 12) ≤
    ∑ i ∈ s, m i * (12 - m i) at hdef
  have hr : M % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hcell := thin_cell_identity (m := M % 12) (by omega)
  have hdiv : M = 12 * (M / 12) + M % 12 := by omega
  change (∑ i ∈ s, m i * (m i - 1)) ≤
    132 * (M / 12) + M % 12 * (M % 12 - 1)
  omega

private lemma partner_gap_identity {m : ℕ} (hm : m ≤ 36) :
    m * (m - 1) + gap12 m =
      11 * m + 864 * (if 13 ≤ m then 1 else 0) := by
  interval_cases m <;> norm_num [gap12]

private lemma dense_partial_gap_ge {m : ℕ} (hlo : 13 ≤ m) (hhi : m ≤ 35) :
    59 ≤ gap12 m := by
  interval_cases m <;> norm_num [gap12]

/-- Every mass-630 family with cap 36 has at least 36 total packing loss.
This allows arbitrarily many dense fibers. -/
theorem gap_sum_ge_36 (s : Finset ι) (m : ι → ℕ)
    (hmass : ∑ i ∈ s, m i = 630)
    (hm : ∀ i ∈ s, m i ≤ 36) :
    36 ≤ ∑ i ∈ s, gap12 (m i) := by
  classical
  by_cases hpartial : ∃ i ∈ s, 13 ≤ m i ∧ m i ≤ 35
  · obtain ⟨i, hi, hlo, hhi⟩ := hpartial
    have hone := dense_partial_gap_ge hlo hhi
    have hsum : gap12 (m i) ≤ ∑ j ∈ s, gap12 (m j) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (gap12 (m j))) hi
    omega
  · have shape : ∀ i ∈ s, m i ≤ 12 ∨ m i = 36 := by
      intro i hi
      have hcap := hm i hi
      have hnot : ¬ (13 ≤ m i ∧ m i ≤ 35) := by
        intro h
        exact hpartial ⟨i, hi, h⟩
      omega
    let u : ι → ℕ := fun i => if m i ≤ 12 then m i else 0
    let z : ι → ℕ := fun i => if m i ≤ 12 then 0 else 1
    have hu : ∀ i ∈ s, u i ≤ 12 := by
      intro i hi
      dsimp [u]
      split_ifs with h
      · exact h
      · omega
    have hcell : ∀ i ∈ s, u i + 36 * z i = m i := by
      intro i hi
      rcases shape i hi with h | h
      · simp [u, z, h]
      · norm_num [u, z, h]
    have hgap : ∀ i ∈ s, gap12 (m i) = u i * (12 - u i) := by
      intro i hi
      rcases shape i hi with h | h
      · simp [gap12, u, h]
      · norm_num [gap12, u, h]
    have htotal : (∑ i ∈ s, u i) + 36 * (∑ i ∈ s, z i) = 630 := by
      calc
        _ = ∑ i ∈ s, (u i + 36 * z i) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ i ∈ s, m i := Finset.sum_congr rfl hcell
        _ = 630 := hmass
    have hmod : (∑ i ∈ s, u i) % 12 = 6 := by omega
    have hthin := thin_deficit_mod s u hu
    rw [hmod] at hthin
    norm_num at hthin
    calc
      36 ≤ ∑ i ∈ s, u i * (12 - u i) := hthin
      _ = ∑ i ∈ s, gap12 (m i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hgap i hi).symm

/-- Numerical packing for a genuine finite family of fiber sizes.
No restriction on how many fibers are dense is assumed. -/
theorem numerical_packing (s : Finset ι) (m : ι → ℕ)
    (hmass : ∑ i ∈ s, m i = 630)
    (hm : ∀ i ∈ s, m i ≤ 36) :
    (∑ i ∈ s, m i * (m i - 1)) ≤
      6894 + 864 * (s.filter (fun i => 13 ≤ m i)).card := by
  classical
  have hgap := gap_sum_ge_36 s m hmass hm
  have hid :
      (∑ i ∈ s, m i * (m i - 1)) + (∑ i ∈ s, gap12 (m i)) =
        11 * (∑ i ∈ s, m i) +
          864 * (s.filter (fun i => 13 ≤ m i)).card := by
    calc
      _ = ∑ i ∈ s, (m i * (m i - 1) + gap12 (m i)) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ i ∈ s, (11 * m i + 864 * (if 13 ≤ m i then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact partner_gap_identity (hm i hi)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.card_filter]
  rw [hmass] at hid
  omega

end Numerical

section Fibers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def colorFiber (s : Finset α) (c : α → β) (r : β) : Finset α :=
  s.filter (fun x => c x = r)

/- Regroup an actual sum over items by its actual color fibers. -/
omit [DecidableEq α] in
theorem sum_by_color_fibers (s : Finset α) (c : α → β) (w : β → ℕ) :
    (∑ x ∈ s, w (c x)) =
      ∑ r ∈ s.image c, (colorFiber s c r).card * w r := by
  classical
  calc
    _ = ∑ x ∈ s, ∑ r ∈ s.image c, if r = c x then w r else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hc : c x ∈ s.image c := Finset.mem_image_of_mem c hx
      simp [hc]
    _ = ∑ r ∈ s.image c, ∑ x ∈ s, if r = c x then w r else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      calc
        _ = ∑ x ∈ s.filter (fun x => c x = r), w r := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x hx
          simp only [eq_comm]
        _ = (colorFiber s c r).card * w r := by
          simp only [colorFiber, Finset.sum_const, smul_eq_mul]

/- Actual fiber sizes partition the item count. -/
omit [DecidableEq α] in
theorem sum_colorFiber_card (s : Finset α) (c : α → β) :
    (∑ r ∈ s.image c, (colorFiber s c r).card) = s.card := by
  have h := sum_by_color_fibers s c (fun _ => 1)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h.symm

/- The universal 6894+864K bound for actual color fibers of 630 items.
The left side is the item-indexed partner count used by the original source. -/
omit [DecidableEq α] in
theorem fiber_partner_bound (s : Finset α) (c : α → β)
    (hcard : s.card = 630)
    (hcap : ∀ r ∈ s.image c, (colorFiber s c r).card ≤ 36) :
    (∑ x ∈ s, ((colorFiber s c (c x)).card - 1)) ≤
      6894 + 864 * ((s.image c).filter
        (fun r => 13 ≤ (colorFiber s c r).card)).card := by
  classical
  have hmass : (∑ r ∈ s.image c, (colorFiber s c r).card) = 630 :=
    (sum_colorFiber_card s c).trans hcard
  calc
    _ = ∑ r ∈ s.image c,
        (colorFiber s c r).card * ((colorFiber s c r).card - 1) :=
      sum_by_color_fibers s c (fun r => (colorFiber s c r).card - 1)
    _ ≤ _ := numerical_packing (s.image c)
      (fun r => (colorFiber s c r).card) hmass hcap

/- The summed partner-count bound on 37 actual families of 630 items.
The dense-pair count is the sum of the actual dense-color cardinalities. -/
omit [DecidableEq α] in
theorem family_partner_bound_37 {κ : Type*} [DecidableEq κ]
    (V : Finset κ) (s : κ → Finset α) (c : κ → α → β)
    (hV : V.card = 37)
    (hcard : ∀ a ∈ V, (s a).card = 630)
    (hcap : ∀ a ∈ V, ∀ r ∈ (s a).image (c a),
      (colorFiber (s a) (c a) r).card ≤ 36) :
    (∑ a ∈ V, ∑ x ∈ s a,
      ((colorFiber (s a) (c a) (c a x)).card - 1)) ≤
      255078 + 864 * (∑ a ∈ V,
        (((s a).image (c a)).filter
          (fun r => 13 ≤ (colorFiber (s a) (c a) r).card)).card) := by
  classical
  calc
    _ ≤ ∑ a ∈ V, (6894 + 864 *
        (((s a).image (c a)).filter
          (fun r => 13 ≤ (colorFiber (s a) (c a) r).card)).card) := by
      apply Finset.sum_le_sum
      intro a ha
      exact fiber_partner_bound (s a) (c a) (hcard a ha) (hcap a ha)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hV,
        ← Finset.mul_sum]

end Fibers

end Round2Packing

/- Author-prepared, root-qualified exact-statement guards.
These guards are uncompiled, just like the source above. -/

section AuthorPreparedGuards

open Finset
open scoped BigOperators

example {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (c : α → β) (hcard : s.card = 630)
    (hcap : ∀ r ∈ s.image c,
      (s.filter (fun x => c x = r)).card ≤ 36) :
    (∑ x ∈ s, ((s.filter (fun y => c y = c x)).card - 1)) ≤
      6894 + 864 * ((s.image c).filter
        (fun r => 13 ≤ (s.filter (fun x => c x = r)).card)).card := by
  exact _root_.Round2Packing.fiber_partner_bound s c hcard hcap

end AuthorPreparedGuards
/- END frozen module FiniteFiberPacking -/

/- BEGIN frozen module DenseRadiusPacking; SHA256 cce50b53ddff922eb69d27ef8a335285c9626caa5e69d1b1eaf8962082a46fb7 -/
/-
# Pack the actual radius fibers and transport the exact H2 uniqueness condition

Complete local proof-source candidate, UNCOMPILED. This file applies the finite
packing theorem to the original R3 triangle families. Its cap of 36 comes from
the original fixed-chord argument. The uniqueness bound uses the geometric
fan predicate appearing literally in the registered H2 child.

The number counted here is the total number of dense vertex-radius pairs;
several dense radii at one vertex are counted separately.
-/

namespace W08DenseRadiusPacking
open Finset OMA.DenseMany W08ExcessCounting
open scoped Classical

variable {α : Type*} [DecidableEq α]

noncomputable def denseColors (X : Finset α) (c : Finset α → ℝ)
    (a : α) : Finset ℝ :=
  ((vertexTriangles X a).image c).filter
    (fun r => 13 ≤ ((vertexTriangles X a).filter (fun T => c T = r)).card)

noncomputable def densePairs (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, (denseColors X c a).card

/-- Deleting the apex injects the actual colored triangle fiber into the
actual colored two-point fan. This is the original source's injection. -/
theorem fiber_le_coloredFan (X : Finset α) (c : Finset α → ℝ)
    (a : α) (r : ℝ) :
    ((vertexTriangles X a).filter (fun T => c T = r)).card ≤
      (((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = r)).card := by
  simpa only [vertexTriangles, singleton_subset_iff] using
    (vertex_fiber X c a r
      ((((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = r)).card) le_rfl)

/-- The full packing bound, summed over the actual 37 vertex families. No
uniqueness assumption is used; the count includes all dense colors. -/
theorem neighborMass_le_densePairs (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    neighborMass X c ≤ 255078 + 864 * densePairs X c := by
  have hcard : ∀ a ∈ X, (vertexTriangles X a).card = 630 := by
    intro a ha
    exact Gv_card X hX ha
  have hcap : ∀ a ∈ X, ∀ r ∈ (vertexTriangles X a).image c,
      (Round2Packing.colorFiber (vertexTriangles X a) c r).card ≤ 36 := by
    intro a ha r _
    exact (fiber_le_coloredFan X c a r).trans (fan_le X c hX edges ha r)
  have fiber_eq (a : α) (r : ℝ) :
      Round2Packing.colorFiber (vertexTriangles X a) c r =
        (vertexTriangles X a).filter (fun t => c t = r) := by
    ext t
    simp only [Round2Packing.colorFiber, mem_filter]
  have dense_eq (a : α) : (((vertexTriangles X a).image c).filter
        (fun r => 13 ≤ (Round2Packing.colorFiber (vertexTriangles X a) c r).card)) =
        denseColors X c a := by
    ext r
    simp only [denseColors, mem_filter, fiber_eq]
  have fiber_mult (a : α) (g : Finset α) :
      (Round2Packing.colorFiber (vertexTriangles X a) c (c g)).card =
        fiberMultiplicity X c a g := by
    unfold fiberMultiplicity
    rw [fiber_eq]
  simpa only [neighborMass, densePairs, dense_eq, fiber_mult] using
    (Round2Packing.family_partner_bound_37 X (vertexTriangles X)
      (fun _ => c) hX hcard hcap)

section Geometry

open EuclideanGeometry Erdos827

/-- On each actual two-point fan, the chosen coloring agrees with the exact
geometric predicate in R3.H2. -/
theorem coloredFan_eq_geometricFan (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (a : ℝ²) (ha : a ∈ X) (r : ℝ) :
    (((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = r)) =
      (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) r)) := by
  apply filter_congr
  intro B hB
  obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB
  have an : a ∉ B := fun h => notMem_erase a X (sub h)
  exact track _ (insert_subset ha (sub.trans (erase_subset ..)))
    (by simp [an, sz]) r

theorem denseColor_geometric (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (a : ℝ²) (ha : a ∈ X) (r : ℝ) (hr : r ∈ denseColors X c a) :
    13 ≤ (((X.erase a).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert a B) r)).card := by
  have hr13 : 13 ≤ ((vertexTriangles X a).filter (fun T => c T = r)).card :=
    (mem_filter.mp hr).2
  have bound := fiber_le_coloredFan X c a r
  rw [coloredFan_eq_geometricFan X c track a ha r] at bound
  exact hr13.trans bound

/-- The registered H2 uniqueness hypothesis bounds each actual dense-color
set by one, without using the excess or dense-vertex hypotheses of H2. -/
theorem denseColors_card_le_one (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (unique : ∀ a ∈ X, ∀ r s : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) r)).card →
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) s)).card → r = s)
    (a : ℝ²) (ha : a ∈ X) :
    (denseColors X c a).card ≤ 1 := by
  apply card_le_one.mpr
  intro r hr s hs
  exact unique a ha r s (denseColor_geometric X c track a ha r hr)
    (denseColor_geometric X c track a ha s hs)

theorem densePairs_le_card_of_unique (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (unique : ∀ a ∈ X, ∀ r s : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) r)).card →
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) s)).card → r = s) :
    densePairs X c ≤ X.card := by
  calc
    densePairs X c = ∑ a ∈ X, (denseColors X c a).card := rfl
    _ ≤ ∑ a ∈ X, 1 := by
      apply sum_le_sum
      intro a ha
      exact denseColors_card_le_one X c track unique a ha
    _ = X.card := by simp

end Geometry
end W08DenseRadiusPacking
/- END frozen module DenseRadiusPacking -/

/- BEGIN frozen module ExcessGeometry; SHA256 fb28db0920849215a4c5ec5d1f2cfb2f002fbc35ab0e9ae18885574a50268682 -/
/-
# The sharpened excess bound for the actual circumradius configuration

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
The input is precisely a 37-point set in the original general position with
no five-point subset having distinct circumradii. The theorem constructs the
existing radius coloring, derives the actual counting budgets, applies the
proved-in-source global four-face classification, and transports back to
explicit geometric finite sets.

The original R3 geometric excess is reproduced by `geometricExcess`; its
truncated summands and its ordered collision relation are unchanged.
The normalized geometric helper imported transitively by GlobalCollisionIdentity
replaces the frozen GeometricFaceClosure module. Do not import both helpers:
they intentionally declare the same W08GeometricFaces names.
-/
namespace W08ExcessGeometry
open Erdos827 EuclideanGeometry Finset
open W08ExcessCounting W08CollisionFibers
open scoped Classical

/-- The exact radius relation inside the original R3 excess expression. -/
noncomputable def geometricFiber (X : Finset ℝ²) (a : ℝ²) (T : Finset ℝ²) :
    Finset (Finset ℝ²) :=
  (X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)

noncomputable def geometricExcess (X : Finset ℝ²) : ℕ :=
  ∑ a ∈ X, ∑ T ∈ vertexTriangles X a, ((geometricFiber X a T).card - 12)

noncomputable def geometricSlack (X : Finset ℝ²) : ℕ :=
  ∑ a ∈ X, ∑ T ∈ vertexTriangles X a, (12 - (geometricFiber X a T).card)

/-- Ordered distinct triangle pairs sharing an edge and a circumradius. -/
noncomputable def geometricCollisionPairs (X : Finset ℝ²) :
    Finset (Finset ℝ² × Finset ℝ²) :=
  (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun uv =>
    uv.2 ≠ uv.1 ∧
    (∃ r, OnCircleOfRadius uv.1 r ∧ OnCircleOfRadius uv.2 r) ∧
    (uv.1 ∩ uv.2).card = 2)

noncomputable def geometricCollisionFiber (X Q : Finset ℝ²) :
    Finset (Finset ℝ² × Finset ℝ²) :=
  (geometricCollisionPairs X).filter (fun uv => uv.1 ∪ uv.2 = Q)

/-- Exactly four ordered equal-radius pairs among the four faces. The proved
geometric classification identifies this with the two-pair partition. -/
noncomputable def geometricTwoPairFourSets (X : Finset ℝ²) :
    Finset (Finset ℝ²) :=
  (X.powersetCard 4).filter (fun Q => (geometricCollisionFiber X Q).card = 4)

/-- Four-sets all of whose triangular faces have the same circumradius. -/
noncomputable def geometricMonoFourSets (X : Finset ℝ²) : Finset (Finset ℝ²) :=
  (X.powersetCard 4).filter (fun Q =>
    ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3,
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)

lemma same_radius_iff_color_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (T : Finset ℝ²) (hT : T ∈ X.powersetCard 3)
    (U : Finset ℝ²) (hU : U ∈ X.powersetCard 3) :
    (∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) ↔ c U = c T := by
  obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
  obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
  constructor
  · rintro ⟨r, hrT, hrU⟩
    exact ((track U ux u3 r).mpr hrU).trans ((track T tx t3 r).mpr hrT).symm
  · intro h
    exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp h⟩

lemma geometricFiber_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (a : ℝ²) (T : Finset ℝ²) (hT : T ∈ X.powersetCard 3) :
    geometricFiber X a T = (vertexTriangles X a).filter (fun U => c U = c T) := by
  ext U
  simp only [geometricFiber, vertexTriangles, mem_filter]
  constructor
  · rintro ⟨hU, aU, h⟩
    exact ⟨⟨hU, aU⟩, (same_radius_iff_color_eq X c track T hT U hU).mp h⟩
  · rintro ⟨⟨hU, aU⟩, h⟩
    exact ⟨hU, aU, (same_radius_iff_color_eq X c track T hT U hU).mpr h⟩

lemma geometricExcess_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricExcess X = excess X c := by
  unfold geometricExcess excess
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro T hT
  unfold fiberMultiplicity
  rw [geometricFiber_eq X c track a T (mem_filter.mp hT).1]

lemma geometricSlack_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricSlack X = fiberSlack X c := by
  unfold geometricSlack fiberSlack
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro T hT
  unfold fiberMultiplicity
  rw [geometricFiber_eq X c track a T (mem_filter.mp hT).1]

lemma geometricCollisionPairs_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricCollisionPairs X = collisionPairs X c := by
  unfold geometricCollisionPairs collisionPairs
  apply filter_congr
  intro uv huv
  obtain ⟨hT, hU⟩ := mem_product.mp huv
  rw [same_radius_iff_color_eq X c track uv.1 hT uv.2 hU]

lemma geometricTwoPairFourSets_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricTwoPairFourSets X = twoPairFourSets X c := by
  unfold geometricTwoPairFourSets geometricCollisionFiber
  rw [geometricCollisionPairs_eq X c track]
  rfl

lemma geometricMonoFourSets_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricMonoFourSets X = monoFourSets X c := by
  unfold geometricMonoFourSets monoFourSets
  apply filter_congr
  intro Q hQ
  have lift : ∀ T ∈ Q.powersetCard 3, T ∈ X.powersetCard 3 := by
    intro T hT
    obtain ⟨tq, t3⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨tq.trans (mem_powersetCard.mp hQ).1, t3⟩
  constructor
  · intro h T hT U hU
    exact ((same_radius_iff_color_eq X c track T (lift T hT) U (lift U hU)).mp
      (h T hT U hU)).symm
  · intro h T hT U hU
    exact (same_radius_iff_color_eq X c track T (lift T hT) U (lift U hU)).mpr
      (h T hT U hU).symm

/-- The same injectivity-to-geometry transport used by the original R3 main
proof. This retains its full `HasDistinctCircumradii` predicate. -/
lemma hasDistinctCircumradii_of_injective (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (Y : Finset ℝ²) (yx : Y ⊆ X)
    (injective : Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))) :
    HasDistinctCircumradii Y := by
  intro T ty U uy st su ne r hr hs
  apply ne
  exact injective
    (mem_powersetCard.mpr ⟨ty, st⟩)
    (mem_powersetCard.mpr ⟨uy, su⟩)
    (((track T (Subset.trans ty yx) st r).mpr hr).trans
      ((track U (Subset.trans uy yx) su r).mpr hs).symm)

end W08ExcessGeometry
/- END frozen module ExcessGeometry -/

/- BEGIN frozen module DensePairArithmetic; SHA256 1ea0fcde8354971964dbeee0475b20703e8c873418ccb90ecd90ae648f1d5e44 -/
/-
# Arithmetic composition for the dense-pair lower bound

Complete source; UNCOMPILED. This module is deliberately only arithmetic.
Its inputs must be supplied by the actual counting, geometry and packing
theorems in the target assembly. It is not a substitute for those theorems
and does not state or claim the Erdős H2 target.
-/
namespace W08DensePairArithmetic

/-- The final linear elimination, after every count has been independently
derived from the actual finite geometric configuration. -/
theorem dense_pair_mass_lower
    (E A d d22 d4 Phi B N K : ℕ)
    (shadow : 389277 ≤ E + 25 * d)
    (vertex : 2 * E + 4 * A + Phi ≤ N + 23310 + 12 * d4)
    (cap : A ≤ 22644)
    (collision : A = 2 * d + 2 * d22 + 10 * d4)
    (profile : 21978 ≤ Phi + 2 * (22644 - A) + 12 * d4 + B)
    (bad_pairs : B ≤ 132 * d22)
    (packing : N ≤ 255078 + 864 * K) :
    32967 ≤ 864 * K := by
  let delta := 22644 - A
  have hdelta : delta + A = 22644 := Nat.sub_add_cancel cap
  have first : 24642 + 21 * delta + 50 * d22 + 238 * d4 + Phi ≤ 864 * K := by
    omega
  have second : 46620 + 19 * delta + 226 * d4 ≤ 864 * K + 82 * d22 := by
    omega
  have base : 24642 + 50 * d22 ≤ 864 * K := by omega
  have weighted : 132 * 32967 ≤ 132 * (864 * K) := by omega
  omega

theorem dense_pair_count_lower
    (E A d d22 d4 Phi B N K : ℕ)
    (shadow : 389277 ≤ E + 25 * d)
    (vertex : 2 * E + 4 * A + Phi ≤ N + 23310 + 12 * d4)
    (cap : A ≤ 22644)
    (collision : A = 2 * d + 2 * d22 + 10 * d4)
    (profile : 21978 ≤ Phi + 2 * (22644 - A) + 12 * d4 + B)
    (bad_pairs : B ≤ 132 * d22)
    (packing : N ≤ 255078 + 864 * K) :
    39 ≤ K := by
  have mass := dense_pair_mass_lower E A d d22 d4 Phi B N K
    shadow vertex cap collision profile bad_pairs packing
  omega

end W08DensePairArithmetic
/- END frozen module DensePairArithmetic -/

/- BEGIN frozen module ExactH2; SHA256 cf25091f51a5f6041991df1d8c28e0020ab388c0e6c46bdebb2a66b17fa3684c -/
/-
# Actual 39-dense-pair theorem and the exact registered R3.H2 target

Complete local proof-source candidate; UNCOMPILED. No Lean runtime is
available here. Every counting, packing and geometric premise in the
arithmetic helper is derived from the actual imported finite configuration.
There is no assumed double-pair bound, graph budget or collision identity.

The final theorem has the literal original registered H2 proposition as
its type. Its excess and dense-vertex hypotheses are accepted unchanged;
the stronger intermediate result does not need those two hypotheses.
H1 and the parent Erdős statement are not conclusions of this module.
-/
namespace W08ExactH2
open Finset EuclideanGeometry Erdos827
open W08ExcessCounting W08CollisionFibers W08NoRainbowGraph W08DenseRadiusPacking
open scoped Classical

/-- Every tracked coloring of an actual no-rainbow GP37 configuration has
at least 32967 units of dense-pair capacity. All numerical inputs are obtained
from the actual finite sets and original geometric hypotheses. -/
theorem no_rainbow_dense_pair_mass (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 → ¬ HasDistinctCircumradii Y) :
    32967 ≤ 864 * densePairs X c := by
  have noColors : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    intro Y yx y5 inj
    exact no Y yx y5
      (W08ExcessGeometry.hasDistinctCircumradii_of_injective X c track Y yx inj)
  obtain ⟨shadow, vertex, cap, _degreeOne, profile⟩ :=
    W08NoRainbowGraph.no_rainbow_graph_budgets X c hX edges noColors
  obtain ⟨collision, dense_eq⟩ :=
    W08GlobalCollision.geometric_collision_identity X gp c track
  rw [dense_eq] at vertex profile
  have bad_pairs := W08GeometricBadPairs.doublePairTotal_le_132 X c hX gp track edges
  have packing := W08DenseRadiusPacking.neighborMass_le_densePairs X c hX edges
  exact W08DensePairArithmetic.dense_pair_mass_lower
    (cleanFiveSets X c).card
    (collisionPairs X c).card
    (badFourSets X c).card
    (twoPairFourSets X c).card
    (monoFourSets X c).card
    (phiTotal X c)
    (doublePairTotal X c)
    (neighborMass X c)
    (densePairs X c)
    shadow vertex cap collision profile bad_pairs packing

/-- The actual dense vertex-radius pair count is at least 39. Several dense
radii at one vertex are counted separately by densePairs. -/
theorem no_rainbow_dense_pairs (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 → ¬ HasDistinctCircumradii Y) :
    39 ≤ densePairs X c := by
  have mass := no_rainbow_dense_pair_mass X c hX gp track edges no
  omega

/-- The original at-most-one-dense-radius condition already forces a rainbow
five-set. The radius coloring and its fixed-chord cap are constructed here. -/
theorem rainbow_of_unique_dense_radius (X : Finset ℝ²)
    (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (unique : ∀ a ∈ X, ∀ r s : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) r)).card →
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) s)).card → r = s) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  by_contra! no
  obtain ⟨c, track, edges⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have lower := no_rainbow_dense_pairs X c hX gp track edges no
  have upper := W08DenseRadiusPacking.densePairs_le_card_of_unique X c track unique
  rw [hX] at upper
  omega

/-- Exact registered child, with all original hypotheses and conclusion. -/
theorem exact_h2 :
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H2 := by
  intro X hX gp _excess unique _denseVertices
  exact rainbow_of_unique_dense_radius X hX gp unique

/-- A literal type guard against accidentally replacing the registered target. -/
example : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H2 := exact_h2

end W08ExactH2
/- END frozen module ExactH2 -/

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H2 :=
  W08ExactH2.exact_h2
