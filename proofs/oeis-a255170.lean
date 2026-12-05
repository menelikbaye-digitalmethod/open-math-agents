import OMAStatements.S_oeis_a255170
import Mathlib

/-!
Deedlit's 2012 MathOverflow answer gives the ordinal operation on exponents
and the cancellation of smaller trailing terms in Cantor normal form:
https://mathoverflow.net/a/103653 . We characterize the exact leaf counts
that realize each finite non-plane rooted tree, and count those shapes.
-/

namespace OMA.S_oeis_a255170

def Tree.children : Tree → List Tree
  | .leaf => []
  | .cons h t => h::t.children


noncomputable def Tree.code : Tree → Ordinal.{0}
  | .leaf => 0
  | .cons h t => Ordinal.omega0 ^ h.code + t.code

/-- The children are canonically arranged in decreasing Cantor-exponent order. -/
def Tree.Good : Tree → Prop
  | .leaf => True
  | .cons h t => h.Good ∧ t.Good ∧ ∀ c∈t.children,c.code≤h.code

def Tree.Star (t : Tree) := ∀ x∈t.children, x=Tree.leaf

def canonicalAt (k : ℕ) := {t : Tree | t.Good ∧ t.weight=k}
def eligible (n : ℕ) := {t : Tree | t.Good ∧ t.weight≤n ∧ (t.Star → t.weight=n)}

open Ordinal

theorem below_omega (t : Tree) (o : Ordinal) (h : ∀ c ∈ t.children, c.code < o) :
    t.code < omega0 ^ o := by
  induction t with
  | leaf => exact opow_pos _ omega0_pos
  | cons a b _ ib =>
    apply isPrincipal_add_omega0_opow o
    · exact (opow_lt_opow_iff_right one_lt_omega0).2 (h a (by simp [Tree.children]))
    · exact ib (fun c hc => h c (by simp [Tree.children, hc]))

theorem cons_code_pos (h t : Tree) : 0 < (Tree.cons h t).code :=
  lt_of_lt_of_le (opow_pos _ omega0_pos) (le_self_add : omega0 ^ h.code ≤ _ + t.code)

theorem code_zero {t : Tree} (eq : t.code=0) : t=.leaf := by
  cases t with
  | leaf => rfl
  | cons a b => exact absurd eq (cons_code_pos a b).ne'

private theorem head_mono {h t k u : Tree} (g : (Tree.cons h t).Good)
    (eq : (Tree.cons h t).code = (Tree.cons k u).code) : k.code ≤ h.code := by
  by_contra! lt
  have small := below_omega (.cons h t) k.code (by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact lt
    · exact (g.2.2 c hc).trans_lt lt)
  rw [eq] at small
  exact (not_lt_of_ge (le_self_add : omega0 ^ k.code ≤ _ + u.code)) small

theorem good_code_inj {a b : Tree} (ha : a.Good) (hb : b.Good) (eq : a.code=b.code) : a=b := by
  induction a generalizing b with
  | leaf => exact (code_zero eq.symm).symm
  | cons h t ih it =>
    cases b with
    | leaf => exact absurd eq (cons_code_pos h t).ne'
    | cons k u =>
      have e := le_antisymm (head_mono hb eq.symm) (head_mono ha eq)
      have he := ih ha.1 hb.1 e
      subst k
      have te : t.code=u.code := add_left_cancel eq
      rw [it ha.2.1 hb.2.1 te]

noncomputable def Expr.grade : Expr → Ordinal
  | .atom => 0
  | .power l r => l.grade + omega0 ^ r.grade

theorem actual_value (e : Expr) : e.value = omega0 ^ (omega0 ^ e.grade) := by
  induction e with
  | atom => simp [Expr.value, Expr.grade]
  | power a b ia ib => rw [Expr.value, ia, ib, ← opow_mul, ← opow_add]; rfl

noncomputable def Tree.graft (l r : Tree) : Tree :=
  match l with
  | .leaf => .cons r .leaf
  | .cons h s => if h.code<r.code then .cons r .leaf else .cons h (s.graft r)

theorem in_graft (l r : Tree) : r ∈ (l.graft r).children := by
  induction l with
  | leaf => simp [Tree.graft, Tree.children]
  | cons a b _ ib => by_cases h : a.code<r.code <;> simp [Tree.graft, h, Tree.children, ib]

theorem graft_origin (l r : Tree) {x : Tree} (hm : x ∈ (l.graft r).children) :
    x=r ∨ x ∈ l.children := by
  induction l with
  | leaf => simpa [Tree.graft, Tree.children] using hm
  | cons a b _ ib =>
    by_cases h : a.code<r.code
    · exact Or.inl (by simpa [Tree.graft, h, Tree.children] using hm)
    · simp only [Tree.graft, if_neg h, Tree.children, List.mem_cons] at hm ⊢
      rcases hm with rfl | hm
      · exact Or.inr (Or.inl rfl)
      · exact (ib hm).imp_right Or.inr

theorem graft_good (l r : Tree) (gl : l.Good) (gr : r.Good) : (l.graft r).Good := by
  have one : (Tree.cons r .leaf).Good := ⟨gr, trivial, by simp [Tree.children]⟩
  induction l with
  | leaf => exact one
  | cons a b _ ib =>
    by_cases h : a.code<r.code
    · simpa [Tree.graft, h] using one
    · rw [Tree.graft, if_neg h]
      refine ⟨gl.1, ib gl.2.1, ?_⟩
      intro x hx
      rcases graft_origin b r hx with rfl | hx
      · exact le_of_not_gt h
      · exact gl.2.2 x hx

theorem graft_code (l r : Tree) (gl : l.Good) : (l.graft r).code = l.code + omega0 ^ r.code := by
  induction l with
  | leaf => simp [Tree.graft, Tree.code]
  | cons a b _ ib =>
    by_cases h : a.code<r.code
    · rw [Tree.graft, if_pos h, add_omega0_opow (below_omega (.cons a b) r.code (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact (gl.2.2 x hx).trans_lt h))]
      simp [Tree.code]
    · rw [Tree.graft, if_neg h, Tree.code, ib gl.2.1, Tree.code, add_assoc]

theorem tree_pos (t : Tree) : 0 < t.weight := by
  induction t with
  | leaf => decide
  | cons a b ia ib => simp [Tree.weight]; omega

theorem graft_weight (l r : Tree) : (l.graft r).weight ≤ l.weight+r.weight := by
  induction l with
  | leaf => simp [Tree.graft, Tree.weight, Nat.add_comm]
  | cons a b _ ib =>
    by_cases h : a.code<r.code
    · have := tree_pos a
      simp [Tree.graft, h, Tree.weight]; omega
    · simp [Tree.graft, h, Tree.weight]; omega

theorem graft_leaf_weight (l : Tree) : (l.graft .leaf).weight=l.weight+1 := by
  induction l with
  | leaf => rfl
  | cons a b _ ib => simp [Tree.graft, Tree.code, Tree.weight, ib, Nat.add_assoc]

theorem graft_leaf_star (l : Tree) (h : (l.graft .leaf).Star) : l.Star := by
  induction l with
  | leaf => simp [Tree.Star, Tree.children]
  | cons a b _ ib =>
    simp only [Tree.graft, Tree.code, not_lt_zero, if_false] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h x (by simp [Tree.children])
    · exact ib (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

noncomputable def Expr.encode : Expr → Tree
  | .atom => .leaf
  | .power l r => l.encode.graft r.encode

theorem encode_good (e : Expr) : e.encode.Good := by
  induction e with
  | atom => trivial
  | power a b ia ib => exact graft_good _ _ ia ib

theorem grade_code (e : Expr) : e.grade=e.encode.code := by
  induction e with
  | atom => rfl
  | power a b ia ib => simp [Expr.grade, Expr.encode, graft_code _ _ (encode_good _), ia, ib]

theorem encode_bound (e : Expr) : e.encode.weight ≤ e.leaves := by
  induction e with
  | atom => rfl
  | power a b ia ib => exact (graft_weight _ _).trans (Nat.add_le_add ia ib)

theorem encode_star (e : Expr) (h : e.encode.Star) : e.encode.weight=e.leaves := by
  induction e with
  | atom => rfl
  | power a b ia ib =>
    have rb := h _ (in_graft a.encode b.encode)
    have bs : b.encode.Star := by rw [rb]; simp [Tree.Star, Tree.children]
    change (a.encode.graft b.encode).Star at h
    rw [rb] at h
    have be := ib bs
    rw [rb] at be
    change (a.encode.graft b.encode).weight=a.leaves+b.leaves
    rw [rb, graft_leaf_weight, ia (graft_leaf_star _ h), ← be]
    rfl

private theorem weight_positive (t : Tree) : 0 < t.weight := by
  induction t with
  | leaf => decide
  | cons a b ia ib => simp only [Tree.weight]; omega

/-- Finite envelope of all trees of bounded weight. -/
private def envelope : ℕ → Finset Tree
  | 0 => ∅
  | n+1 => insert .leaf (((envelope n) ×ˢ (envelope n)).image (fun p => Tree.cons p.1 p.2))

private theorem in_envelope (n : ℕ) (t : Tree) (le : t.weight ≤ n) : t ∈ envelope n := by
  induction n generalizing t with
  | zero => have := weight_positive t; omega
  | succ n ih =>
    cases t with
    | leaf => simp [envelope]
    | cons a b =>
      simp only [Tree.weight] at le
      have ap := weight_positive a
      have bp := weight_positive b
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ih a (by omega), ih b (by omega)⟩, rfl⟩

private def boundedTrees (n : ℕ) := {t : Tree | t.Good ∧ t.weight ≤ n}

private theorem finite_bounded (n : ℕ) : (boundedTrees n).Finite :=
  (envelope n).finite_toSet.subset fun t ht => in_envelope n t ht.2

theorem finite_eligible (n : ℕ) : (eligible n).Finite :=
  (finite_bounded n).subset fun _ ht => ⟨ht.1, ht.2.1⟩

private theorem finite_at (n : ℕ) : (canonicalAt n).Finite :=
  (finite_bounded n).subset fun _ ht => ⟨ht.1, le_of_eq ht.2⟩

private theorem count_bounded (n : ℕ) :
    (boundedTrees n).ncard = ∑ i ∈ Finset.range n, (canonicalAt (i+1)).ncard := by
  induction n with
  | zero =>
    have empty : boundedTrees 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have le := ht.2
      have pos := weight_positive t
      omega
    simp [empty]
  | succ n ih =>
    have eq : boundedTrees (n+1) = boundedTrees n ∪ canonicalAt (n+1) := by
      ext t
      change (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
      constructor
      · rintro ⟨g, h⟩
        by_cases q : t.weight ≤ n
        · exact Or.inl ⟨g, q⟩
        · exact Or.inr ⟨g, by omega⟩
      · rintro (⟨g, h⟩ | ⟨g, h⟩)
        · exact ⟨g, by omega⟩
        · exact ⟨g, by omega⟩
    have disj : Disjoint (boundedTrees n) (canonicalAt (n+1)) := by
      rw [Set.disjoint_left]
      intro t ht hu
      have le := ht.2
      have eq := hu.2
      omega
    rw [eq, Set.ncard_union_eq disj (finite_bounded n) (finite_at _), ih, Finset.sum_range_succ]

/-- The star with k children has k+1 vertices. -/
private def starTree : ℕ → Tree
  | 0 => .leaf
  | k+1 => .cons .leaf (starTree k)

private theorem star_weight (k : ℕ) : (starTree k).weight = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [starTree, Tree.weight, ih, Nat.add_comm]

private theorem star_shape (k : ℕ) : (starTree k).Star := by
  induction k with
  | zero => simp [starTree, Tree.Star, Tree.children]
  | succ k ih => simpa [starTree, Tree.Star, Tree.children] using ih

private theorem star_good (k : ℕ) : (starTree k).Good := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨trivial, ih, ?_⟩
    intro x hx
    rw [star_shape k x hx]

private theorem star_unique (t : Tree) (h : t.Star) : ∃ k, starTree k = t := by
  induction t with
  | leaf => exact ⟨0, rfl⟩
  | cons a b ia ib =>
    have ha : a = .leaf := h a (by simp [Tree.children])
    have hb : b.Star := fun x hx => h x (by simp [Tree.children,hx])
    obtain ⟨k,hk⟩ := ib hb
    exact ⟨k+1, by rw [starTree, hk, ha]⟩

private theorem star_injective : Function.Injective starTree := by
  intro k m eq
  have ht := congrArg Tree.weight eq
  simpa only [star_weight, Nat.add_right_cancel_iff] using ht

theorem count_eligible (n : ℕ) (hn : 1 ≤ n) :
    (eligible n).ncard + (n-1) = ∑ i ∈ Finset.range n, (canonicalAt (i+1)).ncard := by
  let omitted := starTree '' (↑(Finset.range (n-1)) : Set ℕ)
  have sub : omitted ⊆ boundedTrees n := by
    rintro _ ⟨k,hk,rfl⟩
    have hk' : k < n-1 := Finset.mem_range.mp hk
    exact ⟨star_good k, by rw [star_weight]; omega⟩
  have eq : boundedTrees n \ omitted = eligible n := by
    ext t
    constructor
    · rintro ⟨ht, notOm⟩
      refine ⟨ht.1, ht.2, ?_⟩
      intro h
      obtain ⟨k,rfl⟩ := star_unique t h
      have le := ht.2
      rw [star_weight] at le ⊢
      by_contra ne
      exact notOm ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · rintro ⟨good,le,hs⟩
      refine ⟨⟨good,le⟩, ?_⟩
      rintro ⟨k,hk,rfl⟩
      have bound := Finset.mem_range.mp hk
      have e := hs (star_shape k)
      rw [star_weight] at e
      omega
  have count := Set.ncard_sdiff_add_ncard_of_subset sub (finite_bounded n)
  rw [eq, count_bounded] at count
  simpa [omitted, Set.ncard_image_of_injective _ star_injective] using count

theorem weight_invariant {a b} (s : SameShape a b) : a.weight = b.weight := by
  induction s with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cons _ _ h₁ h₂ => simp [Tree.weight, h₁, h₂]
  | swap => simp [Tree.weight]; omega

/-- Sorting inserts an entire child and preserves all the other children. -/
private noncomputable def place (a : Tree) : Tree → Tree
  | .leaf => .cons a .leaf
  | .cons b t => if a.code < b.code then .cons b (place a t) else .cons a (.cons b t)

private theorem place_children (a t x : Tree) :
    x ∈ (place a t).children ↔ x = a ∨ x ∈ t.children := by
  induction t with
  | leaf => simp [place, Tree.children]
  | cons b t _ ih =>
    by_cases p : a.code < b.code
    · simp [place, p, Tree.children, ih, or_left_comm]
    · simp [place, p, Tree.children]

private theorem place_good {a t : Tree} (ga : a.Good) (gt : t.Good) : (place a t).Good := by
  induction t with
  | leaf => exact ⟨ga, trivial, by simp [Tree.children]⟩
  | cons b t _ ih =>
    by_cases p : a.code < b.code
    · rw [place,if_pos p]
      refine ⟨gt.1, ih gt.2.1, ?_⟩
      intro c hc
      rcases (place_children _ _ _).mp hc with rfl | h
      · exact p.le
      · exact gt.2.2 c h
    · rw [place,if_neg p]
      refine ⟨ga,gt,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact le_of_not_gt p
      · exact (gt.2.2 c h).trans (le_of_not_gt p)

private theorem place_same (a t : Tree) : SameShape (.cons a t) (place a t) := by
  induction t with
  | leaf => exact .refl _
  | cons b t _ ih =>
    rw [place]
    split
    · exact .trans (.swap a b t) (.cons (.refl b) ih)
    · exact .refl _

private theorem place_commute {a b : Tree} (ga : a.Good) (gb : b.Good) (t : Tree) :
    place a (place b t) = place b (place a t) := by
  by_cases eq : a.code = b.code
  · rw [good_code_inj ga gb eq]
  induction t with
  | leaf =>
    change (if a.code < b.code then _ else _) = (if b.code < a.code then _ else _)
    split_ifs <;> first | rfl | (exfalso; order)
  | cons x t _ ih =>
    by_cases ax : a.code < x.code <;> by_cases bx : b.code < x.code
    · simp only [place, ax, bx, if_true, ih]
    · have ab : a.code < b.code := ax.trans_le (le_of_not_gt bx)
      simp only [place, ax, bx, ab, if_true, if_false]
    · have ba : b.code < a.code := bx.trans_le (le_of_not_gt ax)
      simp only [place, ax, bx, ba, if_true, if_false]
    · simp only [place, ax, bx, if_false]
      rcases lt_or_gt_of_ne eq with ab | ba
      · simp [ab,not_lt_of_gt ab]
      · simp [ba,not_lt_of_gt ba]

private noncomputable def normal : Tree → Tree
  | .leaf => .leaf
  | .cons a t => place (normal a) (normal t)

private theorem normal_good (t : Tree) : (normal t).Good := by
  induction t with
  | leaf => trivial
  | cons a t ga gt => exact place_good ga gt

private theorem normal_same (t : Tree) : SameShape t (normal t) := by
  induction t with
  | leaf => exact .refl _
  | cons a t ia it => exact .trans (.cons ia it) (place_same _ _)

private theorem normal_invariant {a b : Tree} (s : SameShape a b) : normal a = normal b := by
  induction s with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | cons _ _ i j => simp [normal,i,j]
  | swap a b t => exact place_commute (normal_good a) (normal_good b) (normal t)

private theorem normal_fixed {t : Tree} (g : t.Good) : normal t = t := by
  induction t with
  | leaf => rfl
  | cons a t ia it =>
    rw [normal, ia g.1, it g.2.1]
    cases t with
    | leaf => rfl
    | cons b t =>
      have p := g.2.2 b (by simp [Tree.children])
      simp [place, not_lt_of_ge p]

/-- Count rooted shapes directly as the sibling-permutation quotient. -/


theorem count_shapes (k : ℕ) : (shapeAt k).ncard = (canonicalAt k).ncard := by
  let f : Tree → UnorderedTree := Quotient.mk shapeRelation
  have eq : f '' canonicalAt k = shapeAt k := by
    ext u
    induction u using Quotient.inductionOn with
    | _ t =>
      constructor
      · rintro ⟨a,ha,e⟩
        exact (congrArg UnorderedTree.weight e).symm.trans ha.2
      · intro h
        exact ⟨normal t, ⟨normal_good t,(weight_invariant (normal_same t)).symm.trans h⟩,
          Quotient.sound (normal_same t).symm⟩
  have inj : Set.InjOn f (canonicalAt k) := by
    intro a ha b hb eq
    have v := normal_invariant (Quotient.exact eq : SameShape a b)
    simpa only [normal_fixed ha.1, normal_fixed hb.1] using v
  rw [←eq, inj.ncard_image]

open Ordinal

/-- Append the entire list of children to a left expression, charging one
leaf for each vertex of those children. -/
theorem append_children (t : Tree) (acc : Expr) : ∃ out : Expr,
    out.leaves+1=acc.leaves+t.weight ∧ out.grade=acc.grade+t.code := by
  induction t generalizing acc with
  | leaf => exact ⟨acc, rfl, (add_zero _).symm⟩
  | cons h s ih is =>
    obtain ⟨root, lr, vr⟩ := ih .atom
    change root.leaves + 1 = 1+h.weight at lr
    change root.grade = 0+h.code at vr
    rw [zero_add] at vr
    obtain ⟨out, lo, vo⟩ := is (.power acc root)
    change out.leaves+1=acc.leaves+root.leaves+s.weight at lo
    change out.grade=(acc.grade+omega0^root.grade)+s.code at vo
    exact ⟨out, by change _ = acc.leaves+(h.weight+s.weight); omega,
      by rw [vo, vr, add_assoc, Tree.code]⟩

private theorem realize_min (t : Tree) : ∃ e : Expr, e.leaves=t.weight ∧ e.grade=t.code := by
  obtain ⟨e, l, g⟩ := append_children t .atom
  exact ⟨e, by change e.leaves+1=1+t.weight at l; omega, by simpa [Expr.grade] using g⟩

private def padding : ℕ → Expr
  | 0 => .atom
  | k+1 => .power (padding k) .atom

private theorem padding_spec (k : ℕ) : (padding k).leaves=k+1 ∧ (padding k).grade=(k : Ordinal) := by
  induction k with
  | zero => simp [padding, Expr.leaves, Expr.grade]
  | succ k ih => simp [padding, Expr.leaves, Expr.grade, ih.1, ih.2]

private theorem first_positive {h s : Tree} (g : (Tree.cons h s).Good)
    (ns : ¬(Tree.cons h s).Star) : 0<h.code := by
  by_contra! le
  apply ns
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact code_zero (le_antisymm le zero_le)
  · exact code_zero (le_antisymm ((g.2.2 _ hx).trans le) zero_le)

theorem realize_eligible {n : ℕ} {t : Tree} (ht : t ∈ eligible n) :
    ∃ e : Expr, e.leaves=n ∧ e.grade=t.code := by
  obtain ⟨g,le,star⟩ := ht
  by_cases eq : t.weight=n
  · rw [← eq]; apply realize_min
  have ns : ¬ t.Star := fun h => eq (star h)
  cases t with
  | leaf => exact (ns (by simp [Tree.Star, Tree.children])).elim
  | cons h s =>
    have pos := first_positive g ns
    let k := n-(Tree.cons h s).weight
    obtain ⟨r,lr,vr⟩ := realize_min h
    obtain ⟨lk,gk⟩ := padding_spec k
    have small : (k:Ordinal)<omega0^h.code := by
      have power := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr pos)
      rw [opow_one] at power
      exact (natCast_lt_omega0 k).trans_le power
    obtain ⟨out, lo, vo⟩ := append_children s (.power (padding k) r)
    change out.leaves+1=(padding k).leaves+r.leaves+s.weight at lo
    change out.grade=((padding k).grade+omega0^r.grade)+s.code at vo
    refine ⟨out, ?_, ?_⟩
    · rw [lk,lr] at lo
      dsimp [k,Tree.weight] at lo
      change h.weight+s.weight ≤ n at le
      omega
    · rw [vo,gk,vr,add_omega0_opow small]; rfl

noncomputable def payload (t : Tree) : Ordinal := omega0 ^ (omega0 ^ t.code)

theorem values_image (n : ℕ) : values n=payload '' eligible n := by
  ext v
  constructor
  · rintro ⟨e,le,rfl⟩
    refine ⟨e.encode, ⟨encode_good e, le ▸ encode_bound e, ?_⟩, ?_⟩
    · intro h
      exact (encode_star e h).trans le
    · rw [actual_value, grade_code]; rfl
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨e,le,eq⟩ := realize_eligible ht
    exact ⟨e,le,by rw [actual_value,eq]; rfl⟩

theorem distinct_count (n : ℕ) : (values n).ncard=(eligible n).ncard := by
  rw [values_image]
  apply Set.InjOn.ncard_image
  intro x hx y hy he
  exact good_code_inj hx.1 hy.1 ((opow_right_inj one_lt_omega0).mp
    ((opow_right_inj one_lt_omega0).mp he))

theorem tower_count (n : ℕ) (hn : 1 ≤ n) :
    (values n).ncard+(n-1)=∑ i ∈ Finset.range n, (shapeAt (i+1)).ncard := by
  simpa only [distinct_count, count_shapes] using count_eligible n hn

end OMA.S_oeis_a255170

theorem OMA.solution : type_of% @OMA.S_oeis_a255170.main :=
  OMA.S_oeis_a255170.tower_count
