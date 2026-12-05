import OMAReductions.R_Erdos64_erdos_64_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The binary adjacency kernel of a minimum cubic counterexample

Binary support selection and subdivision lifting build on the cubic team notes
by @mrnavrc (root notes #673169–#673188, #673481). The ring, square,
symmetric-difference, and bridge-completion lemmas are from @edjez, PR #132953,
commit 6467cfc889f157cb04fa2d2db18434fc12858d65; the bridge argument
there credits the merged two-terminal reduction. The subdivision indexing
follows the matching reduction in PR #6558.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R6
open Finset SimpleGraph
open scoped BigOperators Classical symmDiff

section Incidence
variable {A B : Type*} [Fintype A] [Fintype B] (R : A → B → Prop) [DecidableRel R]


omit [Fintype A] [Fintype B] in
private theorem binary_support (J : Finset A) (K : Finset B) (dims : K.card < J.card) :
    ∃ S : Finset A, S.Nonempty ∧ S ⊆ J ∧ ∀ b ∈ K, (S.filter (R · b)).card % 2 = 0 := by
  classical
  let F (x : J → ZMod 2) (b : K) : ZMod 2 :=
    ∑ a : J, if R a.val b.val then x a else 0
  have cards : Fintype.card (K → ZMod 2) < Fintype.card (J → ZMod 2) := by
    simpa [Fintype.card_fun, ZMod.card] using
      (Nat.pow_lt_pow_right (by decide : 1 < 2) dims)
  obtain ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F cards
  let T : Finset J := univ.filter fun a => x a ≠ y a
  let S := T.map (Function.Embedding.subtype _)
  have hx (a : J) : (if a ∈ T then (1 : ZMod 2) else 0) = x a - y a := by
    by_cases h : x a = y a
    · simp [T,h]
    · have h' : x a - y a ≠ 0 := sub_ne_zero.mpr h
      have u : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      simp [T,h,u _ h']
  obtain ⟨e, he⟩ := Function.ne_iff.mp ne
  refine ⟨S, Finset.Nonempty.map (show T.Nonempty from ⟨e, by simpa [T] using he⟩), ?_, ?_⟩
  · intro a ha
    obtain ⟨c, _, rfl⟩ := mem_map.mp ha
    exact c.property
  · intro b hb
    have hsum := congrFun eq (⟨b,hb⟩ : K)
    change (∑ a : J, if R a.val b then x a else 0) =
      ∑ a : J, if R a.val b then y a else 0 at hsum
    have zer : (∑ a : J, if R a.val b then (if a ∈ T then (1 : ZMod 2) else 0) else 0) = 0 := by
      simp_rw [hx]
      have hterm (a : J) : (if R a.val b then x a - y a else 0) =
          (if R a.val b then x a else 0) - (if R a.val b then y a else 0) := by
        by_cases h : R a.val b <;> simp [h]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    have cnt : (((S.filter (R · b)).card : ℕ) : ZMod 2) = 0 := by
      convert zer using 1
      simp only [S, Finset.filter_map, Finset.card_map]
      rw [← Finset.sum_filter]
      rw [Finset.sum_boole]
      congr 2
      ext a
      change a ∈ T.filter (fun u : J => R u.val b) ↔
        a ∈ (univ.filter (fun u : J => R u.val b)).filter (fun u => u ∈ T)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    simpa [ZMod.val_natCast] using congrArg ZMod.val cnt

/-- Counting incidences sharply bounds the number of selected columns. -/
theorem size_bound (triple : ∀ a, (univ.filter (R a)).card = 3)
    (capacity : ∀ b, (univ.filter (R · b)).card ≤ 3)
    (S : Finset A) (one : (univ.filter (fun b => (S.filter (R · b)).card % 2 = 1)).card ≤ 1) :
    3*S.card ≤ 2*Fintype.card B + 1 := by
  classical
  have total : 3*S.card = ∑ b, (S.filter (R · b)).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := S) (t := univ)
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, triple, Nat.mul_comm] using h
  have point (b : B) : (S.filter (R · b)).card ≤ 2+(if (S.filter (R · b)).card % 2 = 1 then 1 else 0) := by
    have cap : (S.filter (R · b)).card ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans (capacity b)
    split <;> omega
  rw [total]
  apply (Finset.sum_le_sum (fun b (_ : b ∈ univ) => point b)).trans
  simpa [Finset.sum_add_distrib, Nat.mul_comm] using Nat.add_le_add_left one (2*Fintype.card B)

/-- In a square incidence system any chosen row can be the exception. -/
theorem prescribe_row [Nonempty A] (dimensions : Fintype.card B ≤ Fintype.card A)
    (j : B) : ∃ S : Finset A, S.Nonempty ∧ ∀ b, b ≠ j → (S.filter (R · b)).card % 2 = 0 := by
  classical
  have dims : (univ.erase j).card < (univ : Finset A).card := by
    rw [card_erase_of_mem (mem_univ j), card_univ, card_univ]
    have := Fintype.card_pos (α := A)
    omega
  obtain ⟨S, hs, _, zero⟩ := binary_support R univ (univ.erase j) dims
  exact ⟨S, hs, fun b h => zero b (by simp [h])⟩

/-- With no square in the incidence graph, each used row at a given vertex gives
exactly one neighbor of that vertex, and different rows give different neighbors. -/
theorem paired_degree (P : B → Finset A) (K : SimpleGraph A) [DecidableRel K.Adj]
    (edges : ∀ x y, K.Adj x y ↔ x ≠ y ∧ ∃ b, x ∈ P b ∧ y ∈ P b) (pairs : ∀ b, (P b).card = 0 ∨ (P b).card = 2)
    (uniqueRow : ∀ x y : A, x ≠ y → ∀ b c, x ∈ P b → y ∈ P b → x ∈ P c → y ∈ P c → b = c)
    (x : A) : open Classical in K.degree x = (univ.filter (fun b => x ∈ P b)).card := by
  classical
  let rows := univ.filter (fun b => x ∈ P b)
  have other (b : B) (hb : b ∈ rows) : ∃! y, x ≠ y ∧ y ∈ P b := by
    have hx := (Finset.mem_filter.mp hb).2
    have pos := Finset.card_pos.mpr (show (P b).Nonempty from ⟨x,hx⟩)
    obtain ⟨u,v,ne,h⟩ := Finset.card_eq_two.mp ((pairs b).resolve_left (by omega))
    rw [h] at hx ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact ⟨v, ⟨ne, .inr rfl⟩, fun y hy => hy.2.resolve_left (Ne.symm hy.1)⟩
    · exact ⟨u, ⟨ne.symm, .inl rfl⟩, fun y hy => hy.2.resolve_right (Ne.symm hy.1)⟩
  let f (b : B) (hb : b ∈ rows) := (other b hb).choose
  have hf (b : B) (hb : b ∈ rows) := (other b hb).choose_spec
  symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij f
  · intro b hb
    exact (K.mem_neighborFinset _ _).mpr <| (edges _ _).mpr
      ⟨(hf b hb).1.1, b, (mem_filter.mp hb).2, (hf b hb).1.2⟩
  · intro b hb c hc eq
    apply uniqueRow x (f b hb) (hf b hb).1.1 b c (mem_filter.mp hb).2 (hf b hb).1.2
      (mem_filter.mp hc).2
    exact eq ▸ (hf c hc).1.2
  · intro y hy
    obtain ⟨hne,b,hxb,hyb⟩ := (edges _ _).mp ((K.mem_neighborFinset _ _).mp hy)
    have hb : b ∈ rows := mem_filter.mpr ⟨mem_univ _,hxb⟩
    exact ⟨b, hb, ((hf b hb).2 y ⟨hne,hyb⟩).symm⟩

open SimpleGraph

/- The cyclic indexing follows the Left to Solve HaarTwoQuotient reduction
(PR 6558) and its subsequent subdivision lemma. Here the branch vertices
and pair midpoints embed disjointly in an arbitrary ambient graph. -/
lemma adj_mod {n : ℕ} (hn : 2≤n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j.val = (i.val+1)%n ∨ i.val = (j.val+1)%n := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
  rw [cycleGraph_adj,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  simp only [Fin.ext_iff,Fin.val_add,Fin.val_one,add_comm 1]
  tauto

lemma cycle_from_period {V : Type*} (G : SimpleGraph V) (m : ℕ) (hm : 2 ≤ m)
    (p : ℕ → V) (stepEdge : ∀ k,G.Adj (p k) (p (k+1))) (last : p m=p 0)
    (distinct : ∀ i j, i < m → j < m → p i=p j → i=j) : cycleGraph m ⊑ G := by
  have along (i j : Fin m) (h : j.val=(i.val+1)%m) : G.Adj (p i.val) (p j.val) := by
    rw [h]
    by_cases hk : i.val+1 < m
    · rw [Nat.mod_eq_of_lt hk]; exact stepEdge _
    · have eq : i.val+1=m := by omega
      rw [eq,Nat.mod_self,←last,←congrArg p eq]; exact stepEdge _
  exact ⟨⟨⟨fun i => p i.val,fun {i j} h =>
    ((adj_mod hm i j).mp h).elim (along i j) (fun k => (along j i k).symm)⟩,
    fun i j h => Fin.ext (distinct i j i.isLt j.isLt h)⟩⟩

theorem subdivided_cycle {X E V : Type*} (B : SimpleGraph X) (G : SimpleGraph V)
    (vertex : X ↪ V) (middle : E ↪ V) (separate : ∀ x e, vertex x ≠ middle e) (l r : E → X)
    (covers : ∀ x y,B.Adj x y → ∃ z,(x=l z ∧ y=r z) ∨ (x=r z ∧ y=l z))
    (hl : ∀ z,G.Adj (vertex (l z)) (middle z))
    (hr : ∀ z,G.Adj (vertex (r z)) (middle z))
    {n : ℕ} (hn : 3≤n) (cycle : cycleGraph n ⊑ B) : cycleGraph (2*n) ⊑ G := by
  classical
  obtain ⟨f⟩ := cycle
  let idx (k : ℕ) : Fin n := ⟨k%n,Nat.mod_lt _ (by omega)⟩
  let next (i : Fin n) := idx (i.val+1)
  have succIdx (k : ℕ) : next (idx k)=idx (k+1) := by
    apply Fin.ext
    exact Nat.mod_add_mod k n 1
  have e (i : Fin n) := covers (f i) (f (next i))
    (f.toHom.map_adj ((adj_mod (by omega) i (next i)).mpr (.inl rfl)))
  choose z hz using e
  have step (i : Fin n) : G.Adj (vertex (f i)) (middle (z i)) ∧
      G.Adj (vertex (f (next i))) (middle (z i)) := by
    rcases hz i with ⟨e,e'⟩|⟨e,e'⟩ <;> rw [e,e'] <;>
      first | exact ⟨hl _,hr _⟩ | exact ⟨hr _,hl _⟩
  have inc (i : Fin n) : (next i).val=i.val+1 ∨ (next i).val=0 ∧ i.val+1=n := by
    by_cases hi : i.val+1<n
    · exact .inl (Nat.mod_eq_of_lt hi)
    · have h : i.val+1=n := by omega
      exact .inr ⟨by simp [next,idx,h],h⟩
  have notflip (i : Fin n) : next (next i) ≠ i := by
    intro eq
    have ev := congrArg Fin.val eq
    rcases inc i with h|h <;> rcases inc (next i) with t|t <;> omega
  have zi : Function.Injective z := by
    intro i j eq
    have x := hz i
    have y := hz j
    rw [eq] at x
    have alt : f i=f j ∨ (f (next i)=f j ∧ f (next j)=f i) := by grind
    rcases alt with same|⟨sj,si⟩
    · exact f.injective same
    · have e1 := f.injective sj
      have e2 := f.injective si
      exact (notflip i ((congrArg next e1).trans e2)).elim
  let p (k : ℕ) : V := if k%2=0 then vertex (f (idx (k/2))) else
    middle (z (idx (k/2)))
  apply cycle_from_period G (2*n) (by omega) p
  · intro k
    by_cases ke : k%2=0
    · have ne : (k+1)%2≠0 := by omega
      simpa [p,ke,ne,show (k+1)/2=k/2 by omega] using (step (idx (k/2))).1
    · have even : (k+1)%2=0 := by omega
      simpa [p,ke,even,show (k+1)/2=k/2+1 by omega,succIdx] using (step (idx (k/2))).2.symm
  · simp [p,idx]
  · intro i j hi hj eq
    have house (i j : ℕ) (hi : i<2*n) (hj : j<2*n) (eq : idx (i/2)=idx (j/2)) : i/2=j/2 := by
      simpa [idx,Nat.mod_eq_of_lt (show i/2<n by omega),Nat.mod_eq_of_lt (show j/2<n by omega)]
        using congrArg Fin.val eq
    by_cases ei : i%2=0 <;> by_cases ej : j%2=0 <;> simp only [p,ei,ej,if_true,if_false,Function.Embedding.apply_eq_iff_eq] at eq
    · have := house _ _ hi hj (f.injective eq)
      omega
    · exact (separate _ _ eq).elim
    · exact (separate _ _ eq.symm).elim
    · have := house _ _ hi hj (zi eq)
      omega


omit [Fintype A] in
/-- Given selected incidences at each row, pair them and record the one lost
incidence at its branch vertex. The set of defective branch vertices has size at most one. -/
theorem pair_rows [DecidableEq A] (T : B → Finset A) (capacity : ∀ b, (T b).card ≤ 3)
    (one : (univ.filter (fun b => (T b).card % 2 = 1)).card ≤ 1) :
    ∃ (P : B → Finset A) (D : Finset A), D.card ≤ 1 ∧ (∀ b, P b ⊆ T b) ∧
      (∀ b, (P b).card = 0 ∨ (P b).card = 2) ∧
      ∀ a, (univ.filter (fun b => a ∈ P b)).card + (if a ∈ D then 1 else 0) =
        (univ.filter (fun b => a ∈ T b)).card := by
  classical
  let O := univ.filter (fun b => (T b).card % 2 = 1)
  by_cases empty : O = ∅
  · refine ⟨T, ∅, by simp, fun _ => Finset.Subset.rfl, ?_, by simp⟩
    intro b
    have hn : b ∉ O := by simp [empty]
    have notodd : (T b).card % 2 ≠ 1 := fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := capacity b
    omega
  · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have oj : O = {j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun b hb => (Finset.card_le_one.mp one) _ hb _ hj⟩
    have odd := (mem_filter.mp hj).2
    have pos : (T j).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := pos
    let P (b : B) := if b = j then (T b).erase x else T b
    refine ⟨P, {x}, by simp, ?_, ?_, ?_⟩
    · intro b
      by_cases h : b = j <;> simp [P,h,Finset.erase_subset]
    · intro b
      by_cases h : b = j
      · subst b
        have := capacity j
        simp only [P,if_pos rfl, Finset.card_erase_of_mem hx]
        omega
      · have hn : b ∉ O := by simpa [oj] using h
        have notodd : (T b).card % 2 ≠ 1 := fun u => hn (mem_filter.mpr ⟨mem_univ _,u⟩)
        have := capacity b
        simp only [P,if_neg h]
        omega
    · intro a
      by_cases ha : a = x
      · subst a
        have q : univ.filter (fun b => x ∈ P b) = (univ.filter (fun b => x ∈ T b)).erase j := by
          ext b
          by_cases hb : b = j <;> simp [P,hb]
        have hjx : j ∈ univ.filter (fun b => x ∈ T b) := mem_filter.mpr ⟨mem_univ _,hx⟩
        rw [q,Finset.card_erase_of_mem hjx]
        have : (univ.filter (fun b => x ∈ T b)).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
        have := Finset.card_pos.mpr this
        simp only [mem_singleton_self, if_true]
        omega
      · have q (b : B) : a ∈ P b ↔ a ∈ T b := by
          by_cases hb : b = j <;> simp [P,hb,ha]
        simp [q,ha]

omit [Fintype A] [Fintype B] in
/-- Each cycle in the graph of pairs lifts to a simple cycle of doubled length. -/
theorem paired_cycle {V : Type*} (G : SimpleGraph V) (P : B → Finset A) (K : SimpleGraph A)
    (edges : ∀ x y, K.Adj x y ↔ x ≠ y ∧ ∃ b, x ∈ P b ∧ y ∈ P b)
    (vertex : A ↪ V) (middle : B ↪ V) (separate : ∀ x b, vertex x ≠ middle b)
    (pairs : ∀ b, (P b).card = 0 ∨ (P b).card = 2)
    (inc : ∀ a b, a ∈ P b → G.Adj (vertex a) (middle b))
    {n : ℕ} (hn : 3 ≤ n) (cycle : cycleGraph n ⊑ K) :
    cycleGraph (2*n) ⊑ G := by
  classical
  let E := { b : B // (P b).card = 2 }
  have ends (b : E) := Finset.card_eq_two.mp b.property
  choose l r ne eq using ends
  apply subdivided_cycle K G vertex
    ((Function.Embedding.subtype _).trans middle) (fun a b => separate a b.val) l r ?_ ?_ ?_ hn cycle
  · intro x y hxy
    obtain ⟨xy,b,hx,hy⟩ := (edges _ _).mp hxy
    have pos := Finset.card_pos.mpr (show (P b).Nonempty from ⟨x,hx⟩)
    let e : E := ⟨b,(pairs b).resolve_left (by omega)⟩
    refine ⟨e,?_⟩
    change x ∈ P e.val at hx
    change y ∈ P e.val at hy
    rw [eq e] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    grind
  · intro e
    apply inc (l e) e.val
    simp [eq e]
  · intro e
    apply inc (r e) e.val
    simp [eq e]

end Incidence

/-- A finite ring of distinct vertices gives a copy of the corresponding cycle. -/
theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

/-- Four cyclically adjacent vertices with distinct opposite pairs form a square. -/
theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut


open Classical in
theorem complete_defect {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (a : V) (da : G'.degree a=2)
    (other : ∀ v, v ≠ a → G'.degree v=3) :
    ∃ H : SimpleGraph (V ⊕ V), (∀ x, H.degree x=3) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ G' := by
  classical
  let H : SimpleGraph (V ⊕ V) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G'.Adj u v
        | Sum.inr u, Sum.inr v => G'.Adj u v
        | Sum.inl u, Sum.inr v => u = a ∧ v = a
        | Sum.inr u, Sum.inl v => u = a ∧ v = a
      symm := ⟨by
        intro x y h
        cases x <;> cases y <;> simp_all [G'.adj_comm]⟩
      loopless := ⟨by
        intro x
        cases x <;> exact G'.loopless.irrefl _⟩ }

  refine ⟨H, ?_, ?_⟩
  · intro x
    have side (u : V) : H.neighborFinset (Sum.inl u) =
        (G'.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (if u=a then {Sum.inr a} else ∅) := by
      ext y
      cases y with
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    have side' (u : V) : H.neighborFinset (Sum.inr u) =
        (G'.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ∪
          (if u=a then {Sum.inl a} else ∅) := by
      ext y
      cases y with
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    rw [←card_neighborFinset_eq_degree]
    cases x with
    | inl u =>
      rw [side]
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
    | inr u =>
      rw [side']
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
  intro m hm found
  obtain ⟨x,c,hc,hlen⟩ := (cycleGraph_isContained_iff hm).mp found
  apply (cycleGraph_isContained_iff hm).mpr
  have hside : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges → y.isLeft = z.isLeft := by
    intro y z w
    induction w with
    | nil => intro _; rfl
    | @cons y1 y2 y3 h12 q ih =>
      intro hno
      have hne : s(y1, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      have hstep : y1.isLeft = y2.isLeft := by
        cases y1 with
        | inl u1 =>
          cases y2 with
          | inl u2 => rfl
          | inr u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne rfl).elim
        | inr u1 =>
          cases y2 with
          | inl u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne Sym2.eq_swap).elim
          | inr u2 => rfl
      exact hstep.trans (ih hnoq)

  have hb : H.IsBridge s(Sum.inl a,Sum.inr a) := by
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro w
    by_contra nh
    have eq := hside w nh
    simp at eq
  have hno_bridge := hb.notMem_edges_of_isCycle hc
  have hliftL : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inl u → z = Sum.inl v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inl = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inl_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inl u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
      | inr u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne rfl).elim
  have hliftR : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inr u → z = Sum.inr v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inr = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inr_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inr u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne Sym2.eq_swap).elim
      | inr u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
  have hcyc_of_map : ∀ {u : V} (f : V → V ⊕ V) (d : G'.Walk u u),
      d.length = c.length → d.support.map f = c.support → d.IsCycle := by
    intro u f d dlen dsupp
    have h3 : 3 ≤ d.length := dlen ▸ hc.three_le_length
    have hnodup : d.support.tail.Nodup := by
      have htail : d.support.tail.map f = c.support.tail := by
        rw [List.map_tail, dsupp]
      exact List.Nodup.of_map f (htail ▸ hc.support_nodup)
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, h3⟩
    cases d with
    | nil => simp at h3
    | cons _ p =>
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr ((Walk.isPath_def (p := p)).mpr (by simpa [Walk.support_cons] using hnodup))
  cases x with
  | inl u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftL c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inl d dlen dsupp, dlen.trans hlen⟩
  | inr u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftR c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inr d dlen dsupp, dlen.trans hlen⟩


section Binary
variable {L R : Type*}
private theorem filter_symmDiff [DecidableEq L] (p : L → Prop) [DecidablePred p] (S T : Finset L) :
    (S ∆ T).filter p = (S.filter p) ∆ (T.filter p) := by
  ext l
  simp only [mem_filter, mem_symmDiff]
  tauto

private theorem card_symmDiff_add_twice_inter [DecidableEq L] (S T : Finset L) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h := Finset.card_union_add_card_inter S T
  have hd : (S ∆ T).card + (S ∩ T).card = (S ∪ T).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans Finset.subset_union_left)
  omega

/-- Symmetric difference on the left gives symmetric difference of the parity syndromes. -/
theorem syndrome_symmDiff [Fintype R] [DecidableEq L] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (S T : Finset L) :
    let syndrome (U : Finset L) : Finset R :=
      univ.filter (fun r => Odd ((U.filter (fun l => a l r)).card))
    syndrome (S ∆ T) = syndrome S ∆ syndrome T := by
  intro syndrome
  ext r
  have h := card_symmDiff_add_twice_inter (S.filter (fun l => a l r)) (T.filter (fun l => a l r))
  simp only [syndrome, mem_filter, mem_univ, true_and, mem_symmDiff, filter_symmDiff, Nat.odd_iff]
  omega

end Binary
section Structure

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem count_subtype {U : Type*} [Fintype U] (S : Finset U)
    (p : U → Prop) [DecidablePred p] :
    (univ.filter (fun x : S => p x.val)).card = (S.filter p).card := by
  classical
  apply Finset.card_bij (fun (x : S) _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨x.property,(mem_filter.mp hx).2⟩
  · intro x _ y _ e
    exact Subtype.ext e
  · intro y hy
    exact ⟨⟨y,(mem_filter.mp hy).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,rfl⟩

private theorem neighborhood (v : V) : (univ.filter (G.Adj v)).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [mem_neighborFinset]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem double_cycle {U : Type} (K : SimpleGraph U)
    (lift : ∀ m, 3 ≤ m → cycleGraph m ⊑ K → cycleGraph (2*m) ⊑ G)
    (found : (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K)) : (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) := by
  obtain ⟨k,hk,hc⟩ := found
  have hm := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
  exact ⟨k+1,by omega,by rw [pow_succ, Nat.mul_comm]; exact lift _ hm hc⟩

/-- A forest support with at most one odd neighborhood will be independent.
This lemma handles the independent case, using the support itself as branch set. -/
private theorem independent_descent (regular : ∀ v, G.degree v = 3)
    (smaller : ∀ (U : Type) [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj],
      Fintype.card U < Fintype.card V → Nonempty U → (∀ u, F.degree u = 3) → (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ F))
    (S : Finset V) (live : S.Nonempty) (one : (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)).card ≤ 1)
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) := by
  classical
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,square⟩
  let R (a : S) (b : (Sᶜ : Finset V)) := G.Adj a.val b.val
  let T (b : (Sᶜ : Finset V)) := univ.filter (fun a : S => R a b)
  have tsize (b : (Sᶜ : Finset V)) : (T b).card = (S.filter (G.Adj · b.val)).card :=
    count_subtype S (G.Adj · b.val)
  have capacity (b : (Sᶜ : Finset V)) : (T b).card ≤ 3 := by
    rw [tsize]
    calc
      _ ≤ (univ.filter (G.Adj · b.val)).card := card_le_card (filter_subset_filter _ (subset_univ S))
      _ = 3 := by simpa only [G.adj_comm] using (neighborhood G b.val).trans (regular b.val)
  have oddrows : (univ.filter (fun b => (T b).card % 2 = 1)).card ≤ 1 := by
    simp_rw [tsize, ← Nat.odd_iff]
    rw [count_subtype Sᶜ (fun v => Odd ((S.filter (G.Adj · v)).card))]
    exact (card_le_card (filter_subset_filter _ (subset_univ Sᶜ))).trans one
  have triple (a : S) : (univ.filter (R a)).card = 3 := by
    change (univ.filter (fun b : (Sᶜ : Finset V) => G.Adj a.val b.val)).card = 3
    rw [count_subtype]
    have h : Sᶜ.filter (G.Adj a.val) = univ.filter (G.Adj a.val) := by
      ext x
      simp only [mem_filter,mem_compl,mem_univ,true_and]
      exact ⟨And.right,fun e => ⟨fun hx => indep _ a.property _ hx e,e⟩⟩
    rw [h,neighborhood,regular]
  obtain ⟨P,D,hd,sub,pairs,counts⟩ := pair_rows T capacity oddrows
  let K : SimpleGraph S := {
    Adj x y := x ≠ y ∧ ∃ b, x ∈ P b ∧ y ∈ P b
    symm := ⟨by rintro x y ⟨h,b,hx,hy⟩; exact ⟨h.symm,b,hy,hx⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have edges (x y : S) : K.Adj x y ↔ x ≠ y ∧ ∃ b, x ∈ P b ∧ y ∈ P b := Iff.rfl
  have rel {a : S} {b : (Sᶜ : Finset V)} (ha : a ∈ P b) : G.Adj a.val b.val :=
    (mem_filter.mp (sub b ha)).2
  have degree (a : S) : K.degree a + (if a ∈ D then 1 else 0) = 3 := by
    rw [paired_degree P K edges pairs]
    · have c := counts a
      have t : (univ.filter (fun b => a ∈ T b)).card = 3 := by simpa [T] using triple a
      convert (c.trans t) using 1
      congr 2
      ext b
      simp
    · intro x y xy b c hx hy hx' hy'
      by_contra bc
      exact square (square_of_four (rel hx) (rel hy).symm (rel hy') (rel hx').symm
        (fun e => xy (Subtype.ext e)) (fun e => bc (Subtype.ext e)))
  have lift : ∀ m, 3 ≤ m → cycleGraph m ⊑ K → cycleGraph (2*m) ⊑ G := by
    intro m hm h
    exact paired_cycle G P K edges (Function.Embedding.subtype _) (Function.Embedding.subtype _)
      (fun a b e => (mem_compl.mp b.property) ((show a.val = b.val from e) ▸ a.property)) pairs (fun _ _ => rel) hm h
  have bound : 3*S.card ≤ 2*(Sᶜ : Finset V).card+1 := by
    have t := size_bound R triple capacity (univ : Finset S) oddrows
    simpa only [Finset.card_univ,Fintype.card_coe] using t
  have npos := card_pos.mpr live
  have sum := Finset.card_compl_add_card S
  have nlarge : 1 < S.card := by
    obtain ⟨x,hx⟩ := live
    have h := degree ⟨x,hx⟩
    have hlt := K.degree_lt_card_verts (⟨x,hx⟩ : S)
    rw [Fintype.card_coe] at hlt
    split at h <;> omega
  have short : 2*S.card < Fintype.card V := by omega
  have ne : Nonempty S := ⟨⟨live.choose, live.choose_spec⟩⟩
  by_cases d : D.Nonempty
  · obtain ⟨a,ha⟩ := d
    have eqD : D = {a} := by
      ext x
      exact ⟨fun h => mem_singleton.mpr (card_le_one_iff.mp hd h ha),
        fun h => (mem_singleton.mp h) ▸ ha⟩
    have da := degree a
    rw [if_pos ha] at da
    have others (x : S) (h : x ≠ a) : K.degree x = 3 := by simpa [eqD,h] using degree x
    obtain ⟨J,reg,drop⟩ := complete_defect K a (by omega) others
    obtain ⟨k,hk,hc⟩ := smaller (S ⊕ S) J (by simpa [Fintype.card_coe,two_mul] using short)
      (ne.elim fun a => ⟨Sum.inl a⟩) reg
    exact double_cycle G K lift ⟨k,hk,drop _ ((by decide : 3 ≤ 2^2).trans
      (Nat.pow_le_pow_right (by decide) hk)) hc⟩
  · apply double_cycle G K lift
    exact smaller S K (by rw [Fintype.card_coe]; omega) ne
      (fun a => by simpa [not_nonempty_iff_eq_empty.mp d] using degree a)

private theorem degree_inside (S : Finset V) (x : S) :
    (G.induce (S : Set V)).degree x = (S.filter (G.Adj · x.val)).card := by
  classical
  rw [← neighborhood]
  rw [← count_subtype S (G.Adj · x.val)]
  congr 1
  ext y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact G.adj_comm _ _

/-- An exceptional odd row always lies outside its own support. -/
theorem disjoint_boundary (S : Finset V) (one : (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)).card ≤ 1) :
    Disjoint S ((univ.filter (fun b => Odd (S.filter (G.Adj · b)).card))) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hb
  let K := G.induce (S : Set V)
  have odd : Odd (K.degree (⟨x,hx⟩ : S)) := by
    change Odd ((G.induce (S : Set V)).degree (⟨x,hx⟩ : S))
    rw [degree_inside]
    exact (mem_filter.mp hb).2
  obtain ⟨y,ne,hy⟩ := K.exists_ne_odd_degree_of_exists_odd_degree _ odd
  have yb : y.val ∈ (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)) := mem_filter.mpr ⟨mem_univ _, (degree_inside G S y) ▸ hy⟩
  exact ne (Subtype.ext (card_le_one_iff.mp one yb hb))

private theorem no_edges_of_even_forest {U : Type} [Fintype U] (K : SimpleGraph U)
    [DecidableRel K.Adj] (forest : K.IsAcyclic) (even : ∀ u, ¬ Odd (K.degree u)) :
    ∀ u v, ¬ K.Adj u v := by
  classical
  intro u v uv
  let C := K.connectedComponentMk u
  have hu : u ∈ C.supp := by simp [C,SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu uv
  let : Nontrivial C := ⟨⟨⟨u,hu⟩,⟨v,hv⟩,fun h => uv.ne (congrArg Subtype.val h)⟩⟩
  have tree : (K.induce C.supp).IsTree := ⟨C.connected_toSimpleGraph,forest.induce C.supp⟩
  obtain ⟨z,hz⟩ := tree.exists_vert_degree_one_of_nontrivial
  have same : (K.induce C.supp).degree z = K.degree z.val :=
    K.degree_induce_of_neighborSet_subset
      (fun _ h => C.mem_supp_of_adj_mem_supp z.property h)
  apply even z
  rw [← same,hz]
  decide

/-- Every nonempty support of syndrome weight at most one in a smallest
cubic counterexample contains a cycle in its induced graph. -/
theorem support_cycle (regular : ∀ v, G.degree v = 3)
    (smaller : ∀ (U : Type) [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj],
      Fintype.card U < Fintype.card V → Nonempty U → (∀ u, F.degree u = 3) → (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ F))
    (bad : ¬ (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)) (S : Finset V) (live : S.Nonempty) (one : (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)).card ≤ 1) :
    ¬ (G.induce (S : Set V)).IsAcyclic := by
  intro forest
  have dis := Finset.disjoint_left.mp (disjoint_boundary G S one)
  have even (a : S) : ¬ Odd ((G.induce (S : Set V)).degree a) := by
    rw [degree_inside]
    exact fun h => dis a.property (mem_filter.mpr ⟨mem_univ _,h⟩)
  have no := no_edges_of_even_forest _ forest even
  apply bad (independent_descent G regular smaller S live one ?_)
  intro x hx y hy
  exact no ⟨x,hx⟩ ⟨y,hy⟩

/-- Cubic regularity equates the parities of a support and its odd boundary. -/
theorem parity_card (regular : ∀ v, G.degree v = 3) (S : Finset V) :
    S.card % 2 = (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)).card % 2 := by
  classical
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := S) (t := univ)
  have total : 3*S.card = ∑ v, (S.filter (G.Adj · v)).card := by
    simpa [Finset.bipartiteAbove,Finset.bipartiteBelow,neighborhood,regular,Nat.mul_comm] using h
  have castEq : ((3*S.card : ℕ) : ZMod 2) = ∑ v, (((S.filter (G.Adj · v)).card : ℕ) : ZMod 2) := by
    rw [← Nat.cast_sum, total]
  have bit (v : V) : (((S.filter (G.Adj · v)).card : ℕ) : ZMod 2) =
      if Odd ((S.filter (G.Adj · v)).card) then 1 else 0 := by
    split <;> rename_i h
    · exact ZMod.natCast_eq_one_iff_odd.mpr h
    · exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp h)
  simp_rw [bit] at castEq
  rw [Finset.sum_boole] at castEq
  change ((3*S.card : ℕ) : ZMod 2) = ((univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)).card : ZMod 2) at castEq
  have q := congrArg ZMod.val castEq
  simp only [ZMod.val_natCast] at q
  omega

private theorem inverse_support [Nonempty V]
    (trivial : ∀ S : Finset V, (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)) = ∅ → S = ∅) (j : V) :
    ∃! S : Finset V, (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)) = {j} := by
  classical
  obtain ⟨S,hs,hg⟩ := prescribe_row G.Adj (le_refl _) j
  have subset : (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)) ⊆ {j} := by
    intro b hb
    by_contra h
    have nz := (Nat.odd_iff.mp (mem_filter.mp hb).2)
    have z := hg b (by simpa using h)
    omega
  have eq : (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)) = {j} := by
    rcases (Finset.subset_singleton_iff).mp subset with empty | all
    · exact (hs.ne_empty (trivial S empty)).elim
    · exact all
  refine ⟨S,eq,?_⟩
  intro T ht
  have z : (univ.filter (fun b => Odd ((T ∆ S).filter (G.Adj · b)).card)) = ∅ := by
    rw [show (univ.filter (fun b => Odd ((T ∆ S).filter (G.Adj · b)).card)) = (univ.filter (fun b => Odd (T.filter (G.Adj · b)).card)) ∆ (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)) from syndrome_symmDiff G.Adj T S, ht,eq]
    simp
  exact Finset.symmDiff_eq_empty.mp (trivial _ z)

end Structure
section Certificates

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Counting the edges between two selections modulo two gives a symmetric pairing. -/
theorem boundary_pair (S T : Finset V) :
    (S ∩ (univ.filter (fun b => Odd (T.filter (G.Adj · b)).card))).card % 2 = (T ∩ (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card))).card % 2 := by
  classical
  have count (A B : Finset V) :
      (∑ v ∈ A, (B.filter (G.Adj · v)).card) % 2 = (A ∩ (univ.filter (fun b => Odd (B.filter (G.Adj · b)).card))).card % 2 := by
    have eq : (((∑ v ∈ A, (B.filter (G.Adj · v)).card) : ℕ) : ZMod 2) = ((A ∩ (univ.filter (fun b => Odd (B.filter (G.Adj · b)).card))).card : ZMod 2) := by
      rw [Nat.cast_sum]
      have h (v : V) : (((B.filter (G.Adj · v)).card : ℕ) : ZMod 2) =
          if Odd ((B.filter (G.Adj · v)).card) then 1 else 0 := by
        split <;> rename_i bit
        · exact ZMod.natCast_eq_one_iff_odd.mpr bit
        · exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp bit)
      simp_rw [h]
      rw [Finset.sum_boole]
      congr 2
      ext x
      simp
    simpa only [ZMod.val_natCast] using congrArg ZMod.val eq
  rw [← count, ← count]
  congr 1
  have dbl := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := S) (t := T)
  simpa only [Finset.bipartiteAbove,Finset.bipartiteBelow,G.adj_comm] using dbl

/-- A bipartition produces a monochromatic support by restricting any nonempty
support with at most one odd row to the color of one of its members. -/
private theorem mono_support [Nonempty V] (bip : G.Colorable 2) :
    ∃ S : Finset V, S.Nonempty ∧ (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)).card ≤ 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  obtain ⟨C⟩ := bip
  let j : V := Classical.arbitrary V
  obtain ⟨S,hs,other⟩ := prescribe_row G.Adj (le_refl _) j
  obtain ⟨a,ha⟩ := hs
  let T := S.filter (fun v => C v = C a)
  have sub : (univ.filter (fun b => Odd (T.filter (G.Adj · b)).card)) ⊆ {j} := by
    intro b hb
    by_contra hj
    have odd := (mem_filter.mp hb).2
    have z := other b (by simpa using hj)
    by_cases col : C b = C a
    · have empty : T.filter (G.Adj · b) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨xt,xb⟩ := mem_filter.mp hx
        exact C.valid xb ((mem_filter.mp xt).2.trans col.symm)
      simp [empty] at odd
    · have eq : T.filter (G.Adj · b) = S.filter (G.Adj · b) := by
        ext x
        simp only [T,mem_filter]
        refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
        have ne := C.valid h.2
        apply Fin.ext
        have h1 := (C x).isLt
        have h2 := (C b).isLt
        have h3 := (C a).isLt
        have nx : (C x).val ≠ (C b).val := fun e => ne (Fin.ext e)
        have na : (C b).val ≠ (C a).val := fun e => col (Fin.ext e)
        omega
      rw [eq] at odd
      have := Nat.odd_iff.mp odd
      omega
  refine ⟨T,⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩,(card_le_card sub).trans_eq (card_singleton _),?_⟩
  intro x hx y hy xy
  exact C.valid xy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

end Certificates

/-- The singular case. The binary kernel has nonempty even supports.
Every nonempty selection with at most one odd neighborhood contains an internal cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let oddNeighbors (S : Finset V) := univ.filter (fun v => Odd (S.filter (G.Adj · v)).card)
    Nonempty V → (∀ v, G.degree v = 3) → ¬ G.Colorable 2 →
    (∃ S : Finset V, S.Nonempty ∧ Even S.card ∧ oddNeighbors S = ∅) →
    (∀ S : Finset V, S.Nonempty → (oddNeighbors S).card ≤ 1 →
      ¬ (G.induce (S : Set V)).IsAcyclic) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The invertible case. Each vertex has one odd support with that singleton
boundary. It misses the vertex, contains a cycle, and the membership relation
between vertices and their supports is symmetric. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let oddNeighbors (S : Finset V) := univ.filter (fun v => Odd (S.filter (G.Adj · v)).card)
    Nonempty V → (∀ v, G.degree v = 3) → ¬ G.Colorable 2 →
    ∀ X : V → Finset V,
      (∀ j, oddNeighbors (X j) = {j} ∧ Odd (X j).card ∧ j ∉ X j ∧
        ¬ (G.induce (X j : Set V)).IsAcyclic) →
      (∀ j (S : Finset V), oddNeighbors S = {j} → S = X j) →
      (∀ i j, i ∈ X j ↔ j ∈ X i) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

section Assembly

private theorem cubic_induction (singular : H1) (invertible : H2) (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → Nonempty V → (∀ v, G.degree v = 3) → (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ size ne regular
    let := ne
    by_contra bad
    have smaller (U : Type) [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj]
        (lt : Fintype.card U < Fintype.card V) : Nonempty U → (∀ u, F.degree u = 3) → (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ F) :=
      ih (Fintype.card U) (lt.trans_eq size) U F rfl
    have rig := support_cycle G regular smaller bad
    have nonbip : ¬ G.Colorable 2 := by
      intro h
      obtain ⟨S,hs,one,ind⟩ := mono_support G h
      exact bad (independent_descent G regular smaller S hs one ind)
    by_cases kernel : ∃ S : Finset V, S.Nonempty ∧ (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)) = ∅
    · obtain ⟨S,hs,zero⟩ := kernel
      have bit := parity_card G regular S
      rw [zero,card_empty] at bit
      exact bad (singular V G ne regular nonbip ⟨S,hs,Nat.even_iff.mpr bit,zero⟩ rig)
    · have trivial (S : Finset V) (h : (univ.filter (fun b => Odd (S.filter (G.Adj · b)).card)) = ∅) : S = ∅ := by
        by_contra hne
        exact kernel ⟨S,Finset.nonempty_iff_ne_empty.mpr hne,h⟩
      have solutions (j : V) := inverse_support G trivial j
      choose X spec using solutions
      have eq (j : V) : (univ.filter (fun b => Odd ((X j).filter (G.Adj · b)).card)) = {j} := (spec j).1
      apply bad (invertible V G ne regular nonbip X ?_ (fun j => (spec j).2) ?_)
      · intro j
        have bit := parity_card G regular (X j)
        rw [eq,card_singleton] at bit
        have odd := Nat.odd_iff.mpr bit
        have live := card_pos.mp (show 0 < (X j).card by omega)
        have one : (univ.filter (fun b => Odd ((X j).filter (G.Adj · b)).card)).card ≤ 1 := by simp [eq]
        refine ⟨eq j,odd,fun hj => disjoint_left.mp (disjoint_boundary G (X j) one) hj ?_,rig _ live one⟩
        simp [eq]
      · intro i j
        have pair := boundary_pair G (X i) (X j)
        rw [eq,eq] at pair
        by_cases h : i ∈ X j <;> by_cases g : j ∈ X i <;>
          simp [Finset.inter_singleton,h,g] at pair ⊢

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1.H1 := by
  intro singular invertible V G _ _ ne regular
  obtain ⟨k,hk,hc⟩ := cubic_induction singular invertible (Fintype.card V) V G rfl ne regular
  have hm := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨v,c,cyc,len⟩ := (cycleGraph_isContained_iff hm).mp hc
  exact ⟨k,v,c,hk,cyc,len⟩

end Assembly
end OMA.R_Erdos64_erdos_64_R1_H1_R6
