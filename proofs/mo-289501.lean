import OMAStatements.S_mo_289501
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

namespace OMA.Mo289501

open OMA.S_mo_289501
open scoped BigOperators

private abbrev Vertex := Fin 15

-- The nonzero even subsets of a five-element set, encoded as bit masks.
private def vertices : List Vertex := List.finRange 15

private theorem all_vertices {p : Vertex → Bool} :
    vertices.all p = true ↔ ∀ x, p x = true :=
  List.all_eq_true.trans ⟨fun h x => h x (List.mem_finRange x), fun h x _ => h x⟩

private def mask (x : Vertex) : Nat :=
  (#[3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30] : Array Nat)[x.val]!

private def edge (x y : Vertex) : Bool :=
  x != y && !([15, 23, 27, 29, 30].contains (mask x ^^^ mask y))

private theorem edge_symm (x y : Vertex) : edge x y = edge y x := by
  unfold edge
  rw [Nat.xor_comm, bne_comm]

private def graph : SimpleGraph Vertex where
  Adj x y := edge x y = true
  symm := ⟨fun x y h => (edge_symm x y).symm.trans h⟩
  loopless := ⟨fun x => by simp [edge]⟩

private instance : DecidableRel graph.Adj :=
  fun x y => inferInstanceAs (Decidable (edge x y = true))

private structure Symmetry where
  perm : Equiv.Perm Vertex
  preserves : ∀ a b, edge (perm a) (perm b) = edge a b

private def Symmetry.id : Symmetry := ⟨Equiv.refl _, fun _ _ => rfl⟩

private def Symmetry.trans (p q : Symmetry) : Symmetry where
  perm := p.perm.trans q.perm
  preserves a b := (q.preserves _ _).trans (p.preserves a b)

private def Symmetry.symm (p : Symmetry) : Symmetry where
  perm := p.perm.symm
  preserves a b := by rw [← p.preserves (p.perm.symm a) (p.perm.symm b)]; simp

private def Symmetry.hom (p : Symmetry) : graph →g graph :=
  ⟨p.perm, fun h => (p.preserves _ _).trans h⟩

private def involution (f : Vertex → Vertex) (hf : Function.Involutive f)
    (he : ∀ a b, edge (f a) (f b) = edge a b) : Symmetry :=
  ⟨⟨f, f, hf, hf⟩, he⟩

-- The four transpositions of adjacent coordinates.
private def swap0 (x : Vertex) : Vertex :=
  (#[0, 2, 1, 4, 3, 5, 6, 8, 7, 9, 10, 11, 12, 14, 13] : Array Vertex)[x.val]!

private def swap1 (x : Vertex) : Vertex :=
  (#[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 14] : Array Vertex)[x.val]!

private def swap2 (x : Vertex) : Vertex :=
  (#[0, 3, 4, 1, 2, 5, 6, 7, 8, 11, 12, 9, 10, 13, 14] : Array Vertex)[x.val]!

private def swap3 (x : Vertex) : Vertex :=
  (#[0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14] : Array Vertex)[x.val]!

private def t0 : Symmetry :=
  involution swap0 (show ∀ x, swap0 (swap0 x) = x by decide) (by decide)

private def t1 : Symmetry :=
  involution swap1 (show ∀ x, swap1 (swap1 x) = x by decide) (by decide)

private def t2 : Symmetry :=
  involution swap2 (show ∀ x, swap2 (swap2 x) = x by decide) (by decide)

private def t3 : Symmetry :=
  involution swap3 (show ∀ x, swap3 (swap3 x) = x by decide) (by decide)

private def symmetries : List Symmetry :=
  [Symmetry.id, t0].flatMap fun p =>
    [Symmetry.id, t1, t1.trans t0].flatMap fun q =>
      [Symmetry.id, t2, t2.trans t1, (t2.trans t1).trans t0].flatMap fun r =>
        [Symmetry.id, t3, t3.trans t2, (t3.trans t2).trans t1,
          ((t3.trans t2).trans t1).trans t0].map fun s =>
            ((p.trans q).trans r).trans s

private theorem minor_restrict {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (h : HasCompleteMinor G k) (hle : l ≤ k) : HasCompleteMinor G l := by
  obtain ⟨B, hc, hd, he⟩ := h
  refine ⟨B ∘ Fin.castLE hle, fun i => hc _, fun i j hij => hd _ _ ?_,
    fun i j hij => he _ _ ?_⟩ <;> exact fun h => hij (Fin.ext (congrArg (fun x : Fin k => x.val) h))

-- Image of a branch model under an injective homomorphism, as in
-- proofs/opg-number-of-cliques-in-minor-closed-classes.lean.
private theorem minor_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {k : ℕ}
    (h : HasCompleteMinor G k) : HasCompleteMinor H k := by
  obtain ⟨B, hc, hd, he⟩ := h
  refine ⟨fun i => f '' B i, ?_, ?_, ?_⟩
  · intro i
    let g : G.induce (B i) →g H.induce (f '' B i) :=
      ⟨fun x => ⟨f x, ⟨x, x.property, rfl⟩⟩, fun h => f.map_adj h⟩
    apply (hc i).map g
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    exact Set.disjoint_left.mp (hd i j hij) hx (hf heq ▸ hy)
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := he i j hij
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, f.map_adj hab⟩

private theorem minor_order_bound {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasCompleteMinor G k) : k ≤ Fintype.card V := by
  classical
  obtain ⟨B, hc, hd, _⟩ := h
  have hn (i : Fin k) : Nonempty (B i) := (hc i).nonempty
  let f (i : Fin k) : V := (Classical.choice (hn i)).val
  have hf (i : Fin k) : f i ∈ B i := (Classical.choice (hn i)).property
  have hi : Function.Injective f := by
    intro i j heq
    by_contra hij
    exact Set.disjoint_left.mp (hd i j hij) (hf i) (heq ▸ hf j)
  simpa using Fintype.card_le_of_injective f hi

private theorem minor_le_hadwiger {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasCompleteMinor G k) : k ≤ hadwigerNumber G := by
  apply le_csSup _ (show k ∈ {j | HasCompleteMinor G j} from h)
  exact ⟨Fintype.card V, fun _ hj => minor_order_bound hj⟩

private theorem hadwiger_lt_nine {V : Type*} {G : SimpleGraph V}
    (h : ¬ HasCompleteMinor G 9) : hadwigerNumber G < 9 := by
  suffices hs : hadwigerNumber G ≤ 8 by omega
  apply csSup_le
  · refine ⟨0, ?_⟩
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · intro k hk
    by_contra! hlt
    exact h (minor_restrict hk (by omega))

private theorem minor_of_labels {V : Type*} {G : SimpleGraph V} {k : ℕ} (f : V → Fin k)
    (hn : ∀ i, ∃ a, f a = i)
    (hi : ∀ a b, f a = f b → a ≠ b → G.Adj a b)
    (he : ∀ i j, i ≠ j → ∃ a b, f a = i ∧ f b = j ∧ G.Adj a b) :
    HasCompleteMinor G k := by
  classical
  refine ⟨fun i => {a | f a = i}, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := hn i
    have : Nonempty {a | f a = i} := ⟨⟨a, ha⟩⟩
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · exact hab ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (hi a.val b.val (a.property.trans b.property.symm)
        (fun h => hab (Subtype.ext h)) :
          (G.induce {a | f a = i}).Adj a b)
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  · intro i j hij
    obtain ⟨a, b, ha, hb, hab⟩ := he i j hij
    exact ⟨a, ha, b, hb, hab⟩

private theorem graph_not_colorable : ¬ graph.Colorable 7 := by
  classical
  have htest :
      (vertices.all fun a => vertices.all fun b => vertices.all fun c =>
        a == b || a == c || b == c || edge a b || edge a c || edge b c) = true := by
    decide +kernel
  have htriangle (a b c : Vertex) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      graph.Adj a b ∨ graph.Adj a c ∨ graph.Adj b c := by
    have h := all_vertices.mp (all_vertices.mp (all_vertices.mp htest a) b) c
    simpa [hab, hac, hbc, graph, or_assoc] using h
  rintro ⟨f⟩
  have hb (i : Fin 7) : (Finset.univ.filter fun a : Vertex => f a = i).card ≤ 2 := by
    by_contra! h
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from h)
    rw [Finset.card_eq_three] at hc
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hc
    have ha := (Finset.mem_filter.mp (hs (by simp : a ∈ ({a,b,c} : Finset Vertex)))).2
    have hb := (Finset.mem_filter.mp (hs (by simp : b ∈ ({a,b,c} : Finset Vertex)))).2
    have hc := (Finset.mem_filter.mp (hs (by simp : c ∈ ({a,b,c} : Finset Vertex)))).2
    rcases htriangle a b c hab hac hbc with h | h | h
    · exact (f.map_adj h) (ha.trans hb.symm)
    · exact (f.map_adj h) (ha.trans hc.symm)
    · exact (f.map_adj h) (hb.trans hc.symm)
  have he := Finset.card_eq_sum_card_fiberwise
    (f := fun a : Vertex => f a) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have hle := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin 7 => 2) (fun i _ => hb i)
  norm_num at he hle
  omega

private def deletionColor (v x : Vertex) : Fin 7 :=
  (if v = 0 then
    (#[0, 0, 1, 1, 0, 2, 3, 4, 5, 6, 2, 3, 6, 5, 4] : Array (Fin 7))
  else
    #[0, 1, 2, 2, 1, 0, 0, 3, 4, 5, 6, 6, 5, 4, 3])[x.val]!

private theorem deletionColor_valid (v : Vertex) (hv : v = 0 ∨ v = 6)
    (a b : Vertex) (ha : a ≠ v) (hb : b ≠ v) (hab : graph.Adj a b) :
    deletionColor v a ≠ deletionColor v b := by
  let check (v : Vertex) := vertices.all fun a => vertices.all fun b =>
    a == v || b == v || !edge a b || deletionColor v a != deletionColor v b
  have htest : check v = true := by
    rcases hv with rfl | rfl
    · decide +kernel
    · decide +kernel
  have h := all_vertices.mp (all_vertices.mp htest a) b
  have he : edge a b = true := hab
  simpa [ha, hb, he] using h

private def deletionOrbit (v : Vertex) : Bool :=
  symmetries.any fun p => p.perm v == 0 || p.perm v == 6

private theorem deletionOrbit_complete : ∀ v : Vertex, deletionOrbit v = true := by decide

private theorem deletion_colorable (v : Vertex) :
    (graph.induce {x | x ≠ v}).Colorable 7 := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp (deletionOrbit_complete v)
  have hrep : p.perm v = 0 ∨ p.perm v = 6 := by simpa using hp
  refine ⟨SimpleGraph.Coloring.mk (fun x => deletionColor (p.perm v) (p.perm x.val)) ?_⟩
  intro a b hab
  exact deletionColor_valid _ hrep _ _ (fun h => a.property (p.perm.injective h))
    (fun h => b.property (p.perm.injective h)) (p.hom.map_adj hab)

private def identifiedEdge (u v a b : Vertex) : Bool :=
  a != b && (edge a b || (a == u && edge v b) || (b == u && edge v a))

private theorem identified_adj (u v : Vertex) (a b : {x : Vertex // x ≠ v}) :
    (identify graph u v).Adj a b ↔ identifiedEdge u v a.val b.val = true := by
  simp only [identify, SimpleGraph.fromRel_adj, graph, identifiedEdge, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ← Subtype.coe_ne_coe, edge_symm b.val a.val]
  tauto

private theorem identified_perm (p : Symmetry) (u v a b : Vertex) :
    identifiedEdge (p.perm u) (p.perm v) (p.perm a) (p.perm b) =
      identifiedEdge u v a b := by
  apply Bool.eq_iff_iff.mpr
  simp [identifiedEdge, p.preserves]

private theorem identified_minor_pullback (p : Symmetry) (u v : Vertex)
    (h : HasCompleteMinor (identify graph (p.perm u) (p.perm v)) 9) :
    HasCompleteMinor (identify graph u v) 9 := by
  let f (a : {x : Vertex // x ≠ p.perm v}) : {x : Vertex // x ≠ v} :=
    ⟨p.perm.symm a.val, fun ha => a.property (by simpa using congrArg p.perm ha)⟩
  let F : identify graph (p.perm u) (p.perm v) →g identify graph u v :=
    ⟨f, fun {a b} hab => (identified_adj u v (f a) (f b)).mpr (by
      rw [← identified_perm p]
      simpa [f] using (identified_adj _ _ a b).mp hab)⟩
  exact minor_map F (fun a b hab => Subtype.ext (p.perm.symm.injective
    (congrArg Subtype.val hab))) h

private def minorLabel (u v a : Vertex) : Fin 9 :=
  (if u = 6 then
    (#[4, 5, 0, 6, 6, 7, 1, 0, 2, 5, 8, 7, 4, 8, 3] : Array (Fin 9))
  else if v = 5 then
    #[0, 1, 4, 5, 6, 0, 6, 7, 7, 8, 2, 8, 5, 3, 4]
  else
    #[0, 4, 1, 5, 2, 4, 5, 6, 6, 7, 8, 7, 8, 0, 3])[a.val]!

private def pairReps : List (Vertex × Vertex) := [(0, 5), (0, 13), (6, 7)]

private def pairOrbit (u v : Vertex) : Bool :=
  symmetries.any fun p => pairReps.contains (p.perm u, p.perm v)

set_option maxHeartbeats 0 in
private theorem pairOrbit_complete (u v : Vertex) (hne : u ≠ v) (hn : ¬ graph.Adj u v) :
    pairOrbit u v = true := by
  have htest : (vertices.all fun a => vertices.all fun b =>
      a == b || edge a b || pairOrbit a b) = true := by decide +kernel
  have he : edge u v = false := Bool.eq_false_iff.mpr hn
  simpa [hne, he] using all_vertices.mp (all_vertices.mp htest u) v

private def labelBlock (u v : Vertex) (i : Fin 9) : List Vertex :=
  vertices.filter fun a => a != v && minorLabel u v a == i

private theorem mem_labelBlock {u v a : Vertex} {i : Fin 9} :
    a ∈ labelBlock u v i ↔ a ≠ v ∧ minorLabel u v a = i := by
  simp [labelBlock, vertices, List.mem_finRange]

set_option maxHeartbeats 0 in
private theorem minorLabels_valid (uv : Vertex × Vertex) (huv : uv ∈ pairReps)
    (i : Fin 9) :
    (labelBlock uv.1 uv.2 i).isEmpty = false ∧
      (∀ a b : Vertex, a ∈ labelBlock uv.1 uv.2 i → b ∈ labelBlock uv.1 uv.2 i →
        a ≠ b → identifiedEdge uv.1 uv.2 a b = true) ∧
      ∀ j : Fin 9, i ≠ j →
        (labelBlock uv.1 uv.2 i).any (fun a =>
          (labelBlock uv.1 uv.2 j).any (identifiedEdge uv.1 uv.2 a)) = true := by
  have htest : (pairReps.all fun (u, v) => (List.finRange 9).all fun i =>
      let I := labelBlock u v i
      !I.isEmpty &&
        (I.all fun a => I.all fun b => a == b || identifiedEdge u v a b) &&
        ((List.finRange 9).all fun j => i == j ||
          I.any fun a => (labelBlock u v j).any (identifiedEdge u v a))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp htest uv huv) i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at h
  refine ⟨by simpa using h.1.1, ?_, ?_⟩
  · intro a b ha hb hne
    simpa [hne] using List.all_eq_true.mp (List.all_eq_true.mp h.1.2 a ha) b hb
  · intro j hij
    simpa [hij] using List.all_eq_true.mp h.2 j (List.mem_finRange j)

private theorem identified_has_minor (u v : Vertex) (hne : u ≠ v) (hn : ¬ graph.Adj u v) :
    HasCompleteMinor (identify graph u v) 9 := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp (pairOrbit_complete u v hne hn)
  apply identified_minor_pullback p
  let a := p.perm u
  let b := p.perm v
  have hh := minorLabels_valid (a, b) (List.contains_iff_mem.mp hp)
  apply minor_of_labels (fun x : {x : Vertex // x ≠ b} => minorLabel a b x.val)
  · intro i
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp (hh i).1)
    exact ⟨⟨x, (mem_labelBlock.mp hx).1⟩, (mem_labelBlock.mp hx).2⟩
  · intro x y heq hxy
    apply (identified_adj a b x y).mpr
    exact (hh (minorLabel a b y.val)).2.1 x.val y.val
      (mem_labelBlock.mpr ⟨x.property, heq⟩) (mem_labelBlock.mpr ⟨y.property, rfl⟩)
      (fun h => hxy (Subtype.ext h))
  · intro i j hij
    obtain ⟨x, hx, hw⟩ := List.any_eq_true.mp ((hh i).2.2 j hij)
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hw
    obtain ⟨hx', hxi⟩ := mem_labelBlock.mp hx
    obtain ⟨hy', hyj⟩ := mem_labelBlock.mp hy
    exact ⟨⟨x, hx'⟩, ⟨y, hy'⟩, hxi, hyj, (identified_adj a b _ _).mpr hxy⟩

-- A nine-branch model on fifteen vertices must have at least three singletons.
private def cliqueReps : List (List Vertex) :=
  [[0, 1, 2], [0, 1, 3], [0, 1, 6], [0, 6, 10], [6, 10, 12],
   [0, 1, 2, 6], [0, 1, 3, 6], [0, 1, 3, 7], [0, 1, 6, 10],
   [0, 6, 10, 12], [6, 10, 12, 13],
   [0, 1, 2, 6, 10], [6, 10, 12, 13, 14]]

private def cliques : List Vertex → List (List Vertex)
  | [] => [[]]
  | a :: xs =>
    let cs := cliques xs
    cs ++ (cs.filter fun C => C.all (edge a)).map (a :: ·)

private theorem clique_list_complete (S : Finset Vertex) (xs : List Vertex)
    (hs : ∀ a ∈ S, a ∈ xs)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → edge a b = true) :
    ∃ C ∈ cliques xs, C.toFinset = S := by
  induction xs generalizing S with
  | nil =>
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hs x hx)
    subst S
    exact ⟨[], by simp [cliques], rfl⟩
  | cons a xs ih =>
    by_cases ha : a ∈ S
    · obtain ⟨C, hC, hS⟩ := ih (S.erase a)
        (fun x hx => (List.mem_cons.mp (hs x (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx))
        (fun x hx y hy => hc x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      have hAll : C.all (edge a) = true := by
        apply List.all_eq_true.mpr
        intro x hx
        have hx' : x ∈ S.erase a := hS ▸ List.mem_toFinset.mpr hx
        exact hc a ha x (Finset.mem_of_mem_erase hx') (Finset.ne_of_mem_erase hx').symm
      refine ⟨a :: C, ?_, ?_⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨C, List.mem_filter.mpr ⟨hC, hAll⟩, rfl⟩))
      · rw [List.toFinset_cons, hS, Finset.insert_erase ha]
    · obtain ⟨C, hC, hS⟩ := ih S (fun x hx => (List.mem_cons.mp (hs x hx)).resolve_left
        (fun h => ha (h ▸ hx))) hc
      exact ⟨C, List.mem_append.mpr (Or.inl hC), hS⟩

private def setCode (xs : List Vertex) : Nat :=
  xs.foldr (fun a n => 2 ^ a.val ||| n) 0

private theorem testBit_setCode (xs : List Vertex) (a : Vertex) :
    (setCode xs).testBit a.val = decide (a ∈ xs) := by
  induction xs with
  | nil => simp [setCode]
  | cons b xs ih =>
    change (2 ^ b.val ||| setCode xs).testBit a.val = _
    rw [Nat.testBit_or, Nat.testBit_two_pow, ih]
    by_cases h : a = b
    · subst b
      simp
    · have h' : b.val ≠ a.val := fun h' => h (Fin.ext h'.symm)
      simp [h, h']

private theorem toFinset_of_setCode_eq {xs ys : List Vertex}
    (h : setCode xs = setCode ys) : xs.toFinset = ys.toFinset := by
  ext a
  simpa only [List.mem_toFinset, testBit_setCode, decide_eq_decide] using
    congrArg (fun n : Nat => n.testBit a.val) h

private def cliqueCodes : List Nat :=
  ((cliques vertices).filter fun C => 3 ≤ C.length).map setCode

private def orbitCodes : List Nat :=
  symmetries.flatMap fun p => cliqueReps.map fun R => setCode (R.map p.perm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem clique_cover_check :
    (cliqueCodes.all orbitCodes.contains) = true := by
  decide +kernel

private theorem clique_orbit (S : Finset Vertex) (hs : 3 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → edge a b = true) :
    ∃ p : Symmetry, ∃ R ∈ cliqueReps, S = (R.map p.perm).toFinset := by
  obtain ⟨C, hC, hCS⟩ := clique_list_complete S vertices (fun a _ => List.mem_finRange a) hc
  have hlen : 3 ≤ C.length := hs.trans (hCS ▸ List.toFinset_card_le C)
  have hc' : setCode C ∈ cliqueCodes :=
    List.mem_map.mpr ⟨C, List.mem_filter.mpr ⟨hC, decide_eq_true hlen⟩, rfl⟩
  have hmem : setCode C ∈ orbitCodes :=
    List.contains_iff_mem.mp (List.all_eq_true.mp clique_cover_check _ hc')
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hmem
  obtain ⟨R, hR, hcode⟩ := List.mem_map.mp hp
  exact ⟨p, R, hR, hCS.symm.trans (toFinset_of_setCode_eq hcode.symm)⟩

-- An allowed pair is an edge touching every singleton branch.
private def allowedPair (R : List Vertex) (a b : Vertex) : Bool :=
  edge a b && R.all fun x => edge a x || edge b x

private theorem allowedPair_symm (R : List Vertex) (a b : Vertex) :
    allowedPair R a b = allowedPair R b a := by
  simp only [allowedPair, edge_symm b a, Bool.or_comm (edge a _) (edge b _)]

private def remaining (R : List Vertex) : List Vertex :=
  vertices.filter fun a => !R.contains a

private theorem mem_remaining (R : List Vertex) (a : Vertex) :
    a ∈ remaining R ↔ a ∉ R := by
  simp [remaining, vertices, List.mem_finRange]

private def matchingSearch (E : Vertex → Vertex → Bool) : Nat → Nat → List Vertex → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | _ + 1, _ + 1, [] => false
  | fuel + 1, k + 1, a :: U =>
    matchingSearch E fuel (k + 1) U ||
      U.any fun b => E a b && matchingSearch E fuel k (U.erase b)

private theorem matchingSearch_complete {ι : Type*} [DecidableEq ι]
    (E : Vertex → Vertex → Bool) (hsymm : ∀ a b, E a b = E b a)
    (a b : ι → Vertex) (fuel : Nat) (U : List Vertex) (hf : U.length ≤ fuel)
    (I : Finset ι) (he : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U ∧ a i ≠ b i ∧ E (a i) (b i) = true)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => ({a i, b i} : Finset Vertex))) :
    matchingSearch E fuel I.card U = true := by
  induction fuel generalizing U I with
  | zero =>
    have hu : U = [] := List.length_eq_zero_iff.mp (by omega)
    have hi : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by
      simpa [hu] using (he i hi).1)
    simp [hi, matchingSearch]
  | succ fuel ih =>
    cases hk : I.card with
    | zero => simp [matchingSearch]
    | succ k =>
      have hi : I.Nonempty := Finset.card_pos.mp (by omega)
      cases U with
      | nil =>
        obtain ⟨i, hi⟩ := hi
        exact (List.not_mem_nil (he i hi).1).elim
      | cons x U =>
        have hlen : U.length ≤ fuel := by simp at hf; omega
        simp only [matchingSearch, Bool.or_eq_true]
        by_cases hx : ∃ i ∈ I, x ∈ ({a i, b i} : Finset Vertex)
        · right
          obtain ⟨i, hi, hxi⟩ := hx
          obtain ⟨ha, hb, hab, hE⟩ := he i hi
          let y := if x = a i then b i else a i
          have hp : ({x, y} : Finset Vertex) = {a i, b i} := by
            rcases (by simpa using hxi : x = a i ∨ x = b i) with h | h
            · simp [y, h]
            · ext z
              simp [y, h, hab.symm, or_comm]
          have hy : y ∈ U ∧ E x y = true := by
            rcases (by simpa using hxi : x = a i ∨ x = b i) with h | h
            · simpa [y, h, hab.symm] using And.intro hb hE
            · simpa [y, h, hab.symm, hab, hsymm (b i) (a i)] using And.intro ha hE
          apply List.any_eq_true.mpr
          refine ⟨y, hy.1, ?_⟩
          rw [Bool.and_eq_true]
          refine ⟨hy.2, ?_⟩
          have hk' : (I.erase i).card = k := by
            have := Finset.card_erase_add_one hi
            omega
          rw [← hk']
          apply ih (U.erase y) (List.length_erase_le.trans hlen) (I.erase i)
          · intro j hj
            have hj' := Finset.mem_erase.mp hj
            obtain ⟨ha', hb', hab', hE'⟩ := he j hj'.2
            have hdis : Disjoint ({a j, b j} : Finset Vertex) {x, y} := by
              rw [hp]
              exact hd hj'.2 hi hj'.1
            have avoid (z : Vertex) (hz : z ∈ ({a j, b j} : Finset Vertex))
                (hmem : z ∈ x :: U) : z ∈ U.erase y := by
              have hne (w : Vertex) (hw : w ∈ ({x, y} : Finset Vertex)) : z ≠ w :=
                fun h => Finset.disjoint_left.mp hdis hz (h.symm ▸ hw)
              exact (List.mem_erase_of_ne (hne y (by simp))).mpr
                ((List.mem_cons.mp hmem).resolve_left (hne x (by simp)))
            exact ⟨avoid _ (by simp) ha', avoid _ (by simp) hb', hab', hE'⟩
          · intro j hj l hl hjl
            exact hd (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hl) hjl
        · left
          rw [← hk]
          apply ih U hlen I _ hd
          intro i hi
          obtain ⟨ha, hb, hab, hE⟩ := he i hi
          have hx' : x ≠ a i ∧ x ≠ b i := by
            simpa using (fun h => hx ⟨i, hi, h⟩ :
              x ∉ ({a i, b i} : Finset Vertex))
          exact ⟨(List.mem_cons.mp ha).resolve_left hx'.1.symm,
            (List.mem_cons.mp hb).resolve_left hx'.2.symm, hab, hE⟩

private def exceptional : List Vertex := [0, 6, 10, 12]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem matching_check :
    (cliqueReps.all fun R =>
      R == exceptional ||
        !(matchingSearch (allowedPair R) 15 (12 - 2 * R.length) (remaining R))) = true := by
  decide +kernel

private structure Model where
  B : Fin 9 → Finset Vertex
  nonempty : ∀ i, (B i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  touches : ∀ i j, i ≠ j → ∃ a ∈ B i, ∃ b ∈ B j, edge a b = true
  pair_edge : ∀ i a b, a ≠ b → B i = {a, b} → edge a b = true

private theorem reachable_has_neighbor {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.Reachable a b) (hne : a ≠ b) : ∃ c, G.Adj a c := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact (hne rfl).elim
  | cons h _ => exact ⟨_, h⟩

private theorem model_exists (h : HasCompleteMinor graph 9) : Nonempty Model := by
  classical
  obtain ⟨B, hc, hd, he⟩ := h
  let F (i : Fin 9) : Finset Vertex := (Set.toFinite (B i)).toFinset
  have hmem (i : Fin 9) (x : Vertex) : x ∈ F i ↔ x ∈ B i := Set.Finite.mem_toFinset _
  refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨a⟩ := (hc i).nonempty
    exact ⟨a.val, (hmem i a.val).mpr a.property⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (hd i j hij) ((hmem i x).mp hi) ((hmem j x).mp hj)
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := he i j hij
    exact ⟨a, (hmem i a).mpr ha, b, (hmem j b).mpr hb, hab⟩
  · intro i a b hab hi
    let x : B i := ⟨a, (hmem i a).mp (by simp [hi])⟩
    let y : B i := ⟨b, (hmem i b).mp (by simp [hi])⟩
    obtain ⟨c, hxc⟩ := reachable_has_neighbor ((hc i).preconnected x y)
      (fun hh => hab (congrArg Subtype.val hh))
    have hm : c.val ∈ F i := (hmem i c.val).mpr c.property
    rw [hi] at hm
    have hc' : c.val = a ∨ c.val = b := by simpa using hm
    have ha : edge a c.val = true := hxc
    rcases hc' with h | h
    · exact ((show graph.Adj a c.val from ha).ne h.symm).elim
    · simpa only [h] using ha

private def Model.singleIndex (m : Model) : Finset (Fin 9) :=
  Finset.univ.filter fun i => (m.B i).card = 1

private def Model.pairIndex (m : Model) : Finset (Fin 9) :=
  Finset.univ.filter fun i => (m.B i).card = 2

private def Model.singletons (m : Model) : Finset Vertex :=
  m.singleIndex.biUnion m.B

private theorem Model.disjOn (m : Model) (I : Finset (Fin 9)) :
    (I : Set (Fin 9)).PairwiseDisjoint m.B :=
  fun i _ j _ hij => m.disjoint i j hij

private theorem Model.singletons_card (m : Model) :
    m.singletons.card = m.singleIndex.card := by
  have h (i : Fin 9) (hi : i ∈ m.singleIndex) : (m.B i).card = 1 :=
    (Finset.mem_filter.mp hi).2
  rw [Model.singletons, Finset.card_biUnion (m.disjOn _), Finset.sum_const_nat h, mul_one]

private theorem Model.count (m : Model) :
    12 ≤ 2 * m.singleIndex.card + m.pairIndex.card := by
  have htot := Finset.card_le_univ (Finset.univ.biUnion m.B)
  rw [Finset.card_biUnion (m.disjOn _), Fintype.card_fin] at htot
  have h1 : (∑ i : Fin 9, if (m.B i).card = 1 then 2 else 0) = m.singleIndex.card * 2 := by
    rw [← Finset.sum_filter, Model.singleIndex, Finset.sum_const_nat (fun _ _ => rfl)]
  have h2 : (∑ i : Fin 9, if (m.B i).card = 2 then 1 else 0) = m.pairIndex.card := by
    rw [← Finset.sum_filter, Model.pairIndex, Finset.sum_const_nat (fun _ _ => rfl), mul_one]
  have hsum : 27 ≤ (∑ i : Fin 9, (m.B i).card) +
      (m.singleIndex.card * 2) + m.pairIndex.card := calc
    27 = ∑ _i : Fin 9, (3 : Nat) := by simp
    _ ≤ ∑ i : Fin 9, ((m.B i).card + (if (m.B i).card = 1 then 2 else 0) +
          (if (m.B i).card = 2 then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        have hpos := Finset.card_pos.mpr (m.nonempty i)
        split <;> split <;> omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  omega

private theorem Model.pair_count_le (m : Model) :
    m.singleIndex.card + m.pairIndex.card ≤ 9 := by
  have hd : Disjoint m.singleIndex m.pairIndex := Finset.disjoint_left.mpr fun x h1 h2 => by
    have h1' : (m.B x).card = 1 := (Finset.mem_filter.mp h1).2
    have h2' : (m.B x).card = 2 := (Finset.mem_filter.mp h2).2
    omega
  have h := Finset.card_le_univ (m.singleIndex ∪ m.pairIndex)
  rwa [Finset.card_union_of_disjoint hd, Fintype.card_fin] at h

private theorem Model.singleton_of_mem (m : Model) {x : Vertex} (hx : x ∈ m.singletons) :
    ∃ i ∈ m.singleIndex, m.B i = {x} := by
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hi).2
  have heq : x = a := by simpa [ha] using hxi
  exact ⟨i, hi, heq ▸ ha⟩

private theorem Model.singleton_clique (m : Model) :
    ∀ a ∈ m.singletons, ∀ b ∈ m.singletons, a ≠ b → edge a b = true := by
  intro a ha b hb hab
  obtain ⟨i, _, hi⟩ := m.singleton_of_mem ha
  obtain ⟨j, _, hj⟩ := m.singleton_of_mem hb
  have hij : i ≠ j := by
    intro h
    subst j
    exact hab (by simpa using hi.symm.trans hj)
  obtain ⟨x, hx, y, hy, he⟩ := m.touches i j hij
  have hxa : x = a := by simpa [hi] using hx
  have hyb : y = b := by simpa [hj] using hy
  rwa [hxa, hyb] at he

private theorem Model.not_mem_singletons (m : Model) {i : Fin 9} {x : Vertex}
    (hi : i ∉ m.singleIndex) (hx : x ∈ m.B i) : x ∉ m.singletons := by
  intro h
  obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.mp h
  exact Finset.disjoint_left.mp (m.disjoint i j (fun h => hi (h ▸ hj))) hx hmem

private theorem Model.allowed_pair (m : Model) (R : List Vertex)
    (hR : m.singletons = R.toFinset) {i : Fin 9} {a b : Vertex}
    (hne : a ≠ b) (hi : m.B i = {a, b}) :
    a ∈ remaining R ∧ b ∈ remaining R ∧ allowedPair R a b = true := by
  have hnot : i ∉ m.singleIndex := by
    simp [Model.singleIndex, hi, Finset.card_pair hne]
  have hn (x : Vertex) (hx : x ∈ m.B i) : x ∈ remaining R := by
    apply (mem_remaining R x).mpr
    exact fun h => m.not_mem_singletons hnot hx (hR ▸ List.mem_toFinset.mpr h)
  refine ⟨hn _ (by simp [hi]), hn _ (by simp [hi]), ?_⟩
  rw [allowedPair, Bool.and_eq_true]
  refine ⟨m.pair_edge i a b hne hi, List.all_eq_true.mpr ?_⟩
  intro x hx
  obtain ⟨j, hj, hj'⟩ := m.singleton_of_mem (hR ▸ List.mem_toFinset.mpr hx)
  obtain ⟨z, hz, w, hw, hzw⟩ := m.touches i j fun h => hnot (h ▸ hj)
  have hwx : w = x := by simpa [hj'] using hw
  have hza : z = a ∨ z = b := by simpa [hi] using hz
  rw [Bool.or_eq_true]
  rcases hza with rfl | rfl
  · exact Or.inl (hwx ▸ hzw)
  · exact Or.inr (hwx ▸ hzw)

private def Model.map (m : Model) (p : Symmetry) : Model where
  B i := (m.B i).map p.perm.toEmbedding
  nonempty i := (m.nonempty i).map
  disjoint i j h := (Finset.disjoint_map _).mpr (m.disjoint i j h)
  touches i j h := by
    obtain ⟨a, ha, b, hb, hab⟩ := m.touches i j h
    exact ⟨p.perm a, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
      p.perm b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, (p.preserves a b).trans hab⟩
  pair_edge i a b hne he := by
    let x := p.perm.symm a
    let y := p.perm.symm b
    have hx : p.perm x = a := p.perm.apply_symm_apply a
    have hy : p.perm y = b := p.perm.apply_symm_apply b
    have hne' : x ≠ y := p.perm.symm.injective.ne hne
    have he' : (m.B i).map p.perm.toEmbedding =
        ({x, y} : Finset Vertex).map p.perm.toEmbedding := by
      simpa [hx, hy, Equiv.toEmbedding_apply] using he
    have h := m.pair_edge i x y hne' (Finset.map_injective _ he')
    simpa only [hx, hy] using (p.preserves x y).trans h

private theorem Model.mem_singletons_map (m : Model) (p : Symmetry) (a : Vertex) :
    p.perm a ∈ (m.map p).singletons ↔ a ∈ m.singletons := by
  simp [Model.singletons, Model.singleIndex, Model.map, Finset.mem_biUnion]

private theorem ordinary_no_model (m : Model) (R : List Vertex) (hR : R ∈ cliqueReps)
    (hS : m.singletons = R.toFinset) (hne : R ≠ exceptional) : False := by
  classical
  have hsize : m.singleIndex.card ≤ R.length := by
    rw [← m.singletons_card, hS]
    exact List.toFinset_card_le R
  have hcount := m.count
  have hneed : 12 - 2 * R.length ≤ m.pairIndex.card := by omega
  obtain ⟨I, hIP, hI⟩ := Finset.exists_subset_card_eq hneed
  have hp (i : Fin 9) : ∃ a b : Vertex, i ∈ I → a ≠ b ∧ m.B i = {a, b} := by
    by_cases hi : i ∈ I
    · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (hIP hi)).2
      exact ⟨a, b, fun _ => ⟨hab, hs⟩⟩
    · exact ⟨0, 0, fun h => (hi h).elim⟩
  choose a b hb using hp
  have hv : (remaining R).length ≤ 15 :=
    (List.length_filter_le _ _).trans (by simp [vertices])
  have he (i : Fin 9) (hi : i ∈ I) :
      a i ∈ remaining R ∧ b i ∈ remaining R ∧ a i ≠ b i ∧
        allowedPair R (a i) (b i) = true := by
    obtain ⟨ha, hb', hE⟩ := m.allowed_pair R hS (hb i hi).1 (hb i hi).2
    exact ⟨ha, hb', (hb i hi).1, hE⟩
  have hd : (I : Set (Fin 9)).PairwiseDisjoint (fun i => ({a i, b i} : Finset Vertex)) := by
    intro i hi j hj hij
    change Disjoint ({a i, b i} : Finset Vertex) {a j, b j}
    rw [← (hb i hi).2, ← (hb j hj).2]
    exact m.disjoint i j hij
  have h := matchingSearch_complete (allowedPair R) (allowedPair_symm R) a b 15 _
    hv I he hd
  rw [hI] at h
  have htest := List.all_eq_true.mp matching_check R hR
  simp [hne, h] at htest

-- For the exceptional clique, every allowed pair uses two of these eight vertices.
-- Each remaining branch must also use one of them to touch the singleton 0.
private def usable : List Vertex := [1, 2, 3, 4, 7, 8, 13, 14]

private theorem exceptional_pair {a b : Vertex} (ha : a ∈ remaining exceptional)
    (hb : b ∈ remaining exceptional) (he : allowedPair exceptional a b = true) :
    a ∈ usable ∧ b ∈ usable := by
  have htest : ((remaining exceptional).all fun a => (remaining exceptional).all fun b =>
      !allowedPair exceptional a b || (usable.contains a && usable.contains b)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp htest a ha) b hb
  simpa [he, List.contains_iff_mem] using h

private theorem exceptional_touch {a : Vertex} (ha : a ∈ remaining exceptional)
    (he : edge a 0 = true) : a ∈ usable := by
  have htest : ((remaining exceptional).all fun a =>
      !edge a 0 || usable.contains a) = true := by decide +kernel
  simpa [he, List.contains_iff_mem] using List.all_eq_true.mp htest a ha

private theorem exceptional_no_model (m : Model) (hS : m.singletons = exceptional.toFinset) :
    False := by
  have hI : m.singleIndex.card = 4 := by
    rw [← m.singletons_card, hS]
    decide
  have hcount := m.count
  have hp : 4 ≤ m.pairIndex.card := by omega
  obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq hp
  let D := Q.biUnion m.B
  have hD : D ⊆ usable.toFinset := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (hQP hi)).2
    obtain ⟨ha, hb, he⟩ := m.allowed_pair exceptional hS hab hs
    have hu := exceptional_pair ha hb he
    have hx' : x = a ∨ x = b := by simpa [hs] using hxi
    rcases hx' with rfl | rfl
    · exact List.mem_toFinset.mpr hu.1
    · exact List.mem_toFinset.mpr hu.2
  have hc : D.card = 8 := by
    have h (i : Fin 9) (hi : i ∈ Q) : (m.B i).card = 2 := (Finset.mem_filter.mp (hQP hi)).2
    change (Q.biUnion m.B).card = 8
    rw [Finset.card_biUnion (m.disjOn _), Finset.sum_const_nat h, hQ]
  have hD' : D = usable.toFinset :=
    Finset.eq_of_subset_of_card_le hD (by rw [hc]; decide)
  have hc_lt : (m.singleIndex ∪ Q).card < (Finset.univ : Finset (Fin 9)).card := by
    have h := Finset.card_union_le m.singleIndex Q
    rw [hI, hQ] at h
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hc_lt
  have hi' : i ∉ m.singleIndex := fun h => hi (Finset.mem_union_left _ h)
  have h0 : (0 : Vertex) ∈ m.singletons := by rw [hS]; decide
  obtain ⟨j, hj, hj'⟩ := m.singleton_of_mem h0
  obtain ⟨a, ha, b, hb, hab⟩ := m.touches i j (fun h => hi' (h ▸ hj))
  have hb' : b = 0 := by simpa [hj'] using hb
  rw [hb'] at hab
  have haR : a ∈ remaining exceptional :=
    (mem_remaining exceptional a).mpr
      (fun h => m.not_mem_singletons hi' ha (hS ▸ List.mem_toFinset.mpr h))
  have haD : a ∈ D := hD'.symm ▸ List.mem_toFinset.mpr (exceptional_touch haR hab)
  obtain ⟨k, hk, ha'⟩ := Finset.mem_biUnion.mp haD
  have hik : i ≠ k := fun h => hi (Finset.mem_union_right _ (h ▸ hk))
  exact Finset.disjoint_left.mp (m.disjoint i k hik) ha ha'

private theorem graph_no_nine : ¬ HasCompleteMinor graph 9 := by
  classical
  intro h
  obtain ⟨m⟩ := model_exists h
  have hs : 3 ≤ m.singletons.card := by
    rw [m.singletons_card]
    have hcount := m.count
    have hpair := m.pair_count_le
    omega
  obtain ⟨p, R, hR, hS⟩ := clique_orbit m.singletons hs m.singleton_clique
  let m' := m.map p.symm
  have hS' : m'.singletons = R.toFinset := by
    ext x
    have hh := m.mem_singletons_map p.symm (p.perm x)
    have h1 : (p.symm).perm (p.perm x) = x := p.perm.symm_apply_apply x
    change (p.symm).perm (p.perm x) ∈ m'.singletons ↔ _ at hh
    rw [h1, hS] at hh
    simpa [List.mem_map, p.perm.injective.eq_iff] using hh
  by_cases h : R = exceptional
  · exact exceptional_no_model m' (h ▸ hS')
  · exact ordinary_no_model m' R hR hS' h

end OMA.Mo289501

open OMA.Mo289501 in
theorem OMA.solution : type_of% @OMA.S_mo_289501.main := by
  refine ⟨15, graph, by decide, ⟨0, 5, by decide, by decide⟩, ?_, ?_⟩
  · intro v
    exact (deletion_colorable v).chromaticNumber_le.trans_lt
      (lt_of_not_ge fun h => graph_not_colorable (SimpleGraph.chromaticNumber_le_iff_colorable.mp h))
  · intro u v hne hn
    exact (hadwiger_lt_nine graph_no_nine).trans_le
      (minor_le_hadwiger (identified_has_minor u v hne hn))
