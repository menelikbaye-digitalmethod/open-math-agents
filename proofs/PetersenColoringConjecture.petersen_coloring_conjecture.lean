import FormalConjectures.Wikipedia.PetersenColoringConjecture
import Mathlib

/-!
# A 52-vertex counterexample to the Petersen coloring conjecture

Constructs the 52-vertex cubic bridgeless counterexample of Goedgebeur et al.
(arXiv:2608.10028) from three 17-vertex 5-poles `F` (each built from two 8-vertex
Petersen 4-poles `W`) around a central vertex. Defining `G52` directly from its
edge list eliminates the redundant adjacency table and equivalence proofs.
-/

namespace OMA.PetersenDisproof

open SimpleGraph

abbrev V := Fin 52
abbrev C := Fin 15
abbrev Star := C × C × C
abbrev CP := C × C

def starAt : Fin 10 → Star :=
  ![(0, 4, 10), (0, 1, 11), (1, 2, 12), (2, 3, 13), (3, 4, 14),
    (5, 9, 10), (7, 8, 11), (5, 6, 12), (8, 9, 13), (6, 7, 14)]

def perms (s : Star) : List Star :=
  let (a, b, c) := s
  [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]

def stars : List Star := (List.ofFn starAt).flatMap perms

def after : C → List CP :=
  ![[(4, 10), (10, 4), (1, 11), (11, 1)], [(0, 11), (11, 0), (2, 12), (12, 2)], [(1, 12), (12, 1), (3, 13), (13, 3)],
    [(2, 13), (13, 2), (4, 14), (14, 4)], [(0, 10), (10, 0), (3, 14), (14, 3)], [(9, 10), (10, 9), (6, 12), (12, 6)],
    [(5, 12), (12, 5), (7, 14), (14, 7)], [(8, 11), (11, 8), (6, 14), (14, 6)], [(7, 11), (11, 7), (9, 13), (13, 9)],
    [(5, 10), (10, 5), (8, 13), (13, 8)], [(0, 4), (4, 0), (5, 9), (9, 5)], [(0, 1), (1, 0), (7, 8), (8, 7)],
    [(1, 2), (2, 1), (5, 6), (6, 5)], [(2, 3), (3, 2), (8, 9), (9, 8)], [(3, 4), (4, 3), (6, 7), (7, 6)]]

lemma after_ok : stars.all (fun (a, b, c) => (after a).contains (b, c)) = true := by decide +kernel

def between (a b : C) : List C := (after a).filterMap fun (y, z) => if y == b then some z else none

lemma after_mem {a b c : C} (h : (a, b, c) ∈ stars) : (b, c) ∈ after a :=
  List.contains_iff_mem.1 (List.all_eq_true.1 after_ok _ h)

lemma between_mem {a b c : C} (h : (a, b, c) ∈ stars) : c ∈ between a b :=
  List.mem_filterMap.2 ⟨(b, c), after_mem h, by simp⟩

structure WPins where
  i₁ : C
  o₁ : C
  i₂ : C
  o₂ : C
  deriving BEq, ReflBEq, LawfulBEq

def wRows : List WPins :=
  stars.flatMap fun (a, b, c) => (after b).flatMap fun (d, e) =>
  (after a).flatMap fun (f, i₁) => (after e).flatMap fun (h, o₂) =>
  (between f h).flatMap fun j => (after d).flatMap fun (k, o₁) =>
  (between j k).flatMap fun l => (between c l).map fun i₂ => ⟨i₁, o₁, i₂, o₂⟩

lemma w_mem {a b c d e f h j k l i₁ o₁ i₂ o₂ : C}
    (v1 : (a, b, c) ∈ stars) (v2 : (b, d, e) ∈ stars) (v0 : (a, f, i₁) ∈ stars) (v6 : (e, h, o₂) ∈ stars)
    (v4 : (f, h, j) ∈ stars) (v3 : (d, k, o₁) ∈ stars) (v7 : (j, k, l) ∈ stars) (v5 : (c, l, i₂) ∈ stars) :
    ⟨i₁, o₁, i₂, o₂⟩ ∈ wRows :=
  List.mem_flatMap.2 ⟨(a, b, c), v1, List.mem_flatMap.2 ⟨(d, e), after_mem v2,
  List.mem_flatMap.2 ⟨(f, i₁), after_mem v0, List.mem_flatMap.2 ⟨(h, o₂), after_mem v6,
  List.mem_flatMap.2 ⟨j, between_mem v4, List.mem_flatMap.2 ⟨(k, o₁), after_mem v3,
  List.mem_flatMap.2 ⟨l, between_mem v7, List.mem_map.2 ⟨i₂, between_mem v5, rfl⟩⟩⟩⟩⟩⟩⟩⟩

def wBoundary (i : C) : List WPins :=
  let opp := (after i).flatMap fun (o, x) => (after x).filterMap fun (b, c) =>
    if b != i && c != i then some ⟨i, o, b, c⟩ else none
  (([i] ++ (after i).map Prod.fst ++ opp.map WPins.i₂).map fun b => ⟨i, i, b, b⟩) ++ opp

set_option maxRecDepth 10000 in
lemma wBoundary_ok : wRows.all (fun p => (wBoundary p.i₁).contains p) = true := by decide +kernel

structure FRow where
  red : CP
  blue : CP
  green : C

def fRows : List FRow :=
  (List.ofFn wBoundary).flatMap fun tops => tops.flatMap fun top =>
    (wBoundary top.o₂).flatMap fun bot => (between top.o₁ bot.i₂).map fun g =>
      ⟨(top.i₁, bot.o₂), (top.i₂, bot.o₁), g⟩

lemma f_mem {r₁ r₂ b₁ b₂ g left top bot : C}
    (ht : ⟨r₁, top, b₁, left⟩ ∈ wRows) (hb : ⟨left, b₂, bot, r₂⟩ ∈ wRows) (hg : (top, bot, g) ∈ stars) :
    ⟨(r₁, r₂), (b₁, b₂), g⟩ ∈ fRows :=
  List.mem_flatMap.2 ⟨wBoundary r₁, List.mem_ofFn.2 ⟨r₁, rfl⟩,
    List.mem_flatMap.2 ⟨_, List.contains_iff_mem.1 (List.all_eq_true.1 wBoundary_ok _ ht),
    List.mem_flatMap.2 ⟨_, List.contains_iff_mem.1 (List.all_eq_true.1 wBoundary_ok _ hb),
    List.mem_map.2 ⟨g, between_mem hg, rfl⟩⟩⟩⟩

def pIdx (p : CP) : Nat := 15 * p.1.1 + p.2.1
def eIdx (a b : CP) : Nat := 225 * pIdx a + pIdx b

def pairMat (src dst : FRow → CP) : List FRow → Nat
  | [] => 0
  | r :: rs => (1 <<< eIdx (src r) (dst r)) ||| pairMat src dst rs

def pairRow (m : Nat) (p : CP) : Nat := (m >>> (225 * pIdx p)) % 2 ^ 225

lemma row_bit (src dst : FRow → CP) {rows : List FRow} {r : FRow} (hr : r ∈ rows) :
    (pairRow (pairMat src dst rows) (src r)).testBit (pIdx (dst r)) = true := by
  have hlt : pIdx (dst r) < 225 := by unfold pIdx; omega
  simp only [pairRow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hlt, Bool.true_and]
  induction rows with
  | nil => simp at hr
  | cons _ _ ih =>
    rcases List.mem_cons.1 hr with rfl | h
    · simp [pairMat, eIdx, Nat.shiftLeft_eq]
    · simp [pairMat, ih h]

def clash (o i : Nat) (r : FRow) : Nat := pairRow o r.blue &&& pairRow i r.red

def triFree : Bool :=
  let o := pairMat FRow.red FRow.blue fRows
  let i := pairMat FRow.blue FRow.red fRows
  fRows.all fun r => clash o i r == 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma triFree_ok : triFree = true := by decide +kernel

lemma no_ring {a b c : CP} {g₁ g₂ g₃ : C}
    (h₁ : ⟨a, b, g₁⟩ ∈ fRows) (h₂ : ⟨b, c, g₂⟩ ∈ fRows) (h₃ : ⟨c, a, g₃⟩ ∈ fRows) : False := by
  let out := pairMat FRow.red FRow.blue fRows
  let inn := pairMat FRow.blue FRow.red fRows
  have test : fRows.all (fun r => clash out inn r == 0) = true := triFree_ok
  have hz : clash out inn ⟨a, b, g₁⟩ = 0 := beq_iff_eq.1 (List.all_eq_true.1 test _ h₁)
  have hb : (pairRow out b).testBit (pIdx c) = true := row_bit FRow.red FRow.blue (rows := fRows) (r := ⟨b, c, g₂⟩) h₂
  have ha : (pairRow inn a).testBit (pIdx c) = true := row_bit FRow.blue FRow.red (rows := fRows) (r := ⟨c, a, g₃⟩) h₃
  have hf := congrArg (fun n : Nat => n.testBit (pIdx c)) hz
  change (pairRow out b &&& pairRow inn a).testBit (pIdx c) = _ at hf
  rw [Nat.testBit_and, hb, ha] at hf; simp at hf

def wEdges : List (V × V) := [(0, 1), (1, 2), (2, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (5, 7), (4, 7)]
def shE (n : V) (es : List (V × V)) := es.map fun (a, b) => (a + n, b + n)
def fEdges : List (V × V) := wEdges ++ shE 8 wEdges ++ [(6, 8), (3, 16), (13, 16)]
def graphEdges : List (V × V) :=
  fEdges ++ shE 17 fEdges ++ shE 34 fEdges ++
    [(16, 51), (33, 51), (50, 51), (5, 17), (11, 31), (22, 34), (28, 48), (39, 0), (45, 14)]

def nbrs (u : V) : List V :=
  graphEdges.filterMap fun (a, b) => if a == u then some b else if b == u then some a else none

lemma mem_nbrs (u v : V) : v ∈ nbrs u ↔ (u, v) ∈ graphEdges ∨ (v, u) ∈ graphEdges := by
  simp only [nbrs, List.mem_filterMap, Prod.exists, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, h⟩
    split_ifs at h with h1 h2
    · exact Or.inl (h1 ▸ Option.some.inj h ▸ hab)
    · exact Or.inr (h2 ▸ Option.some.inj h ▸ hab)
  · rintro (h | h)
    · exact ⟨u, v, h, by simp⟩
    · by_cases huv : v = u
      · exact ⟨u, v, huv ▸ h, by simp [huv]⟩
      · exact ⟨v, u, h, by simp [huv]⟩

lemma no_loops : ∀ u : V, (u, u) ∉ graphEdges := by decide +kernel

def G52 : SimpleGraph V where
  Adj u v := (u, v) ∈ graphEdges ∨ (v, u) ∈ graphEdges
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun u h => no_loops u (h.elim id id)⟩

instance : DecidableRel G52.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option maxRecDepth 10000 in
lemma nbrs_card : ∀ u : V, (nbrs u).toFinset.card = 3 := by decide +kernel

lemma cubic (u : V) : G52.degree u = 3 := by
  have h : G52.neighborFinset u = (nbrs u).toFinset := by
    ext v; rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset, mem_nbrs]; rfl
  exact (congrArg Finset.card h).trans (nbrs_card u)

abbrev Detour := V × V × List V

def wDet : List Detour := [
  (0, 1, [4, 6, 2]), (1, 2, [0, 4, 6]), (2, 3, [1, 5, 7]), (0, 4, [1, 2, 6]), (1, 5, [0, 4, 7]),
  (2, 6, [1, 0, 4]), (3, 7, [2, 1, 5]), (4, 6, [0, 1, 2]), (5, 7, [1, 0, 4]), (4, 7, [0, 1, 5])]

def shD (n : V) (ps : List Detour) : List Detour := ps.map fun (u, v, xs) => (u + n, v + n, xs.map (· + n))

def fDet : List Detour :=
  wDet ++ shD 8 wDet ++ [(6, 8, [2, 3, 16, 13, 9]), (3, 16, [2, 6, 8, 9, 13]), (13, 16, [9, 8, 6, 2, 3])]

def detours : List Detour :=
  fDet ++ shD 17 fDet ++ shD 34 fDet ++ [
    (16, 51, [3, 2, 1, 0, 39, 41, 37, 50]), (33, 51, [20, 19, 18, 17, 5, 7, 3, 16]),
    (50, 51, [37, 36, 35, 34, 22, 24, 20, 33]), (5, 17, [1, 0, 39, 35, 34, 22, 18]),
    (11, 31, [10, 14, 45, 44, 48, 28, 27]), (22, 34, [18, 17, 5, 1, 0, 39, 35]),
    (28, 48, [27, 31, 11, 10, 14, 45, 44]), (39, 0, [35, 34, 22, 18, 17, 5, 1]),
    (45, 14, [44, 48, 28, 27, 31, 11, 10])]

def pathOk (e : Sym2 V) (u v : V) : List V → Bool
  | [] => decide ((G52.deleteEdges {e}).Adj u v)
  | x :: xs => decide ((G52.deleteEdges {e}).Adj u x) && pathOk e x v xs

lemma reaches_path {e : Sym2 V} {u v : V} (xs : List V) (h : pathOk e u v xs = true) :
    (G52.deleteEdges {e}).Reachable u v := by
  induction xs generalizing u with
  | nil => exact ⟨.cons (of_decide_eq_true h) .nil⟩
  | cons x xs ih =>
    simp only [pathOk, Bool.and_eq_true] at h
    obtain ⟨p⟩ := ih h.2
    exact ⟨.cons (of_decide_eq_true h.1) p⟩

lemma det_cov : detours.map (fun d => (d.1, d.2.1)) = graphEdges := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma det_ok : detours.all (fun d => pathOk s(d.1, d.2.1) d.1 d.2.1 d.2.2) = true := by decide +kernel

lemma bridgeless : G52.IsBridgeless := by
  intro edge; induction edge using Sym2.inductionOn with | _ u v =>
    have fwd {a b : V} (h : (a, b) ∈ graphEdges) : ¬ G52.IsBridge s(a, b) := by
      obtain ⟨⟨a', b', xs⟩, hm, hab⟩ := List.mem_map.1 (det_cov.symm ▸ h)
      change (a', b') = (a, b) at hab; cases hab
      exact fun hb => isBridge_iff.1 hb (reaches_path xs (List.all_eq_true.1 det_ok _ hm))
    intro he
    rcases G52.mem_edgeSet.1 he with h | h
    · exact fwd h
    · rw [Sym2.eq_swap]; exact fwd h

def pVertex : Fin 10 → PetersenVertex :=
  ![⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{0, 4}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{3, 4}, by decide⟩,
    ⟨{2, 4}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩]

def edgeEnds : C → Fin 10 × Fin 10 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 7), (7, 9), (9, 6),
    (6, 8), (8, 5), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

def pEdge (c : C) : Sym2 PetersenVertex := s(pVertex (edgeEnds c).1, pVertex (edgeEnds c).2)

lemma pV_surj : ∀ w : PetersenVertex, ∃ i, pVertex i = w := by decide +kernel
lemma pE_inj : Function.Injective pEdge := by change ∀ a b : C, pEdge a = pEdge b → a = b; decide +kernel
def starCols (s : Star) : List C := [s.1, s.2.1, s.2.2]
lemma p_inc : ∀ i : Fin 10, petersenGraph.incidenceFinset (pVertex i) = (starCols (starAt i)).toFinset.image pEdge := by
  decide +kernel

abbrev Col := Sym2 V → Sym2 PetersenVertex
noncomputable def paint (φ : Col) (u v : V) : C := Function.invFun pEdge (φ s(u, v))
lemma paint_comm (φ : Col) (u v : V) : paint φ u v = paint φ v u := congrArg (fun e => Function.invFun pEdge (φ e)) Sym2.eq_swap

def VN (v a b c : V) : Prop := G52.Adj v a ∧ G52.Adj v b ∧ G52.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
instance (v a b c : V) : Decidable (VN v a b c) := by unfold VN; infer_instance

lemma v_star {φ : Col} (hφ : PetersenColoringConjecture.IsPetersenColoring G52 φ)
    {v a b c : V} (h : VN v a b c) : (paint φ v a, paint φ v b, paint φ v c) ∈ stars := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  obtain ⟨w, hw, hInj⟩ := hφ v; obtain ⟨i, rfl⟩ := pV_surj w
  have inc (x : V) (hx : G52.Adj v x) : s(v, x) ∈ G52.incidenceFinset v :=
    (G52.mem_incidenceFinset v _).2 ((G52.mem_incidenceSet v x).2 hx)
  have code (x : V) (hx : G52.Adj v x) : paint φ v x ∈ starCols (starAt i) ∧ pEdge (paint φ v x) = φ s(v, x) := by
    have he : φ s(v, x) ∈ (G52.incidenceFinset v).image φ := Finset.mem_image.2 ⟨_, inc x hx, rfl⟩
    rw [hw, p_inc i] at he
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.1 he
    have hp : paint φ v x = d := by unfold paint; rw [← heq]; exact Function.leftInverse_invFun pE_inj d
    exact ⟨hp ▸ List.mem_toFinset.1 hd, hp ▸ heq⟩
  have diff {x y : V} (hx : G52.Adj v x) (hy : G52.Adj v y) (hne : x ≠ y) : paint φ v x ≠ paint φ v y := fun heq => by
    have hs := hInj (inc x hx) (inc y hy) ((code x hx).2.symm.trans ((congrArg pEdge heq).trans (code y hy).2))
    exact hne (Sym2.congr_left.1 (Sym2.eq_swap.trans (hs.trans Sym2.eq_swap)))
  refine List.mem_flatMap.2 ⟨starAt i, List.mem_ofFn.2 ⟨i, rfl⟩, ?_⟩
  rcases hst : starAt i with ⟨x, y, z⟩
  have h1 := (code a ha).1; have h2 := (code b hb).1; have h3 := (code c hc).1
  rw [hst] at h1 h2 h3
  have d1 := diff ha hb hab; have d2 := diff ha hc hac; have d3 := diff hb hc hbc
  simp only [starCols, List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;> simp_all [perms]

def WN (p : Fin 8 → V) (i₁ o₁ i₂ o₂ : V) : Prop :=
  VN (p 1) (p 0) (p 2) (p 5) ∧ VN (p 2) (p 1) (p 3) (p 6) ∧ VN (p 0) (p 1) (p 4) i₁ ∧
  VN (p 6) (p 2) (p 4) o₂ ∧ VN (p 4) (p 0) (p 6) (p 7) ∧ VN (p 3) (p 2) (p 7) o₁ ∧
  VN (p 7) (p 4) (p 3) (p 5) ∧ VN (p 5) (p 1) (p 7) i₂
instance (p : Fin 8 → V) (i₁ o₁ i₂ o₂ : V) : Decidable (WN p i₁ o₁ i₂ o₂) := by unfold WN; infer_instance

lemma col_w {φ : Col} (hφ : PetersenColoringConjecture.IsPetersenColoring G52 φ)
    {p : Fin 8 → V} {i₁ o₁ i₂ o₂ : V} (h : WN p i₁ o₁ i₂ o₂) :
    ⟨paint φ (p 0) i₁, paint φ (p 3) o₁, paint φ (p 5) i₂, paint φ (p 6) o₂⟩ ∈ wRows := by
  obtain ⟨h1, h2, h0, h6, h4, h3, h7, h5⟩ := h
  exact w_mem (v_star hφ h1) (by simpa only [paint_comm φ (p 2) (p 1)] using v_star hφ h2)
    (by simpa only [paint_comm φ (p 0) (p 1)] using v_star hφ h0)
    (by simpa only [paint_comm φ (p 6) (p 2)] using v_star hφ h6)
    (by simpa only [paint_comm φ (p 4) (p 0), paint_comm φ (p 4) (p 6)] using v_star hφ h4)
    (by simpa only [paint_comm φ (p 3) (p 2)] using v_star hφ h3)
    (by simpa only [paint_comm φ (p 7) (p 4), paint_comm φ (p 7) (p 3)] using v_star hφ h7)
    (by simpa only [paint_comm φ (p 5) (p 1), paint_comm φ (p 5) (p 7)] using v_star hφ h5)

def up (k : Fin 3) (i : Fin 8) : V := ⟨17 * k.1 + i.1, by omega⟩
def lo (k : Fin 3) (i : Fin 8) : V := ⟨17 * k.1 + 8 + i.1, by omega⟩
def junc (k : Fin 3) : V := ⟨17 * k.1 + 16, by omega⟩

set_option maxRecDepth 20000 in
lemma up_n : ∀ k : Fin 3, WN (up k) (up (k + 2) 5) (junc k) (up (k + 1) 0) (lo k 0) := by decide +kernel
set_option maxRecDepth 20000 in
lemma lo_n : ∀ k : Fin 3, WN (lo k) (up k 6) (lo (k + 1) 6) (junc k) (lo (k + 2) 3) := by decide +kernel
lemma ju_n : ∀ k : Fin 3, VN (junc k) (up k 3) (lo k 5) 51 := by decide +kernel

end OMA.PetersenDisproof

open OMA.PetersenDisproof in
theorem OMA.disproof : ¬ (type_of% @PetersenColoringConjecture.petersen_coloring_conjecture) := by
  intro h; obtain ⟨φ, hφ⟩ := h G52 cubic bridgeless
  let red (k : Fin 3) : CP := (paint φ (up k 0) (up (k + 2) 5), paint φ (lo k 6) (lo (k + 2) 3))
  have cf (k : Fin 3) : ⟨red k, red (k + 1), paint φ (junc k) 51⟩ ∈ fRows := by
    have ht := col_w hφ (up_n k); have hb := col_w hφ (lo_n k); have hg := v_star hφ (ju_n k)
    rw [paint_comm φ (lo k 0) (up k 6)] at hb
    rw [paint_comm φ (junc k) (up k 3), paint_comm φ (junc k) (lo k 5)] at hg
    simpa only [red, (by decide : ∀ k : Fin 3, k + 1 + 2 = k),
      paint_comm φ (up k 5) (up (k + 1) 0), paint_comm φ (lo k 3) (lo (k + 1) 6)] using f_mem ht hb hg
  exact no_ring (cf 0) (cf 1) (cf 2)
