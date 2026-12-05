import OMAReductions.R_opg_saturation_in_the_hypercube_R1
import Mathlib

namespace HypSatProof

open SimpleGraph OMA.S_opg_saturation_in_the_hypercube

abbrev V2 := Fin 2 → Bool
abbrev V3 := Fin 3 → Bool

lemma forall_v2 {P : V2 → Prop} (h : ∀ a b : Bool, P ![a, b]) (x : V2) : P x := by
  have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [hx]; exact h _ _

lemma forall_v3 {P : V3 → Prop} (h : ∀ a b c : Bool, P ![a, b, c]) (x : V3) : P x := by
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]; exact h _ _ _

lemma forall_m12 {P : (Fin 12 → Bool) → Prop}
    (h : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool,
      P ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]) (m : Fin 12 → Bool) : P m := by
  have hm : m = ![m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, m 9, m 10, m 11] := by
    funext i; fin_cases i <;> rfl
  rw [hm]; exact h _ _ _ _ _ _ _ _ _ _ _ _

lemma ncard_le_of_isContained {α β : Type} [Finite β] {A : SimpleGraph α} {B : SimpleGraph β}
    (h : A.IsContained B) : A.edgeSet.ncard ≤ B.edgeSet.ncard := by
  obtain ⟨f⟩ := h
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ f.mapEdgeSet.injective

lemma ncard_sup_edge_le {V : Type} [Finite V] (F : SimpleGraph V) (u v : V) :
    (F ⊔ edge u v).edgeSet.ncard ≤ F.edgeSet.ncard + 1 := by
  rw [edgeSet_sup]
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  have hsub : (edge u v).edgeSet ⊆ {s(u, v)} := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeSet, edge_adj] at he
      rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Set.mem_singleton _
      · exact Sym2.eq_swap
  calc (edge u v).edgeSet.ncard ≤ ({s(u, v)} : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = 1 := Set.ncard_singleton _

lemma sat_self {V : Type} [Fintype V] (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    sat G G = G.edgeSet.ncard - 1 := by
  have hcard : (G.deleteEdges {s(u, v)}).edgeSet.ncard = G.edgeSet.ncard - 1 := by
    rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem (by exact huv)]
  have hpos : 1 ≤ G.edgeSet.ncard := by
    have : ({s(u, v)} : Set (Sym2 V)).ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard (by intro e he; rw [Set.mem_singleton_iff] at he; subst he; exact huv)
        (Set.toFinite _)
    rwa [Set.ncard_singleton] at this
  have hmem : G.edgeSet.ncard - 1 ∈
      {k | ∃ F : SimpleGraph V, IsSaturated G G F ∧ F.edgeSet.ncard = k} := by
    refine ⟨G.deleteEdges {s(u, v)}, ⟨deleteEdges_le _, ?_, ?_⟩, hcard⟩
    · intro h
      have := ncard_le_of_isContained h
      omega
    · intro x y hxy hn
      apply IsContained.of_le
      intro a b hab
      rw [sup_adj]
      by_cases hF : (G.deleteEdges {s(u, v)}).Adj a b
      · exact Or.inl hF
      · right
        simp only [deleteEdges_adj, Set.mem_singleton_iff, not_and, not_not] at hn hF
        have h1 := hn hxy
        have h2 := hF hab
        rw [edge_adj]
        refine ⟨?_, hab.ne⟩
        rw [← h1, Sym2.eq_iff] at h2
        exact h2
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨F, ⟨_, hnot, hsat⟩, rfl⟩
  obtain ⟨a, b, hab, hn⟩ : ∃ a b, G.Adj a b ∧ ¬F.Adj a b := by
    by_contra hc
    push Not at hc
    exact hnot (IsContained.of_le fun a b h => hc a b h)
  have h1 := ncard_le_of_isContained (hsat a b hab hn)
  have h2 := ncard_sup_edge_le F a b
  omega

lemma edgeSet_eq_image {V : Type} {k : ℕ} (G : SimpleGraph V) (a b : Fin k → V)
    (p : Fin k → Prop)
    (h : ∀ x y, G.Adj x y ↔ ∃ i, p i ∧ (x = a i ∧ y = b i ∨ x = b i ∧ y = a i)) :
    G.edgeSet = (fun i => s(a i, b i)) '' {i | p i} := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_edgeSet, h]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sym2.eq_iff]
    constructor
    · rintro ⟨i, hp, hi⟩
      exact ⟨i, hp, by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · rintro ⟨i, hp, hi⟩
      exact ⟨i, hp, by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

def vt : Fin 8 → V3 := ![![false, false, false], ![true, false, false], ![false, true, false],
  ![true, true, false], ![false, false, true], ![true, false, true], ![false, true, true],
  ![true, true, true]]
def ia : Fin 12 → Fin 8 := ![0, 2, 4, 6, 0, 1, 4, 5, 0, 1, 2, 3]
def ib : Fin 12 → Fin 8 := ![1, 3, 5, 7, 2, 3, 6, 7, 4, 5, 6, 7]
def ea (i : Fin 12) : V3 := vt (ia i)
def eb (i : Fin 12) : V3 := vt (ib i)

lemma adj3_aux : ∀ a b c a' b' c' : Bool,
    (![a, b, c] ≠ ![a', b', c'] ∧ (hammingDist ![a, b, c] ![a', b', c'] = 1 ∨
      hammingDist ![a', b', c'] ![a, b, c] = 1)) ↔
    ∃ i, (![a, b, c] = ea i ∧ ![a', b', c'] = eb i ∨ ![a, b, c] = eb i ∧ ![a', b', c'] = ea i) := by
  decide

lemma adj3 (x y : V3) :
    (hypercube 3).Adj x y ↔ ∃ i, (x = ea i ∧ y = eb i ∨ x = eb i ∧ y = ea i) := by
  simp only [hypercube, fromRel_adj]
  revert x y
  exact forall_v3 fun a b c => forall_v3 fun a' b' c' => adj3_aux a b c a' b' c'

def c2 : Fin 4 → V2 := ![![false, false], ![true, false], ![true, true], ![false, true]]

lemma adj2_aux : ∀ a b a' b' : Bool,
    (![a, b] ≠ ![a', b'] ∧
      (hammingDist ![a, b] ![a', b'] = 1 ∨ hammingDist ![a', b'] ![a, b] = 1)) ↔
    ∃ i : Fin 4, True ∧
      (![a, b] = c2 i ∧ ![a', b'] = c2 (i + 1) ∨ ![a, b] = c2 (i + 1) ∧ ![a', b'] = c2 i) := by
  decide

lemma adj2 (x y : V2) : (hypercube 2).Adj x y ↔
    ∃ i : Fin 4, True ∧ (x = c2 i ∧ y = c2 (i + 1) ∨ x = c2 (i + 1) ∧ y = c2 i) := by
  simp only [hypercube, fromRel_adj]
  revert x y
  exact forall_v2 fun a b => forall_v2 fun a' b' => adj2_aux a b a' b'

lemma inj2_aux : ∀ i j : Fin 4,
    (c2 i = c2 j ∧ c2 (i + 1) = c2 (j + 1) ∨ c2 i = c2 (j + 1) ∧ c2 (i + 1) = c2 j) → i = j := by
  decide

lemma inj2 : Function.Injective fun i : Fin 4 => s(c2 i, c2 (i + 1)) :=
  fun i j h => inj2_aux i j (Sym2.eq_iff.1 h)

lemma ncard_Q2 : (hypercube 2).edgeSet.ncard = 4 := by
  rw [edgeSet_eq_image _ c2 (fun i => c2 (i + 1)) (fun _ => True) adj2,
    Set.ncard_image_of_injective _ inj2]
  simp

lemma inj3_aux : ∀ i j : Fin 12,
    (ea i = ea j ∧ eb i = eb j ∨ ea i = eb j ∧ eb i = ea j) → i = j := by
  decide

lemma inj3 : Function.Injective fun i : Fin 12 => s(ea i, eb i) :=
  fun i j h => inj3_aux i j (Sym2.eq_iff.1 h)

lemma ncard_Q3 : (hypercube 3).edgeSet.ncard = 12 := by
  rw [edgeSet_eq_image _ ea eb (fun _ => True) (fun x y => by rw [adj3]; simp only [true_and]),
    Set.ncard_image_of_injective _ inj3]
  simp

lemma satQ2Q2 : sat (hypercube 2) (hypercube 2) = 3 := by
  rw [sat_self (hypercube 2) ((adj2 (c2 0) (c2 1)).2 ⟨0, trivial, Or.inl ⟨rfl, rfl⟩⟩), ncard_Q2]

lemma Q3adj_e (i : Fin 12) : (hypercube 3).Adj (ea i) (eb i) :=
  (adj3 _ _).2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩

lemma satQ3Q3 : sat (hypercube 3) (hypercube 3) = 11 := by
  rw [sat_self (hypercube 3) (Q3adj_e 0), ncard_Q3]

lemma adjF {F : SimpleGraph V3} (hF : F ≤ hypercube 3) (x y : V3) :
    F.Adj x y ↔ ∃ i, F.Adj (ea i) (eb i) ∧ (x = ea i ∧ y = eb i ∨ x = eb i ∧ y = ea i) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (adj3 x y).1 (hF h)
    refine ⟨i, ?_, hi⟩
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · rintro ⟨i, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h
    · exact h.symm

noncomputable def mk (F : SimpleGraph V3) (i : Fin 12) : Bool :=
  @decide (F.Adj (ea i) (eb i)) (Classical.propDecidable _)

lemma mk_iff (F : SimpleGraph V3) (i : Fin 12) : mk F i = true ↔ F.Adj (ea i) (eb i) := by
  unfold mk; exact @decide_eq_true_iff _ (Classical.propDecidable _)

def cnt (m : Fin 12 → Bool) : ℕ := (Finset.univ.filter fun i => m i = true).card

lemma ncard_F {F : SimpleGraph V3} (hF : F ≤ hypercube 3) : F.edgeSet.ncard = cnt (mk F) := by
  rw [edgeSet_eq_image F ea eb (fun i => F.Adj (ea i) (eb i)) (adjF hF),
    Set.ncard_image_of_injective _ inj3, cnt, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [mk_iff]

def face : Fin 6 → Fin 4 → Fin 12 := ![![4, 6, 8, 10], ![5, 7, 9, 11], ![0, 2, 8, 9],
  ![1, 3, 10, 11], ![0, 1, 4, 5], ![2, 3, 6, 7]]

def hasFace (m : Fin 12 → Bool) : Bool := decide (∃ j : Fin 6, ∀ t : Fin 4, m (face j t) = true)

def phi : Fin 6 → V2 → V3 := ![fun x => ![false, x 0, x 1], fun x => ![true, x 0, x 1],
  fun x => ![x 0, false, x 1], fun x => ![x 0, true, x 1], fun x => ![x 0, x 1, false],
  fun x => ![x 0, x 1, true]]

lemma phi_inj_aux : ∀ j : Fin 6, ∀ a b a' b' : Bool,
    phi j ![a, b] = phi j ![a', b'] → ![a, b] = ![a', b'] := by
  decide

lemma phi_inj (j : Fin 6) : Function.Injective (phi j) := by
  intro x y h
  exact forall_v2 (P := fun x => ∀ y, phi j x = phi j y → x = y)
    (fun a b => forall_v2 (P := fun y => phi j ![a, b] = phi j y → ![a, b] = y)
      (fun a' b' => phi_inj_aux j a b a' b')) x y h

lemma phi_adj : ∀ j : Fin 6, ∀ i : Fin 4, ∃ t : Fin 4,
    (phi j (c2 i) = ea (face j t) ∧ phi j (c2 (i + 1)) = eb (face j t)) ∨
    (phi j (c2 i) = eb (face j t) ∧ phi j (c2 (i + 1)) = ea (face j t)) := by
  decide

abbrev onEdge (e : Fin 12) (q q' : Fin 8) : Prop := ia e = q ∧ ib e = q' ∨ ia e = q' ∧ ib e = q

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
lemma c4idx : ∀ q0 q1 q2 q3 : Fin 8, (∃ i, onEdge i q0 q1) → (∃ i, onEdge i q1 q2) →
    (∃ i, onEdge i q2 q3) → (∃ i, onEdge i q3 q0) → q0 ≠ q2 → q1 ≠ q3 →
    ∃ j : Fin 6, ∀ t : Fin 4, onEdge (face j t) q0 q1 ∨ onEdge (face j t) q1 q2 ∨
      onEdge (face j t) q2 q3 ∨ onEdge (face j t) q3 q0 := by
  decide +kernel

lemma vt_inj : ∀ q q' : Fin 8, vt q = vt q' → q = q' := by decide

lemma vt_surj_aux : ∀ a b c : Bool, ∃ q, vt q = ![a, b, c] := by decide

lemma vt_surj (x : V3) : ∃ q, vt q = x := forall_v3 (P := fun x => ∃ q, vt q = x) vt_surj_aux x

lemma adj8_of {q q' : Fin 8} (h : (hypercube 3).Adj (vt q) (vt q')) : ∃ i, onEdge i q q' := by
  obtain ⟨i, hi⟩ := (adj3 _ _).1 h
  refine ⟨i, ?_⟩
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨vt_inj (ia i) q h1.symm, vt_inj (ib i) q' h2.symm⟩
  · exact Or.inr ⟨vt_inj (ia i) q' h2.symm, vt_inj (ib i) q h1.symm⟩

lemma mk_of_onEdge {F : SimpleGraph V3} {e : Fin 12} {q q' : Fin 8} (h : onEdge e q q')
    (hadj : F.Adj (vt q) (vt q')) : mk F e = true := by
  rw [mk_iff]
  show F.Adj (vt (ia e)) (vt (ib e))
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hadj
  · rw [h1, h2]; exact hadj.symm

lemma contained_iff {F : SimpleGraph V3} (hF : F ≤ hypercube 3) :
    (hypercube 2).IsContained F ↔ hasFace (mk F) = true := by
  rw [hasFace, decide_eq_true_iff]
  constructor
  · rintro ⟨f⟩
    have hA : ∀ k : Fin 4, F.Adj (f (c2 k)) (f (c2 (k + 1))) := fun k =>
      f.toHom.map_adj ((adj2 _ _).2 ⟨k, trivial, Or.inl ⟨rfl, rfl⟩⟩)
    obtain ⟨q0, h0⟩ := vt_surj (f (c2 0))
    obtain ⟨q1, h1⟩ := vt_surj (f (c2 1))
    obtain ⟨q2, h2⟩ := vt_surj (f (c2 2))
    obtain ⟨q3, h3⟩ := vt_surj (f (c2 3))
    have e01 : F.Adj (vt q0) (vt q1) := by rw [h0, h1]; exact hA 0
    have e12 : F.Adj (vt q1) (vt q2) := by rw [h1, h2]; exact hA 1
    have e23 : F.Adj (vt q2) (vt q3) := by rw [h2, h3]; exact hA 2
    have e30 : F.Adj (vt q3) (vt q0) := by rw [h3, h0]; exact hA 3
    have n02 : q0 ≠ q2 := by
      rintro rfl
      have := f.injective (h0.symm.trans h2)
      exact absurd this (by decide)
    have n13 : q1 ≠ q3 := by
      rintro rfl
      have := f.injective (h1.symm.trans h3)
      exact absurd this (by decide)
    obtain ⟨j, hj⟩ := c4idx q0 q1 q2 q3 (adj8_of (hF e01)) (adj8_of (hF e12))
      (adj8_of (hF e23)) (adj8_of (hF e30)) n02 n13
    refine ⟨j, fun t => ?_⟩
    rcases hj t with h | h | h | h
    · exact mk_of_onEdge h e01
    · exact mk_of_onEdge h e12
    · exact mk_of_onEdge h e23
    · exact mk_of_onEdge h e30
  · rintro ⟨j, hj⟩
    refine ⟨⟨⟨phi j, fun {x y} hxy => ?_⟩, phi_inj j⟩⟩
    obtain ⟨i, -, hi⟩ := (adj2 x y).1 hxy
    obtain ⟨t, ht⟩ := phi_adj j i
    have hE := (mk_iff F (face j t)).1 (hj t)
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hE
      · rw [h1, h2]; exact hE.symm
    · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hE.symm
      · rw [h1, h2]; exact hE

def setb (m : Fin 12 → Bool) (i0 : Fin 12) : Fin 12 → Bool := fun i => m i || decide (i = i0)

lemma edge_idx : ∀ i i0 : Fin 12,
    ((ea i = ea i0 ∧ eb i = eb i0 ∨ ea i = eb i0 ∧ eb i = ea i0) ∧ ea i ≠ eb i) ↔ i = i0 := by
  decide

lemma ne_ea_eb : ∀ i : Fin 12, ea i ≠ eb i := by decide

lemma sup_le3 {F : SimpleGraph V3} (hF : F ≤ hypercube 3) (i0 : Fin 12) :
    F ⊔ edge (ea i0) (eb i0) ≤ hypercube 3 := by
  intro a b h
  rw [sup_adj, edge_adj] at h
  rcases h with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  · exact hF h
  · exact Q3adj_e i0
  · exact (Q3adj_e i0).symm

lemma mk_sup (F : SimpleGraph V3) (i0 : Fin 12) :
    mk (F ⊔ edge (ea i0) (eb i0)) = setb (mk F) i0 := by
  funext i
  rw [Bool.eq_iff_iff, mk_iff, setb, Bool.or_eq_true, mk_iff, decide_eq_true_iff, sup_adj,
    edge_adj, edge_idx]

def satB (m : Fin 12 → Bool) : Bool :=
  !hasFace m && decide (∀ i, m i = false → hasFace (setb m i) = true)

lemma satB_iff (m : Fin 12 → Bool) : satB m = true ↔
    (hasFace m = false ∧ ∀ i, m i = false → hasFace (setb m i) = true) := by
  simp [satB]

lemma sat_iff {F : SimpleGraph V3} (hF : F ≤ hypercube 3) :
    IsSaturated (hypercube 3) (hypercube 2) F ↔ satB (mk F) = true := by
  unfold IsSaturated
  rw [contained_iff hF, satB_iff]
  constructor
  · rintro ⟨-, hn, hs⟩
    refine ⟨by simpa using hn, fun i hi => ?_⟩
    have hna : ¬F.Adj (ea i) (eb i) := fun h => by simp [(mk_iff F i).2 h] at hi
    rw [← mk_sup, ← contained_iff (sup_le3 hF i)]
    exact hs _ _ (Q3adj_e i) hna
  · rintro ⟨hn, hs⟩
    refine ⟨hF, by rw [hn]; exact Bool.false_ne_true, fun u v huv hna => ?_⟩
    obtain ⟨i, hi⟩ := (adj3 u v).1 huv
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [contained_iff (sup_le3 hF i), mk_sup]
      exact hs i (Bool.eq_false_iff.2 fun h => hna ((mk_iff F i).1 h))
    · rw [edge_comm, contained_iff (sup_le3 hF i), mk_sup]
      exact hs i (Bool.eq_false_iff.2 fun h => hna ((mk_iff F i).1 h).symm)

lemma low_bits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool,
    satB ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] = true →
      8 ≤ cnt ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] := by
  decide +kernel

lemma low_aux (m : Fin 12 → Bool) (h : satB m = true) : 8 ≤ cnt m :=
  forall_m12 (P := fun m => satB m = true → 8 ≤ cnt m) low_bits m h

def w : Fin 12 → Bool :=
  ![false, true, true, false, true, true, true, true, true, true, false, false]

def F0 : SimpleGraph V3 := SimpleGraph.fromRel fun x y => ∃ i, w i = true ∧ x = ea i ∧ y = eb i

lemma F0_le : F0 ≤ hypercube 3 := by
  intro x y h
  rw [F0, fromRel_adj] at h
  rcases h.2 with ⟨i, -, rfl, rfl⟩ | ⟨i, -, rfl, rfl⟩
  · exact Q3adj_e i
  · exact (Q3adj_e i).symm

lemma mk_F0 : mk F0 = w := by
  funext i
  rw [Bool.eq_iff_iff, mk_iff, F0, fromRel_adj]
  constructor
  · rintro ⟨-, ⟨k, hk, h1, h2⟩ | ⟨k, hk, h1, h2⟩⟩
    · rwa [(edge_idx i k).1 ⟨Or.inl ⟨h1, h2⟩, ne_ea_eb i⟩]
    · rwa [(edge_idx i k).1 ⟨Or.inr ⟨h2, h1⟩, ne_ea_eb i⟩]
  · intro h
    exact ⟨ne_ea_eb i, Or.inl ⟨i, h, rfl, rfl⟩⟩

lemma w_sat : satB w = true := by decide

lemma w_cnt : cnt w = 8 := by decide

lemma satQ3Q2 : sat (hypercube 3) (hypercube 2) = 8 := by
  have hmem : 8 ∈ {k | ∃ F : SimpleGraph V3,
      IsSaturated (hypercube 3) (hypercube 2) F ∧ F.edgeSet.ncard = k} := by
    refine ⟨F0, (sat_iff F0_le).2 ?_, ?_⟩
    · rw [mk_F0]; exact w_sat
    · rw [ncard_F F0_le, mk_F0, w_cnt]
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨F, hs, rfl⟩
  rw [ncard_F hs.1]
  exact low_aux (mk F) ((sat_iff hs.1).1 hs)

end HypSatProof

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1.H1 :=
  ⟨HypSatProof.satQ2Q2, HypSatProof.satQ3Q2, HypSatProof.satQ3Q3⟩
