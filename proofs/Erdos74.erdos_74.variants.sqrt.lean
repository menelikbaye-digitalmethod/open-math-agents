import FormalConjectures.ErdosProblems.«74»

/-!
# Disproof of Erdős Problem 74 (sqrt variant)

There is no graph `G` of infinite chromatic number whose finite `n`-vertex subgraphs can all be made
bipartite by deleting at most `√n` edges. We prove every such `G` has finite chromatic number via:
1. Short odd-walk transversals `T_L` of size `≤ L^2`,
2. A zero-skip-edge shell filtration `C_j = B_G(C_{j-1}, 1) ∪ T_j`, `A_j = C_j \ C_{j-1}`,
3. Stepping-path no-internal-intersection and quotient-graph odd-girth bounds,
4. Elementary ball-carving using Bernoulli's inequality.
-/

open Erdos74 SimpleGraph

namespace OMA.DisproofErdos74Sqrt

universe u

section Helpers

variable {V : Type u} {G : SimpleGraph V}

lemma induce_adj {s : Set V} {a b : s} (h : (G.induce s).Adj a b) : G.Adj a.1 b.1 := h

def walkMap {s : Set V} : ∀ {a b : s}, (G.induce s).Walk a b → G.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (induce_adj h) (walkMap p)

lemma walkMap_len {s : Set V} : ∀ {a b : s} (p : (G.induce s).Walk a b), (walkMap p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ p => by dsimp [walkMap]; rw [walkMap_len p]

lemma walkMap_supp {s : Set V} : ∀ {a b : s} (p : (G.induce s).Walk a b) {z}, z ∈ (walkMap p).support → z ∈ s
  | a, _, .nil, _, hz => by simp only [walkMap, Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ a.2
  | a, _, .cons _ q, _, hz => by
    dsimp [walkMap] at hz; exact (List.mem_cons.mp hz).elim (fun h => h ▸ a.2) (walkMap_supp q)

lemma mem_supp_append {a b c : V} {p : G.Walk a b} {q : G.Walk b c} {x : V}
    (hx : x ∈ (p.append q).support) : x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil => exact Or.inr hx
  | cons _ _ ih =>
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at hx ⊢
    exact hx.elim (fun h => Or.inl (Or.inl h)) (fun h => (ih h).imp_left Or.inr)

def walkDrop : ∀ {a b : V} (p : G.Walk a b) (t : ℕ), t ≤ p.length → G.Walk (p.getVert t) b
  | _, _, p, 0, _ => p.copy (Walk.getVert_zero p).symm rfl
  | _, _, .nil, _ + 1, ht => False.elim (by simp at ht)
  | _, _, .cons h q, t + 1, ht =>
    (walkDrop q t (by simp at ht; omega)).copy (by simp [Walk.getVert_cons_succ]) rfl

lemma walkDrop_len : ∀ {a b : V} (p : G.Walk a b) (t : ℕ) (ht : t ≤ p.length),
    (walkDrop p t ht).length = p.length - t
  | _, _, p, 0, _ => by simp [walkDrop]
  | _, _, .nil, _ + 1, ht => False.elim (by simp at ht)
  | _, _, .cons _ q, t + 1, ht => by
    simp [walkDrop, walkDrop_len q t (by simp at ht; omega)]

lemma walkDrop_getVert : ∀ {a b : V} (p : G.Walk a b) (t : ℕ) (ht : t ≤ p.length) (s : ℕ),
    (walkDrop p t ht).getVert s = p.getVert (t + s)
  | _, _, p, 0, _, s => by simp [walkDrop]
  | _, _, .nil, _ + 1, ht, _ => False.elim (by simp at ht)
  | _, _, .cons _ q, t + 1, ht, s => by
    simp only [walkDrop, Nat.succ_add, Walk.getVert_cons_succ, Walk.getVert_copy]
    exact walkDrop_getVert q t (by simp at ht; omega) s

def walkTake : ∀ {a b : V} (p : G.Walk a b) (t : ℕ), t ≤ p.length → G.Walk a (p.getVert t)
  | _, _, p, 0, _ => Walk.nil.copy rfl (Walk.getVert_zero p).symm
  | _, _, .nil, _ + 1, ht => False.elim (by simp at ht)
  | _, _, .cons h q, t + 1, ht =>
    (Walk.cons h (walkTake q t (by simp at ht; omega))).copy rfl (by simp [Walk.getVert_cons_succ])

lemma walkTake_len : ∀ {a b : V} (p : G.Walk a b) (t : ℕ) (ht : t ≤ p.length),
    (walkTake p t ht).length = t
  | _, _, _, 0, _ => by simp [walkTake]
  | _, _, .nil, _ + 1, ht => False.elim (by simp at ht)
  | _, _, .cons _ q, t + 1, ht => by
    simp [walkTake, walkTake_len q t (by simp at ht; omega)]

lemma mem_supp_getVert {a b : V} (p : G.Walk a b) (x : V) :
    x ∈ p.support ↔ ∃ t ≤ p.length, p.getVert t = x := by
  induction p with
  | nil => simp [eq_comm]
  | cons _ _ ih =>
    simp only [Walk.support_cons, List.mem_cons, Walk.length_cons, ih]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨t, ht, h⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨t + 1, Nat.succ_le_succ ht, h⟩
    · rintro ⟨_ | t, ht, h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨t, Nat.le_of_succ_le_succ ht, h⟩

lemma mem_supp_tail {a b : V} (p : G.Walk a b) (x : V) :
    x ∈ p.support.tail ↔ ∃ t, 1 ≤ t ∧ t ≤ p.length ∧ p.getVert t = x := by
  cases p with
  | nil => simp
  | cons _ q =>
    simp only [Walk.support_cons, List.tail_cons, mem_supp_getVert, Walk.length_cons]
    refine ⟨fun ⟨t, ht, h⟩ => ⟨t + 1, by omega, Nat.succ_le_succ ht, h⟩, ?_⟩
    rintro ⟨_ | t, h1, hle, h⟩
    · omega
    · exact ⟨t, Nat.le_of_succ_le_succ hle, h⟩

lemma col2_walk_parity (c : G.Coloring (Fin 2)) :
    ∀ {x y : V} (p : G.Walk x y), (c y : ℕ) % 2 = ((c x : ℕ) + p.length) % 2
  | _, _, .nil => by simp
  | x, _, .cons (v := y) hxy q => by
    have ih := col2_walk_parity c q
    have hne : (c x : ℕ) ≠ (c y : ℕ) := fun h => c.valid hxy (Fin.ext h)
    have := (c x).isLt; have := (c y).isLt
    simp only [Walk.length_cons]; omega

lemma not_col2_odd_walk {v : V} (p : G.Walk v v) (hodd : Odd p.length) : ¬ G.Colorable 2 := by
  rintro ⟨c⟩; have := col2_walk_parity c p; obtain ⟨k, hk⟩ := hodd; omega

lemma col2_of_no_odd_walk (hno : ∀ v : V, ∀ p : G.Walk v v, ¬ Odd p.length) : G.Colorable 2 := by
  classical
  let rep : G.ConnectedComponent → V := fun c => Classical.choose c.exists_rep
  let walkTo : ∀ v : V, G.Walk (rep (G.connectedComponentMk v)) v := fun v =>
    Classical.choice (ConnectedComponent.exact (Classical.choose_spec (G.connectedComponentMk v).exists_rep))
  refine ⟨Coloring.mk (fun v => ⟨(walkTo v).length % 2, Nat.mod_lt _ (by decide)⟩) fun {x y} hxy hEq => ?_⟩
  have hcc : G.connectedComponentMk x = G.connectedComponentMk y := ConnectedComponent.sound hxy.reachable
  have hEq' : (walkTo x).length % 2 = (walkTo y).length % 2 := congrArg Fin.val hEq
  let closed := ((walkTo x).append (.cons hxy .nil)).append ((walkTo y).copy (congrArg rep hcc.symm) rfl).reverse
  exact hno _ closed ⟨(walkTo x).length / 2 + (walkTo y).length / 2 + (walkTo x).length % 2, by
    simp [closed]; omega⟩

lemma closed_supp_card_le [DecidableEq V] {v : V} (p : G.Walk v v) (hlen : 1 ≤ p.length) :
    p.support.toFinset.card ≤ p.length := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
    have hset : (Walk.cons h q).support.toFinset = q.support.toFinset := by
      ext x; simp only [Walk.support_cons, List.mem_toFinset, List.mem_cons]
      exact ⟨fun hx => hx.elim (fun e => e ▸ Walk.end_mem_support q) id, Or.inr⟩
    rw [hset]
    exact (List.toFinset_card_le _).trans (by rw [Walk.length_support]; rfl)

lemma col_union {s t : Set V} {a b : ℕ}
    (hs : (G.induce s).Colorable a) (ht : (G.induce t).Colorable b) :
    (G.induce (s ∪ t)).Colorable (a + b) := by
  classical
  obtain ⟨cs⟩ := hs; obtain ⟨ct⟩ := ht
  refine ⟨Coloring.mk (fun x =>
    if hx : x.1 ∈ s then ⟨cs ⟨x.1, hx⟩, Nat.lt_of_lt_of_le (cs _).isLt (Nat.le_add_right a b)⟩
    else ⟨a + ct ⟨x.1, x.2.resolve_left hx⟩, Nat.add_lt_add_left (ct _).isLt a⟩) fun {x y} hxy => ?_⟩
  by_cases hx : x.1 ∈ s <;> by_cases hy : y.1 ∈ s <;>
    simp only [hx, hy, ↓reduceDIte, ne_eq, Fin.mk.injEq]
  · exact fun h => cs.valid (show (G.induce s).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy) (Fin.ext h)
  · have := (cs ⟨x.1, hx⟩).isLt; omega
  · have := (cs ⟨y.1, hy⟩).isLt; omega
  · exact fun h => ct.valid (show (G.induce t).Adj ⟨x.1, x.2.resolve_left hx⟩ ⟨y.1, y.2.resolve_left hy⟩ from hxy) (Fin.ext (by omega))

lemma col_subset {s t : Set V} {k : ℕ} (hst : s ⊆ t) (ht : (G.induce t).Colorable k) :
    (G.induce s).Colorable k := by
  obtain ⟨c⟩ := ht; exact ⟨Coloring.mk (fun x => c ⟨x.1, hst x.2⟩) (fun h => c.valid h)⟩

lemma col_finset (S : Finset V) : (G.induce (S : Set V)).Colorable S.card := by
  classical
  let e : {x // x ∈ (S : Set V)} ≃ Fin S.card :=
    (Equiv.subtypeEquivRight fun _ => Finset.mem_coe).trans (Fintype.equivFinOfCardEq (Fintype.card_coe S))
  exact ⟨Coloring.mk e fun hxy hEq => (G.induce (S : Set V)).ne_of_adj hxy (e.injective hEq)⟩

lemma col_iUnion_disj {ι : Type*} (P : ι → Set V) {k : ℕ}
    (hcol : ∀ i, (G.induce (P i)).Colorable k)
    (hno : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, ¬ G.Adj x y) :
    (G.induce (⋃ i, P i)).Colorable k := by
  classical
  let col : ∀ i, (G.induce (P i)).Coloring (Fin k) := fun i => Classical.choice (hcol i)
  let idx : {v // v ∈ ⋃ i, P i} → ι := fun x => Classical.choose (Set.mem_iUnion.mp x.2)
  have hidx : ∀ x, x.1 ∈ P (idx x) := fun x => Classical.choose_spec (Set.mem_iUnion.mp x.2)
  have hcast : ∀ {a b : ι} (_ : a = b) (v : V) (hva : v ∈ P a) (hvb : v ∈ P b),
      col a ⟨v, hva⟩ = col b ⟨v, hvb⟩ := by rintro a _ rfl _ _ _; rfl
  refine ⟨Coloring.mk (fun x => col (idx x) ⟨x.1, hidx x⟩) fun {x y} hxy => ?_⟩
  have heq : idx x = idx y := by_contra fun hne => hno _ _ hne _ (hidx x) _ (hidx y) hxy
  rw [hcast heq.symm y.1 (hidx y) (heq ▸ hidx y)]
  exact (col (idx x)).valid (show (G.induce (P (idx x))).Adj ⟨x.1, hidx x⟩ ⟨y.1, heq ▸ hidx y⟩ from hxy)

lemma col_iUnion_parity (P : ℕ → Set V) {k : ℕ}
    (hcol : ∀ i, (G.induce (P i)).Colorable k)
    (hno : ∀ i j, i + 2 ≤ j → ∀ x ∈ P i, ∀ y ∈ P j, ¬ G.Adj x y) :
    (G.induce (⋃ i, P i)).Colorable (k + k) := by
  have heq : (⋃ i, P i) = (⋃ m : ℕ, P (2 * m)) ∪ (⋃ m : ℕ, P (2 * m + 1)) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    refine ⟨fun ⟨i, hi⟩ => (Nat.even_or_odd i).elim (fun ⟨m, hm⟩ => Or.inl ⟨m, by rwa [two_mul, ← hm]⟩)
      (fun ⟨m, hm⟩ => Or.inr ⟨m, hm ▸ hi⟩), fun h => h.elim (fun ⟨m, hm⟩ => ⟨2 * m, hm⟩) (fun ⟨m, hm⟩ => ⟨2 * m + 1, hm⟩)⟩
  rw [heq]
  refine col_union
    (col_iUnion_disj (fun m => P (2 * m)) (fun m => hcol _) fun a b hab x hx y hy hxy =>
      (lt_or_gt_of_ne hab).elim (fun _ => hno _ _ (by omega) x hx y hy hxy) (fun _ => hno _ _ (by omega) y hy x hx hxy.symm))
    (col_iUnion_disj (fun m => P (2 * m + 1)) (fun m => hcol _) fun a b hab x hx y hy hxy =>
      (lt_or_gt_of_ne hab).elim (fun _ => hno _ _ (by omega) x hx y hy hxy) (fun _ => hno _ _ (by omega) y hy x hx hxy.symm))

lemma exists_max_disj_packing {α : Type*} [DecidableEq V]
    (P : α → Prop) (F : α → Finset V) (B : ℕ) :
    ∃ (m : ℕ) (f : Fin m → α), m ≤ B ∧ (∀ i, P (f i)) ∧
      (∀ i j, i ≠ j → Disjoint (F (f i)) (F (f j))) ∧
      (m < B → ∀ x, P x → ¬ Disjoint (F x) (Finset.univ.biUnion fun i => F (f i))) := by
  classical
  let Pack (k : ℕ) : Prop :=
    ∃ f : Fin k → α, (∀ i, P (f i)) ∧ (∀ i j, i ≠ j → Disjoint (F (f i)) (F (f j)))
  let good := (Finset.range (B + 1)).filter Pack
  have hne : good.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩
  let m := good.max' hne
  have hm := Finset.mem_filter.mp (Finset.max'_mem good hne)
  obtain ⟨f, hfP, hfD⟩ := hm.2
  refine ⟨m, f, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1), hfP, hfD, fun hlt x hxP hxD => ?_⟩
  have hpack : Pack (m + 1) := by
    let f' : Fin (m + 1) → α := fun i => if h : i.1 < m then f ⟨i.1, h⟩ else x
    refine ⟨f', fun i => by by_cases h : i.1 < m <;> simp [f', h, hfP, hxP], fun i j hij => ?_⟩
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp only [f', hi, hj, ↓reduceDIte]
    · exact hfD ⟨i.1, hi⟩ ⟨j.1, hj⟩ fun h => hij (Fin.ext (Fin.mk.inj h))
    · exact Disjoint.mono_left (Finset.subset_biUnion_of_mem (fun k => F (f k)) (Finset.mem_univ _)) hxD.symm
    · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem (fun k => F (f k)) (Finset.mem_univ _)) hxD
    · exact (hij (Fin.ext (by omega))).elim
  have hle := Finset.le_max' good (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpack⟩)
  omega

end Helpers

section BridgeAndTransversal

variable {V : Type u} {G : SimpleGraph V}

lemma walk_lift_deleteEdges {A : G.Subgraph} {E : Set (Sym2 V)}
    (hA : ∀ u v, u ∈ A.verts → v ∈ A.verts → G.Adj u v → A.Adj u v) :
    ∀ {x y : V} (p : G.Walk x y) (hx : x ∈ A.verts) (hy : y ∈ A.verts),
      (∀ z ∈ p.support, z ∈ A.verts) → (∀ e ∈ p.edges, e ∉ E) →
      ∃ q : (A.deleteEdges E).coe.Walk ⟨x, hx⟩ ⟨y, hy⟩, q.length = p.length
  | _, _, .nil, _, _, _, _ => ⟨.nil, rfl⟩
  | x, _, .cons (v := y) hxy p, hx, hz, hsupp, hedge => by
    obtain ⟨q, hq⟩ := walk_lift_deleteEdges hA p (hsupp y (by simp)) hz
      (fun w hw => hsupp w (by simp [hw])) (fun e he => hedge e (by simp [he]))
    have hadj : (A.deleteEdges E).coe.Adj ⟨x, hx⟩ ⟨y, hsupp y (by simp)⟩ :=
      ⟨hA x y hx (hsupp y (by simp)) hxy, hedge s(x, y) (by simp)⟩
    exact ⟨.cons hadj q, by rw [Walk.length_cons, Walk.length_cons, hq]⟩

lemma disjoint_odd_walks_sq_le
    (hG : ∀ n : ℕ, (maxSubgraphEdgeDistToBipartite G n : ℝ) ≤ (n : ℝ).sqrt)
    (S : Finset V) {t : ℕ} (w : Fin t → Σ v : V, G.Walk v v)
    (hodd : ∀ i, Odd (w i).2.length)
    (hsupp : ∀ i, ∀ z ∈ (w i).2.support, z ∈ S)
    (hdisj : ∀ i j, i ≠ j → ∀ e ∈ (w i).2.edges, e ∉ (w j).2.edges) :
    t ^ 2 ≤ S.card := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  obtain ⟨E, hEsub, hEbip, hEcard⟩ := Nat.sInf_mem (edgeDistancesToBipartite_nonempty A)
  have hEfin : E.Finite :=
    (((S.finite_toSet.prod S.finite_toSet).image (fun p : V × V => s(p.1, p.2))).subset fun e he => by
      induction e using Sym2.ind with | _ x y =>
      have hadj : A.Adj x y := he
      exact ⟨(x, y), ⟨hadj.1, hadj.2.1⟩, rfl⟩).subset hEsub
  have hhit : ∀ i : Fin t, ∃ e ∈ E, e ∈ (w i).2.edges := fun i => by
    by_contra hno; push Not at hno
    have hvi : (w i).1 ∈ A.verts := hsupp i _ (Walk.start_mem_support _)
    obtain ⟨q, hq⟩ := walk_lift_deleteEdges (A := A) (fun _ _ hx hy h => ⟨hx, hy, h⟩) (w i).2 hvi hvi (hsupp i)
      (fun e he hE => hno e hE he)
    exact not_col2_odd_walk q (hq ▸ hodd i) hEbip
  let pick : Fin t → Sym2 V := fun i => Classical.choose (hhit i)
  have hpickE : ∀ i, pick i ∈ E := fun i => (Classical.choose_spec (hhit i)).1
  have hpickW : ∀ i, pick i ∈ (w i).2.edges := fun i => (Classical.choose_spec (hhit i)).2
  have hinj : Function.Injective pick := fun i j hij => by
    by_contra hne; exact hdisj j i (Ne.symm hne) _ (hpickW j) (hij ▸ hpickW i)
  have htE : t ≤ E.ncard := by
    have h1 := Set.ncard_le_ncard (show Set.range pick ⊆ E by rintro _ ⟨i, rfl⟩; exact hpickE i) hEfin
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at h1; exact h1
  have hmax : minEdgeDistToBipartite A ≤ maxSubgraphEdgeDistToBipartite G S.card :=
    le_csSup (subgraphEdgeDistsToBipartite_bddAbove G S.card) ⟨A, Set.ncard_coe_finset S, S.finite_toSet, rfl⟩
  have hEeq : E.ncard = minEdgeDistToBipartite A := hEcard
  have ht_real : (t : ℝ) ≤ (S.card : ℝ).sqrt :=
    (Nat.cast_le.mpr (by omega)).trans (hG S.card)
  exact Nat.cast_le.mp (by
    have h1 : (t : ℝ) ^ 2 ≤ ((S.card : ℝ).sqrt) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) t, Real.sqrt_nonneg (S.card : ℝ)]
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h1; exact_mod_cast h1)

lemma exists_odd_walk_transversal
    (hG : ∀ n : ℕ, (maxSubgraphEdgeDistToBipartite G n : ℝ) ≤ (n : ℝ).sqrt) (L : ℕ) :
    ∃ T : Finset V, T.card ≤ L ^ 2 ∧
      ∀ v : V, ∀ p : G.Walk v v, Odd p.length → p.length ≤ L → ∃ x ∈ p.support, x ∈ T := by
  classical
  obtain ⟨m, w, hmB, hwP, hwD, hmax⟩ := exists_max_disj_packing
    (fun x : Σ v : V, G.Walk v v => Odd x.2.length ∧ x.2.length ≤ L)
    (fun x => x.2.support.toFinset) (L + 1)
  let T : Finset V := Finset.univ.biUnion fun i => (w i).2.support.toFinset
  have hTcard : T.card ≤ m * L := by
    calc T.card ≤ ∑ i : Fin m, (w i).2.support.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, L := Finset.sum_le_sum fun i _ =>
          (closed_supp_card_le (w i).2 (by obtain ⟨r, hr⟩ := (hwP i).1; omega)).trans (hwP i).2
      _ = m * L := by simp
  have hmL : m ≤ L := by
    have hsq := disjoint_odd_walks_sq_le hG T w (fun i => (hwP i).1)
      (fun i z hz => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hz⟩)
      (fun i j hij e hei hej => by
        induction e using Sym2.ind with | _ a _ =>
        exact Finset.disjoint_left.mp (hwD i j hij)
          (List.mem_toFinset.mpr (Walk.fst_mem_support_of_mem_edges _ hei))
          (List.mem_toFinset.mpr (Walk.fst_mem_support_of_mem_edges _ hej)))
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact Nat.zero_le L
    · exact Nat.le_of_mul_le_mul_left (by nlinarith : m * m ≤ m * L) hmpos
  refine ⟨T, hTcard.trans (by nlinarith), fun v p hpodd hplen => ?_⟩
  have hnd := hmax (by omega) ⟨v, p⟩ ⟨hpodd, hplen⟩
  rw [Finset.disjoint_left] at hnd; push Not at hnd
  obtain ⟨x, hx1, hx2⟩ := hnd
  exact ⟨x, List.mem_toFinset.mp hx1, hx2⟩

end BridgeAndTransversal

section BallCarving

lemma ball_carving_step {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    {r : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hodd : ∀ v : W, ∀ p : H.Walk v v, Odd p.length → 2 * r + 1 < p.length)
    (hgrow : (Fintype.card W : ℝ) < (1 + α) ^ r) :
    ∀ n : ℕ, ∀ U : Finset W, U.card = n →
      ∃ R : Finset W, R ⊆ U ∧ (H.induce ((U \ R : Finset W) : Set W)).Colorable 2 ∧
        (R.card : ℝ) ≤ α * (U.card : ℝ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hUcard
    rcases U.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
    · exact ⟨∅, Finset.empty_subset _, ⟨Coloring.mk (fun x => (by simpa using x.2 : False).elim)
        (fun {x} => (by simpa using x.2 : False).elim)⟩, by simp⟩
    let HU := H.induce (U : Set W)
    let v0' : {x // x ∈ (U : Set W)} := ⟨v0, hv0⟩
    let B (k : ℕ) : Finset W := U.filter fun w => ∃ hw : w ∈ (U : Set W), ∃ p : HU.Walk v0' ⟨w, hw⟩, p.length ≤ k
    have hv0B (k : ℕ) : v0 ∈ B k := Finset.mem_filter.mpr ⟨hv0, hv0, .nil, Nat.zero_le _⟩
    have hB0 : B 0 = {v0} := by
      ext w; simp only [B, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, p, hp⟩ => congrArg Subtype.val (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)).symm,
        fun h => h ▸ ⟨hv0, hv0, .nil, le_rfl⟩⟩
    have hBmono (k : ℕ) : B k ⊆ B (k + 1) := fun w hw => by
      obtain ⟨h1, h2, p, hp⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨h1, h2, p, Nat.le_succ_of_le hp⟩
    have hprod_lt : ∏ i ∈ Finset.range r, ((B (i + 1)).card : ℝ) <
        ∏ i ∈ Finset.range r, ((1 + α) * ((B i).card : ℝ)) := by
      have htel : ∀ m : ℕ, (∏ i ∈ Finset.range m, ((B (i + 1)).card : ℝ)) * ((B 0).card : ℝ) =
          ((B m).card : ℝ) * (∏ i ∈ Finset.range m, ((B i).card : ℝ)) := fun m => by
        induction m with
        | zero => simp
        | succ k ihk => rw [Finset.prod_range_succ, Finset.prod_range_succ]; linear_combination ((B (k + 1)).card : ℝ) * ihk
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have h1 := htel r; simp [hB0] at h1; rw [h1]
      exact mul_lt_mul_of_pos_right
        ((Nat.cast_le.mpr (Finset.card_le_univ (B r))).trans_lt hgrow)
        (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v0, hv0B i⟩))
    have hex_i : ∃ i < r, ((B (i + 1)).card : ℝ) < (1 + α) * ((B i).card : ℝ) := by
      by_contra h; push Not at h
      linarith [Finset.prod_le_prod (f := fun i => (1 + α) * ((B i).card : ℝ))
        (fun i _ => mul_nonneg (by linarith) (Nat.cast_nonneg _)) (fun i hi => h i (Finset.mem_range.mp hi))]
    obtain ⟨i, hi_lt, hi_bd⟩ := hex_i
    let R1 := B (i + 1) \ B i; let U' := U \ B (i + 1)
    have hU'_lt : U'.card < n := hUcard ▸ Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ hv0)).2 (hv0B _)⟩)
    obtain ⟨R2, hR2sub, hR2col, hR2card⟩ := ih U'.card hU'_lt U' rfl
    let R := R1 ∪ R2
    have hRdisj : Disjoint R1 R2 := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp (hR2sub h2)).2 (Finset.mem_sdiff.mp h1).1
    have hR1card : (R1.card : ℝ) ≤ α * ((B i).card : ℝ) := by
      have h : ((B i).card : ℝ) + (R1.card : ℝ) = ((B (i + 1)).card : ℝ) := by
        exact_mod_cast (Nat.add_comm _ _ ▸ Finset.card_sdiff_add_card_eq_card (hBmono i))
      linarith
    have hRcard : (R.card : ℝ) ≤ α * (U.card : ℝ) := by
      have h2 : (B i).card + U'.card ≤ U.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (hBmono i h1))]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) Finset.sdiff_subset)
      have h2R : ((B i).card : ℝ) + (U'.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast h2
      rw [Finset.card_union_of_disjoint hRdisj, Nat.cast_add]; nlinarith
    have hBicol : (H.induce ((B i : Finset W) : Set W)).Colorable 2 := by
      have hex : ∀ x : {w // w ∈ ((B i : Finset W) : Set W)},
          ∃ k, ∃ hxU : x.1 ∈ (U : Set W), ∃ p : HU.Walk v0' ⟨x.1, hxU⟩, p.length = k := fun x => by
        obtain ⟨_, hxU, p, _⟩ := Finset.mem_filter.mp x.2; exact ⟨p.length, hxU, p, rfl⟩
      let d (x) := Nat.find (hex x)
      have hd_le (x) : d x ≤ i := by
        obtain ⟨_, hxU, p, hp⟩ := Finset.mem_filter.mp x.2
        exact (Nat.find_min' (hex x) ⟨hxU, p, rfl⟩).trans hp
      refine ⟨Coloring.mk (fun x => ⟨d x % 2, Nat.mod_lt _ (by decide)⟩) fun {x y} hxy hEq => ?_⟩
      obtain ⟨_, px, hpx⟩ := Nat.find_spec (hex x)
      obtain ⟨_, py, hpy⟩ := Nat.find_spec (hex y)
      have hxy' : H.Adj x.1 y.1 := hxy
      let closed : H.Walk v0 v0 := ((walkMap px).append (.cons hxy' .nil)).append (walkMap py).reverse
      have hcl : closed.length = d x + 1 + d y := by simp [closed, walkMap_len, hpx, hpy, d]
      have hEq' : d x % 2 = d y % 2 := congrArg Fin.val hEq
      have hgt := hodd v0 closed ⟨d x / 2 + d y / 2 + d x % 2, by omega⟩
      have := hd_le x; have := hd_le y; omega
    refine ⟨R, Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
      (hR2sub.trans Finset.sdiff_subset), ?_, hRcard⟩
    have hunion : ((U \ R : Finset W) : Set W) =
        ⋃ b : Bool, (if b then ((B i : Finset W) : Set W) else ((U' \ R2 : Finset W) : Set W)) := by
      ext x; simp only [Finset.mem_coe, Finset.mem_sdiff, Set.mem_iUnion, Bool.exists_bool,
        Bool.false_eq_true, ↓reduceIte, R, R1, U', Finset.mem_union]
      refine ⟨fun ⟨hxU, hno⟩ => if h : x ∈ B i then Or.inr h else Or.inl ⟨⟨hxU, fun h1 => hno (Or.inl ⟨h1, h⟩)⟩, fun h2 => hno (Or.inr h2)⟩, ?_⟩
      rintro (⟨⟨hxU, h1⟩, h2⟩ | h)
      · exact ⟨hxU, fun c => c.elim (fun a => h1 a.1) h2⟩
      · exact ⟨Finset.filter_subset _ _ h, fun c => c.elim (fun a => a.2 h) fun a => (Finset.mem_sdiff.mp (hR2sub a)).2 (hBmono i h)⟩
    rw [hunion]
    refine col_iUnion_disj _ (fun b => by cases b <;> assumption) fun b1 b2 hne x hx y hy hxy => ?_
    have hstep : ∀ a ∈ B i, ∀ b ∈ U' \ R2, ¬ H.Adj a b := fun a ha b hb hab => by
      obtain ⟨_, haU, pa, hpa⟩ := Finset.mem_filter.mp ha
      have hbU' := (Finset.mem_sdiff.mp hb).1
      have hbU := (Finset.mem_sdiff.mp hbU').1
      have hbnot := (Finset.mem_sdiff.mp hbU').2
      have hab' : HU.Adj ⟨a, haU⟩ ⟨b, hbU⟩ := hab
      exact hbnot (Finset.mem_filter.mpr ⟨hbU, hbU, pa.append (.cons hab' .nil), by simp; omega⟩)
    cases b1 <;> cases b2
    · exact hne rfl
    · exact hstep y hy x hx hxy.symm
    · exact hstep x hx y hy hxy
    · exact hne rfl

lemma colorable_38_of_poly_bound {W : Type u} [Fintype W] (H : SimpleGraph W)
    {j N : ℕ} (hj : 2 ≤ j) (hN : 2 ^ (200 + 20 * j) ≤ N)
    (hcard : Fintype.card W ≤ 256 * j ^ 3 * (N ^ 2) ^ 8)
    (hodd : ∀ v : W, ∀ w : H.Walk v v, Odd w.length → N ^ 2 < (2 * j - 1) * w.length) :
    H.Colorable 38 := by
  classical
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN_gt1 : 1 < N := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 200)
    ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hN)
  have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
  have hW_le : Fintype.card W ≤ N ^ 18 := by
    have h256 : 256 * j ^ 3 ≤ N ^ 2 := by
      have h1 : 256 * j ^ 3 < 2 ^ (8 + 3 * j) := by
        calc 256 * j ^ 3 < 2 ^ 8 * (2 ^ j) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hjlt (by norm_num)) (by norm_num)
          _ = 2 ^ (8 + 3 * j) := by rw [← pow_mul, ← pow_add, mul_comm j 3]
      have h2 := (Nat.pow_le_pow_right (by norm_num) (by omega : 8 + 3 * j ≤ 200 + 20 * j)).trans hN
      exact (le_of_lt h1).trans (h2.trans (Nat.le_self_pow (by norm_num) N))
    calc Fintype.card W ≤ 256 * j ^ 3 * (N ^ 2) ^ 8 := hcard
      _ ≤ N ^ 2 * (N ^ 2) ^ 8 := Nat.mul_le_mul_right _ h256
      _ = N ^ 18 := by ring
  let q := N ^ 2 / (76 * j); let r := 19 * q; let α : ℝ := 1 / (N : ℝ)
  have h152 : (152 * j) ^ 19 < N := by
    have h1 : 152 * j < 2 ^ (8 + j) := by
      calc 152 * j < 2 ^ 8 * 2 ^ j := Nat.mul_lt_mul_of_lt_of_lt (by norm_num) hjlt
        _ = 2 ^ (8 + j) := (pow_add 2 8 j).symm
    calc (152 * j) ^ 19 < (2 ^ (8 + j)) ^ 19 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = 2 ^ (152 + 19 * j) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (200 + 20 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ N := hN
  have hN_big : 152 * j < N := (Nat.le_self_pow (by norm_num : 19 ≠ 0) _).trans_lt h152
  have hq_ge : 2 * j ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hr_odd : ∀ v : W, ∀ w : H.Walk v v, Odd w.length → 2 * r + 1 < w.length := fun v w hw => by
    have hlt := hodd v w hw
    have h1 : 4 * j * r ≤ N ^ 2 := by
      have hqm : 76 * j * q ≤ N ^ 2 := Nat.mul_div_le (N ^ 2) (76 * j)
      have : 4 * j * r = 76 * j * q := by dsimp [r]; ring
      omega
    have h2 : (2 * j - 1) * (2 * r + 1) ≤ N ^ 2 := by
      have : (2 * j - 1) * (2 * r + 1) + 2 * r = 4 * j * r + (2 * j - 1) := by zify [show 1 ≤ 2 * j by omega]; ring
      omega
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left (2 * j - 1) hle; omega
  have hgrow : (Fintype.card W : ℝ) < (1 + α) ^ r := by
    have hN2_lt : N ^ 2 < 152 * j * q := by
      have hdiv := Nat.lt_mul_div_succ (N ^ 2) (by omega : 0 < 76 * j)
      change N ^ 2 < 76 * j * (q + 1) at hdiv
      have : 76 * j * (q + 1) ≤ 152 * j * q := by nlinarith
      omega
    have hq19 : N ^ 37 < q ^ 19 := by
      have h1 : (N ^ 2) ^ 19 < (152 * j) ^ 19 * q ^ 19 := by
        rw [← mul_pow]; exact Nat.pow_lt_pow_left hN2_lt (by norm_num)
      have h2 : (152 * j) ^ 19 * N ^ 37 < (N ^ 2) ^ 19 := by
        calc (152 * j) ^ 19 * N ^ 37 < N * N ^ 37 := Nat.mul_lt_mul_of_pos_right h152 (by positivity)
          _ = (N ^ 2) ^ 19 := by ring
      exact Nat.lt_of_mul_lt_mul_left (h2.trans h1)
    have hbern : 1 + (q : ℝ) * α ≤ (1 + α) ^ q :=
      one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ α by positivity]) q
    have hqα : (N : ℝ) ^ 18 < ((q : ℝ) * α) ^ 19 := by
      have hR : ((N : ℝ) ^ 18) * ((N : ℝ) ^ 19) < (q : ℝ) ^ 19 := by
        exact_mod_cast (by simpa [show N ^ 18 * N ^ 19 = N ^ 37 by ring] using hq19)
      rw [mul_pow, show α ^ 19 = 1 / (N : ℝ) ^ 19 by simp [α, one_div, inv_pow], ← mul_div_assoc, mul_one,
        lt_div_iff₀ (by positivity)]
      exact hR
    calc (Fintype.card W : ℝ) ≤ (N : ℝ) ^ 18 := by exact_mod_cast hW_le
      _ < ((q : ℝ) * α) ^ 19 := hqα
      _ < (1 + (q : ℝ) * α) ^ 19 := pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      _ ≤ ((1 + α) ^ q) ^ 19 := pow_le_pow_left₀ (by positivity) hbern 19
      _ = (1 + α) ^ r := by rw [← pow_mul, mul_comm q 19]
  have hiter : ∀ k : ℕ, ∃ R : Finset W, (H.induce (R : Set W)ᶜ).Colorable (2 * k) ∧
      (R.card : ℝ) ≤ α ^ k * (Fintype.card W : ℝ) := fun k => by
    induction k with
    | zero =>
      refine ⟨Finset.univ, ?_, by simp⟩
      have h : ((Finset.univ : Finset W) : Set W)ᶜ = ∅ := by simp
      rw [h]; exact ⟨Coloring.mk (fun x => x.2.elim) (fun {x} => x.2.elim)⟩
    | succ k ih =>
      obtain ⟨R, hRcol, hRcard⟩ := ih
      obtain ⟨R', hR'sub, hR'col, hR'card⟩ := ball_carving_step H (by positivity) hr_odd hgrow R.card R rfl
      refine ⟨R', ?_, ?_⟩
      · have hu : (R' : Set W)ᶜ = (R : Set W)ᶜ ∪ ((R \ R' : Finset W) : Set W) := by
          ext x; simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_union, Finset.mem_sdiff]
          by_cases hx : x ∈ R
          · simp [hx]
          · simp [hx]; exact fun h => hx (hR'sub h)
        rw [hu, Nat.mul_succ]; exact col_union hRcol hR'col
      · calc (R'.card : ℝ) ≤ α * (R.card : ℝ) := hR'card
          _ ≤ α * (α ^ k * (Fintype.card W : ℝ)) := mul_le_mul_of_nonneg_left hRcard (by positivity)
          _ = α ^ (k + 1) * (Fintype.card W : ℝ) := by rw [pow_succ']; ring
  obtain ⟨R, hRcol, hRcard⟩ := hiter 19
  have hshrink : α ^ 19 * (Fintype.card W : ℝ) < 1 := by
    calc α ^ 19 * (Fintype.card W : ℝ) ≤ α ^ 19 * (N : ℝ) ^ 18 :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hW_le) (by positivity)
      _ = 1 / (N : ℝ) := by dsimp [α]; field_simp
      _ < 1 := (div_lt_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast hN_gt1)
  have hRempty : R = ∅ := Finset.card_eq_zero.mp (by
    have : R.card < 1 := by exact_mod_cast hRcard.trans_lt hshrink
    omega)
  subst hRempty
  obtain ⟨c⟩ := hRcol
  exact ⟨Coloring.mk (fun x => c ⟨x, by simp⟩) (fun h => c.valid h)⟩

end BallCarving

section ShellDecomposition

variable {V : Type u} {G : SimpleGraph V}

def scaleN (k : ℕ) : ℕ := 2 ^ (220 + 20 * k)
def scaleL (k : ℕ) : ℕ := (scaleN k) ^ 2

lemma scaleL_succ (k : ℕ) : scaleL (k + 1) = 2 ^ 40 * scaleL k := by
  dsimp [scaleL, scaleN]
  rw [show 220 + 20 * (k + 1) = 20 + (220 + 20 * k) by omega, pow_add, mul_pow]; ring

lemma scaleL_sum_sq_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (scaleL k) ^ 2 ≤ 2 * (scaleL m) ^ 2 := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; omega
    · have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by ext x; simp; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : 2 * (scaleL k) ^ 2 ≤ (scaleL (k + 1)) ^ 2 := by
        rw [scaleL_succ, mul_pow]; exact Nat.mul_le_mul_right _ (by norm_num)
      have := ih hk; omega

lemma scaleN_pred_ge {j : ℕ} (hj : 2 ≤ j) : 2 ^ (200 + 20 * j) ≤ scaleN (j - 1) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

lemma scaleL_gt_two_j {j : ℕ} (hj : 2 ≤ j) : 2 * j ≤ scaleL (j - 1) := by
  have h1 := scaleN_pred_ge hj
  have h2 : 2 * j < 2 ^ (200 + 20 * j) :=
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n := j)) (by omega)).trans_le
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  exact (le_of_lt h2).trans (h1.trans (Nat.le_self_pow (by norm_num) _))

lemma exists_shortest_odd_walk_distinct {W : Type u} {H : SimpleGraph W}
    (hex : ∃ v : W, ∃ p : H.Walk v v, Odd p.length) :
    ∃ (ℓ : ℕ) (v : W) (p : H.Walk v v), Odd ℓ ∧ p.length = ℓ ∧ 3 ≤ ℓ ∧
      ∀ a b : ℕ, a < b → b < ℓ → p.getVert a ≠ p.getVert b := by
  classical
  have hexL : ∃ ℓ, Odd ℓ ∧ ∃ v : W, ∃ p : H.Walk v v, p.length = ℓ := by
    obtain ⟨v, p, hp⟩ := hex; exact ⟨p.length, hp, v, p, rfl⟩
  let ℓ := Nat.find hexL
  obtain ⟨hℓ_odd, v, p, hplen⟩ := Nat.find_spec hexL
  have hℓ_ge3 : 3 ≤ ℓ := by
    obtain ⟨_ | k, hk⟩ := hℓ_odd
    · cases p with
      | nil => simp at hplen; omega
      | cons hadj q =>
        simp only [Walk.length_cons] at hplen
        exact (H.ne_of_adj hadj (Walk.eq_of_length_eq_zero (show q.length = 0 by omega)).symm).elim
    · omega
  refine ⟨ℓ, v, p, hℓ_odd, hplen, hℓ_ge3, fun a b hab hb heq => ?_⟩
  let p_mid : H.Walk (p.getVert a) (p.getVert a) :=
    (walkTake (walkDrop p a (by omega)) (b - a) (by rw [walkDrop_len]; omega)).copy rfl
      ((show (walkDrop p a (by omega)).getVert (b - a) = p.getVert b by rw [walkDrop_getVert]; congr 1; omega).trans heq.symm)
  let p_out : H.Walk v v := (walkTake p a (by omega)).append ((walkDrop p b (by omega)).copy heq.symm rfl)
  have hml : p_mid.length = b - a := by simp [p_mid, walkTake_len]
  have hol : p_out.length = a + (ℓ - b) := by simp [p_out, walkTake_len, walkDrop_len, hplen, ℓ]
  rcases Nat.even_or_odd p_mid.length with ⟨r, hr⟩ | hmo
  · obtain ⟨s, hs⟩ := hℓ_odd
    exact Nat.find_min hexL (show p_out.length < ℓ by omega) ⟨⟨s - r, by omega⟩, v, p_out, rfl⟩
  · exact Nat.find_min hexL (show p_mid.length < ℓ by omega) ⟨hmo, p.getVert a, p_mid, rfl⟩

lemma pigeonhole_disjoint_finsets [DecidableEq V] {M : ℕ}
    (B : Fin (M + 1) → Finset V) (U : Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hcard : U.card < M + 1) :
    ∃ i : Fin (M + 1), Disjoint (B i) U := by
  classical
  by_contra hall; push Not at hall
  have hhit : ∀ i, ∃ x ∈ B i, x ∈ U := fun i => by
    have := hall i; rw [Finset.disjoint_left] at this; push Not at this; exact this
  let f (i) := Classical.choose (hhit i)
  have hinj : Function.Injective f := fun i j hij => by_contra fun hne => by
    have h1 : f i ∈ B i := (Classical.choose_spec (hhit i)).1
    rw [hij] at h1
    exact Finset.disjoint_left.mp (hdisj j i (Ne.symm hne)) (Classical.choose_spec (hhit j)).1 h1
  have hle := Finset.card_le_card (show Finset.univ.image f ⊆ U by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (Classical.choose_spec (hhit i)).2)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hle; omega

def shells (T : ℕ → Finset V) : ℕ → Set V
  | 0 => ∅
  | j + 1 => shells T j ∪ {v | ∃ u ∈ shells T j, G.Adj u v} ∪ (T (j + 1) : Set V)

def annulus (T : ℕ → Finset V) (j : ℕ) : Set V :=
  shells (G := G) T j \ shells (G := G) T (j - 1)

lemma shells_mono (T : ℕ → Finset V) : ∀ {i j}, i ≤ j → shells (G := G) T i ⊆ shells (G := G) T j := by
  intro i j hij; induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact fun _ hx => Or.inl (Or.inl (ih hx))

lemma annulus_no_skip (T : ℕ → Finset V) {i j : ℕ} (hij : i + 2 ≤ j)
    {x y : V} (hx : x ∈ annulus (G := G) T i) (hy : y ∈ annulus (G := G) T j) : ¬ G.Adj x y := fun hxy => by
  have hy1 : y ∈ shells (G := G) T (i + 1) := Or.inl (Or.inr ⟨x, hx.1, hxy⟩)
  exact hy.2 (shells_mono T (by omega) hy1)

lemma annulus_disjoint (T : ℕ → Finset V) {i j : ℕ} (hij : i ≠ j)
    {x : V} (hxi : x ∈ annulus (G := G) T i) (hxj : x ∈ annulus (G := G) T j) : False :=
  (lt_or_gt_of_ne hij).elim (fun _ => hxj.2 (shells_mono T (by omega) hxi.1))
    (fun _ => hxi.2 (shells_mono T (by omega) hxj.1))

lemma mem_shells_iff (T : ℕ → Finset V) :
    ∀ (j : ℕ) (v : V), v ∈ shells (G := G) T j ↔
      ∃ k, 1 ≤ k ∧ k ≤ j ∧ ∃ u ∈ T k, ∃ p : G.Walk u v, p.length ≤ j - k
  | 0, _ => by simp [shells]
  | j + 1, v => by
    simp only [shells, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ((hv | ⟨u, hu, huv⟩) | hv)
      · obtain ⟨k, h1, h2, u0, hu0, p, hp⟩ := (mem_shells_iff T j v).mp hv
        exact ⟨k, h1, by omega, u0, hu0, p, by omega⟩
      · obtain ⟨k, h1, h2, u0, hu0, p, hp⟩ := (mem_shells_iff T j u).mp hu
        exact ⟨k, h1, by omega, u0, hu0, p.append (.cons huv .nil), by simp; omega⟩
      · exact ⟨j + 1, by omega, le_rfl, v, hv, .nil, by simp⟩
    · rintro ⟨k, h1, h2, u0, hu0, p, hp⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inr ((Walk.eq_of_length_eq_zero (show p.length = 0 by omega)) ▸ hu0)
      · rcases Nat.eq_zero_or_pos p.length with hp0 | hppos
        · exact Or.inl (Or.inl ((mem_shells_iff T j v).mpr ⟨k, h1, by omega, u0, hu0, p, by omega⟩))
        · rcases hrev : p.reverse with _ | ⟨hvw, q⟩
          · have := Walk.length_reverse p; rw [hrev] at this; simp at this; omega
          · have hql : q.length = p.length - 1 := by
              have := Walk.length_reverse p; rw [hrev, Walk.length_cons] at this; omega
            exact Or.inl (Or.inr ⟨_, (mem_shells_iff T j _).mpr ⟨k, h1, by omega, u0, hu0, q.reverse, by simp [hql]; omega⟩, hvw.symm⟩)

def shellS [DecidableEq V] (T : ℕ → Finset V) (j : ℕ) : Finset V :=
  (Finset.Icc 1 (j - 1)).biUnion T

def annulusPrime (G : SimpleGraph V) (T : ℕ → Finset V) (j : ℕ) : Set V :=
  annulus (G := G) T j \ (T j : Set V)

lemma shellS_card_le [DecidableEq V] (T : ℕ → Finset V)
    (hT_card : ∀ k, (T k).card ≤ (scaleL k) ^ 2) {j : ℕ} (hj : 2 ≤ j) :
    (shellS T j).card ≤ 2 * (scaleL (j - 1)) ^ 2 :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun k _ => hT_card k).trans (scaleL_sum_sq_le (j - 1) (by omega)))

lemma mem_shellS_pred [DecidableEq V] (T : ℕ → Finset V) {j : ℕ} (hj : 2 ≤ j)
    {x : V} (hx : x ∈ T (j - 1)) : x ∈ shellS T j :=
  Finset.mem_biUnion.mpr ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩

lemma exists_stepping_path [DecidableEq V] (T : ℕ → Finset V) {j : ℕ} (hj : 2 ≤ j)
    {v : V} (hvA : v ∈ annulus (G := G) T j) (hvnotT : v ∉ T j) :
    ∃ (m : ℕ) (u : V) (p : G.Walk u v),
      1 ≤ m ∧ m < j ∧ u ∈ shellS T j ∧ p.length = j - m ∧
      (∀ t ≤ p.length, p.getVert t ∈ annulus (G := G) T (m + t)) ∧
      (∀ t, 1 ≤ t → t ≤ p.length → p.getVert t ∉ shellS T j) := by
  obtain ⟨k, hk1, hkj, w0, hw0, pfull, hple⟩ := (mem_shells_iff T j v).mp hvA.1
  have hkl : k < j := by_contra fun hge => by
    have : k = j := by omega
    subst this; exact hvnotT ((Walk.eq_of_length_eq_zero (show pfull.length = 0 by omega)) ▸ hw0)
  have hpeq : pfull.length = j - k := by_contra fun hne =>
    hvA.2 ((mem_shells_iff T (j - 1) v).mpr ⟨k, hk1, by omega, w0, hw0, pfull, by omega⟩)
  have hstep_A : ∀ t (ht : t ≤ pfull.length), pfull.getVert t ∈ annulus (G := G) T (k + t) := fun t ht =>
    ⟨(mem_shells_iff T (k + t) _).mpr ⟨k, hk1, by omega, w0, hw0, walkTake pfull t ht, by rw [walkTake_len]; omega⟩,
     fun hprev => by
      obtain ⟨k', hk'1, hk'le, u', hu', q', hq'⟩ := (mem_shells_iff T (k + t - 1) _).mp hprev
      exact hvA.2 ((mem_shells_iff T (j - 1) v).mpr ⟨k', hk'1, by omega, u', hu', q'.append (walkDrop pfull t ht),
        by simp [walkDrop_len, hpeq]; omega⟩)⟩
  let hits := (Finset.range (pfull.length + 1)).filter fun t => pfull.getVert t ∈ shellS T j
  have h0 : 0 ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by
    simpa [shellS] using ⟨k, ⟨hk1, by omega⟩, hw0⟩⟩
  let t0 := hits.max' ⟨0, h0⟩
  have ht0 := Finset.mem_filter.mp (Finset.max'_mem hits ⟨0, h0⟩)
  have ht0_le : t0 ≤ pfull.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht0.1)
  have ht0_lt : t0 < pfull.length := by_contra fun hge => by
    have hvS : v ∈ shellS T j := by
      have : t0 = pfull.length := by omega
      rw [← Walk.getVert_length pfull, ← this]; exact ht0.2
    obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hvS
    have hr' := Finset.mem_Icc.mp hr
    exact hvA.2 ((mem_shells_iff T (j - 1) v).mpr ⟨r, hr'.1, hr'.2, v, hxr, .nil, by simp⟩)
  refine ⟨k + t0, pfull.getVert t0, walkDrop pfull t0 ht0_le, by omega, by omega, ht0.2,
    by rw [walkDrop_len, hpeq]; omega, fun t ht => ?_, fun t h1 hle hm => ?_⟩
  · rw [walkDrop_len] at ht; rw [walkDrop_getVert]
    simpa [Nat.add_assoc] using hstep_A (t0 + t) (by omega)
  · rw [walkDrop_len] at hle; rw [walkDrop_getVert] at hm
    have := Finset.le_max' hits (t0 + t) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩)
    omega

lemma piece0_colorable_38 (T : ℕ → Finset V)
    (hT_card : ∀ k, (T k).card ≤ (scaleL k) ^ 2)
    (hT_hit : ∀ k v (p : G.Walk v v), Odd p.length → p.length ≤ scaleL k → ∃ x ∈ p.support, x ∈ T k)
    {j : ℕ} (hj : 2 ≤ j) :
    (G.induce (annulus (G := G) T j ∩ (T j : Set V))).Colorable 38 := by
  classical
  let L := scaleL (j - 1); let N := scaleN (j - 1)
  have hN_ge : 2 ^ (200 + 20 * j) ≤ N := scaleN_pred_ge hj
  let F0 : Finset V := (T j).filter fun x => x ∈ annulus (G := G) T j
  have hF0 : (F0 : Set V) = annulus (G := G) T j ∩ (T j : Set V) := by ext x; simp [F0, and_comm]
  rw [← hF0]
  refine colorable_38_of_poly_bound (j := j) (N := N) _ hj hN_ge ?_ ?_
  · rw [Fintype.card_of_subtype F0 (fun _ => Finset.mem_coe.symm)]
    have hscale : scaleL j = 2 ^ 40 * L := by rw [show j = (j - 1) + 1 by omega, scaleL_succ]
    have h280 : (2 ^ 40) ^ 2 ≤ L ^ 6 :=
      ((show (2 ^ 40) ^ 2 ≤ 2 ^ (200 + 20 * j) by
          calc (2 ^ 40) ^ 2 = 2 ^ 80 := by norm_num
            _ ≤ 2 ^ (200 + 20 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)).trans hN_ge).trans
        ((Nat.le_self_pow (by norm_num) N).trans (Nat.le_self_pow (by norm_num) L))
    calc F0.card ≤ (T j).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (2 ^ 40 * L) ^ 2 := hscale ▸ hT_card j
      _ = (2 ^ 40) ^ 2 * L ^ 2 := mul_pow _ _ _
      _ ≤ L ^ 6 * L ^ 2 := Nat.mul_le_mul_right _ h280
      _ = 1 * L ^ 8 := by ring
      _ ≤ (256 * j ^ 3) * L ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by positivity))
  · intro v w hw; by_contra hle; push Not at hle
    have hwl : (walkMap w).length ≤ L := by
      rw [walkMap_len]; exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * j - 1)).trans hle
    obtain ⟨x, hxs, hxT⟩ := hT_hit (j - 1) v.1 (walkMap w) (by rw [walkMap_len]; exact hw) hwl
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp (walkMap_supp w hxs))).2.2
      ((mem_shells_iff T (j - 1) x).mpr ⟨j - 1, by omega, le_rfl, x, hxT, .nil, by simp⟩)

structure StepChoice [DecidableEq V] (G : SimpleGraph V) (T : ℕ → Finset V) (j : ℕ) where
  mU : {x // x ∈ annulusPrime G T j} → ℕ
  u0 : {x // x ∈ annulusPrime G T j} → V
  P : ∀ v, G.Walk (u0 v) v.1
  hspec : ∀ v, 1 ≤ mU v ∧ mU v < j ∧ u0 v ∈ shellS T j ∧ (P v).length = j - mU v ∧
    (∀ t ≤ (P v).length, (P v).getVert t ∈ annulus (G := G) T (mU v + t)) ∧
    (∀ t, 1 ≤ t → t ≤ (P v).length → (P v).getVert t ∉ shellS T j)

noncomputable def mkStepChoice [DecidableEq V] (T : ℕ → Finset V) {j : ℕ} (hj : 2 ≤ j) :
    StepChoice G T j where
  mU v := Classical.choose (exists_stepping_path (G := G) T hj v.2.1 v.2.2)
  u0 v := Classical.choose (Classical.choose_spec (exists_stepping_path (G := G) T hj v.2.1 v.2.2))
  P v := Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_stepping_path (G := G) T hj v.2.1 v.2.2)))
  hspec v := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_stepping_path (G := G) T hj v.2.1 v.2.2)))

def StepChoice.intVerts [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (v : {x // x ∈ annulusPrime G T j}) : Finset V :=
  (sc.P v).support.tail.toFinset

lemma StepChoice.intVerts_mem [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (v : {x // x ∈ annulusPrime G T j}) (x : V) :
    x ∈ sc.intVerts v ↔ ∃ t, 1 ≤ t ∧ t ≤ (sc.P v).length ∧ (sc.P v).getVert t = x := by
  simp only [StepChoice.intVerts, List.mem_toFinset, mem_supp_tail]

lemma StepChoice.intVerts_card [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (v : {x // x ∈ annulusPrime G T j}) : (sc.intVerts v).card ≤ j - 1 := by
  have := (sc.hspec v).1; have := (sc.hspec v).2.2.2.1
  calc (sc.intVerts v).card ≤ (sc.P v).support.tail.length := List.toFinset_card_le _
    _ = (sc.P v).length := by rw [List.length_tail, Walk.length_support]; omega
    _ ≤ j - 1 := by omega

lemma StepChoice.intVerts_notS [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (v : {x // x ∈ annulusPrime G T j}) {x : V} (hx : x ∈ sc.intVerts v) :
    x ∉ shellS T j := by
  obtain ⟨t, h1, hle, rfl⟩ := (sc.intVerts_mem v x).mp hx
  exact (sc.hspec v).2.2.2.2.2 t h1 hle

lemma StepChoice.self_mem_intVerts [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (v : {x // x ∈ annulusPrime G T j}) : v.1 ∈ sc.intVerts v :=
  (sc.intVerts_mem v v.1).mpr ⟨(sc.P v).length, by have := (sc.hspec v).2.1; have := (sc.hspec v).2.2.2.1; omega,
    le_rfl, Walk.getVert_length _⟩

lemma StepChoice.P_supp [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (v : {x // x ∈ annulusPrime G T j}) {x : V} (hx : x ∈ (sc.P v).support) :
    x = sc.u0 v ∨ x ∈ sc.intVerts v := by
  obtain ⟨_ | t, ht, hxt⟩ := (mem_supp_getVert (sc.P v) x).mp hx
  · exact Or.inl (by simpa using hxt.symm)
  · exact Or.inr ((sc.intVerts_mem v x).mpr ⟨t + 1, by omega, ht, hxt⟩)

/-- Suffix walk from an internal vertex `z ∈ sc.intVerts v` to `v.1`, staying outside `shellS T j`. -/
lemma StepChoice.tailWalk [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (v : {x // x ∈ annulusPrime G T j}) {z : V} (hz : z ∈ sc.intVerts v) :
    ∃ (m : ℕ) (q : G.Walk z v.1), 1 ≤ m ∧ m ≤ j ∧ z ∈ annulus (G := G) T m ∧
      q.length = j - m ∧ ∀ y ∈ q.support, y ∉ shellS T j := by
  obtain ⟨t, ht1, htle, hzeq⟩ := (sc.intVerts_mem v z).mp hz
  have hlen := (sc.hspec v).2.2.2.1
  refine ⟨sc.mU v + t, (walkDrop (sc.P v) t htle).copy hzeq rfl, by have := (sc.hspec v).1; omega,
    by omega, hzeq ▸ (sc.hspec v).2.2.2.2.1 t htle, by simp [walkDrop_len, hlen]; omega, fun y hy => ?_⟩
  obtain ⟨s, hs, hys⟩ := (mem_supp_getVert _ y).mp (by simpa [Walk.support_copy] using hy)
  rw [walkDrop_len] at hs; rw [walkDrop_getVert] at hys
  exact hys ▸ (sc.hspec v).2.2.2.2.2 (t + s) (by omega) (by omega)

/-- Walk from `sc.u0 a` to `sc.u0 b` via `P a`, edge `a - b`, and `(P b).reverse`. -/
lemma StepChoice.bridgeWalk [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) {a b : {x // x ∈ annulusPrime G T j}} (hab : G.Adj a.1 b.1) :
    ∃ q : G.Walk (sc.u0 a) (sc.u0 b),
      q.length = (j - sc.mU a) + 1 + (j - sc.mU b) ∧
      (∀ x ∈ q.support, x = sc.u0 a ∨ x = sc.u0 b ∨ x ∈ sc.intVerts a ∪ sc.intVerts b) ∧
      (∀ e ∈ q.edges, ∃ x ∈ sc.intVerts a ∪ sc.intVerts b, x ∈ e) := by
  let q := ((sc.P a).append (.cons hab .nil)).append (sc.P b).reverse
  have hsupp : ∀ x ∈ q.support, x = sc.u0 a ∨ x = sc.u0 b ∨ x ∈ sc.intVerts a ∪ sc.intVerts b := fun x hx => by
    rcases mem_supp_append hx with h1 | h2
    · rcases mem_supp_append h1 with hpa | hcons
      · exact (sc.P_supp a hpa).imp_right fun h => Or.inr (Finset.mem_union_left _ h)
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hcons
        rcases hcons with rfl | rfl
        · exact Or.inr (Or.inr (Finset.mem_union_left _ (sc.self_mem_intVerts a)))
        · exact Or.inr (Or.inr (Finset.mem_union_right _ (sc.self_mem_intVerts b)))
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact (sc.P_supp b h2).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Finset.mem_union_right _ h)))
  have hPedg : ∀ (v : {x // x ∈ annulusPrime G T j}) (e : Sym2 V), e ∈ (sc.P v).edges → ∃ x ∈ sc.intVerts v, x ∈ e := by
    intro v e he; induction e using Sym2.ind with | _ x y =>
    have hne := G.ne_of_adj (Walk.adj_of_mem_edges (sc.P v) he)
    rcases sc.P_supp v (Walk.fst_mem_support_of_mem_edges _ he) with rfl | hx
    · exact ⟨y, (sc.P_supp v (Walk.snd_mem_support_of_mem_edges _ he)).resolve_left hne.symm, by simp⟩
    · exact ⟨x, hx, by simp⟩
  refine ⟨q, by simp [q, (sc.hspec a).2.2.2.1, (sc.hspec b).2.2.2.1], hsupp, fun e he => ?_⟩
  rw [Walk.edges_append, List.mem_append] at he
  rcases he with h1 | h2
  · rw [Walk.edges_append, List.mem_append] at h1
    rcases h1 with hpa | hcons
    · obtain ⟨x, hx, hxe⟩ := hPedg a e hpa; exact ⟨x, Finset.mem_union_left _ hx, hxe⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hcons
      exact ⟨a.1, Finset.mem_union_left _ (sc.self_mem_intVerts a), hcons ▸ by simp⟩
  · rw [Walk.edges_reverse, List.mem_reverse] at h2
    obtain ⟨x, hx, hxe⟩ := hPedg b e h2; exact ⟨x, Finset.mem_union_right _ hx, hxe⟩

lemma no_internal_intersection [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j)
    (hT_hit : ∀ k v (p : G.Walk v v), Odd p.length → p.length ≤ scaleL k → ∃ x ∈ p.support, x ∈ T k)
    (hj : 2 ≤ j) (a b : {x // x ∈ annulusPrime G T j}) (hab : G.Adj a.1 b.1) :
    Disjoint (sc.intVerts a) (sc.intVerts b) := by
  have h2j := scaleL_gt_two_j hj
  refine Finset.disjoint_left.mpr fun z hza hzb => ?_
  obtain ⟨ma, qa, hma1, hmaj, hzaA, hqal, hqaS⟩ := sc.tailWalk a hza
  obtain ⟨mb, qb, _, _, hzbA, hqbl, hqbS⟩ := sc.tailWalk b hzb
  have hmeq : ma = mb := by_contra fun h => annulus_disjoint T h hzaA hzbA
  let closed : G.Walk z z := (qa.append (.cons hab .nil)).append qb.reverse
  have hcl : closed.length = 2 * (j - ma) + 1 := by simp [closed, hqal, hqbl, hmeq]; omega
  obtain ⟨x, hxs, hxT⟩ := hT_hit (j - 1) z closed ⟨j - ma, hcl⟩ (by omega)
  have hxnotS : x ∉ shellS T j := by
    rcases mem_supp_append hxs with h1 | h2
    · rcases mem_supp_append h1 with hqa | hcons
      · exact hqaS x hqa
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hcons
        exact hcons.elim (fun e => e ▸ hqaS _ (Walk.end_mem_support qa)) (fun e => e ▸ hqbS _ (Walk.end_mem_support qb))
    · exact hqbS x (by simpa [Walk.support_reverse] using h2)
  exact hxnotS (mem_shellS_pred T hj hxT)

lemma quotient_colorable_38 [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j)
    (hT_hit : ∀ k v (p : G.Walk v v), Odd p.length → p.length ≤ scaleL k → ∃ x ∈ p.support, x ∈ T k)
    (hj : 2 ≤ j) (Z : Finset V) (hZ_notS : ∀ z ∈ Z, z ∉ shellS T j)
    (hZ_card : Z.card ≤ 256 * j ^ 3 * (scaleL (j - 1)) ^ 8) :
    (G.induce {v : V | ∃ hv : v ∈ annulusPrime G T j, ∃ z ∈ Z, z ∈ sc.intVerts ⟨v, hv⟩}).Colorable 38 := by
  classical
  let AZ : Set V := {v : V | ∃ hv : v ∈ annulusPrime G T j, ∃ z ∈ Z, z ∈ sc.intVerts ⟨v, hv⟩}
  let zPick (v : AZ) : Z := ⟨Classical.choose v.2.choose_spec, (Classical.choose_spec v.2.choose_spec).1⟩
  have hzPick_int (v : AZ) : (zPick v).1 ∈ sc.intVerts ⟨v.1, v.2.choose⟩ := (Classical.choose_spec v.2.choose_spec).2
  let QZ : SimpleGraph Z := {
    Adj := fun z1 z2 => ∃ a b : AZ, G.Adj a.1 b.1 ∧ zPick a = z1 ∧ zPick b = z2
    symm := ⟨fun _ _ ⟨a, b, h, ha, hb⟩ => ⟨b, a, h.symm, hb, ha⟩⟩
    loopless := ⟨fun z ⟨a, b, hab, ha, hb⟩ =>
      Finset.disjoint_left.mp (no_internal_intersection sc hT_hit hj ⟨a.1, a.2.choose⟩ ⟨b.1, b.2.choose⟩ hab)
        (ha ▸ hzPick_int a) (hb ▸ hzPick_int b)⟩
  }
  let mZ (z : Z) : ℕ := if h : ∃ m ≤ j, z.1 ∈ annulus (G := G) T m then Classical.choose h else 0
  have hmZ_eq (z : Z) {m : ℕ} (hm : m ≤ j) (hzA : z.1 ∈ annulus (G := G) T m) : mZ z = m := by
    have hex : ∃ m' ≤ j, z.1 ∈ annulus (G := G) T m' := ⟨m, hm, hzA⟩
    simp only [mZ, hex, ↓reduceDIte]
    exact by_contra fun hne => annulus_disjoint T hne (Classical.choose_spec hex).2 hzA
  have hQZ_lift : ∀ {z1 z2 : Z} (w : QZ.Walk z1 z2), ∃ q : G.Walk z1.1 z2.1,
      (∀ x ∈ q.support, x ∉ shellS T j) ∧
      q.length % 2 = (mZ z1 + mZ z2 + w.length) % 2 ∧ q.length ≤ (2 * j - 1) * w.length := by
    intro z1 z2 w; induction w with
    | @nil z => exact ⟨.nil, fun x hx => (by simpa using hx : x = z.1) ▸ hZ_notS z.1 z.2, by simp; omega, by simp⟩
    | @cons z1 z2 z3 h12 w' ih =>
      obtain ⟨a, b, hab, haZ, hbZ⟩ := h12; obtain ⟨q', hq'S, hq'par, hq'len⟩ := ih
      obtain ⟨ma, qa, hma1, hmaj, hzaA, hqal, hqaS⟩ := sc.tailWalk ⟨a.1, a.2.choose⟩ (haZ ▸ hzPick_int a)
      obtain ⟨mb, qb, hmb1, hmbj, hzbA, hqbl, hqbS⟩ := sc.tailWalk ⟨b.1, b.2.choose⟩ (hbZ ▸ hzPick_int b)
      have hm1 := hmZ_eq z1 hmaj hzaA; have hm2 := hmZ_eq z2 hmbj hzbA
      let qstep : G.Walk z1.1 z2.1 := (qa.append (.cons hab .nil)).append qb.reverse
      have hqsl : qstep.length = (j - ma) + 1 + (j - mb) := by simp [qstep, hqal, hqbl]
      refine ⟨qstep.append q', fun x hx => ?_, by rw [Walk.length_append, Walk.length_cons, hqsl, hm1]; rw [hm2] at hq'par; omega, ?_⟩
      · rcases mem_supp_append hx with h1 | h2
        · rcases mem_supp_append h1 with h3 | h4
          · rcases mem_supp_append h3 with hqa | hcons
            · exact hqaS x hqa
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hcons
              exact hcons.elim (fun e => e ▸ hqaS _ (Walk.end_mem_support qa)) (fun e => e ▸ hqbS _ (Walk.end_mem_support qb))
          · exact hqbS x (by simpa [Walk.support_reverse] using h4)
        · exact hq'S x h2
      · rw [Walk.length_append, Walk.length_cons]
        have : qstep.length ≤ 2 * j - 1 := by omega
        calc qstep.length + q'.length ≤ (2 * j - 1) + (2 * j - 1) * w'.length := Nat.add_le_add this hq'len
          _ = (2 * j - 1) * (w'.length + 1) := by ring
  obtain ⟨c⟩ := colorable_38_of_poly_bound QZ hj (scaleN_pred_ge hj) (by rw [Fintype.card_coe]; exact hZ_card)
    (fun z w hw => by
      obtain ⟨q, hqS, hqpar, hqlen⟩ := hQZ_lift w
      by_contra hle; push Not at hle
      obtain ⟨r, hr⟩ := hw
      obtain ⟨x, hxs, hxT⟩ := hT_hit (j - 1) z.1 q ⟨q.length / 2, by omega⟩ (hqlen.trans hle)
      exact hqS x hxs (mem_shellS_pred T hj hxT))
  exact ⟨Coloring.mk (fun v => c (zPick v)) fun h => c.valid ⟨_, _, h, rfl, rfl⟩⟩

def PackPair [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (Aclean : Set V) (u w : V) (k : ℕ) : Prop :=
  ∃ ab : Fin k → {x // x ∈ annulusPrime G T j} × {x // x ∈ annulusPrime G T j},
    (∀ i, (ab i).1.1 ∈ Aclean ∧ (ab i).2.1 ∈ Aclean ∧
          sc.u0 (ab i).1 = u ∧ sc.u0 (ab i).2 = w ∧ G.Adj (ab i).1.1 (ab i).2.1) ∧
    (∀ i1 i2, i1 ≠ i2 →
      Disjoint (sc.intVerts (ab i1).1 ∪ sc.intVerts (ab i1).2)
               (sc.intVerts (ab i2).1 ∪ sc.intVerts (ab i2).2))

lemma exists_piece1_clean [DecidableEq V]
    (hG : ∀ n : ℕ, (maxSubgraphEdgeDistToBipartite G n : ℝ) ≤ (n : ℝ).sqrt)
    {T : ℕ → Finset V} {j : ℕ} (sc : StepChoice G T j)
    (hT_card : ∀ k, (T k).card ≤ (scaleL k) ^ 2) (hj : 2 ≤ j) :
    ∃ X : Finset V, (∀ z ∈ X, z ∉ shellS T j) ∧ X.card ≤ 256 * j ^ 3 * (scaleL (j - 1)) ^ 8 ∧
      ∀ a b : {x // x ∈ annulusPrime G T j},
        a.1 ∉ ({v : V | ∃ hv : v ∈ annulusPrime G T j, ∃ z ∈ X, z ∈ sc.intVerts ⟨v, hv⟩} : Set V) →
        b.1 ∉ ({v : V | ∃ hv : v ∈ annulusPrime G T j, ∃ z ∈ X, z ∈ sc.intVerts ⟨v, hv⟩} : Set V) →
        sc.u0 a = sc.u0 b → ¬ G.Adj a.1 b.1 := by
  classical
  let L := scaleL (j - 1)
  have h2j := scaleL_gt_two_j hj; have hS_card := shellS_card_le T hT_card hj
  have hbound : ∀ u k, PackPair sc (annulusPrime G T j) u u k → k ≤ 2 * j - 1 := by
    rintro u k ⟨ab, hab, hdisj⟩
    have hbr (i : Fin k) := sc.bridgeWalk (hab i).2.2.2.2
    let cyc (i : Fin k) : Σ v : V, G.Walk v v :=
      ⟨u, (Classical.choose (hbr i)).copy (hab i).2.2.1 (hab i).2.2.2.1⟩
    let Uset := insert u (Finset.univ.biUnion fun i => sc.intVerts (ab i).1 ∪ sc.intVerts (ab i).2)
    have hUcard : Uset.card ≤ 1 + k * (2 * (j - 1)) := by
      calc Uset.card ≤ 1 + (Finset.univ.biUnion fun i => sc.intVerts (ab i).1 ∪ sc.intVerts (ab i).2).card := by
            rw [Nat.add_comm]; exact Finset.card_insert_le _ _
        _ ≤ 1 + ∑ i : Fin k, (sc.intVerts (ab i).1 ∪ sc.intVerts (ab i).2).card :=
            Nat.add_le_add_left Finset.card_biUnion_le 1
        _ ≤ 1 + ∑ _i : Fin k, (2 * (j - 1)) := Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
            (Finset.card_union_le _ _).trans (by have := sc.intVerts_card (ab i).1; have := sc.intVerts_card (ab i).2; omega)) 1
        _ = 1 + k * (2 * (j - 1)) := by simp
    have hodd : ∀ i, Odd (cyc i).2.length := fun i => by
      have hA1 : u ∈ annulus (G := G) T (sc.mU (ab i).1) := by
        simpa [Walk.getVert_zero, (hab i).2.2.1] using (sc.hspec (ab i).1).2.2.2.2.1 0 (Nat.zero_le _)
      have hA2 : u ∈ annulus (G := G) T (sc.mU (ab i).2) := by
        simpa [Walk.getVert_zero, (hab i).2.2.2.1] using (sc.hspec (ab i).2).2.2.2.2.1 0 (Nat.zero_le _)
      have hm : sc.mU (ab i).1 = sc.mU (ab i).2 := by_contra fun h => annulus_disjoint T h hA1 hA2
      have hql := (Classical.choose_spec (hbr i)).1
      refine ⟨j - sc.mU (ab i).1, ?_⟩
      change ((Classical.choose (hbr i)).copy _ _).length = _
      rw [Walk.length_copy, hql, hm]; omega
    have hsupp_sub : ∀ i z, z ∈ (cyc i).2.support → z = u ∨ z ∈ sc.intVerts (ab i).1 ∪ sc.intVerts (ab i).2 := fun i z hz => by
      rcases (Classical.choose_spec (hbr i)).2.1 z (by simpa [cyc, Walk.support_copy] using hz) with h | h | h
      · exact Or.inl (h.trans (hab i).2.2.1)
      · exact Or.inl (h.trans (hab i).2.2.2.1)
      · exact Or.inr h
    have hsq := disjoint_odd_walks_sq_le hG Uset cyc hodd
      (fun i z hz => (hsupp_sub i z hz).elim (fun e => e ▸ Finset.mem_insert_self _ _)
        (fun h => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)))
      (fun i1 i2 hne e he1 he2 => by
        obtain ⟨x, hx1, hxe⟩ := (Classical.choose_spec (hbr i1)).2.2 e (by simpa [cyc, Walk.edges_copy] using he1)
        have hxne : x ≠ u := fun e => by
          rcases Finset.mem_union.mp hx1 with h | h
          · exact sc.intVerts_notS _ h (e ▸ (hab i1).2.2.1 ▸ (sc.hspec (ab i1).1).2.2.1)
          · exact sc.intVerts_notS _ h (e ▸ (hab i1).2.2.2.1 ▸ (sc.hspec (ab i1).2).2.2.1)
        have hx2 : x ∈ (cyc i2).2.support := by
          induction e using Sym2.ind with | _ a b =>
          rcases (Sym2.mem_iff.mp hxe) with rfl | rfl
          · exact Walk.fst_mem_support_of_mem_edges _ he2
          · exact Walk.snd_mem_support_of_mem_edges _ he2
        exact Finset.disjoint_left.mp (hdisj i1 i2 hne) hx1 ((hsupp_sub i2 x hx2).resolve_left hxne))
    have h1 := hsq.trans hUcard
    by_contra hgt
    have hge : 2 * j ≤ k := by omega
    have : k * (2 * (j - 1)) + 2 * k = k * (2 * j) := by zify [show 1 ≤ j by omega]; ring
    nlinarith
  have hpk (u : V) := exists_max_disj_packing
    (fun ab : {x // x ∈ annulusPrime G T j} × {x // x ∈ annulusPrime G T j} =>
      ab.1.1 ∈ annulusPrime G T j ∧ ab.2.1 ∈ annulusPrime G T j ∧ sc.u0 ab.1 = u ∧ sc.u0 ab.2 = u ∧ G.Adj ab.1.1 ab.2.1)
    (fun ab => sc.intVerts ab.1 ∪ sc.intVerts ab.2) (2 * j)
  let mX (u) := Classical.choose (hpk u)
  let fX (u) := Classical.choose (Classical.choose_spec (hpk u))
  have hfX (u) := Classical.choose_spec (Classical.choose_spec (hpk u))
  let Xu (u) : Finset V := Finset.univ.biUnion fun i : Fin (mX u) => sc.intVerts (fX u i).1 ∪ sc.intVerts (fX u i).2
  let X : Finset V := (shellS T j).biUnion Xu
  refine ⟨X, fun z hz => ?_, ?_, fun a b ha hb hu hab => ?_⟩
  · obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hzu
    exact (Finset.mem_union.mp hzi).elim (sc.intVerts_notS _) (sc.intVerts_notS _)
  · have hXu (u) : (Xu u).card ≤ 4 * j ^ 2 := by
      have hm : mX u ≤ 2 * j - 1 := hbound u _ ⟨fX u, (hfX u).2.1, (hfX u).2.2.1⟩
      calc (Xu u).card ≤ ∑ i : Fin (mX u), (sc.intVerts (fX u i).1 ∪ sc.intVerts (fX u i).2).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin (mX u), (2 * (j - 1)) := Finset.sum_le_sum fun i _ =>
            (Finset.card_union_le _ _).trans (by have := sc.intVerts_card (fX u i).1; have := sc.intVerts_card (fX u i).2; omega)
        _ = mX u * (2 * (j - 1)) := by simp
        _ ≤ (2 * j) * (2 * j) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * j ^ 2 := by ring
    have hX1 : X.card ≤ 8 * j ^ 2 * L ^ 2 :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun u _ => hXu u).trans (by
        simp only [Finset.sum_const, smul_eq_mul]; nlinarith))
    exact hX1.trans (Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by omega : 1 ≤ L) (by norm_num)))
  · have hm : mX (sc.u0 a) < 2 * j := by
      have hm1 : mX (sc.u0 a) ≤ 2 * j - 1 := hbound (sc.u0 a) _ ⟨fX (sc.u0 a), (hfX (sc.u0 a)).2.1, (hfX (sc.u0 a)).2.2.1⟩
      omega
    refine (hfX (sc.u0 a)).2.2.2 hm (a, b) ⟨a.2, b.2, rfl, hu.symm, hab⟩ ?_
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun z hza hzu =>
      ha ⟨a.2, z, Finset.mem_biUnion.mpr ⟨sc.u0 a, (sc.hspec a).2.2.1, hzu⟩, hza⟩,
      Finset.disjoint_left.mpr fun z hzb hzu =>
      hb ⟨b.2, z, Finset.mem_biUnion.mpr ⟨sc.u0 a, (sc.hspec a).2.2.1, hzu⟩, hzb⟩⟩

def auxGraphQS [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (Aclean : Set V) (M : ℕ) : SimpleGraph {u // u ∈ shellS T j} where
  Adj u w := u ≠ w ∧ PackPair sc Aclean u.1 w.1 (M + 1)
  symm := ⟨fun _ _ ⟨hne, ab, hab, hd⟩ => ⟨hne.symm, fun i => ((ab i).2, (ab i).1),
    fun i => let ⟨h1, h2, h3, h4, h5⟩ := hab i; ⟨h2, h1, h4, h3, h5.symm⟩,
    fun i1 i2 h => by simpa only [Finset.union_comm] using hd i1 i2 h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma qs_lift_one_cycle [DecidableEq V] {T : ℕ → Finset V} {j : ℕ}
    (sc : StepChoice G T j) (Aclean : Set V) (M : ℕ)
    {ℓ : ℕ} {u_start : {u // u ∈ shellS T j}}
    (pQ : (auxGraphQS sc Aclean M).Walk u_start u_start) (hℓ_odd : Odd ℓ) (hplen : pQ.length = ℓ)
    (used : Finset V) (hused_lt : used.card + 2 * (j - 1) * ℓ < M + 1) :
    ∃ (q : G.Walk u_start.1 u_start.1) (intQ : Finset V),
      Odd q.length ∧ intQ.card ≤ 2 * (j - 1) * ℓ ∧ Disjoint intQ used ∧
      (∀ x ∈ intQ, x ∉ shellS T j) ∧ (∀ x ∈ q.support, x ∈ shellS T j ∨ x ∈ intQ) ∧
      (∀ e ∈ q.edges, ∃ x ∈ intQ, x ∈ e) := by
  classical
  let mS (u : {u // u ∈ shellS T j}) : ℕ :=
    if h : ∃ m ≤ j, u.1 ∈ annulus (G := G) T m then Classical.choose h else 0
  have hmS_eq (u : {u // u ∈ shellS T j}) {m : ℕ} (hm : m ≤ j) (huA : u.1 ∈ annulus (G := G) T m) : mS u = m := by
    have hex : ∃ m' ≤ j, u.1 ∈ annulus (G := G) T m' := ⟨m, hm, huA⟩
    simp only [mS, hex, ↓reduceDIte]
    exact by_contra fun hne => annulus_disjoint T hne (Classical.choose_spec hex).2 huA
  have hseg : ∀ k ≤ ℓ, ∃ (q : G.Walk u_start.1 (pQ.getVert k).1) (intQ : Finset V),
      intQ.card ≤ 2 * (j - 1) * k ∧ Disjoint intQ used ∧ (∀ x ∈ intQ, x ∉ shellS T j) ∧
      (∀ x ∈ q.support, x ∈ shellS T j ∨ x ∈ intQ) ∧ (∀ e ∈ q.edges, ∃ x ∈ intQ, x ∈ e) ∧
      q.length % 2 = (mS u_start + mS (pQ.getVert k) + k) % 2 := fun k => by
    induction k with
    | zero =>
      intro _
      let q0 : G.Walk u_start.1 (pQ.getVert 0).1 := Walk.nil.copy rfl (congrArg Subtype.val (Walk.getVert_zero pQ).symm)
      exact ⟨q0, ∅, by simp, Finset.disjoint_empty_left _, by simp,
        fun x hx => Or.inl ((by simpa [q0, Walk.support_copy] using hx : x = u_start.1) ▸ u_start.2),
        fun e he => by simp [q0, Walk.edges_copy] at he, by simp [q0, Walk.getVert_zero]; omega⟩
    | succ k ih =>
      intro hkle
      obtain ⟨q, intQ, hcard, hdisj, hnotS, hsupp, hedg, hpar⟩ := ih (by omega)
      let u1 := pQ.getVert k; let u2 := pQ.getVert (k + 1)
      obtain ⟨ab, hab, hdisj_ab⟩ := (Walk.adj_getVert_succ pQ (show k < pQ.length by omega)).2
      let B (i : Fin (M + 1)) := sc.intVerts (ab i).1 ∪ sc.intVerts (ab i).2
      have hlt : (used ∪ intQ).card < M + 1 := by
        have := Finset.card_union_le used intQ
        have := Nat.mul_le_mul_left (2 * (j - 1)) (show k ≤ ℓ by omega); omega
      obtain ⟨idx, hidx⟩ := pigeonhole_disjoint_finsets B (used ∪ intQ) hdisj_ab hlt
      let a := (ab idx).1; let b := (ab idx).2
      obtain ⟨qraw, hqrl, hqrs, hqre⟩ := sc.bridgeWalk (hab idx).2.2.2.2
      let qstep : G.Walk u1.1 u2.1 := qraw.copy (hab idx).2.2.1 (hab idx).2.2.2.1
      have hm1 : mS u1 = sc.mU a := hmS_eq u1 (by have := (sc.hspec a).2.1; omega)
        (by have h0 := (sc.hspec a).2.2.2.2.1 0 (Nat.zero_le _); simpa [Walk.getVert_zero, a, (hab idx).2.2.1] using h0)
      have hm2 : mS u2 = sc.mU b := hmS_eq u2 (by have := (sc.hspec b).2.1; omega)
        (by have h0 := (sc.hspec b).2.2.2.2.1 0 (Nat.zero_le _); simpa [Walk.getVert_zero, b, (hab idx).2.2.2.1] using h0)
      have hBcard : (B idx).card ≤ 2 * (j - 1) := (Finset.card_union_le _ _).trans
        (by have h1 := sc.intVerts_card a; have h2 := sc.intVerts_card b; dsimp only [a, b] at h1 h2; omega)
      refine ⟨q.append qstep, intQ ∪ B idx,
        (Finset.card_union_le _ _).trans (by nlinarith),
        Finset.disjoint_union_left.mpr ⟨hdisj, (Finset.disjoint_union_right.mp hidx).1⟩,
        fun x hx => (Finset.mem_union.mp hx).elim (hnotS x) (fun h => (Finset.mem_union.mp h).elim (sc.intVerts_notS _) (sc.intVerts_notS _)),
        fun x hx => (mem_supp_append hx).elim (fun h => (hsupp x h).imp_right (Finset.mem_union_left _)) (fun h => by
          rcases hqrs x (by simpa [qstep, Walk.support_copy] using h) with e | e | hB
          · exact Or.inl (e ▸ (hab idx).2.2.1 ▸ u1.2)
          · exact Or.inl (e ▸ (hab idx).2.2.2.1 ▸ u2.2)
          · exact Or.inr (Finset.mem_union_right _ hB)),
        fun e he => by
          rw [Walk.edges_append, List.mem_append] at he
          rcases he with h1 | h2
          · obtain ⟨x, hx, hxe⟩ := hedg e h1; exact ⟨x, Finset.mem_union_left _ hx, hxe⟩
          · obtain ⟨x, hx, hxe⟩ := hqre e (by simpa [qstep, Walk.edges_copy] using h2)
            exact ⟨x, Finset.mem_union_right _ hx, hxe⟩,
        by
          have : mS u1 ≤ j := hm1 ▸ (sc.hspec a).2.1.le
          have : mS u2 ≤ j := hm2 ▸ (sc.hspec b).2.1.le
          have hql : qstep.length = (j - mS u1) + 1 + (j - mS u2) := by simp [qstep, hqrl, hm1, hm2, a, b]
          rw [Walk.length_append, hql]; dsimp only [u1, u2] at *; omega⟩
  obtain ⟨q, intQ, hcard, hdisj, hnotS, hsupp, hedg, hpar⟩ := hseg ℓ le_rfl
  have hend : pQ.getVert ℓ = u_start := hplen ▸ Walk.getVert_length pQ
  let qcl : G.Walk u_start.1 u_start.1 := q.copy rfl (congrArg Subtype.val hend)
  obtain ⟨r, hr⟩ := hℓ_odd
  refine ⟨qcl, intQ, ⟨q.length / 2, by rw [Walk.length_copy]; rw [congrArg mS hend] at hpar; omega⟩,
    hcard, hdisj, hnotS, fun x hx => hsupp x (by simpa [qcl, Walk.support_copy] using hx),
    fun e he => hedg e (by simpa [qcl, Walk.edges_copy] using he)⟩

lemma qs_colorable_two [DecidableEq V]
    (hG : ∀ n : ℕ, (maxSubgraphEdgeDistToBipartite G n : ℝ) ≤ (n : ℝ).sqrt)
    {T : ℕ → Finset V} {j : ℕ} (sc : StepChoice G T j) (Aclean : Set V) (hj : 2 ≤ j) :
    (auxGraphQS sc Aclean (6 * j ^ 2 * (shellS T j).card ^ 2 + 1)).Colorable 2 := by
  classical
  let s := (shellS T j).card; let M := 6 * j ^ 2 * s ^ 2 + 1
  refine col2_of_no_odd_walk fun u0 p hp => ?_
  obtain ⟨ℓ, u_start, pQ, hℓ_odd, hplen, hℓ_ge3, hdist⟩ := exists_shortest_odd_walk_distinct ⟨u0, p, hp⟩
  have hℓ_le_s : ℓ ≤ s := by
    have := Fintype.card_le_of_injective (fun i : Fin ℓ => pQ.getVert i.1) fun a b hab => by_contra fun hne =>
      (lt_or_gt_of_ne (fun h => hne (Fin.ext h))).elim (fun h => hdist _ _ h b.isLt hab) (fun h => hdist _ _ h a.isLt hab.symm)
    simpa [s, Fintype.card_coe] using this
  let t := 3 * j * s
  have hiter : ∀ r ≤ t, ∃ (w : Fin r → Σ v : V, G.Walk v v) (intR : Fin r → Finset V),
      (∀ i, Odd (w i).2.length) ∧ (∀ i, (intR i).card ≤ 2 * (j - 1) * ℓ) ∧
      (∀ i1 i2, i1 ≠ i2 → Disjoint (intR i1) (intR i2)) ∧ (∀ i, ∀ x ∈ intR i, x ∉ shellS T j) ∧
      (∀ i, ∀ x ∈ (w i).2.support, x ∈ shellS T j ∨ x ∈ intR i) ∧ (∀ i, ∀ e ∈ (w i).2.edges, ∃ x ∈ intR i, x ∈ e) := fun r => by
    induction r with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨w, intR, hodd, hcard, hdisj, hnotS, hsupp, hedg⟩ := ih (by omega)
      let used := Finset.univ.biUnion intR
      have hused_lt : used.card + 2 * (j - 1) * ℓ < M + 1 := by
        have h1 : used.card ≤ r * (2 * (j - 1) * ℓ) :=
          Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => hcard i).trans (by simp))
        have h2 : (r + 1) * (2 * (j - 1) * ℓ) ≤ t * (2 * j * s) :=
          Nat.mul_le_mul hr (Nat.mul_le_mul (show 2 * (j - 1) ≤ 2 * j by omega) hℓ_le_s)
        have h3 : t * (2 * j * s) = 6 * j ^ 2 * s ^ 2 := by dsimp [t]; ring
        dsimp [M]; nlinarith
      obtain ⟨q, intQ, hq_odd, hq_card, hq_disj, hq_notS, hq_supp, hq_edg⟩ :=
        qs_lift_one_cycle sc Aclean M pQ hℓ_odd hplen used hused_lt
      let w' : Fin (r + 1) → Σ v : V, G.Walk v v := fun i => if h : i.1 < r then w ⟨i.1, h⟩ else ⟨u_start.1, q⟩
      let intR' : Fin (r + 1) → Finset V := fun i => if h : i.1 < r then intR ⟨i.1, h⟩ else intQ
      have hw'_lt : ∀ i (h : i.1 < r), w' i = w ⟨i.1, h⟩ := fun _ h => dif_pos h
      have hw'_ge : ∀ i (h : ¬ i.1 < r), w' i = ⟨u_start.1, q⟩ := fun _ h => dif_neg h
      have hi'_lt : ∀ i (h : i.1 < r), intR' i = intR ⟨i.1, h⟩ := fun _ h => dif_pos h
      have hi'_ge : ∀ i (h : ¬ i.1 < r), intR' i = intQ := fun _ h => dif_neg h
      refine ⟨w', intR',
        fun i => by by_cases h : i.1 < r
                    · rw [hw'_lt i h]; exact hodd _
                    · rw [hw'_ge i h]; exact hq_odd,
        fun i => by by_cases h : i.1 < r
                    · rw [hi'_lt i h]; exact hcard _
                    · rw [hi'_ge i h]; exact hq_card,
        fun i1 i2 hne => by
          by_cases h1 : i1.1 < r <;> by_cases h2 : i2.1 < r
          · rw [hi'_lt i1 h1, hi'_lt i2 h2]; exact hdisj _ _ fun h => hne (Fin.ext (Fin.mk.inj h))
          · rw [hi'_lt i1 h1, hi'_ge i2 h2]; exact Disjoint.mono_left (Finset.subset_biUnion_of_mem intR (Finset.mem_univ _)) hq_disj.symm
          · rw [hi'_ge i1 h1, hi'_lt i2 h2]; exact Disjoint.mono_right (Finset.subset_biUnion_of_mem intR (Finset.mem_univ _)) hq_disj
          · exact (hne (Fin.ext (by omega))).elim,
        fun i => by by_cases h : i.1 < r
                    · rw [hi'_lt i h]; exact hnotS _
                    · rw [hi'_ge i h]; exact hq_notS,
        fun i => by by_cases h : i.1 < r
                    · rw [hw'_lt i h, hi'_lt i h]; exact hsupp _
                    · rw [hw'_ge i h, hi'_ge i h]; exact hq_supp,
        fun i => by by_cases h : i.1 < r
                    · rw [hw'_lt i h, hi'_lt i h]; exact hedg _
                    · rw [hw'_ge i h, hi'_ge i h]; exact hq_edg⟩
  obtain ⟨w, intR, hodd, hcard, hdisj, hnotS, hsupp, hedg⟩ := hiter t le_rfl
  let Uall := shellS T j ∪ Finset.univ.biUnion intR
  have hUcard : Uall.card < t ^ 2 := by
    have h1 : Uall.card ≤ s + t * (2 * (j - 1) * ℓ) := (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => hcard i).trans (by simp))) s)
    have h2 : t * (2 * (j - 1) * ℓ) ≤ 6 * j ^ 2 * s ^ 2 :=
      (Nat.mul_le_mul_left t (Nat.mul_le_mul (show 2 * (j - 1) ≤ 2 * j by omega) hℓ_le_s)).trans_eq (by dsimp [t]; ring)
    have h3 : t ^ 2 = 9 * j ^ 2 * s ^ 2 := by dsimp [t]; ring
    have hs3 : 3 ≤ s := hℓ_ge3.trans hℓ_le_s
    have hs_lt : s < 3 * j ^ 2 * s ^ 2 := by
      have : s ^ 2 ≤ 3 * j ^ 2 * s ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
      nlinarith
    have hsum : 3 * j ^ 2 * s ^ 2 + 6 * j ^ 2 * s ^ 2 = 9 * j ^ 2 * s ^ 2 := by ring
    omega
  have hsq := disjoint_odd_walks_sq_le hG Uall w hodd
    (fun i z hz => (hsupp i z hz).elim (Finset.mem_union_left _)
      (fun h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)))
    (fun i1 i2 hne e he1 he2 => by
      obtain ⟨x, hx1, hxe⟩ := hedg i1 e he1
      have hx2 : x ∈ (w i2).2.support := by
        induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact Walk.fst_mem_support_of_mem_edges _ he2
        · exact Walk.snd_mem_support_of_mem_edges _ he2
      exact (hsupp i2 x hx2).elim (hnotS i1 x hx1) (Finset.disjoint_left.mp (hdisj i1 i2 hne) hx1))
  omega

lemma exists_piece2_bip [DecidableEq V]
    (hG : ∀ n : ℕ, (maxSubgraphEdgeDistToBipartite G n : ℝ) ≤ (n : ℝ).sqrt)
    {T : ℕ → Finset V} {j : ℕ} (sc : StepChoice G T j)
    (hT_card : ∀ k, (T k).card ≤ (scaleL k) ^ 2) (hj : 2 ≤ j) (Aclean : Set V)
    (hAclean_sub : Aclean ⊆ annulusPrime G T j)
    (hclean_indep : ∀ a b : {x // x ∈ annulusPrime G T j}, a.1 ∈ Aclean → b.1 ∈ Aclean → sc.u0 a = sc.u0 b → ¬ G.Adj a.1 b.1) :
    ∃ Y : Finset V, (∀ z ∈ Y, z ∉ shellS T j) ∧ Y.card ≤ 256 * j ^ 3 * (scaleL (j - 1)) ^ 8 ∧
      (G.induce (Aclean \ {v : V | ∃ hv : v ∈ annulusPrime G T j, ∃ z ∈ Y, z ∈ sc.intVerts ⟨v, hv⟩})).Colorable 2 := by
  classical
  let L := scaleL (j - 1); let s := (shellS T j).card; let M := 6 * j ^ 2 * s ^ 2 + 1
  have hS_card : s ≤ 2 * L ^ 2 := shellS_card_le T hT_card hj
  have hpk (uw : V × V) := exists_max_disj_packing
    (fun ab : {x // x ∈ annulusPrime G T j} × {x // x ∈ annulusPrime G T j} =>
      ab.1.1 ∈ Aclean ∧ ab.2.1 ∈ Aclean ∧ sc.u0 ab.1 = uw.1 ∧ sc.u0 ab.2 = uw.2 ∧ G.Adj ab.1.1 ab.2.1)
    (fun ab => sc.intVerts ab.1 ∪ sc.intVerts ab.2) (M + 1)
  let mP (uw) := Classical.choose (hpk uw)
  let fP (uw) := Classical.choose (Classical.choose_spec (hpk uw))
  have hfP (uw) := Classical.choose_spec (Classical.choose_spec (hpk uw))
  let Ypair (uw : V × V) : Finset V :=
    if mP uw < M + 1 then Finset.univ.biUnion fun i : Fin (mP uw) => sc.intVerts (fP uw i).1 ∪ sc.intVerts (fP uw i).2 else ∅
  let Y : Finset V := (shellS T j ×ˢ shellS T j).biUnion Ypair
  refine ⟨Y, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨uw, _, hzuw⟩ := Finset.mem_biUnion.mp hz
    dsimp only [Ypair] at hzuw; split_ifs at hzuw
    · obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hzuw
      exact (Finset.mem_union.mp hzi).elim (sc.intVerts_notS _) (sc.intVerts_notS _)
    · simp at hzuw
  · have hYp (uw) : (Ypair uw).card ≤ 2 * (j - 1) * M := by
      dsimp only [Ypair]; split_ifs with hlt
      · calc _ ≤ ∑ i : Fin (mP uw), (sc.intVerts (fP uw i).1 ∪ sc.intVerts (fP uw i).2).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin (mP uw), (2 * (j - 1)) := Finset.sum_le_sum fun i _ =>
              (Finset.card_union_le _ _).trans (by have := sc.intVerts_card (fP uw i).1; have := sc.intVerts_card (fP uw i).2; omega)
          _ = mP uw * (2 * (j - 1)) := by simp
          _ ≤ M * (2 * (j - 1)) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (j - 1) * M := by ring
      · simp
    calc Y.card ≤ ∑ uw ∈ shellS T j ×ˢ shellS T j, (Ypair uw).card := Finset.card_biUnion_le
      _ ≤ ∑ _uw ∈ shellS T j ×ˢ shellS T j, (2 * (j - 1) * M) := Finset.sum_le_sum fun uw _ => hYp uw
      _ = s ^ 2 * (2 * (j - 1) * M) := by simp [s, sq]
      _ ≤ 256 * j ^ 3 * L ^ 8 := by
        rcases Nat.eq_zero_or_pos s with hs0 | hspos
        · simp [hs0]
        · have hM : M ≤ 7 * j ^ 2 * s ^ 2 := by dsimp [M]; nlinarith [Nat.mul_pos (by positivity : 0 < j ^ 2) (by positivity : 0 < s ^ 2)]
          have hs4 : s ^ 4 ≤ 16 * L ^ 8 := (Nat.pow_le_pow_left hS_card 4).trans_eq (by ring)
          calc s ^ 2 * (2 * (j - 1) * M) ≤ s ^ 2 * (2 * j * (7 * j ^ 2 * s ^ 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hM)
            _ = 14 * j ^ 3 * s ^ 4 := by ring
            _ ≤ 14 * j ^ 3 * (16 * L ^ 8) := Nat.mul_le_mul_left _ hs4
            _ = 224 * (j ^ 3 * L ^ 8) := by ring
            _ ≤ 256 * (j ^ 3 * L ^ 8) := Nat.mul_le_mul_right _ (by omega)
            _ = 256 * j ^ 3 * L ^ 8 := by ring
  · obtain ⟨cQ⟩ := qs_colorable_two hG sc Aclean hj
    refine ⟨Coloring.mk (fun v => cQ ⟨sc.u0 ⟨v.1, hAclean_sub v.2.1⟩, (sc.hspec ⟨v.1, hAclean_sub v.2.1⟩).2.2.1⟩) fun {a b} hab => ?_⟩
    let a' : {x // x ∈ annulusPrime G T j} := ⟨a.1, hAclean_sub a.2.1⟩
    let b' : {x // x ∈ annulusPrime G T j} := ⟨b.1, hAclean_sub b.2.1⟩
    let uw : V × V := (sc.u0 a', sc.u0 b')
    have huw : uw ∈ shellS T j ×ˢ shellS T j := Finset.mem_product.mpr ⟨(sc.hspec a').2.2.1, (sc.hspec b').2.2.1⟩
    have hm_eq : mP uw = M + 1 := by
      have hle : mP uw ≤ M + 1 := (hfP uw).1
      by_contra hne
      have hlt : mP uw < M + 1 := by omega
      have hYp_eq : Ypair uw = Finset.univ.biUnion fun i : Fin (mP uw) => sc.intVerts (fP uw i).1 ∪ sc.intVerts (fP uw i).2 := by
        simp only [Ypair, hlt, ↓reduceIte]
      refine (hfP uw).2.2.2 hlt (a', b') ⟨a.2.1, b.2.1, rfl, rfl, hab⟩ (hYp_eq ▸ ?_)
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun z hza hzy =>
        a.2.2 ⟨a'.2, z, Finset.mem_biUnion.mpr ⟨uw, huw, hzy⟩, hza⟩,
        Finset.disjoint_left.mpr fun z hzb hzy => b.2.2 ⟨b'.2, z, Finset.mem_biUnion.mpr ⟨uw, huw, hzy⟩, hzb⟩⟩
    have hcast : ∀ i : Fin (M + 1), i.1 < mP uw := fun i => by rw [hm_eq]; exact i.2
    exact cQ.valid ⟨fun h => hclean_indep a' b' a.2.1 b.2.1 (congrArg Subtype.val h) hab,
      ⟨fun i => fP uw ⟨i.1, hcast i⟩, fun i => (hfP uw).2.1 _,
       fun i1 i2 h => (hfP uw).2.2.1 _ _ (fun e => h (Fin.ext (Fin.mk.inj e)))⟩⟩

lemma annulus_colorable_116
    (hG : ∀ n : ℕ, (maxSubgraphEdgeDistToBipartite G n : ℝ) ≤ (n : ℝ).sqrt)
    (T : ℕ → Finset V) (hT_card : ∀ k, (T k).card ≤ (scaleL k) ^ 2)
    (hT_hit : ∀ k v (p : G.Walk v v), Odd p.length → p.length ≤ scaleL k → ∃ x ∈ p.support, x ∈ T k)
    {j : ℕ} (hj : 2 ≤ j) : (G.induce (annulus (G := G) T j)).Colorable 116 := by
  classical
  let sc := mkStepChoice (G := G) T hj
  let A0 := annulus (G := G) T j ∩ (T j : Set V)
  obtain ⟨X, hX_notS, hX_card, hclean_indep⟩ := exists_piece1_clean hG sc hT_card hj
  let AX : Set V := {v : V | ∃ hv : v ∈ annulusPrime G T j, ∃ z ∈ X, z ∈ sc.intVerts ⟨v, hv⟩}
  let Aclean := annulusPrime G T j \ AX
  obtain ⟨Y, hY_notS, hY_card, hAbip⟩ := exists_piece2_bip hG sc hT_card hj Aclean Set.sdiff_subset
    (fun a b ha hb => hclean_indep a b ha.2 hb.2)
  let AY : Set V := {v : V | ∃ hv : v ∈ annulusPrime G T j, ∃ z ∈ Y, z ∈ sc.intVerts ⟨v, hv⟩}
  refine col_subset (fun x hx => ?_) (col_union (col_union (col_union
    (piece0_colorable_38 T hT_card hT_hit hj) (quotient_colorable_38 sc hT_hit hj X hX_notS hX_card))
    (quotient_colorable_38 sc hT_hit hj Y hY_notS hY_card)) hAbip)
  by_cases hT : x ∈ T j
  · exact Or.inl (Or.inl (Or.inl ⟨hx, hT⟩))
  · by_cases hX : x ∈ AX
    · exact Or.inl (Or.inl (Or.inr hX))
    · by_cases hY : x ∈ AY
      · exact Or.inl (Or.inr hY)
      · exact Or.inr ⟨⟨⟨hx, hT⟩, hX⟩, hY⟩

lemma finite_chromatic_of_sqrt_bound
    (hG : ∀ n : ℕ, (maxSubgraphEdgeDistToBipartite G n : ℝ) ≤ (n : ℝ).sqrt) :
    ∃ K : ℕ, G.Colorable K := by
  classical
  let T (k) := Classical.choose (exists_odd_walk_transversal hG (scaleL k))
  have hT_card (k) := (Classical.choose_spec (exists_odd_walk_transversal hG (scaleL k))).1
  have hT_hit (k) := (Classical.choose_spec (exists_odd_walk_transversal hG (scaleL k))).2
  let Vhi := ⋃ i : ℕ, annulus (G := G) T (i + 2)
  have hVhi : (G.induce Vhi).Colorable (116 + 116) := col_iUnion_parity _
    (fun i => annulus_colorable_116 hG T hT_card hT_hit (by omega))
    (fun _ _ hab _ hx _ hy => annulus_no_skip T (by omega) hx hy)
  let Vrest := (⋃ j : ℕ, shells (G := G) T j)ᶜ
  have hVrest : (G.induce Vrest).Colorable 2 := col2_of_no_odd_walk fun v p hp => by
    let pG := walkMap p
    have hle : pG.length ≤ scaleL (pG.length + 1) :=
      (le_of_lt Nat.lt_two_pow_self).trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans
        (Nat.le_self_pow (by norm_num) _))
    obtain ⟨x, hxs, hxT⟩ := hT_hit (pG.length + 1) v.1 pG (by rw [walkMap_len]; exact hp) hle
    exact walkMap_supp p hxs (Set.mem_iUnion.mpr ⟨pG.length + 1,
      (mem_shells_iff T (pG.length + 1) x).mpr ⟨pG.length + 1, by omega, le_rfl, x, hxT, .nil, by simp⟩⟩)
  have hcov : (Set.univ : Set V) ⊆ (T 1 : Set V) ∪ (Vhi ∪ Vrest) := fun v _ => by
    by_cases hm : v ∈ ⋃ j : ℕ, shells (G := G) T j
    · have hex : ∃ j, v ∈ shells (G := G) T j := Set.mem_iUnion.mp hm
      let jmin := Nat.find hex
      have hjmin : v ∈ shells (G := G) T jmin := Nat.find_spec hex
      have hpos : 1 ≤ jmin := by_contra fun h => by
        have hj0 : jmin = 0 := by omega
        rw [hj0] at hjmin; exact hjmin
      rcases eq_or_lt_of_le hpos with h1 | hge2
      · exact Or.inl (by simpa [shells] using (h1 ▸ hjmin : v ∈ shells (G := G) T 1))
      · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨jmin - 2, by
          rw [show jmin - 2 + 2 = jmin by omega]; exact ⟨hjmin, Nat.find_min hex (by omega)⟩⟩))
    · exact Or.inr (Or.inr hm)
  obtain ⟨c⟩ := col_subset hcov (col_union (col_finset (T 1)) (col_union hVhi hVrest))
  exact ⟨(T 1).card + ((116 + 116) + 2), ⟨Coloring.mk (fun v => c ⟨v, trivial⟩) (fun h => c.valid h)⟩⟩

end ShellDecomposition

end OMA.DisproofErdos74Sqrt

theorem OMA.disproof : ¬ (type_of% @Erdos74.erdos_74.variants.sqrt) := by
  rintro ⟨V, G, hchi, hG⟩
  obtain ⟨K, hcol⟩ := OMA.DisproofErdos74Sqrt.finite_chromatic_of_sqrt_bound hG
  have hle := hcol.chromaticNumber_le; rw [hchi] at hle
  exact not_le_of_gt (WithTop.coe_lt_top K) hle
