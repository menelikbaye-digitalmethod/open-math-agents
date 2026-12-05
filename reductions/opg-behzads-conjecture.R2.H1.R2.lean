import OMAReductions.R_opg_behzads_conjecture_R2
import Mathlib

/-!
# Reduction R2 of `opg-behzads-conjecture.R2.H1` (`3 ≤ Δ ≤ 5`)

Reduces the `3 ≤ Δ ≤ 5` case of Behzad's Total Colouring Conjecture (`IsTotalColoring`) to three
balanced hypotheses that each admit self-contained proofs under the 512 KiB file limit:
* `H1`: `3 ≤ Δ ≤ 4` total colouring (Rosenfeld 1971, Vijayaditya 1971, Kostochka 1977) and
  Kostochka's Section 6 reduction of a `Δ = 5` counterexample to a 5-regular loopless multigraph
  whose support has a perfect matching;
* `H2`: Kostochka's Section 5 three-colour palette lemma for pairs of max-degree-2 simple graphs
  `(S, F)` avoiding the marked square obstruction;
* `H3`: Kostochka's Section 4 discharging transfer showing any uncolourable 5-regular matched
  multigraph yields either a failed degree-≤2 path/cycle decomposition or a failed `(S, F)` palette.

Inside `main`, this file proves the full path/cycle decomposition theorem for finite loopless
multigraphs of maximum degree at most 2 (handling doubled edges as length-2 cycles) inline,
eliminating the first disjunct of `H3` directly.
-/

namespace OMA.R_opg_behzads_conjecture_R2_H1_R2

open SimpleGraph OMA.S_opg_behzads_conjecture
open scoped Classical BigOperators

/-- Total colouring for `3 ≤ Δ ≤ 4` and Kostochka's reduction of `Δ = 5` counterexamples
to 5-regular loopless multigraphs whose support has a perfect matching. -/
def H1 : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → G.maxDegree ≤ 4 →
      ∃ (cv : V → Fin (G.maxDegree + 2)) (ce : G.edgeSet → Fin (G.maxDegree + 2)),
        IsTotalColoring G cv ce) ∧
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 5 → ¬ (∃ (cv : V → Fin 7) (ce : G.edgeSet → Fin 7), IsTotalColoring G cv ce) →
    ∃ (W : Type) (_ : Fintype W) (A : SimpleGraph W) (mult : W → W → ℕ),
      (∀ x y, mult x y = mult y x) ∧ (∀ x, mult x x = 0) ∧
      (∀ x, ∑ y, mult x y = 5) ∧ (∀ x y, A.Adj x y ↔ 0 < mult x y) ∧
      (∃ M : A.Subgraph, M.IsPerfectMatching) ∧
      ¬ ∃ (vc : W → Fin 7) (ec : W → W → Finset (Fin 7)),
        (∀ x y, ec x y = ec y x) ∧ (∀ x y, (ec x y).card = mult x y) ∧
        (∀ x y, A.Adj x y → vc x ≠ vc y) ∧ (∀ x y, vc x ∉ ec x y) ∧
        (∀ x y z, y ≠ z → Disjoint (ec x y) (ec x z)))

/-- A common three-color palette for the vertices of `S` and edges of `F`,
with incident colors excluded at the marked vertices. -/
def H2 : Prop :=
  ∀ (U : Type) [Fintype U] (S F : SimpleGraph U) (t : U → Bool),
    (∀ v, S.degree v ≤ 2) →
    (∀ v, F.degree v ≤ 2) →
    (∀ x y, F.Adj x y → t x = true → t y = true → S.Adj x y) →
    (∀ x y z, x ≠ z → F.Adj x y → F.Adj y z → ¬ (t x = true ∧ t y = true ∧ t z = true)) →
    (∀ s : Fin 4 ↪ U, (∀ i, t (s i) = true) → (∀ i, S.Adj (s i) (s (i+1))) →
      (∀ i, F.Adj (s i) (s (i+1)) ∨ F.Adj (s i) (s (i+3))) →
      ∀ x y, t x = false → t y = false → F.Adj (s 0) x → F.Adj (s 2) x →
        F.Adj (s 1) y → F.Adj (s 3) y → False) →
    ∃ (c : U → Fin 3) (h : F.edgeSet → Fin 3),
      (∀ x y, S.Adj x y → c x ≠ c y) ∧
      (∀ e f, e ≠ f → (∃ v : U, v ∈ e.val ∧ v ∈ f.val) → h e ≠ h f) ∧
      (∀ v e, t v = true → v ∈ e.val → h e ≠ c v)

/-- A counterexample to seven-total-coloring of a 5-regular matched multigraph yields
a failed degree-≤2 row decomposition on its vertex set or a failed palette on `Sym2 W`. -/
def H3 : Prop :=
  ∀ (W : Type) [Fintype W] (A : SimpleGraph W) (mult : W → W → ℕ),
    (∀ x y, mult x y = mult y x) → (∀ x, mult x x = 0) →
    (∀ x, ∑ y, mult x y = 5) → (∀ x y, A.Adj x y ↔ 0 < mult x y) →
    (∃ M : A.Subgraph, M.IsPerfectMatching) →
    ¬ (∃ (vc : W → Fin 7) (ec : W → W → Finset (Fin 7)),
        (∀ x y, ec x y = ec y x) ∧ (∀ x y, (ec x y).card = mult x y) ∧
        (∀ x y, A.Adj x y → vc x ≠ vc y) ∧ (∀ x y, vc x ∉ ec x y) ∧
        (∀ x y z, y ≠ z → Disjoint (ec x y) (ec x z))) →
    (∃ k : W → W → ℕ, (∀ x y, k x y = k y x) ∧ (∀ x, k x x = 0) ∧
      (∀ x, ∑ y, k x y ≤ 2) ∧ ¬ (
        let row (l : List W) (c : Bool) (x y : W) :=
          if ∃ i : Fin l.length, (c = true ∨ i.val + 1 < l.length) ∧
            s(x,y) = s(l[i.val],l[(i.val+1)%l.length]'(Nat.mod_lt _ (Fin.pos i)))
          then (if c = true ∧ l.length = 2 then 2 else 1) else 0
        ∃ P : List (List W × Bool), (P.map (fun p => p.1.toFinset)).Pairwise Disjoint ∧
          (∀ x, ∃ p ∈ P, x ∈ p.1) ∧ ∀ p ∈ P, p.1.Nodup ∧ p.1 ≠ [] ∧
            ∀ x ∈ p.1, ∀ y, k x y = row p.1 p.2 x y)) ∨ (
      let U := Sym2 W
      ∃ (S F : SimpleGraph U) (t : U → Bool),
        (∀ v, S.degree v ≤ 2) ∧
        (∀ v, F.degree v ≤ 2) ∧
        (∀ x y, F.Adj x y → t x = true → t y = true → S.Adj x y) ∧
        (∀ x y z, x ≠ z → F.Adj x y → F.Adj y z → ¬ (t x = true ∧ t y = true ∧ t z = true)) ∧
        (∀ s : Fin 4 ↪ U, (∀ i, t (s i) = true) → (∀ i, S.Adj (s i) (s (i+1))) →
        (∀ i, F.Adj (s i) (s (i+1)) ∨ F.Adj (s i) (s (i+3))) →
        ∀ x y, t x = false → t y = false → F.Adj (s 0) x → F.Adj (s 2) x →
          F.Adj (s 1) y → F.Adj (s 3) y → False) ∧
        ¬ ∃ (c : U → Fin 3) (h : F.edgeSet → Fin 3),
        (∀ x y, S.Adj x y → c x ≠ c y) ∧
        (∀ e f, e ≠ f → (∃ v : U, v ∈ e.val ∧ v ∈ f.val) → h e ≠ h f) ∧
        (∀ v e, t v = true → v ∈ e.val → h e ≠ c v))

section Helpers

private lemma exists_path_row {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hconn : G.Connected)
    (hforest : G.IsAcyclic) (hd : ∀ w, G.degree w ≤ 2) :
    ∃ l : List W, l.Nodup ∧ l ≠ [] ∧ (∀ x, x ∈ l) ∧
      ∀ x y, G.Adj x y ↔ ∃ i : Fin l.length, i.val + 1 < l.length ∧
        s(x,y) = s(l[i.val], l[(i.val+1)%l.length]'(Nat.mod_lt _ (Fin.pos i))) := by
  classical
  let : Nonempty W := hconn.nonempty
  obtain ⟨u, v, p, hp, longest⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have closed : ∀ x y, x ∈ p.support → G.Adj x y → y ∈ p.support := by
    intro x y hx hxy
    by_contra hy
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hz : i = 0
    · subst i
      rw [Walk.getVert_zero] at hxy
      have h := longest y v (.cons hxy.symm p) (hp.cons hy)
      simp at h
    by_cases hlast : i = p.length
    · subst i
      rw [Walk.getVert_length] at hxy
      have hy' : y ∉ p.reverse.support := by simpa using hy
      have h := longest y u (.cons hxy.symm p.reverse) (hp.reverse.cons hy')
      simp at h
    have cardInternal := hp.ncard_neighborSet_toSubgraph_internal_eq_two hz (by omega : i < p.length)
    have sub : p.toSubgraph.neighborSet (p.getVert i) ⊆ G.neighborSet (p.getVert i) :=
      fun _ hz => p.toSubgraph.adj_sub hz
    have card : (G.neighborSet (p.getVert i)).ncard ≤ 2 := by
      simpa [Set.ncard_eq_toFinset_card', SimpleGraph.degree, SimpleGraph.neighborFinset] using hd (p.getVert i)
    have hsets := Set.eq_of_subset_of_ncard_le sub (card.trans_eq cardInternal.symm)
    have hin : y ∈ p.toSubgraph.neighborSet (p.getVert i) := hsets.symm ▸ (show y ∈ G.neighborSet (p.getVert i) from hxy)
    exact hy (Walk.mem_support_of_adj_toSubgraph hin.symm)
  have transport : ∀ {a b : W} (q : G.Walk a b), a ∈ p.support → b ∈ p.support := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hab q ih => exact fun ha => ih (closed _ _ ha hab)
  have allMem (x : W) : x ∈ p.support :=
    transport (hconn.preconnected u x).some p.start_mem_support
  let inc : p.toSubgraph.coe →g p.toSubgraph.spanningCoe := ⟨Subtype.val, fun h => h⟩
  have onto : Function.Surjective inc :=
    fun x => ⟨⟨x, p.mem_verts_toSubgraph.mpr (allMem x)⟩, rfl⟩
  have hc : p.toSubgraph.spanningCoe.Connected :=
    SimpleGraph.Connected.map inc onto p.toSubgraph_connected
  have tree : G.IsTree := ⟨hconn, hforest⟩
  have subgraph : G ≤ p.toSubgraph.spanningCoe :=
    (SimpleGraph.isTree_iff_minimal_connected.mp tree).2 hc p.toSubgraph.spanningCoe_le
  refine ⟨p.support, hp.support_nodup, p.support_ne_nil, allMem, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨j, hpair, hj⟩ := (p.toSubgraph_adj_iff).mp (subgraph h)
    have hlen := p.length_support
    have hj' : j + 1 < p.support.length := by omega
    refine ⟨⟨j, by omega⟩, hj', ?_⟩
    simpa only [Nat.mod_eq_of_lt hj', Walk.support_getElem_eq_getVert] using hpair.symm
  · rintro ⟨i, hi, hpair⟩
    have hlen := p.length_support
    have hi' : i.val < p.length := by omega
    apply p.toSubgraph.adj_sub
    apply (p.toSubgraph_adj_iff).mpr
    refine ⟨i.val, ?_, hi'⟩
    simpa only [Nat.mod_eq_of_lt hi, Walk.support_getElem_eq_getVert] using hpair.symm

private lemma cycle_row_of_not_acyclic {V : Type} {F : SimpleGraph V} [Fintype V] [DecidableRel F.Adj]
    (hconn : F.Connected) (upper : ∀ x, F.degree x ≤ 2) (hcyc : ¬ F.IsAcyclic) :
    ∃ l : List V, l.Nodup ∧ l ≠ [] ∧ (∀ x, x ∈ l) ∧ 3 ≤ l.length ∧
      ∀ x y, F.Adj x y ↔ ∃ i : Fin l.length,
        s(x, y) = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))) := by
  classical
  obtain ⟨v, p, hp⟩ : ∃ (v : V) (p : F.Walk v v), p.IsCycle := by
    by_contra! ha
    exact hcyc (fun _ w => ha _ w)
  have closed : ∀ x ∈ p.toSubgraph.verts, ∀ y, F.Adj x y → p.toSubgraph.Adj x y := by
    intro x hx y hxy
    have eq : p.toSubgraph.neighborSet x = F.neighborSet x := by
      apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
      rw [hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx)]
      exact (Nat.card_eq_fintype_card.trans (F.card_neighborSet_eq_degree x)).le.trans (upper x)
    change y ∈ p.toSubgraph.neighborSet x
    rw [eq]
    exact hxy
  have spans (x : V) : x ∈ p.toSubgraph.verts :=
    (hconn v x).mem_subgraphVerts closed (p.mem_verts_toSubgraph.mpr p.start_mem_support)
  let l := p.support.dropLast
  have length_eq : l.length = p.length := by simp [l]
  have three : 3 ≤ l.length := length_eq.symm ▸ hp.three_le_length
  have entry (n : ℕ) (h : n < l.length) : l[n] = p.getVert n := by
    simp [l, List.getElem_dropLast, p.support_getElem_eq_getVert]
  have wrap (n : ℕ) (hn : n ≤ l.length) :
      l[n % l.length]'(Nat.mod_lt _ (by omega)) = p.getVert n := by
    rw [entry]
    by_cases he : n = l.length
    · simp [he, length_eq]
    · rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨l, hp.nodup_dropLast_support, ?_, ?_, three, ?_⟩
  · intro he
    simp [he] at three
  · intro x
    obtain ⟨n, hn, hnlen⟩ := Walk.mem_support_iff_exists_getVert.mp
      (p.mem_verts_toSubgraph.mp (spans x))
    have h := wrap n (length_eq.symm ▸ hnlen)
    exact (h.trans hn) ▸ List.getElem_mem (Nat.mod_lt n (show 0 < l.length by omega))
  · intro x y
    constructor
    · intro hxy
      obtain ⟨n, h, hn⟩ := p.toSubgraph_adj_iff.mp (closed x (spans x) y hxy)
      have hi : n < l.length := length_eq.symm ▸ hn
      refine ⟨⟨n, hi⟩, ?_⟩
      change s(x, y) = s(l[n], l[(n + 1) % l.length]'(Nat.mod_lt _ (by omega)))
      rw [entry, wrap (n + 1) (by omega)]
      exact h.symm
    · rintro ⟨i, h⟩
      have hi := i.isLt
      rw [entry, wrap (i.val + 1) (by omega)] at h
      exact (p.toSubgraph_adj_iff.mpr ⟨i.val, h.symm, length_eq ▸ hi⟩).adj_sub

private lemma other_multiplicity_zero {W : Type*} [Fintype W] [DecidableEq W] (k : W → W → ℕ)
    (hdeg : ∀ x, ∑ y, k x y ≤ 2) {x y z : W}
    (hxy : 2 ≤ k x y) (hyz : y ≠ z) : k x z = 0 := by
  have hpair : k x y + k x z ≤ ∑ u, k x u := by
    calc
      k x y + k x z = ∑ u ∈ ({y, z} : Finset W), k x u := by simp [hyz]
      _ ≤ ∑ u, k x u := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
  have := hdeg x
  omega

private lemma double_edge_row {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (k : W → W → ℕ)
    (hsym : ∀ x y, k x y = k y x) (hloop : ∀ x, k x x = 0)
    (hdeg : ∀ x, ∑ y, k x y ≤ 2)
    (hadj : ∀ x y, G.Adj x y ↔ 0 < k x y) (hconn : G.Connected)
    {x y : W} (hdouble : 2 ≤ k x y) :
    ([x,y] : List W).Nodup ∧ (∀ a, a ∈ [x,y]) ∧
      ∀ a b, k a b =
        if ∃ i : Fin ([x,y] : List W).length, (true = true ∨ i.val + 1 < ([x,y] : List W).length) ∧
          s(a,b) = s(([x,y] : List W)[i.val],
            ([x,y] : List W)[(i.val+1)%([x,y] : List W).length]'(Nat.mod_lt _ (Fin.pos i)))
        then (if true = true ∧ ([x,y] : List W).length = 2 then 2 else 1) else 0 := by
  classical
  have hne : x ≠ y := by
    rintro rfl
    simp [hloop] at hdouble
  have hvalue : k x y = 2 := by
    have le : k x y ≤ ∑ z, k x z :=
      Finset.single_le_sum (fun z _ => Nat.zero_le (k x z)) (Finset.mem_univ y)
    exact Nat.le_antisymm (le.trans (hdeg x)) hdouble
  have hrev : k y x = 2 := (hsym y x).trans hvalue
  have closed (a b : W) (ha : a = x ∨ a = y) (hab : G.Adj a b) : b = x ∨ b = y := by
    rcases ha with ha | ha <;> subst a
    · right
      by_contra h
      have hzero := other_multiplicity_zero k hdeg hdouble (Ne.symm h)
      have hpos := (hadj x b).1 hab
      omega
    · left
      by_contra h
      have hzero := other_multiplicity_zero k hdeg (le_of_eq hrev.symm) (Ne.symm h)
      have hpos := (hadj y b).1 hab
      omega
  have transport : ∀ {a b : W} (w : G.Walk a b), a = x ∨ a = y → b = x ∨ b = y := by
    intro a b w
    induction w with
    | nil => exact id
    | cons hab w ih => exact fun ha => ih (closed _ _ ha hab)
  have allPairs (a : W) : a = x ∨ a = y :=
    transport (hconn.preconnected x a).some (Or.inl rfl)
  refine ⟨by simp [hne], fun a => by simpa using allPairs a, ?_⟩
  intro a b
  have iffPair :
      (∃ i : Fin ([x,y] : List W).length, (true = true ∨ i.val + 1 < ([x,y] : List W).length) ∧
        s(a,b) = s(([x,y] : List W)[i.val],
          ([x,y] : List W)[(i.val+1)%([x,y] : List W).length]'(Nat.mod_lt _ (Fin.pos i)))) ↔
        s(a,b) = s(x,y) := by
    constructor
    · rintro ⟨i, _, hi⟩
      change Fin 2 at i
      fin_cases i
      · exact hi
      · norm_num [Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk] at hi ⊢
        tauto
    · intro h
      exact ⟨0, Or.inl rfl, h⟩
  have hrp :
      (if ∃ i : Fin ([x,y] : List W).length, (true = true ∨ i.val + 1 < ([x,y] : List W).length) ∧
          s(a,b) = s(([x,y] : List W)[i.val],
            ([x,y] : List W)[(i.val+1)%([x,y] : List W).length]'(Nat.mod_lt _ (Fin.pos i)))
        then (if true = true ∧ ([x,y] : List W).length = 2 then 2 else 1) else 0) =
      if s(a,b) = s(x,y) then 2 else 0 := by
    split
    next yes =>
      have h := iffPair.mp yes
      rw [if_pos h]
      simp
    next no =>
      have h := mt iffPair.mpr no
      rw [if_neg h]
  rw [hrp]
  rcases allPairs a with ha | ha <;> rcases allPairs b with hb | hb <;> subst a <;> subst b <;>
    simp [hloop, hne, Ne.symm hne, hvalue, hrev, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]

private lemma connected_row {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (k : W → W → ℕ)
    (hsym : ∀ x y, k x y = k y x) (hloop : ∀ x, k x x = 0)
    (hdeg : ∀ x, ∑ y, k x y ≤ 2)
    (hadj : ∀ x y, G.Adj x y ↔ 0 < k x y) (hconn : G.Connected) :
    ∃ (l : List W) (c : Bool), l.Nodup ∧ l ≠ [] ∧ (∀ x, x ∈ l) ∧
      ∀ x y, k x y =
        if ∃ i : Fin l.length, (c = true ∨ i.val + 1 < l.length) ∧
          s(x,y) = s(l[i.val], l[(i.val+1)%l.length]'(Nat.mod_lt _ (Fin.pos i)))
        then (if c = true ∧ l.length = 2 then 2 else 1) else 0 := by
  classical
  by_cases hdbl : ∃ x y, 2 ≤ k x y
  · obtain ⟨x, y, hxy⟩ := hdbl
    obtain ⟨hn, hall, hk⟩ := double_edge_row G k hsym hloop hdeg hadj hconn hxy
    exact ⟨[x,y], true, hn, by simp, hall, hk⟩
  have simple (x y : W) : k x y = if G.Adj x y then 1 else 0 := by
    have hlt : ¬ 2 ≤ k x y := fun h => hdbl ⟨x,y,h⟩
    split_ifs with h
    · have := (hadj x y).1 h
      omega
    · have := mt (hadj x y).2 h
      omega
  have upper (x : W) : G.degree x ≤ 2 := by
    calc
      G.degree x = ∑ _ ∈ G.neighborFinset x, 1 := by simp
      _ ≤ ∑ y ∈ G.neighborFinset x, k x y :=
        Finset.sum_le_sum fun y hy => (hadj x y).1 ((G.mem_neighborFinset x y).mp hy)
      _ ≤ ∑ y, k x y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
      _ ≤ 2 := hdeg x
  by_cases hforest : G.IsAcyclic
  · obtain ⟨l, hn, hne, hall, edges⟩ := exists_path_row G hconn hforest upper
    refine ⟨l, false, hn, hne, hall, ?_⟩
    intro x y
    rw [simple x y]
    simp only [Bool.false_eq_true, false_or, false_and, if_false, ← edges x y]
  · obtain ⟨l, hn, hne, hall, hlen, edges⟩ := cycle_row_of_not_acyclic hconn upper hforest
    refine ⟨l, true, hn, hne, hall, ?_⟩
    intro x y
    rw [simple x y]
    have hlen' : l.length ≠ 2 := by omega
    simp only [eq_self, true_or, true_and, ← edges x y, if_neg hlen']

private lemma deg_le_two_rows {W : Type} [Fintype W] [DecidableEq W] (k : W → W → ℕ)
    (hsym : ∀ x y, k x y = k y x) (hloop : ∀ x, k x x = 0)
    (hdeg : ∀ x, ∑ y, k x y ≤ 2) :
    let row (l : List W) (c : Bool) (x y : W) :=
      if ∃ i : Fin l.length, (c = true ∨ i.val + 1 < l.length) ∧
        s(x,y) = s(l[i.val],l[(i.val+1)%l.length]'(Nat.mod_lt _ (Fin.pos i)))
      then (if c = true ∧ l.length = 2 then 2 else 1) else 0
    ∃ P : List (List W × Bool), (P.map (fun p => p.1.toFinset)).Pairwise Disjoint ∧
      (∀ x, ∃ p ∈ P, x ∈ p.1) ∧ ∀ p ∈ P, p.1.Nodup ∧ p.1 ≠ [] ∧
        ∀ x ∈ p.1, ∀ y, k x y = row p.1 p.2 x y := by
  classical
  intro row
  let G : SimpleGraph W :=
    { Adj := fun x y => 0 < k x y
      symm := ⟨fun x y h => (hsym x y) ▸ h⟩
      loopless := ⟨fun x => by simp [hloop]⟩ }
  have each (C : G.ConnectedComponent) :
      ∃ (l : List W) (b : Bool), l.Nodup ∧ l ≠ [] ∧ (∀ x, x ∈ l ↔ x ∈ C.supp) ∧
        ∀ x ∈ l, ∀ y, k x y = row l b x y := by
    let kC (x y : C.supp) := k x.val y.val
    have upper (x : C.supp) : ∑ y, kC x y ≤ 2 := by
      have splitSum := Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ C.supp) (k x.val)
      have total := hdeg x.val
      change ∑ y : C.supp, k x.val y.val ≤ 2
      have hfirst := (Nat.le_add_right _ _).trans (Nat.le_of_eq splitSum)
      convert hfirst.trans total using 2
    obtain ⟨l, b, hnd, hne, hcover, hval⟩ :=
      connected_row (G.induce C.supp) kC (fun x y => hsym x y) (fun x => hloop x) upper
        (fun _ _ => Iff.rfl) C.connected_toSimpleGraph
    let L := l.map (Subtype.val : C.supp → W)
    have memL (x : W) : x ∈ L ↔ x ∈ C.supp := by
      constructor
      · intro h
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
        exact v.property
      · intro h
        exact List.mem_map.mpr ⟨⟨x,h⟩, hcover _, rfl⟩
    refine ⟨L, b, hnd.map Subtype.val_injective, ?_, memL, ?_⟩
    · exact fun h => hne (List.map_eq_nil_iff.mp h)
    · intro x hx y
      let vx : C.supp := ⟨x, (memL x).mp hx⟩
      by_cases hy : y ∈ C.supp
      · let vy : C.supp := ⟨y, hy⟩
        have hmap : row L b (Subtype.val vx) (Subtype.val vy) =
            if ∃ i : Fin l.length, (b = true ∨ i.val + 1 < l.length) ∧
              s(vx, vy) = s(l[i.val], l[(i.val+1)%l.length]'(Nat.mod_lt _ (Fin.pos i)))
            then (if b = true ∧ l.length = 2 then 2 else 1) else 0 := by
          simp only [row, L, List.length_map, List.getElem_map]
          congr 1
          apply propext
          constructor
          · rintro ⟨i, h1, h2⟩
            refine ⟨⟨i.val, by simpa only [List.length_map] using i.isLt⟩, h1, ?_⟩
            rw [Sym2.eq_iff] at h2 ⊢
            rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨Subtype.val_injective ha, Subtype.val_injective hb⟩
            · exact Or.inr ⟨Subtype.val_injective ha, Subtype.val_injective hb⟩
          · rintro ⟨i, h1, h2⟩
            refine ⟨⟨i.val, by simpa only [List.length_map] using i.isLt⟩, h1, ?_⟩
            rw [Sym2.eq_iff] at h2 ⊢
            rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩
            · exact Or.inr ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩
        exact (hval vx vy).trans hmap.symm
      · have hzero : row L b x y = 0 := by
          dsimp only [row]
          apply if_neg
          rintro ⟨i, _, hi⟩
          rcases Sym2.eq_iff.mp hi with ⟨_, hy'⟩ | ⟨_, hy'⟩ <;>
            exact hy ((memL y).mp (hy' ▸ List.getElem_mem _))
        rw [hzero]
        by_contra hn
        have ha : G.Adj x y := Nat.pos_of_ne_zero hn
        exact hy (C.mem_supp_of_adj_mem_supp ((memL x).mp hx) ha)
  choose l b hnd hne hmem hval using each
  let rowP (C : G.ConnectedComponent) : List W × Bool := (l C, b C)
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let cs := (Finset.univ : Finset G.ConnectedComponent).toList
  refine ⟨cs.map rowP, ?_, ?_, ?_⟩
  · rw [List.map_map, List.pairwise_map]
    refine (Finset.univ.nodup_toList : cs.Nodup).imp ?_
    intro C D hCD
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    apply hCD
    exact ConnectedComponent.eq_of_common_vertex ((hmem C x).mp (List.mem_toFinset.mp hx))
      ((hmem D x).mp (List.mem_toFinset.mp hy))
  · intro x
    let C := G.connectedComponentMk x
    exact ⟨rowP C, List.mem_map.mpr ⟨C, by simp [cs], rfl⟩, (hmem C x).mpr rfl⟩
  · intro p hp
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hnd C, hne C, hval C⟩

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_opg_behzads_conjecture_R2.H1 := by
  classical
  rintro ⟨h34, hred5⟩ hpaint htransfer V _ G _ hlo hhi
  by_cases hle4 : G.maxDegree ≤ 4
  · exact h34 V G hlo hle4
  · have h5 : G.maxDegree = 5 := by omega
    rw [h5]
    by_contra hno
    obtain ⟨W, hfin, A, mult, hsym, hloop, hdeg, hsupp, hmatch, hbad⟩ := hred5 V G h5 hno
    rcases @htransfer W hfin A mult hsym hloop hdeg hsupp hmatch hbad with failed | failed
    · obtain ⟨k, ks, kl, kd, hmiss⟩ := failed
      exact hmiss (@deg_le_two_rows W hfin (Classical.decEq W) k ks kl kd)
    · obtain ⟨S, F, t, sd, fd, hinside, hthree, hsq, hmiss⟩ := failed
      exact hmiss (@hpaint (Sym2 W) _ S F t sd fd hinside hthree hsq)

end OMA.R_opg_behzads_conjecture_R2_H1_R2
