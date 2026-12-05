import OMAReductions.R_Erdos23_erdos_23_R2

/-!
Erdos 23, middle density range: independent-set cuts and the Andrasfai-Erdos-Sos barrier.

Reduction of `Erdos23.erdos_23.R2.H1` (a maximal triangle-free graph on `5n` vertices with
`2 n^2 ≤ e < 5 n^2` edges has a vertex partition with at most `n^2` same-side edges).

Proved here, unconditionally:
1. Independent-set cut: for an independent set `S`, the same-side edges of the partition
   into `S` and its complement number at most `e - ∑ u ∈ S, deg u`. So only graphs in which
   every independent set has `n^2 + ∑ u ∈ S, deg u < e` remain (this contains the
   neighbourhood cuts of Erdos-Faudree-Pach-Spencer and all bipartite graphs).
2. Andrasfai-Erdos-Sos: if every degree exceeds `2n = 2N/5` the graph is bipartite and
   the cut is perfect. So only graphs with a vertex of degree at most `2n` remain.
3. Three-colour cut: a properly three-coloured graph has a cut with at most `e / 3`
   same-side edges, which settles `e ≤ 3 n^2 + 2`.

The two hypotheses are the remaining low range (not three-colourable) and high range.
-/

namespace OMA.R_Erdos23_erdos_23_R2_H1_R1

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_R2 (same_mk)
open scoped Classical

/-- Low range: `2 n^2 ≤ e ≤ 3 n^2 + 2`, not three-colourable, every independent set has
small degree sum, and some vertex has degree at most `2n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (K : SimpleGraph V), K.CliqueFree 3 →
      (∀ L : SimpleGraph V, K ≤ L → L.CliqueFree 3 → L = K) →
      2 * n ^ 2 ≤ K.edgeFinset.card → K.edgeFinset.card ≤ 3 * n ^ 2 + 2 →
      (¬ ∃ c : V → Fin 3, ∀ x y, K.Adj x y → c x ≠ c y) →
      (∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ K.Adj x y) →
        n ^ 2 + ∑ u ∈ S, K.degree u < K.edgeFinset.card) →
      (∃ v : V, K.degree v ≤ 2 * n) →
      ∃ S : Finset V,
        (K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

/-- High range: `3 n^2 + 3 ≤ e < 5 n^2`, every independent set has small degree sum, and
some vertex has degree at most `2n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (K : SimpleGraph V), K.CliqueFree 3 →
      (∀ L : SimpleGraph V, K ≤ L → L.CliqueFree 3 → L = K) →
      3 * n ^ 2 + 3 ≤ K.edgeFinset.card → K.edgeFinset.card < 5 * n ^ 2 →
      (∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ K.Adj x y) →
        n ^ 2 + ∑ u ∈ S, K.degree u < K.edgeFinset.card) →
      (∃ v : V, K.degree v ≤ 2 * n) →
      ∃ S : Finset V,
        (K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

-- Cutting along an independent set: same-side edges avoid the set, and the edges meeting
-- the set are counted exactly by its degree sum.
lemma indep_cut {V : Type} [Fintype V] (K : SimpleGraph V) (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ K.Adj x y) :
    (K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card
      + ∑ u ∈ S, K.degree u ≤ K.edgeFinset.card := by
  have hsub1 : K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) ⊆
      K.edgeFinset.filter (fun e => ∀ x ∈ e, x ∉ S) := by
    intro e he
    rw [mem_filter] at he ⊢
    obtain ⟨he1, he2⟩ := he
    refine ⟨he1, ?_⟩
    induction e using Sym2.ind with
    | h x y =>
      rw [same_mk] at he2
      rw [mem_edgeFinset, mem_edgeSet] at he1
      have hx : x ∉ S := fun h => hS x h y (he2.1 h) he1
      have hy : y ∉ S := fun h => hS x (he2.2 h) y h he1
      intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hx
      · exact hy
  have hsub : S.biUnion (fun u => K.incidenceFinset u) ⊆
      K.edgeFinset.filter (fun e => ¬ ∀ x ∈ e, x ∉ S) := by
    intro e he
    rw [mem_biUnion] at he
    obtain ⟨u, hu, heu⟩ := he
    rw [mem_incidenceFinset] at heu
    rw [mem_filter, mem_edgeFinset]
    exact ⟨heu.1, fun h => h u heu.2 hu⟩
  have hdisj : (S : Set V).PairwiseDisjoint (fun u => K.incidenceFinset u) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro e hea heb
    rw [mem_incidenceFinset] at hea heb
    have he : e = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨hea.2, heb.2⟩
    have hadj : K.Adj a b := by
      have := hea.1
      rw [he] at this
      exact this
    exact hS a (Finset.mem_coe.1 ha) b (Finset.mem_coe.1 hb) hadj
  have hcard := card_biUnion hdisj
  simp only [card_incidenceFinset_eq_degree] at hcard
  have h1 := card_le_card hsub
  have h0 := card_le_card hsub1
  have h2 := card_filter_add_card_filter_not (s := K.edgeFinset)
    (fun e => ∀ x ∈ e, x ∉ S)
  omega

lemma two_pattern : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b := by decide

-- Andrasfai-Erdos-Sos: all degrees above 2n on 5n vertices force a perfect cut.
lemma aes_cut (n : ℕ) {V : Type} [Fintype V] (hcard : Fintype.card V = 5 * n)
    (K : SimpleGraph V) (hK : K.CliqueFree 3) (hdeg : ∀ v, 2 * n < K.degree v) :
    ∃ S : Finset V,
      (K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, ?_⟩
    have : K.edgeFinset = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e
      induction e using Sym2.ind with
      | h x y => exact isEmptyElim x
    simp [this]
  have hmin : 2 * n + 1 ≤ K.minDegree :=
    K.le_minDegree_of_forall_le_degree (2 * n + 1) (fun v => hdeg v)
  have hd : (3 * 2 - 4) * Fintype.card V / (3 * 2 - 1) < K.minDegree := by
    rw [hcard]
    omega
  obtain ⟨c⟩ := colorable_of_cliqueFree_lt_minDegree (r := 2) hK hd
  refine ⟨univ.filter (fun x : V => c x = 0), ?_⟩
  have hempty : K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ univ.filter (fun x : V => c x = 0) ↔ y ∈ univ.filter (fun x : V => c x = 0))) = ∅ := by
    apply filter_eq_empty_iff.2
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [same_mk]
      rw [mem_edgeFinset, mem_edgeSet] at he
      have hv := c.valid he
      simp only [mem_filter, mem_univ, true_and]
      intro h
      exact hv (two_pattern _ _ h)
  rw [hempty]
  simp

lemma three_pattern : ∀ a b : Fin 3, a ≠ b →
    (∑ t : Fin 3, if (a = t ↔ b = t) then 1 else 0) = (1 : ℕ) := by decide +kernel

-- A proper three-colouring yields a cut with at most a third of the edges on one side.
lemma three_class_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : V → Fin 3) (hproper : ∀ x y, G.Adj x y → c x ≠ c y) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤
        G.edgeFinset.card / 3 := by
  let side (t : Fin 3) := univ.filter (fun x : V => c x = t)
  let same (t : Fin 3) (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ side t ↔ y ∈ side t)
  let cost (t : Fin 3) := (G.edgeFinset.filter (same t)).card
  have edgeOnce (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (∑ t : Fin 3, if same t e then 1 else 0) = (1 : ℕ) := by
    induction e using Sym2.ind with
    | h x y =>
      have pair (t : Fin 3) : same t s(x, y) ↔ (c x = t ↔ c y = t) := by
        simpa only [same, side, Finset.mem_filter, Finset.mem_univ, true_and] using
          (same_mk (side t) x y)
      simp_rw [pair]
      exact three_pattern (c x) (c y) (hproper x y (mem_edgeFinset.mp he))
  have total : (∑ t : Fin 3, cost t) = G.edgeFinset.card := by
    calc
      _ = ∑ t : Fin 3, ∑ e ∈ G.edgeFinset, (if same t e then 1 else 0 : ℕ) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        dsimp only [cost]
        rw [Finset.card_filter]
      _ = ∑ e ∈ G.edgeFinset, ∑ t : Fin 3, (if same t e then 1 else 0 : ℕ) := Finset.sum_comm
      _ = ∑ _e ∈ G.edgeFinset, (1 : ℕ) := Finset.sum_congr rfl edgeOnce
      _ = _ := by simp
  have cheap : ∃ t : Fin 3, cost t ≤ G.edgeFinset.card / 3 := by
    by_contra! h
    have total2 : cost 0 + (cost 1 + cost 2) = G.edgeFinset.card := by
      simpa only [Fin.sum_univ_three, Nat.add_assoc] using total
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  obtain ⟨t, ht⟩ := cheap
  exact ⟨side t, ht⟩

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2.H1 := by
  intro low high n V instV hcard K hK hmax hlow hhigh
  by_cases hind : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ K.Adj x y) →
      n ^ 2 + ∑ u ∈ S, K.degree u < K.edgeFinset.card
  swap
  · push_neg at hind
    obtain ⟨S, hS, hbig⟩ := hind
    refine ⟨S, ?_⟩
    have := indep_cut K S hS
    omega
  by_cases hdeg : ∃ v : V, K.degree v ≤ 2 * n
  swap
  · push_neg at hdeg
    exact aes_cut n hcard K hK hdeg
  by_cases small : K.edgeFinset.card ≤ 3 * n ^ 2 + 2
  · by_cases hc : ∃ c : V → Fin 3, ∀ x y, K.Adj x y → c x ≠ c y
    · obtain ⟨c, hc⟩ := hc
      obtain ⟨S, hS⟩ := three_class_cut K c hc
      exact ⟨S, hS.trans (by omega)⟩
    · exact low n V hcard K hK hmax hlow small hc hind hdeg
  · exact high n V hcard K hK hmax (by omega) hhigh hind hdeg

end OMA.R_Erdos23_erdos_23_R2_H1_R1
