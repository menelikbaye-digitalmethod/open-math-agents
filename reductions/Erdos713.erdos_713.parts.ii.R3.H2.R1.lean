import OMAReductions.R_Erdos713_erdos_713_parts_ii_R3
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

-- Reduction Erdos713.erdos_713.parts.ii.R3.H2.R1 of Erdős Problem 713 — ii (step R3.H2)
-- Credit: @mucoucah

/-!
Erdős Problem 713, Part (ii), step R3.H2: structural reduction of minimal bipartite Turán
exponents in the dense range `3 / 2 < α < 2`.

What this file proves unconditionally (zero extra axioms):
1. Dependent-Random-Choice `t = 2` Bilateral High-Degree Theorem (`drc_side_three_deg_three`,
   `drc_bilateral_deg_three`, and `six_le_vertices_and_nine_le_edges`):
   Since `3 / 2 < α` and `2 - 1 / 2 = 3 / 2`, instantiating the dependent-random-choice
   exceptional-degree bound at `t = 2` on both color classes of any two-coloring `c` of `F`
   proves that each color class contains at least `3` distinct vertices of degree at least `3`.
   By disjointness and handshaking, `6 ≤ r` and `9 ≤ F.edgeFinset.card` follow unconditionally,
   eliminating all orders `r ≤ 5`, all edge counts `≤ 8`, all subcubic graphs, and all bipartite
   graphs with at most `2` vertices of degree `≥ 3` on either side.
2. Minimality Isolate-Freeness and Connectedness Theorems (`no_isolated_of_minimal` and
   `connected_of_minimal`):
   Any isolated vertex can be removed without changing `extremalNumber n F` for `n ≥ r`, while any
   disconnected `F` splits into nonempty reachability components `C₁` and `C₂ = C₁ᶜ` of sizes
   `s₁, s₂ < r` satisfying
   `extremalNumber n F ≤ extremalNumber n J₁ + extremalNumber (n - s₁) J₂ + r * n` for `n ≥ r`.
   Combined with `shifted_isLittleO_rpow` and `linear_isLittleO_rpow`, minimality rules out all
   disconnected forbidden graphs.
3. Minimality Minimum-Degree `≥ 2` Theorem (`peel_low_pos_degree` and `min_deg_two_of_minimal`):
   Iterative edge deletion on `Fin n` removes vertices of degree in `[1, r - 1]` while losing at
   most `r * n` edges, leaving a subgraph whose vertices all have degree `0` or `≥ r`. For
   connected `F` with `6 ≤ r`, the unique neighbor `p` of any leaf `v₀` has another neighbor in
   `F - v₀`, forcing its image to have degree `≥ r` and extending any copy of `F - v₀` to `F`.
   Hence `2 ≤ F.degree v` holds for every vertex `v`.

Remaining two-way split (Bukh–Conlon / Kővári–Sós–Turán dichotomy above `3 / 2`):
* `H1`: `C₄`-free dense minimal connected `δ ≥ 2` bipartite graphs with `3 / 2 < α < 2`.
* `H2`: `C₄`-containing minimal connected `δ ≥ 2` bipartite graphs with `3 / 2 < α < 2`.
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R3_H2_R1

open Filter Asymptotics SimpleGraph Finset
open scoped Classical BigOperators Topology Sym2

/-- Graph containment implies edge-count monotonicity. -/
private lemma card_edges_le_of_isContained {V W : Type*} [Fintype V] [Fintype W]
    {J : SimpleGraph V} {F : SimpleGraph W} (h : J ⊑ F) :
    J.edgeFinset.card ≤ F.edgeFinset.card := by
  obtain ⟨c⟩ := h
  rw [← Finset.card_map c.toEmbedding.sym2Map]
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
  induction a using Sym2.inductionOn with
  | hf u v =>
    exact mem_edgeFinset.mpr (c.toHom.map_rel' (mem_edgeFinset.mp ha))

/-- Linear growth `c * n` is `o(n ^ α)` whenever `1 < α`. -/
private lemma linear_isLittleO_rpow {α : ℝ} (hα : 1 < α) (c : ℕ) :
    (fun n : ℕ => ((c * n : ℕ) : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (c : ℝ) * (n : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(α - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
    have hsub : -(α - 1) = 1 - α := by ring
    rw [hsub] at hp
    simpa only [mul_zero] using hp.const_mul (c : ℝ)
  filter_upwards [(tendsto_order.mp hlim).2 ε hε, eventually_ge_atTop (1 : ℕ)] with n hlt hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpos : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg hnpos.le α
  rw [Real.norm_natCast, Real.norm_of_nonneg hrpos]
  push_cast
  have hid : (c : ℝ) * (n : ℝ) = ((c : ℝ) * (n : ℝ) ^ (1 - α)) * (n : ℝ) ^ α := by
    rw [mul_assoc, ← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one]
  rw [hid]
  exact mul_le_mul_of_nonneg_right hlt.le hrpos

/-- Translating the argument by `- k` preserves `o(n ^ α)` for `0 ≤ α`. -/
private lemma shifted_isLittleO_rpow {α : ℝ} (hα : 0 ≤ α) {W : Type*} (J : SimpleGraph W)
    (k : ℕ)
    (hf : (fun m : ℕ => (extremalNumber m J : ℝ)) =o[atTop] (fun m : ℕ => (m : ℝ) ^ α)) :
    (fun n : ℕ => (extremalNumber (n - k) J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) := by
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hf hε)
  rw [eventually_atTop]
  refine ⟨M + k, fun n hn => ?_⟩
  have hm : M ≤ n - k := by omega
  have hstep := hM (n - k) hm
  rw [Real.norm_natCast,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n - k)) α)] at hstep
  rw [Real.norm_natCast,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)]
  have hmono : ((n - k : ℕ) : ℝ) ^ α ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n k)) hα
  exact hstep.trans (mul_le_mul_of_nonneg_left hmono hε.le)

/-- Eventual domination by a real sequence transfers `o(h)` bounds. -/
private lemma isLittleO_of_eventually_le {f : ℕ → ℕ} {g h : ℕ → ℝ}
    (hg : g =o[atTop] h) (hle : ∀ᶠ n in atTop, (f n : ℝ) ≤ g n) :
    (fun n : ℕ => (f n : ℝ)) =o[atTop] h := by
  have hO : (fun n : ℕ => (f n : ℝ)) =O[atTop] g := by
    apply IsBigO.of_bound 1
    filter_upwards [hle] with n hn
    rw [Real.norm_natCast, Real.norm_eq_abs, one_mul]
    exact hn.trans (le_abs_self _)
  exact hO.trans_isLittleO hg

/-- Any vertex subset of `Fin r` induces a graph isomorphic to one on `Fin s` with
`s = Fintype.card U`. -/
private lemma exists_induce_copy {r : ℕ} (F : SimpleGraph (Fin r)) (U : Set (Fin r)) :
    ∃ (s : ℕ) (J : SimpleGraph (Fin s)), s = Fintype.card U ∧ Nonempty (J ≃g F.induce U) :=
  ⟨Fintype.card U, (F.induce U).comap (Fintype.equivFin U).symm, rfl,
    ⟨⟨(Fintype.equivFin U).symm, Iff.rfl⟩⟩⟩

/-- A vertex set missing some vertex of `Fin r` has fewer than `r` elements. -/
private lemma card_set_lt {r : ℕ} (U : Set (Fin r)) (v : Fin r) (hv : v ∉ U) :
    Fintype.card U < r := by
  have h := Fintype.card_lt_of_injective_of_notMem (fun x : U => x.val) Subtype.val_injective
    (b := v) (by simpa using hv)
  rwa [Fintype.card_fin] at h

/-- At `t = 2`, `3 / 2 < α` forces at least `3` vertices of degree `≥ 3` outside any bipartition
side `R`. -/
private lemma drc_side_three_deg_three {r : ℕ} {F : SimpleGraph (Fin r)} {α : ℝ}
    (hα : 3 / 2 < α)
    (hdrc : ∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
      (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
      ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
        (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ))
    (R : Finset (Fin r)) (hR : ∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) :
    3 ≤ (Finset.univ.filter (fun v : Fin r => v ∉ R ∧ 3 ≤ F.degree v)).card := by
  by_contra hlt
  have hle : (Finset.univ.filter (fun v : Fin r => v ∉ R ∧ 3 ≤ F.degree v)).card ≤ 2 := by
    omega
  let E : Finset {v : Fin r // v ∉ R} :=
    Finset.univ.filter (fun v => 3 ≤ F.degree v.val)
  have hmap : E.map (Function.Embedding.subtype _) =
      Finset.univ.filter (fun v : Fin r => v ∉ R ∧ 3 ≤ F.degree v) := by
    ext x
    simp only [E, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hdeg, rfl⟩
      exact ⟨ha, hdeg⟩
    · rintro ⟨hxR, hdeg⟩
      exact ⟨x, hxR, hdeg, rfl⟩
  have hE_le : E.card ≤ 2 := by
    rw [← Finset.card_map (Function.Embedding.subtype _), hmap]
    exact hle
  have hE_deg : ∀ v : {v : Fin r // v ∉ R}, v ∉ E → F.degree v.val ≤ 2 := by
    intro v hv
    have hnot : ¬ 3 ≤ F.degree v.val := by
      simpa [E] using hv
    omega
  have hbound := hdrc R 2 (by decide) hR E hE_le hE_deg
  norm_num at hbound
  linarith

/-- Bilateral `t = 2` DRC theorem: every `2`-coloring of `F` has at least `3` distinct vertices of
degree `≥ 3` in each color class, and `6 ≤ r ∧ 9 ≤ F.edgeFinset.card`. -/
private lemma drc_bilateral_and_counts {r : ℕ} {F : SimpleGraph (Fin r)} (hFb : F.IsBipartite)
    {α : ℝ} (hα : 3 / 2 < α)
    (hdrc : ∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
      (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
      ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
        (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) :
    6 ≤ r ∧ 9 ≤ F.edgeFinset.card ∧
      ∀ (c : F.Coloring (Fin 2)) (k : Fin 2),
        ∃ u₁ u₂ u₃ : Fin r, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
          c u₁ = k ∧ c u₂ = k ∧ c u₃ = k ∧
          3 ≤ F.degree u₁ ∧ 3 ≤ F.degree u₂ ∧ 3 ≤ F.degree u₃ := by
  have h2eq : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y = z := by decide
  have hside_card : ∀ (c : F.Coloring (Fin 2)) (k : Fin 2),
      3 ≤ (Finset.univ.filter (fun v : Fin r => c v = k ∧ 3 ≤ F.degree v)).card := by
    intro c k
    let R : Finset (Fin r) := Finset.univ.filter (fun v => c v ≠ k)
    have hR : ∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R) := by
      intro u v huv
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      constructor
      · intro hcu
        exact h2eq (c u) (c v) k (c.valid huv) hcu
      · intro hcv
        rw [← hcv]
        exact c.valid huv
    have hcard := drc_side_three_deg_three hα hdrc R hR
    have heq : Finset.univ.filter (fun v : Fin r => v ∉ R ∧ 3 ≤ F.degree v) =
        Finset.univ.filter (fun v : Fin r => c v = k ∧ 3 ≤ F.degree v) := by
      ext v
      simp [R]
    rwa [heq] at hcard
  have hbilat : ∀ (c : F.Coloring (Fin 2)) (k : Fin 2),
      ∃ u₁ u₂ u₃ : Fin r, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        c u₁ = k ∧ c u₂ = k ∧ c u₃ = k ∧
        3 ≤ F.degree u₁ ∧ 3 ≤ F.degree u₂ ∧ 3 ≤ F.degree u₃ := by
    intro c k
    have h2lt : 2 < (Finset.univ.filter (fun v : Fin r => c v = k ∧ 3 ≤ F.degree v)).card :=
      Nat.lt_of_lt_of_le (by decide : 2 < 3) (hside_card c k)
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp h2lt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂ hu₃
    exact ⟨u₁, u₂, u₃, h12, h13, h23, hu₁.1, hu₂.1, hu₃.1, hu₁.2, hu₂.2, hu₃.2⟩
  obtain ⟨c₀⟩ := hFb
  let S₀ : Finset (Fin r) := Finset.univ.filter (fun v => c₀ v = 0 ∧ 3 ≤ F.degree v)
  let S₁ : Finset (Fin r) := Finset.univ.filter (fun v => c₀ v = 1 ∧ 3 ≤ F.degree v)
  have hc0 : 3 ≤ S₀.card := hside_card c₀ 0
  have hc1 : 3 ≤ S₁.card := hside_card c₀ 1
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv1
    exact absurd (hv0.1.symm.trans hv1.1) (by decide)
  have hunion_card : 6 ≤ (S₀ ∪ S₁).card := by
    rw [Finset.card_union_of_disjoint hdisj]
    omega
  have hr6 : 6 ≤ r := by
    have hle : (S₀ ∪ S₁).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
    rw [Finset.card_fin] at hle
    omega
  have hedges9 : 9 ≤ F.edgeFinset.card := by
    have hdeg3 : ∀ v ∈ S₀ ∪ S₁, 3 ≤ F.degree v := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv0 | hv1
      · exact (Finset.mem_filter.mp hv0).2.2
      · exact (Finset.mem_filter.mp hv1).2.2
    have hsum1 : 3 * (S₀ ∪ S₁).card ≤ ∑ v ∈ S₀ ∪ S₁, F.degree v := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hdeg3
    have hsum2 : (∑ v ∈ S₀ ∪ S₁, F.degree v) ≤ ∑ v : Fin r, F.degree v :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hhand := F.sum_degrees_eq_twice_card_edges
    omega
  exact ⟨hr6, hedges9, hbilat⟩

/-- Removing a vertex subset `S` loses at most `S.card * n` edges on `Fin n`. -/
private lemma card_edges_le_induce_compl_add {n : ℕ} (X : SimpleGraph (Fin n))
    [DecidableRel X.Adj] (S : Finset (Fin n)) :
    X.edgeFinset.card ≤
      (X.induce ((S : Set (Fin n))ᶜ)).edgeFinset.card + S.card * n := by
  have hsub : X.edgeFinset ⊆
      (X.induce ((S : Set (Fin n))ᶜ)).edgeFinset.map (Function.Embedding.subtype _).sym2Map ∪
        S.biUnion (fun v => X.incidenceFinset v) := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf a b =>
      by_cases ha : a ∈ S
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩)
        rw [incidenceFinset_eq_filter, Finset.mem_filter]
        exact ⟨he, by simp⟩
      · by_cases hb : b ∈ S
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩)
          rw [incidenceFinset_eq_filter, Finset.mem_filter]
          exact ⟨he, by simp⟩
        · refine Finset.mem_union_left _ (Finset.mem_map.mpr ?_)
          have hab : X.Adj a b := by simpa using he
          refine ⟨s(⟨a, by simpa using ha⟩, ⟨b, by simpa using hb⟩), ?_, rfl⟩
          simpa using hab
  have hcard1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map] at hcard1
  have hbi : (S.biUnion (fun v => X.incidenceFinset v)).card ≤ S.card * n := by
    calc
      (S.biUnion (fun v => X.incidenceFinset v)).card ≤ ∑ u ∈ S, (X.incidenceFinset u).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S, n := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [card_incidenceFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      _ = S.card * n := by rw [Finset.sum_const, smul_eq_mul]
  omega

/-- A vertex-plus-edge minimal graph at power scale `n ^ α` has no isolated vertices. -/
private lemma no_isolated_of_minimal {r : ℕ} {F : SimpleGraph (Fin r)} {α : ℝ}
    (hno_o : ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α))
    (hminimal : ∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
      s + J.edgeFinset.card < r + F.edgeFinset.card →
      (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) :
    ∀ v : Fin r, 1 ≤ F.degree v := by
  intro v₀
  by_contra hv₀
  have hdeg0 : F.degree v₀ = 0 := by omega
  have hno_adj : ∀ u : Fin r, ¬ F.Adj v₀ u := by
    intro u hu
    have hpos : 0 < F.degree v₀ := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset F v₀ u).mpr hu⟩
    omega
  obtain ⟨s, J, hs, ⟨iso⟩⟩ := exists_induce_copy F ({v₀}ᶜ : Set (Fin r))
  have hs_lt : s < r := by
    rw [hs]
    exact card_set_lt _ v₀ (by simp)
  have hJF : J ⊑ F := iso.toCopy.isContained.trans (Copy.induce F _).isContained
  have hedge_le := card_edges_le_of_isContained hJF
  have hJo := hminimal s J hJF (by omega)
  have hex_le : ∀ᶠ n : ℕ in atTop, extremalNumber n F ≤ extremalNumber n J := by
    filter_upwards [eventually_ge_atTop r] with n hn
    rw [← Fintype.card_fin n, extremalNumber_le_iff (V := Fin n)]
    intro X _ hfree
    rw [Fintype.card_fin]
    have hJfree : J.Free X := by
      rintro ⟨f⟩
      obtain ⟨used, hused⟩ : ∃ u : Finset (Fin n), u = Finset.univ.map f.toEmbedding :=
        ⟨_, rfl⟩
      have hused_card : used.card = s := by
        rw [hused]
        simp
      have hmem : ∀ (a : Fin r) (ha : a ≠ v₀), f (iso.symm ⟨a, ha⟩) ∈ used := by
        intro a ha
        rw [hused]
        exact Finset.mem_map.mpr ⟨iso.symm ⟨a, ha⟩, Finset.mem_univ _, rfl⟩
      have hnonempty : (Finset.univ \ used).Nonempty := by
        by_contra hempty
        have hsub := Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.not_nonempty_iff_eq_empty.mp hempty)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin, hused_card] at hc
        omega
      obtain ⟨z, hz⟩ := hnonempty
      have hz_not : z ∉ used := (Finset.mem_sdiff.mp hz).2
      let g : Fin r → Fin n := fun v => if hv : v = v₀ then z else f (iso.symm ⟨v, hv⟩)
      refine hfree ⟨⟨⟨g, ?_⟩, ?_⟩⟩
      · intro a b hab
        have ha : a ≠ v₀ := fun h => hno_adj b (h ▸ hab)
        have hb : b ≠ v₀ := fun h => hno_adj a (h ▸ hab.symm)
        simp only [g, dif_neg ha, dif_neg hb]
        exact (f.comp iso.symm.toCopy).toHom.map_adj
          (show (F.induce ({v₀}ᶜ : Set (Fin r))).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
      · intro a b heq
        change g a = g b at heq
        by_cases ha : a = v₀ <;> by_cases hb : b = v₀
        · exact ha.trans hb.symm
        · simp only [g, dif_pos ha, dif_neg hb] at heq
          exact (hz_not (by rw [heq]; exact hmem b hb)).elim
        · simp only [g, dif_neg ha, dif_pos hb] at heq
          exact (hz_not (by rw [← heq]; exact hmem a ha)).elim
        · simp only [g, dif_neg ha, dif_neg hb] at heq
          exact congrArg Subtype.val (iso.symm.injective (f.injective heq))
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hJfree
  exact hno_o (isLittleO_of_eventually_le (f := fun n => extremalNumber n F) hJo
    (by filter_upwards [hex_le] with n hn; exact_mod_cast hn))

/-- A vertex-plus-edge minimal graph at power scale `n ^ α` (`1 < α`, `6 ≤ r`) is connected. -/
private lemma connected_of_minimal {r : ℕ} {F : SimpleGraph (Fin r)} (hr : 6 ≤ r)
    {α : ℝ} (hα : 1 < α)
    (hno_o : ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α))
    (hminimal : ∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
      s + J.edgeFinset.card < r + F.edgeFinset.card →
      (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) :
    F.Connected := by
  by_contra hdis
  obtain ⟨v₀⟩ : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hnot_all : ¬ ∀ w : Fin r, F.Reachable v₀ w :=
    fun hall => hdis (F.connected_iff_exists_forall_reachable.mpr ⟨v₀, hall⟩)
  obtain ⟨w₀, hw₀⟩ := not_forall.mp hnot_all
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin r), ∀ v, v ∈ T ↔ F.Reachable v₀ v :=
    ⟨Finset.univ.filter (fun v => F.Reachable v₀ v), fun v => by simp⟩
  obtain ⟨s₁, J₁, hs₁, ⟨iso₁⟩⟩ := exists_induce_copy F (T : Set (Fin r))
  obtain ⟨s₂, J₂, hs₂, ⟨iso₂⟩⟩ := exists_induce_copy F ((T : Set (Fin r))ᶜ)
  have hs1_lt : s₁ < r := by
    rw [hs₁]
    exact card_set_lt _ w₀ (by simpa [hT] using hw₀)
  have hs2_lt : s₂ < r := by
    rw [hs₂]
    refine card_set_lt _ v₀ ?_
    simp only [Set.mem_compl_iff, Finset.mem_coe, not_not, hT]
    exact Reachable.refl _
  have hJ₁F : J₁ ⊑ F := iso₁.toCopy.isContained.trans (Copy.induce F _).isContained
  have hJ₂F : J₂ ⊑ F := iso₂.toCopy.isContained.trans (Copy.induce F _).isContained
  have he1 := card_edges_le_of_isContained hJ₁F
  have he2 := card_edges_le_of_isContained hJ₂F
  have hJ₁o := hminimal s₁ J₁ hJ₁F (by omega)
  have hJ₂o := hminimal s₂ J₂ hJ₂F (by omega)
  have hex_le : ∀ᶠ n : ℕ in atTop,
      extremalNumber n F ≤ extremalNumber n J₁ + extremalNumber (n - s₁) J₂ + r * n := by
    filter_upwards [eventually_ge_atTop r] with n _
    rw [← Fintype.card_fin n, extremalNumber_le_iff (V := Fin n)]
    intro X _ hfree
    rw [Fintype.card_fin]
    by_cases hJ₁ : J₁ ⊑ X
    · obtain ⟨f₁⟩ := hJ₁
      obtain ⟨used, hused⟩ : ∃ u : Finset (Fin n), u = Finset.univ.map f₁.toEmbedding :=
        ⟨_, rfl⟩
      have hused_card : used.card = s₁ := by
        rw [hused]
        simp
      have hmem₁ : ∀ (a : Fin r) (ha : a ∈ (T : Set (Fin r))),
          f₁ (iso₁.symm ⟨a, ha⟩) ∈ used := by
        intro a ha
        rw [hused]
        exact Finset.mem_map.mpr ⟨iso₁.symm ⟨a, ha⟩, Finset.mem_univ _, rfl⟩
      have hJ₂free : J₂.Free (X.induce ((used : Set (Fin n))ᶜ)) := by
        rintro ⟨f₂⟩
        let g : Fin r → Fin n := fun v =>
          if hv : v ∈ (T : Set (Fin r)) then f₁ (iso₁.symm ⟨v, hv⟩)
          else (f₂ (iso₂.symm ⟨v, hv⟩)).val
        refine hfree ⟨⟨⟨g, ?_⟩, ?_⟩⟩
        · intro a b hab
          by_cases ha : a ∈ (T : Set (Fin r))
          · have hb : b ∈ (T : Set (Fin r)) := by
              rw [Finset.mem_coe, hT] at ha ⊢
              exact ha.trans hab.reachable
            simp only [g, dif_pos ha, dif_pos hb]
            exact (f₁.comp iso₁.symm.toCopy).toHom.map_adj
              (show (F.induce (T : Set (Fin r))).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
          · have hb : b ∉ (T : Set (Fin r)) := by
              intro hb
              apply ha
              rw [Finset.mem_coe, hT] at hb ⊢
              exact hb.trans hab.symm.reachable
            simp only [g, dif_neg ha, dif_neg hb]
            exact (f₂.comp iso₂.symm.toCopy).toHom.map_adj
              (show (F.induce ((T : Set (Fin r))ᶜ)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
        · intro a b heq
          change g a = g b at heq
          by_cases ha : a ∈ (T : Set (Fin r)) <;> by_cases hb : b ∈ (T : Set (Fin r))
          · simp only [g, dif_pos ha, dif_pos hb] at heq
            exact congrArg Subtype.val (iso₁.symm.injective (f₁.injective heq))
          · simp only [g, dif_pos ha, dif_neg hb] at heq
            have hm := hmem₁ a ha
            rw [heq] at hm
            exact ((f₂ (iso₂.symm ⟨b, hb⟩)).property (Finset.mem_coe.mpr hm)).elim
          · simp only [g, dif_neg ha, dif_pos hb] at heq
            have hm := hmem₁ b hb
            rw [← heq] at hm
            exact ((f₂ (iso₂.symm ⟨a, ha⟩)).property (Finset.mem_coe.mpr hm)).elim
          · simp only [g, dif_neg ha, dif_neg hb] at heq
            exact congrArg Subtype.val (iso₂.symm.injective (f₂.injective (Subtype.ext heq)))
      have hX₂_le := card_edgeFinset_le_extremalNumber hJ₂free
      rw [Fintype.card_compl_set, Fintype.card_fin] at hX₂_le
      have hcu : Fintype.card ((used : Set (Fin n)) : Type) = used.card :=
        Fintype.card_of_subtype used (fun _ => Iff.rfl)
      rw [hcu, hused_card] at hX₂_le
      have htot := card_edges_le_induce_compl_add X used
      have hsn_le : used.card * n ≤ r * n := by
        rw [hused_card]
        exact Nat.mul_le_mul_right n hs1_lt.le
      omega
    · have hX_le := card_edgeFinset_le_extremalNumber hJ₁
      rw [Fintype.card_fin] at hX_le
      omega
  have h2 := shifted_isLittleO_rpow (by linarith) J₂ s₁ hJ₂o
  have h3 := linear_isLittleO_rpow hα r
  have hle : ∀ᶠ n : ℕ in atTop, ((extremalNumber n F : ℕ) : ℝ) ≤
      (extremalNumber n J₁ : ℝ) + (extremalNumber (n - s₁) J₂ : ℝ) + ((r * n : ℕ) : ℝ) := by
    filter_upwards [hex_le] with n hn
    exact_mod_cast hn
  exact hno_o (isLittleO_of_eventually_le (f := fun n => extremalNumber n F)
    ((hJ₁o.add h2).add h3) hle)

/-- Iterative edge deletion on `Fin n` removes all vertices of positive degree `< r` while losing
at most `r * n` edges. -/
private lemma peel_low_pos_degree {n : ℕ} (X : SimpleGraph (Fin n)) [DecidableRel X.Adj]
    (r : ℕ) :
    ∃ (Y : SimpleGraph (Fin n)) (_ : DecidableRel Y.Adj), Y ≤ X ∧
      X.edgeFinset.card ≤ Y.edgeFinset.card + r * n ∧
      ∀ v : Fin n, Y.degree v = 0 ∨ r ≤ Y.degree v := by
  have aux : ∀ (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Finset.univ.filter (fun v : Fin n => 0 < G.degree v)).card = k →
      ∃ (Y : SimpleGraph (Fin n)) (_ : DecidableRel Y.Adj), Y ≤ G ∧
        G.edgeFinset.card ≤ Y.edgeFinset.card + r * k ∧
        ∀ v : Fin n, Y.degree v = 0 ∨ r ≤ Y.degree v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro G _ hk
      by_cases hlow : ∃ x : Fin n, 0 < G.degree x ∧ G.degree x < r
      · obtain ⟨x, hx_pos, hx_lt⟩ := hlow
        have hle : G.deleteIncidenceSet x ≤ G := G.deleteIncidenceSet_le x
        have hdel := G.card_edgeFinset_deleteIncidenceSet x
        have hx_deg0 : (G.deleteIncidenceSet x).degree x = 0 := by
          rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro y hy
          have hadj := (mem_neighborFinset _ x y).mp hy
          exact (deleteIncidenceSet_adj.mp hadj).2.1 rfl
        have hssub : Finset.univ.filter (fun v : Fin n => 0 < (G.deleteIncidenceSet x).degree v) ⊂
            Finset.univ.filter (fun v : Fin n => 0 < G.degree v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact lt_of_lt_of_le hv ((G.deleteIncidenceSet x).degree_le_of_le hle)
          · intro heq
            have hx_in : x ∈ Finset.univ.filter (fun v : Fin n => 0 < G.degree v) := by
              simp [hx_pos]
            rw [← heq] at hx_in
            simp [hx_deg0] at hx_in
        obtain ⟨k', hk'⟩ : ∃ k',
            (Finset.univ.filter (fun v : Fin n => 0 < (G.deleteIncidenceSet x).degree v)).card =
              k' := ⟨_, rfl⟩
        have hk'_lt : k' < k := by
          rw [← hk', ← hk]
          exact Finset.card_lt_card hssub
        obtain ⟨Y, instY, hYG', hY_edges, hY_deg⟩ := ih k' hk'_lt (G.deleteIncidenceSet x) hk'
        refine ⟨Y, instY, hYG'.trans hle, ?_, hY_deg⟩
        have hmul : r * k' + r ≤ r * k := by
          have := Nat.mul_le_mul_left r hk'_lt
          rwa [Nat.mul_succ] at this
        omega
      · refine ⟨G, inferInstance, le_rfl, Nat.le_add_right _ _, fun v => ?_⟩
        by_cases hv : G.degree v = 0
        · exact Or.inl hv
        · exact Or.inr (Nat.le_of_not_lt fun hlt => hlow ⟨v, Nat.pos_of_ne_zero hv, hlt⟩)
  obtain ⟨Y, instY, hYX, hY_edges, hY_deg⟩ := aux _ X rfl
  have hk₀_le : (Finset.univ.filter (fun v : Fin n => 0 < X.degree v)).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact ⟨Y, instY, hYX,
    hY_edges.trans (Nat.add_le_add_left (Nat.mul_le_mul_left r hk₀_le) _), hY_deg⟩

/-- A connected vertex-plus-edge minimal graph at power scale `n ^ α` (`1 < α`, `6 ≤ r`) has
minimum degree at least `2`. -/
private lemma min_deg_two_of_minimal {r : ℕ} {F : SimpleGraph (Fin r)} (hr : 6 ≤ r)
    (hconn : F.Connected) (hdeg1 : ∀ v : Fin r, 1 ≤ F.degree v)
    {α : ℝ} (hα : 1 < α)
    (hno_o : ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α))
    (hminimal : ∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
      s + J.edgeFinset.card < r + F.edgeFinset.card →
      (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) :
    ∀ v : Fin r, 2 ≤ F.degree v := by
  intro v₀
  by_contra hv₀
  have hdeg_one : F.degree v₀ = 1 := by
    have h1 := hdeg1 v₀
    omega
  obtain ⟨p, hp_adj, hp_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_one
  have hp_ne : p ≠ v₀ := hp_adj.ne.symm
  have hex_q : ∃ q : Fin r, q ≠ v₀ ∧ F.Adj p q := by
    by_contra hno_q
    let S : Set (Fin r) := {v : Fin r | v = v₀ ∨ v = p}
    have hstep : ∀ {a b : Fin r}, a ∈ S → F.Adj a b → b ∈ S := by
      intro a b ha hab
      rcases ha with rfl | rfl
      · exact Or.inr (hp_uniq b hab)
      · refine Or.inl ?_
        by_contra hne
        exact hno_q ⟨b, hne, hab⟩
    have hwalk : ∀ {a b : Fin r}, F.Walk a b → a ∈ S → b ∈ S := by
      intro a b w
      induction w with
      | nil => exact id
      | cons hab _ ih => exact fun ha => ih (hstep ha hab)
    have hpair_card : (insert v₀ ({p} : Finset (Fin r))).card ≤ 2 :=
      (Finset.card_insert_le v₀ {p}).trans (by simp)
    have hrest : (Finset.univ \ insert v₀ ({p} : Finset (Fin r))).Nonempty := by
      by_contra hempty
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp hempty)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hc
      omega
    obtain ⟨z, hz⟩ := hrest
    have hz_not : z ∉ insert v₀ ({p} : Finset (Fin r)) := (Finset.mem_sdiff.mp hz).2
    have hz_notS : z ∉ S := by
      rintro (rfl | rfl) <;> simp at hz_not
    obtain ⟨w⟩ := hconn v₀ z
    exact hz_notS (hwalk w (Or.inl rfl))
  obtain ⟨q, hq_ne, hpq⟩ := hex_q
  obtain ⟨s, J, hs, ⟨iso⟩⟩ := exists_induce_copy F ({v₀}ᶜ : Set (Fin r))
  have hs_lt : s < r := by
    rw [hs]
    exact card_set_lt _ v₀ (by simp)
  have hJF : J ⊑ F := iso.toCopy.isContained.trans (Copy.induce F _).isContained
  have hedge_le := card_edges_le_of_isContained hJF
  have hJo := hminimal s J hJF (by omega)
  have hex_le : ∀ᶠ n : ℕ in atTop, extremalNumber n F ≤ extremalNumber n J + r * n := by
    filter_upwards [eventually_ge_atTop r] with n _
    rw [← Fintype.card_fin n, extremalNumber_le_iff (V := Fin n)]
    intro X _ hfree
    rw [Fintype.card_fin]
    obtain ⟨Y, instY, hYX, hY_edges, hY_deg⟩ := peel_low_pos_degree X r
    have hFfreeY : F.Free Y := fun hFY => hfree (hFY.trans (IsContained.of_le hYX))
    have hJfreeY : J.Free Y := by
      rintro ⟨f⟩
      have hpq_Y : Y.Adj (f (iso.symm ⟨p, hp_ne⟩)) (f (iso.symm ⟨q, hq_ne⟩)) :=
        (f.comp iso.symm.toCopy).toHom.map_adj
          (show (F.induce ({v₀}ᶜ : Set (Fin r))).Adj ⟨p, hp_ne⟩ ⟨q, hq_ne⟩ from hpq)
      have hpos_deg : 0 < Y.degree (f (iso.symm ⟨p, hp_ne⟩)) := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset Y _ _).mpr hpq_Y⟩
      have hr_deg : r ≤ Y.degree (f (iso.symm ⟨p, hp_ne⟩)) := by
        rcases hY_deg (f (iso.symm ⟨p, hp_ne⟩)) with h0 | hge
        · omega
        · exact hge
      obtain ⟨used, hused⟩ : ∃ u : Finset (Fin n), u = Finset.univ.map f.toEmbedding :=
        ⟨_, rfl⟩
      have hused_card : used.card = s := by
        rw [hused]
        simp
      have hmem : ∀ (a : Fin r) (ha : a ≠ v₀), f (iso.symm ⟨a, ha⟩) ∈ used := by
        intro a ha
        rw [hused]
        exact Finset.mem_map.mpr ⟨iso.symm ⟨a, ha⟩, Finset.mem_univ _, rfl⟩
      have hfresh : ∃ y ∈ Y.neighborFinset (f (iso.symm ⟨p, hp_ne⟩)), y ∉ used := by
        by_contra hall
        have hsub : Y.neighborFinset (f (iso.symm ⟨p, hp_ne⟩)) ⊆ used := fun y hy =>
          Classical.byContradiction fun hny => hall ⟨y, hy, hny⟩
        have hc := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, hused_card] at hc
        omega
      obtain ⟨y, hy_mem, hy_not⟩ := hfresh
      have hy_adj : Y.Adj (f (iso.symm ⟨p, hp_ne⟩)) y := (mem_neighborFinset Y _ _).mp hy_mem
      let g : Fin r → Fin n := fun v => if hv : v = v₀ then y else f (iso.symm ⟨v, hv⟩)
      have hleaf_adj : ∀ u : Fin r, F.Adj v₀ u → Y.Adj (g v₀) (g u) := by
        intro u hu
        have hup : u = p := hp_uniq u hu
        subst hup
        simp only [g, dif_pos rfl, dif_neg hp_ne]
        exact hy_adj.symm
      refine hFfreeY ⟨⟨⟨g, ?_⟩, ?_⟩⟩
      · intro a b hab
        by_cases ha : a = v₀
        · subst ha
          exact hleaf_adj b hab
        · by_cases hb : b = v₀
          · subst hb
            exact (hleaf_adj a hab.symm).symm
          · simp only [g, dif_neg ha, dif_neg hb]
            exact (f.comp iso.symm.toCopy).toHom.map_adj
              (show (F.induce ({v₀}ᶜ : Set (Fin r))).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
      · intro a b heq
        change g a = g b at heq
        by_cases ha : a = v₀ <;> by_cases hb : b = v₀
        · exact ha.trans hb.symm
        · simp only [g, dif_pos ha, dif_neg hb] at heq
          exact (hy_not (by rw [heq]; exact hmem b hb)).elim
        · simp only [g, dif_neg ha, dif_pos hb] at heq
          exact (hy_not (by rw [← heq]; exact hmem a ha)).elim
        · simp only [g, dif_neg ha, dif_neg hb] at heq
          exact congrArg Subtype.val (iso.symm.injective (f.injective heq))
    have hY_le : Y.edgeFinset.card ≤ extremalNumber n J := by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hJfreeY
    omega
  exact hno_o (isLittleO_of_eventually_le (f := fun n => extremalNumber n F)
    (hJo.add (linear_isLittleO_rpow hα r))
    (by filter_upwards [hex_le] with n hn; exact_mod_cast hn))

/-- `C₄`-free dense minimal connected `δ ≥ 2` bipartite case in `3 / 2 < α < 2`, with at least `3`
vertices of degree `≥ 3` in each color class. -/
def H1 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), F.IsBipartite →
    6 ≤ r → 9 ≤ F.edgeFinset.card → F.Connected → (∀ v : Fin r, 2 ≤ F.degree v) →
    (∀ (c : F.Coloring (Fin 2)) (k : Fin 2),
      ∃ u₁ u₂ u₃ : Fin r, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        c u₁ = k ∧ c u₂ = k ∧ c u₃ = k ∧
        3 ≤ F.degree u₁ ∧ 3 ≤ F.degree u₂ ∧ 3 ≤ F.degree u₃) →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ∀ α : ℝ, 3 / 2 < α → α < 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

/-- `C₄`-containing minimal connected `δ ≥ 2` bipartite case in `3 / 2 < α < 2`, with at least `3`
vertices of degree `≥ 3` in each color class. -/
def H2 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), F.IsBipartite →
    6 ≤ r → 9 ≤ F.edgeFinset.card → F.Connected → (∀ v : Fin r, 2 ≤ F.degree v) →
    (∀ (c : F.Coloring (Fin 2)) (k : Fin 2),
      ∃ u₁ u₂ u₃ : Fin r, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        c u₁ = k ∧ c u₂ = k ∧ c u₃ = k ∧
        3 ≤ F.degree u₁ ∧ 3 ≤ F.degree u₂ ∧ 3 ≤ F.degree u₃) →
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ∀ α : ℝ, 3 / 2 < α → α < 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R3.H2 := by
  intro h1 h2 r F hFb α hα_lo hα_hi hO hno_o hminimal hdel hdrc
  have hα1 : 1 < α := by linarith
  obtain ⟨hr6, he9, hbilat⟩ := drc_bilateral_and_counts hFb hα_lo hdrc
  have hdeg1 : ∀ v : Fin r, 1 ≤ F.degree v := no_isolated_of_minimal hno_o hminimal
  have hconn : F.Connected := connected_of_minimal hr6 hα1 hno_o hminimal
  have hdeg2 : ∀ v : Fin r, 2 ≤ F.degree v :=
    min_deg_two_of_minimal hr6 hconn hdeg1 hα1 hno_o hminimal
  by_cases hC4 : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F
  · exact h2 r F hFb hr6 he9 hconn hdeg2 hbilat hC4 α hα_lo hα_hi hO hno_o hminimal hdel hdrc
  · exact h1 r F hFb hr6 he9 hconn hdeg2 hbilat hC4 α hα_lo hα_hi hO hno_o hminimal hdel hdrc

end OMA.R_Erdos713_erdos_713_parts_ii_R3_H2_R1
