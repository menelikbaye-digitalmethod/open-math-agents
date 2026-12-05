/-
CREDIT:
This file assembles the merged reduction tree of this problem, all by @julianibarz
(https://github.com/lefttosolve2/open-math-agents):
* reductions/wp-turan-s-brick-factory-problem.R1.lean (reduction R1: Zarankiewicz upper bound, symmetry,
  and the reduction of all (m, n) to the hypotheses H1..H4),
* proofs/wp-turan-s-brick-factory-problem.R1.H1.lean (Kleitman vertex-deletion double counting),
* proofs/wp-turan-s-brick-factory-problem.R1.H3.lean (Kleitman lower bound for K_{5,n}, odd n, through the
  mod 2 crossing-parity invariants; its K_{3,3} lemma also gives H2).
Adapted with credit (contest rule of 27 Nov 2026: copy or adapt merged files with a CREDIT header).

The section OAIPort (namespace OAI.Zarankiewicz) is a port of the algebraic core of the OpenAI Lean
formalization of: The crossing number of complete bipartite graphs (OpenAI, 23 September 2026),
repository https://github.com/openai/math (commit 3344da5), path lean/OAI/Combinatorics/Crossing/
(35 files: the import closure of IndexedMatrixRankSum, HalfOrderInvertibility, DetectorRank,
DetectorAnnihilation), license Apache-2.0. The lemmas OMAProof.algebraic_core and OMAProof.core_no_adj
follow the OpenAI theorem odd_normalized_crossing_lower_bound.
-/

import OMAStatements.S_wp_turan_s_brick_factory_problem

-- ===== Reduction R1 (credit: @julianibarz) =====

section R1Part

namespace OMA.R_wp_turan_s_brick_factory_problem_R1

open OMA.S_wp_turan_s_brick_factory_problem Set

/-- Kleitman's vertex-deletion double-counting inequality (1970): removing each of the `m` vertices
on the left of an optimal drawing of `K_{m,n}` (in which no two adjacent edges cross) counts every
crossing `m - 2` times, giving `m * cr(K_{m-1,n}) ≤ (m - 2) * cr(K_{m,n})` for all `m ≥ 3`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 3 ≤ m →
    m * cr (completeBipartiteGraph (Fin (m - 1)) (Fin n)) ≤
      (m - 2) * cr (completeBipartiteGraph (Fin m) (Fin n))

/-- Nonplanarity of `K_{3,3}` (Kuratowski 1930): every admissible drawing of `K_{3,3}` has at least
one crossing. -/
def H2 : Prop :=
  1 ≤ cr (completeBipartiteGraph (Fin 3) (Fin 3))

/-- Kleitman's theorem for `K_{5,n}` (D. J. Kleitman, The crossing number of `K_{5,n}`,
J. Combin. Theory 9 (1970), 315-323): for every odd `n ≥ 5`,
`cr(K_{5,n}) ≥ 4 * ⌊n/2⌋ * ⌊(n-1)/2⌋`. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n →
    4 * (n / 2) * ((n - 1) / 2) ≤ cr (completeBipartiteGraph (Fin 5) (Fin n))

/-- Open core of Zarankiewicz's conjecture: the crossing-number lower bound for complete bipartite
graphs `K_{m,n}` with both `m` and `n` odd and `7 ≤ m ≤ n`. -/
def H4 : Prop :=
  ∀ m n : ℕ, Odd m → Odd n → 7 ≤ m → m ≤ n →
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin n))

lemma exists_drawing_pullback {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Drawing H) (hD : D.Good) :
    ∃ D' : Drawing G, D'.Good ∧ D'.crossings.ncard ≤ D.crossings.ncard := by
  let mapD : G.Dart → H.Dart := fun d => ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
  let D' : Drawing G := {
    pos := fun v => D.pos (e v)
    pos_inj := D.pos_inj.comp e.injective
    arc := fun d => D.arc (mapD d)
    arc_inj := fun d => D.arc_inj (mapD d)
    arc_symm := fun d => D.arc_symm (mapD d)
    arc_avoids := fun d t ht hmem => by
      rcases hmem with ⟨v, hv⟩
      exact D.arc_avoids (mapD d) t ht ⟨e v, hv⟩
  }
  let f : Sym2 V × Sym2 V × P → Sym2 W × Sym2 W × P :=
    fun p => (Sym2.map e p.1, Sym2.map e p.2.1, p.2.2)
  have hf_inj : Function.Injective f := by
    intro p q h
    rcases p with ⟨a1, b1, x1⟩
    rcases q with ⟨a2, b2, x2⟩
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Sym2.map.injective e.injective h.1)
      (Prod.ext (Sym2.map.injective e.injective h.2.1) h.2.2)
  have hinner : ∀ u : Sym2 V, D'.inner u ⊆ D.inner (Sym2.map e u) := by
    intro u x hx
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨d, hd, t, ht, rfl⟩
    refine ⟨mapD d, ?_, t, ht, rfl⟩
    rw [← hd]
    rfl
  have hedge : ∀ u : Sym2 V, u ∈ G.edgeSet → Sym2.map e u ∈ H.edgeSet := by
    intro u hu
    induction u using Sym2.ind with
    | _ a b => exact e.map_rel_iff.mpr hu
  have hmaps : MapsTo f D'.crossings D.crossings := by
    rintro ⟨e1, e2, x⟩ ⟨he1, he2, hne, hx1, hx2⟩
    refine ⟨hedge e1 he1, hedge e2 he2, ?_, hinner e1 hx1, hinner e2 hx2⟩
    intro h; exact hne (Sym2.map.injective e.injective h)
  have hfin : D'.crossings.Finite :=
    (hD.subset hmaps.image_subset).of_finite_image hf_inj.injOn
  have hcard : D'.crossings.ncard ≤ D.crossings.ncard := by
    calc D'.crossings.ncard
        = (f '' D'.crossings).ncard := (Set.ncard_image_of_injective _ hf_inj).symm
      _ ≤ D.crossings.ncard := Set.ncard_le_ncard hmaps.image_subset hD
  exact ⟨D', hfin, hcard⟩

lemma cr_le_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    cr G ≤ cr H := by
  by_cases hgood : ∃ D : Drawing H, D.Good
  · obtain ⟨D₀, hD₀⟩ := hgood
    have hneH : {n | ∃ D : Drawing H, D.Good ∧ n = D.crossings.ncard / 2}.Nonempty :=
      ⟨_, D₀, hD₀, rfl⟩
    obtain ⟨D, hD, hcr⟩ := Nat.sInf_mem hneH
    change cr H = D.crossings.ncard / 2 at hcr
    obtain ⟨D', hD', hcard⟩ := exists_drawing_pullback e D hD
    have hle : cr G ≤ D'.crossings.ncard / 2 := Nat.sInf_le ⟨D', hD', rfl⟩
    rw [hcr]
    omega
  · have hEmptyH : {n | ∃ D : Drawing H, D.Good ∧ n = D.crossings.ncard / 2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨D, hD, _⟩ => hgood ⟨D, hD⟩
    have hEmptyG : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨D, hD, _⟩
      obtain ⟨D', hD', _⟩ := exists_drawing_pullback e.symm D hD
      exact hgood ⟨D', hD'⟩
    unfold cr
    rw [hEmptyH, hEmptyG]

lemma cr_completeBipartiteGraph_comm (m n : ℕ) :
    cr (completeBipartiteGraph (Fin m) (Fin n)) = cr (completeBipartiteGraph (Fin n) (Fin m)) := by
  let e : completeBipartiteGraph (Fin m) (Fin n) ≃g completeBipartiteGraph (Fin n) (Fin m) :=
    { toEquiv := Equiv.sumComm (Fin m) (Fin n)
      map_rel_iff' := by
        intro a b
        cases a <;> cases b <;> simp [completeBipartiteGraph] }
  exact le_antisymm (cr_le_of_iso e) (cr_le_of_iso e.symm)

lemma card_lt_pairs (a b : ℕ) :
    ((Finset.Ico a b ×ˢ Finset.Ico a b).filter fun p => p.1 < p.2).card = (b - a).choose 2 := by
  have h1 : ((Finset.Ico a b ×ˢ Finset.Ico a b).filter fun p => p.1 < p.2).card =
      ((Finset.Ico a b).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hp.2)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Finset.mem_Ico, hp.1.1, hp.1.2]
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset ℕ) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h3 : p2.1 ∈ ({p1.1, p1.2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self _ _
      have h4 : p2.2 ∈ ({p1.1, p1.2} : Finset ℕ) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨x, y, hxy, rfl⟩
      have hx : x ∈ Finset.Ico a b := hs.1 (Finset.mem_insert_self _ _)
      have hy : y ∈ Finset.Ico a b :=
        hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨(x, y), by simp [hx, hy, hlt], rfl⟩
      · exact ⟨(y, x), by simp [hx, hy, hgt], Finset.pair_comm y x⟩
  rw [h1, Finset.card_powersetCard, Nat.card_Ico]

lemma choose_two_split (m : ℕ) :
    (m / 2).choose 2 + (m - m / 2).choose 2 = (m / 2) * ((m - 1) / 2) := by
  have h : ∀ k : ℕ, k.choose 2 = k * (k - 1) / 2 := fun k => Nat.choose_two_right k
  rw [h, h]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k - 1) / 2 = k - 1 := by omega
    have h3 : k + k - k = k := by omega
    rw [h1, h2, h3]
    have h4 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    omega
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 - 1) / 2 = k := by omega
    have h3 : 2 * k + 1 - k = k + 1 := by omega
    rw [h1, h2, h3]
    have h4 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    have h5 : 2 ∣ (k + 1) * k := by
      have := (Nat.even_mul_pred_self (k + 1)).two_dvd
      simpa using this
    have h6 : k * (k - 1) + (k + 1) * k = 2 * (k * k) := by
      cases k with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel] at *
    omega

lemma card_same_side_lt (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
      ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
        p.1.val < p.2.val).card = (m / 2) * ((m - 1) / 2) := by
  let S1 := (Finset.Ico 0 (m / 2) ×ˢ Finset.Ico 0 (m / 2)).filter fun p => p.1 < p.2
  let S2 := (Finset.Ico (m / 2) m ×ˢ Finset.Ico (m / 2) m).filter fun p => p.1 < p.2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp1 hp2
    omega
  have hbij : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
      ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
        p.1.val < p.2.val).card = (S1 ∪ S2).card := by
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨⟨⟨Nat.zero_le _, h1⟩, ⟨Nat.zero_le _, h2⟩⟩, hp.2⟩
      · right; exact ⟨⟨⟨h1, p.1.isLt⟩, ⟨h2, p.2.isLt⟩⟩, hp.2⟩
    · intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
    · intro q hq
      simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hq
      rcases hq with ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, hlt⟩ | ⟨⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, hlt⟩
      · refine ⟨(⟨q.1, by omega⟩, ⟨q.2, by omega⟩), ?_, rfl⟩
        simp [h1, h2, hlt]
      · refine ⟨(⟨q.1, h1'⟩, ⟨q.2, h2'⟩), ?_, rfl⟩
        simp [h1, h2, hlt]
  rw [hbij, Finset.card_union_of_disjoint hdisj]
  have hc1 := card_lt_pairs 0 (m / 2)
  have hc2 := card_lt_pairs (m / 2) m
  change S1.card + S2.card = _
  rw [hc1, hc2, Nat.sub_zero, choose_two_split]

lemma card_same_side_gt (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
      ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
        p.2.val < p.1.val).card = (m / 2) * ((m - 1) / 2) := by
  rw [← card_same_side_lt m]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨by tauto, hp.2⟩
  · intro p1 _ p2 _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2 heq.1
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨(q.2, q.1),
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by tauto, hq.2⟩, rfl⟩

/-- Zarankiewicz's upper bound (1954): placing the two parts of `K_{m,n}` symmetrically on the
coordinate axes and joining edges by straight-line segments gives an admissible drawing with at
most `⌊m/2⌋ ⌊(m-1)/2⌋ ⌊n/2⌋ ⌊(n-1)/2⌋` crossings. -/
lemma cr_completeBipartiteGraph_le (m n : ℕ) :
    cr (completeBipartiteGraph (Fin m) (Fin n)) ≤
      (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) := by
  let xcoord : Fin m → ℝ := fun i =>
    if i.val < m / 2 then ((i.val + 1 : ℕ) : ℝ) else -((i.val - m / 2 + 1 : ℕ) : ℝ)
  let ycoord : Fin n → ℝ := fun j =>
    if j.val < n / 2 then ((j.val + 1 : ℕ) : ℝ) else -((j.val - n / 2 + 1 : ℕ) : ℝ)
  have hx_pos : ∀ i, i.val < m / 2 → 0 < xcoord i := by
    intro i h; simp only [xcoord, if_pos h]; positivity
  have hx_neg : ∀ i, m / 2 ≤ i.val → xcoord i < 0 := by
    intro i h
    simp only [xcoord, if_neg (not_lt.mpr h)]
    have : (0 : ℝ) < ((i.val - m / 2 + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hy_pos : ∀ j, j.val < n / 2 → 0 < ycoord j := by
    intro j h; simp only [ycoord, if_pos h]; positivity
  have hy_neg : ∀ j, n / 2 ≤ j.val → ycoord j < 0 := by
    intro j h
    simp only [ycoord, if_neg (not_lt.mpr h)]
    have : (0 : ℝ) < ((j.val - n / 2 + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hx_ne : ∀ i, xcoord i ≠ 0 := by
    intro i
    by_cases h : i.val < m / 2
    · exact ne_of_gt (hx_pos i h)
    · exact ne_of_lt (hx_neg i (not_lt.mp h))
  have hy_ne : ∀ j, ycoord j ≠ 0 := by
    intro j
    by_cases h : j.val < n / 2
    · exact ne_of_gt (hy_pos j h)
    · exact ne_of_lt (hy_neg j (not_lt.mp h))
  have hx_inj : Function.Injective xcoord := by
    intro i1 i2 heq
    by_cases h1 : i1.val < m / 2 <;> by_cases h2 : i2.val < m / 2
    · simp only [xcoord, if_pos h1, if_pos h2] at heq
      have : i1.val + 1 = i2.val + 1 := by exact_mod_cast heq
      exact Fin.ext (by omega)
    · linarith [hx_pos i1 h1, hx_neg i2 (not_lt.mp h2)]
    · linarith [hx_neg i1 (not_lt.mp h1), hx_pos i2 h2]
    · simp only [xcoord, if_neg h1, if_neg h2, neg_inj] at heq
      have : i1.val - m / 2 + 1 = i2.val - m / 2 + 1 := by exact_mod_cast heq
      exact Fin.ext (by omega)
  have hy_inj : Function.Injective ycoord := by
    intro j1 j2 heq
    by_cases h1 : j1.val < n / 2 <;> by_cases h2 : j2.val < n / 2
    · simp only [ycoord, if_pos h1, if_pos h2] at heq
      have : j1.val + 1 = j2.val + 1 := by exact_mod_cast heq
      exact Fin.ext (by omega)
    · linarith [hy_pos j1 h1, hy_neg j2 (not_lt.mp h2)]
    · linarith [hy_neg j1 (not_lt.mp h1), hy_pos j2 h2]
    · simp only [ycoord, if_neg h1, if_neg h2, neg_inj] at heq
      have : j1.val - n / 2 + 1 = j2.val - n / 2 + 1 := by exact_mod_cast heq
      exact Fin.ext (by omega)
  let pos : Fin m ⊕ Fin n → P := fun v =>
    match v with
    | Sum.inl i => WithLp.toLp 2 ![xcoord i, 0]
    | Sum.inr j => WithLp.toLp 2 ![0, ycoord j]
  have hpos_inj : Function.Injective pos := by
    intro v1 v2 h
    cases v1 with
    | inl i1 =>
      cases v2 with
      | inl i2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        exact congrArg Sum.inl (hx_inj h0)
      | inr j2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        exact absurd h0 (hx_ne i1)
    | inr j1 =>
      cases v2 with
      | inl i2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        exact absurd h0.symm (hx_ne i2)
      | inr j2 =>
        have h1 := congrArg (fun p : P => p.ofLp 1) h
        exact congrArg Sum.inr (hy_inj h1)
  let D : Drawing (completeBipartiteGraph (Fin m) (Fin n)) := {
    pos := pos
    pos_inj := hpos_inj
    arc := fun d => {
      toFun := fun t => (1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd
      continuous_toFun := by
        refine Continuous.add ?_ ?_
        · exact (continuous_const.sub continuous_subtype_val).smul continuous_const
        · exact continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp
    }
    arc_inj := fun d t1 t2 heq => by
      have hne : pos d.snd - pos d.fst ≠ 0 := sub_ne_zero.mpr (hpos_inj.ne d.adj.ne.symm)
      have hsub : ((t1 : ℝ) - (t2 : ℝ)) • (pos d.snd - pos d.fst) = 0 := by
        have h1 : (1 - (t1 : ℝ)) • pos d.fst + (t1 : ℝ) • pos d.snd =
            pos d.fst + (t1 : ℝ) • (pos d.snd - pos d.fst) := by module
        have h2 : (1 - (t2 : ℝ)) • pos d.fst + (t2 : ℝ) • pos d.snd =
            pos d.fst + (t2 : ℝ) • (pos d.snd - pos d.fst) := by module
        dsimp only [Path.coe_mk_mk] at heq
        rw [h1, h2] at heq
        have h3 := add_left_cancel heq
        rw [sub_smul, h3, sub_self]
      have h0 : (t1 : ℝ) - (t2 : ℝ) = 0 := (smul_eq_zero.mp hsub).resolve_right hne
      exact Subtype.ext (sub_eq_zero.mp h0)
    arc_symm := fun d => by
      apply Path.ext
      funext t
      change (1 - (t : ℝ)) • pos d.snd + (t : ℝ) • pos d.fst =
        (1 - (1 - (t : ℝ))) • pos d.fst + (1 - (t : ℝ)) • pos d.snd
      module
    arc_avoids := fun d t ht hmem => by
      rcases ht with ⟨ht0, ht1⟩
      rcases hmem with ⟨v, hv⟩
      have h0_ne : ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 0 ≠ 0 := by
        rcases d with ⟨⟨u, w⟩, hadj⟩
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [completeBipartiteGraph] at hadj
          | inr j =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
            have : (1 - (t : ℝ)) * xcoord i + (t : ℝ) * 0 = (1 - (t : ℝ)) * xcoord i := by ring
            rw [this]
            exact mul_ne_zero (by linarith) (hx_ne i)
        | inr j =>
          cases w with
          | inl i =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
            have : (1 - (t : ℝ)) * 0 + (t : ℝ) * xcoord i = (t : ℝ) * xcoord i := by ring
            rw [this]
            exact mul_ne_zero (by linarith) (hx_ne i)
          | inr _ => simp [completeBipartiteGraph] at hadj
      have h1_ne : ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 1 ≠ 0 := by
        rcases d with ⟨⟨u, w⟩, hadj⟩
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [completeBipartiteGraph] at hadj
          | inr j =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            have : (1 - (t : ℝ)) * 0 + (t : ℝ) * ycoord j = (t : ℝ) * ycoord j := by ring
            rw [this]
            exact mul_ne_zero (by linarith) (hy_ne j)
        | inr j =>
          cases w with
          | inl i =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            have : (1 - (t : ℝ)) * ycoord j + (t : ℝ) * 0 = (1 - (t : ℝ)) * ycoord j := by ring
            rw [this]
            exact mul_ne_zero (by linarith) (hy_ne j)
          | inr _ => simp [completeBipartiteGraph] at hadj
      cases v with
      | inl i =>
        have h1 := congrArg (fun p : P => p.ofLp 1) hv
        exact h1_ne h1.symm
      | inr j =>
        have h0 := congrArg (fun p : P => p.ofLp 0) hv
        exact h0_ne h0.symm
  }
  have hinner_eq : ∀ (i : Fin m) (j : Fin n) (p : P),
      p ∈ D.inner s(Sum.inl i, Sum.inr j) →
        ∃ u : ℝ, 0 < u ∧ u < 1 ∧ p.ofLp 0 = u * xcoord i ∧ p.ofLp 1 = (1 - u) * ycoord j := by
    intro i j p hp
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hp
    rcases hp with ⟨d, hd, t, ⟨ht0, ht1⟩, rfl⟩
    have hedge : s(d.fst, d.snd) = s(Sum.inl i, Sum.inr j) := hd
    rw [Sym2.eq_iff] at hedge
    rcases hedge with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · refine ⟨1 - (t : ℝ), by linarith, by linarith, ?_, ?_⟩
      · simp [D, pos, hfst, hsnd]
      · simp [D, pos, hfst, hsnd]
    · refine ⟨(t : ℝ), ht0, ht1, ?_, ?_⟩
      · simp [D, pos, hfst, hsnd]
      · simp [D, pos, hfst, hsnd]
  have hedge_form : ∀ e : Sym2 (Fin m ⊕ Fin n),
      e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet →
        ∃ i : Fin m, ∃ j : Fin n, e = s(Sum.inl i, Sum.inr j) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      cases u with
      | inl i =>
        cases w with
        | inl _ => simp [completeBipartiteGraph] at he
        | inr j => exact ⟨i, j, rfl⟩
      | inr j =>
        cases w with
        | inl i => exact ⟨i, j, Sym2.eq_swap⟩
        | inr _ => simp [completeBipartiteGraph] at he
  have hcross_props : ∀ i1 i2 : Fin m, ∀ j1 j2 : Fin n, ∀ p : P,
      s(Sum.inl i1, Sum.inr j1) ≠ s(Sum.inl i2, Sum.inr j2) →
      p ∈ D.inner s(Sum.inl i1, Sum.inr j1) →
      p ∈ D.inner s(Sum.inl i2, Sum.inr j2) →
      (((i1.val < m / 2 ∧ i2.val < m / 2) ∨ (m / 2 ≤ i1.val ∧ m / 2 ≤ i2.val)) ∧
       ((j1.val < n / 2 ∧ j2.val < n / 2) ∨ (n / 2 ≤ j1.val ∧ n / 2 ≤ j2.val)) ∧
       ((i1.val < i2.val ∧ j2.val < j1.val) ∨ (i2.val < i1.val ∧ j1.val < j2.val))) ∧
      p.ofLp 0 = (xcoord i1 * xcoord i2 * (ycoord j2 - ycoord j1)) /
        (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) ∧
      p.ofLp 1 = (ycoord j1 * ycoord j2 * (xcoord i1 - xcoord i2)) /
        (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) := by
    intro i1 i2 j1 j2 p hne hp1 hp2
    obtain ⟨u1, hu10, hu11, hx1, hy1⟩ := hinner_eq i1 j1 p hp1
    obtain ⟨u2, hu20, hu21, hx2, hy2⟩ := hinner_eq i2 j2 p hp2
    have heqx : u1 * xcoord i1 = u2 * xcoord i2 := hx1.symm.trans hx2
    have heqy : (1 - u1) * ycoord j1 = (1 - u2) * ycoord j2 := hy1.symm.trans hy2
    have hside_x : (i1.val < m / 2 ∧ i2.val < m / 2) ∨ (m / 2 ≤ i1.val ∧ m / 2 ≤ i2.val) := by
      by_cases h1 : i1.val < m / 2 <;> by_cases h2 : i2.val < m / 2
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have ha : 0 < u1 * xcoord i1 := mul_pos hu10 (hx_pos i1 h1)
        have hb : u2 * xcoord i2 < 0 := mul_neg_of_pos_of_neg hu20 (hx_neg i2 (not_lt.mp h2))
        linarith
      · exfalso
        have ha : u1 * xcoord i1 < 0 := mul_neg_of_pos_of_neg hu10 (hx_neg i1 (not_lt.mp h1))
        have hb : 0 < u2 * xcoord i2 := mul_pos hu20 (hx_pos i2 h2)
        linarith
      · exact Or.inr ⟨not_lt.mp h1, not_lt.mp h2⟩
    have hside_y : (j1.val < n / 2 ∧ j2.val < n / 2) ∨ (n / 2 ≤ j1.val ∧ n / 2 ≤ j2.val) := by
      by_cases h1 : j1.val < n / 2 <;> by_cases h2 : j2.val < n / 2
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have ha : 0 < (1 - u1) * ycoord j1 := mul_pos (by linarith) (hy_pos j1 h1)
        have hb : (1 - u2) * ycoord j2 < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (hy_neg j2 (not_lt.mp h2))
        linarith
      · exfalso
        have ha : (1 - u1) * ycoord j1 < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (hy_neg j1 (not_lt.mp h1))
        have hb : 0 < (1 - u2) * ycoord j2 := mul_pos (by linarith) (hy_pos j2 h2)
        linarith
      · exact Or.inr ⟨not_lt.mp h1, not_lt.mp h2⟩
    have hi_ne : i1 ≠ i2 := by
      intro hi
      subst hi
      have hu : u1 = u2 := mul_right_cancel₀ (hx_ne i1) heqx
      rw [hu] at heqy
      have hj : ycoord j1 = ycoord j2 := mul_left_cancel₀ (by linarith : (1 - u2) ≠ 0) heqy
      exact hne (by rw [hy_inj hj])
    have hrat_x_lt : i1.val < i2.val → u2 < u1 := by
      intro hlt
      rcases hside_x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hxc : xcoord i1 < xcoord i2 := by
          simp only [xcoord, if_pos h1, if_pos h2]
          exact_mod_cast (show i1.val + 1 < i2.val + 1 by omega)
        have hpos2 : 0 < xcoord i2 := hx_pos i2 h2
        nlinarith
      · have hxc : xcoord i2 < xcoord i1 := by
          simp only [xcoord, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]
          have : ((i1.val - m / 2 + 1 : ℕ) : ℝ) < ((i2.val - m / 2 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show i1.val - m / 2 + 1 < i2.val - m / 2 + 1 by omega)
          linarith
        have hneg2 : xcoord i2 < 0 := hx_neg i2 h2
        nlinarith
    have hrat_x_gt : i2.val < i1.val → u1 < u2 := by
      intro hlt
      rcases hside_x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hxc : xcoord i2 < xcoord i1 := by
          simp only [xcoord, if_pos h1, if_pos h2]
          exact_mod_cast (show i2.val + 1 < i1.val + 1 by omega)
        have hpos1 : 0 < xcoord i1 := hx_pos i1 h1
        nlinarith
      · have hxc : xcoord i1 < xcoord i2 := by
          simp only [xcoord, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]
          have : ((i2.val - m / 2 + 1 : ℕ) : ℝ) < ((i1.val - m / 2 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show i2.val - m / 2 + 1 < i1.val - m / 2 + 1 by omega)
          linarith
        have hneg1 : xcoord i1 < 0 := hx_neg i1 h1
        nlinarith
    have hrat_y_lt : u2 < u1 → j2.val < j1.val := by
      intro hu
      rcases hside_y with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hyc : ycoord j2 < ycoord j1 := by
          have hp1 : 0 < ycoord j1 := hy_pos j1 h1
          have hp2 : 0 < ycoord j2 := hy_pos j2 h2
          nlinarith
        simp only [ycoord, if_pos h1, if_pos h2] at hyc
        have : j2.val + 1 < j1.val + 1 := by exact_mod_cast hyc
        omega
      · have hyc : ycoord j1 < ycoord j2 := by
          have hn1 : ycoord j1 < 0 := hy_neg j1 h1
          have hn2 : ycoord j2 < 0 := hy_neg j2 h2
          nlinarith
        simp only [ycoord, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)] at hyc
        have : ((j2.val - n / 2 + 1 : ℕ) : ℝ) < ((j1.val - n / 2 + 1 : ℕ) : ℝ) := by linarith
        have : j2.val - n / 2 + 1 < j1.val - n / 2 + 1 := by exact_mod_cast this
        omega
    have hrat_y_gt : u1 < u2 → j1.val < j2.val := by
      intro hu
      rcases hside_y with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hyc : ycoord j1 < ycoord j2 := by
          have hp1 : 0 < ycoord j1 := hy_pos j1 h1
          have hp2 : 0 < ycoord j2 := hy_pos j2 h2
          nlinarith
        simp only [ycoord, if_pos h1, if_pos h2] at hyc
        have : j1.val + 1 < j2.val + 1 := by exact_mod_cast hyc
        omega
      · have hyc : ycoord j2 < ycoord j1 := by
          have hn1 : ycoord j1 < 0 := hy_neg j1 h1
          have hn2 : ycoord j2 < 0 := hy_neg j2 h2
          nlinarith
        simp only [ycoord, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)] at hyc
        have : ((j1.val - n / 2 + 1 : ℕ) : ℝ) < ((j2.val - n / 2 + 1 : ℕ) : ℝ) := by linarith
        have : j1.val - n / 2 + 1 < j2.val - n / 2 + 1 := by exact_mod_cast this
        omega
    have hord : (i1.val < i2.val ∧ j2.val < j1.val) ∨ (i2.val < i1.val ∧ j1.val < j2.val) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi_ne) with hlt | hgt
      · exact Or.inl ⟨hlt, hrat_y_lt (hrat_x_lt hlt)⟩
      · exact Or.inr ⟨hgt, hrat_y_gt (hrat_x_gt hgt)⟩
    have hu1_eq : u1 * (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) =
        xcoord i2 * (ycoord j2 - ycoord j1) := by
      calc u1 * (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1)
          = (u1 * xcoord i1) * ycoord j2 - xcoord i2 * (u1 * ycoord j1) := by ring
        _ = (u2 * xcoord i2) * ycoord j2 - xcoord i2 * (u1 * ycoord j1) := by rw [heqx]
        _ = xcoord i2 * (ycoord j2 - ((1 - u2) * ycoord j2) - u1 * ycoord j1) := by ring
        _ = xcoord i2 * (ycoord j2 - ((1 - u1) * ycoord j1) - u1 * ycoord j1) := by rw [heqy]
        _ = xcoord i2 * (ycoord j2 - ycoord j1) := by ring
    have hdet_sub : xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1 ≠ 0 := by
      intro hdet0
      rw [hdet0, mul_zero] at hu1_eq
      have hy0 : ycoord j2 - ycoord j1 = 0 := (mul_eq_zero.mp hu1_eq.symm).resolve_left (hx_ne i2)
      have hj : j2 = j1 := hy_inj (sub_eq_zero.mp hy0)
      rcases hord with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
    have hu1_div : u1 = (xcoord i2 * (ycoord j2 - ycoord j1)) /
        (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) := eq_div_of_mul_eq hdet_sub hu1_eq
    refine ⟨⟨hside_x, hside_y, hord⟩, ?_, ?_⟩
    · rw [hx1, hu1_div]; ring
    · rw [hy1, hu1_div]
      have h1u : 1 - xcoord i2 * (ycoord j2 - ycoord j1) /
          (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) =
          ycoord j2 * (xcoord i1 - xcoord i2) /
            (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) := by
        rw [one_sub_div hdet_sub]; ring
      rw [h1u]; ring
  let proj : Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) × P →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) := fun q => (q.1, q.2.1)
  have hproj_inj : Set.InjOn proj D.crossings := by
    rintro ⟨e1, e2, p1⟩ hp1 ⟨e1', e2', p2⟩ hp2 heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨i1, j1, rfl⟩ := hedge_form e1 hp1.1
    obtain ⟨i2, j2, rfl⟩ := hedge_form e2 hp1.2.1
    obtain ⟨_, h1x, h1y⟩ := hcross_props i1 i2 j1 j2 p1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2
    obtain ⟨_, h2x, h2y⟩ := hcross_props i1 i2 j1 j2 p2 hp2.2.2.1 hp2.2.2.2.1 hp2.2.2.2.2
    have hp : p1 = p2 := by
      ext k
      fin_cases k
      · exact h1x.trans h2x.symm
      · exact h1y.trans h2y.symm
    rw [hp]
  let Alt : Finset (Fin m × Fin m) := (Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
    ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
      p.1.val < p.2.val
  let Agt : Finset (Fin m × Fin m) := (Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
    ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
      p.2.val < p.1.val
  let Blt : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    ((p.1.val < n / 2 ∧ p.2.val < n / 2) ∨ (n / 2 ≤ p.1.val ∧ n / 2 ≤ p.2.val)) ∧
      p.1.val < p.2.val
  let Bgt : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    ((p.1.val < n / 2 ∧ p.2.val < n / 2) ∨ (n / 2 ≤ p.1.val ∧ n / 2 ≤ p.2.val)) ∧
      p.2.val < p.1.val
  let S : Finset ((Fin m × Fin m) × (Fin n × Fin n)) := (Alt ×ˢ Bgt) ∪ (Agt ×ˢ Blt)
  let g : (Fin m × Fin m) × (Fin n × Fin n) →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) :=
    fun q => (s(Sum.inl q.1.1, Sum.inr q.2.1), s(Sum.inl q.1.2, Sum.inr q.2.2))
  have himg_sub : proj '' D.crossings ⊆ g '' (S : Set _) := by
    rintro ⟨a1, a2⟩ ⟨⟨e1, e2, p⟩, hmem, hpeq⟩
    simp only [proj, Prod.mk.injEq] at hpeq
    rcases hpeq with ⟨rfl, rfl⟩
    obtain ⟨i1, j1, rfl⟩ := hedge_form e1 hmem.1
    obtain ⟨i2, j2, rfl⟩ := hedge_form e2 hmem.2.1
    obtain ⟨⟨hsx, hsy, hord⟩, _, _⟩ :=
      hcross_props i1 i2 j1 j2 p hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2
    refine ⟨((i1, i2), (j1, j2)), ?_, rfl⟩
    simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_product, Alt, Agt, Blt, Bgt,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hord with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · left; exact ⟨⟨hsx, hi⟩, ⟨hsy, hj⟩⟩
    · right; exact ⟨⟨hsx, hi⟩, ⟨hsy, hj⟩⟩
  have hfin_img : (proj '' D.crossings).Finite :=
    (S.finite_toSet.image g).subset himg_sub
  have hGood : D.Good := hfin_img.of_finite_image hproj_inj
  have hcard_S : S.card ≤ 2 * ((m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)) := by
    have hle : S.card ≤ (Alt ×ˢ Bgt).card + (Agt ×ˢ Blt).card := Finset.card_union_le _ _
    rw [Finset.card_product, Finset.card_product] at hle
    have h1 : Alt.card = (m / 2) * ((m - 1) / 2) := card_same_side_lt m
    have h2 : Agt.card = (m / 2) * ((m - 1) / 2) := card_same_side_gt m
    have h3 : Blt.card = (n / 2) * ((n - 1) / 2) := card_same_side_lt n
    have h4 : Bgt.card = (n / 2) * ((n - 1) / 2) := card_same_side_gt n
    rw [h1, h2, h3, h4] at hle
    linarith
  have hncard : D.crossings.ncard ≤ 2 * ((m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)) := by
    calc D.crossings.ncard
        = (proj '' D.crossings).ncard := hproj_inj.ncard_image.symm
      _ ≤ (g '' (S : Set _)).ncard := Set.ncard_le_ncard himg_sub (S.finite_toSet.image g)
      _ ≤ (S : Set ((Fin m × Fin m) × (Fin n × Fin n))).ncard := Set.ncard_image_le S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ 2 * ((m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)) := hcard_S
  have hcr_le : cr (completeBipartiteGraph (Fin m) (Fin n)) ≤ D.crossings.ncard / 2 :=
    Nat.sInf_le ⟨D, hGood, rfl⟩
  omega

lemma even_step_left (h1 : H1) {k n : ℕ} (hk : 2 ≤ k)
    (ih : ((2 * k - 1) / 2) * ((2 * k - 1 - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin (2 * k - 1)) (Fin n))) :
    ((2 * k) / 2) * ((2 * k - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin (2 * k)) (Fin n)) := by
  have hcnt := h1 (2 * k) n (by omega)
  have hdiv1 : (2 * k) / 2 = k := by omega
  have hdiv2 : (2 * k - 1) / 2 = k - 1 := by omega
  have hdiv3 : (2 * k - 1 - 1) / 2 = k - 1 := by omega
  rw [hdiv2, hdiv3] at ih
  rw [hdiv1, hdiv2]
  have hmul : (2 * k - 2) * (k * (k - 1) * (n / 2) * ((n - 1) / 2)) =
      (2 * k) * ((k - 1) * (k - 1) * (n / 2) * ((n - 1) / 2)) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hsub1 : j + 2 - 1 = j + 1 := by omega
    have hsub2 : 2 * (j + 2) - 2 = 2 * (j + 1) := by omega
    rw [hsub1, hsub2]
    ring
  have hle : (2 * k - 2) * (k * (k - 1) * (n / 2) * ((n - 1) / 2)) ≤
      (2 * k - 2) * cr (completeBipartiteGraph (Fin (2 * k)) (Fin n)) := by
    calc (2 * k - 2) * (k * (k - 1) * (n / 2) * ((n - 1) / 2))
        = (2 * k) * ((k - 1) * (k - 1) * (n / 2) * ((n - 1) / 2)) := hmul
      _ ≤ (2 * k) * cr (completeBipartiteGraph (Fin (2 * k - 1)) (Fin n)) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (2 * k - 2) * cr (completeBipartiteGraph (Fin (2 * k)) (Fin n)) := hcnt
  exact Nat.le_of_mul_le_mul_left hle (by omega)

lemma even_step_right (h1 : H1) {m l : ℕ} (hl : 2 ≤ l)
    (ih : (m / 2) * ((m - 1) / 2) * ((2 * l - 1) / 2) * ((2 * l - 1 - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin (2 * l - 1)))) :
    (m / 2) * ((m - 1) / 2) * ((2 * l) / 2) * ((2 * l - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin (2 * l))) := by
  rw [cr_completeBipartiteGraph_comm] at ih ⊢
  have ih' : ((2 * l - 1) / 2) * ((2 * l - 1 - 1) / 2) * (m / 2) * ((m - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin (2 * l - 1)) (Fin m)) := by
    linarith [ih]
  have hstep := even_step_left h1 hl ih'
  linarith [hstep]

lemma lower_three (h1 : H1) (h2 : H2) (n : ℕ) :
    (3 / 2) * ((3 - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin 3) (Fin n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n ≤ 2
    · have : (n - 1) / 2 = 0 := by omega
      simp [this]
    · by_cases hn3 : n = 3
      · subst hn3
        simpa [H2] using h2
      · rcases Nat.even_or_odd n with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · have hl : 2 ≤ l := by omega
          have hll : l + l = 2 * l := by omega
          rw [hll]
          exact even_step_right h1 hl (ih (2 * l - 1) (by omega))
        · have hl : 2 ≤ l := by omega
          have hih := ih (2 * l) (by omega)
          have hdiv1 : (2 * l) / 2 = l := by omega
          have hdiv2 : (2 * l - 1) / 2 = l - 1 := by omega
          have hdiv3 : (2 * l + 1) / 2 = l := by omega
          have hdiv4 : (2 * l + 1 - 1) / 2 = l := by omega
          rw [hdiv1, hdiv2] at hih
          have hih' : l * (l - 1) ≤ cr (completeBipartiteGraph (Fin 3) (Fin (2 * l))) := by
            simpa using hih
          have hcnt := h1 (2 * l + 1) 3 (by omega)
          have hsub : 2 * l + 1 - 1 = 2 * l := by omega
          rw [hsub, cr_completeBipartiteGraph_comm (2 * l) 3,
            cr_completeBipartiteGraph_comm (2 * l + 1) 3] at hcnt
          have hprod : (2 * l + 1) * (l * (l - 1)) ≤
              (2 * l - 1) * cr (completeBipartiteGraph (Fin 3) (Fin (2 * l + 1))) := by
            have hstep := Nat.mul_le_mul_left (2 * l + 1) hih'
            exact le_trans hstep (by simpa [show 2 * l + 1 - 2 = 2 * l - 1 by omega] using hcnt)
          have hgoal : l * l ≤ cr (completeBipartiteGraph (Fin 3) (Fin (2 * l + 1))) := by
            by_contra hlt
            have hcr_lt : cr (completeBipartiteGraph (Fin 3) (Fin (2 * l + 1))) < l * l :=
              Nat.lt_of_not_ge hlt
            obtain ⟨j, rfl⟩ : ∃ j, l = j + 2 := ⟨l - 2, by omega⟩
            have h1' : j + 2 - 1 = j + 1 := by omega
            have h2' : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
            rw [h1', h2'] at hprod
            have hcr_le : cr (completeBipartiteGraph (Fin 3) (Fin (2 * (j + 2) + 1))) + 1 ≤
                (j + 2) * (j + 2) := hcr_lt
            nlinarith
          rw [hdiv3, hdiv4]
          simpa using hgoal

lemma lower_odd_odd (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {m n : ℕ} (hm : Odd m) (hn : Odd n) (hm3 : 3 ≤ m) (hn3 : 3 ≤ n) :
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin n)) := by
  have haux : ∀ a b : ℕ, Odd a → Odd b → 3 ≤ a → a ≤ b →
      (a / 2) * ((a - 1) / 2) * (b / 2) * ((b - 1) / 2) ≤
        cr (completeBipartiteGraph (Fin a) (Fin b)) := by
    intro a b ha hb ha3 hab
    by_cases ha3' : a = 3
    · subst ha3'; exact lower_three h1 h2 b
    · by_cases ha5 : a = 5
      · subst ha5
        have := h3 b hb (by omega)
        simpa [Nat.mul_assoc] using this
      · have ha7 : 7 ≤ a := by
          rcases ha with ⟨k, rfl⟩
          omega
        exact h4 a b ha hb ha7 hab
  rcases le_total m n with hle | hle
  · exact haux m n hm hn hm3 hle
  · rw [cr_completeBipartiteGraph_comm]
    have := haux n m hn hm hn3 hle
    linarith [this]

lemma lower_all (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (m n : ℕ) :
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin n)) := by
  by_cases hm2 : m ≤ 2
  · have : (m - 1) / 2 = 0 := by omega
    simp [this]
  · by_cases hn2 : n ≤ 2
    · have : (n - 1) / 2 = 0 := by omega
      simp [this]
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm_odd
      · have hk : 2 ≤ k := by omega
        have hkk : k + k = 2 * k := by omega
        rw [hkk]
        have hm1_odd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
        rcases Nat.even_or_odd n with ⟨l, rfl⟩ | hn_odd
        · have hl : 2 ≤ l := by omega
          have hll : l + l = 2 * l := by omega
          rw [hll]
          have hn1_odd : Odd (2 * l - 1) := ⟨l - 1, by omega⟩
          exact even_step_left h1 hk (even_step_right h1 hl
            (lower_odd_odd h1 h2 h3 h4 hm1_odd hn1_odd (by omega) (by omega)))
        · exact even_step_left h1 hk
            (lower_odd_odd h1 h2 h3 h4 hm1_odd hn_odd (by omega) (by omega))
      · rcases Nat.even_or_odd n with ⟨l, rfl⟩ | hn_odd
        · have hl : 2 ≤ l := by omega
          have hll : l + l = 2 * l := by omega
          rw [hll]
          have hn1_odd : Odd (2 * l - 1) := ⟨l - 1, by omega⟩
          exact even_step_right h1 hl
            (lower_odd_odd h1 h2 h3 h4 hm_odd hn1_odd (by omega) (by omega))
        · exact lower_odd_odd h1 h2 h3 h4 hm_odd hn_odd (by omega) (by omega)

theorem r1_main : H1 → H2 → H3 → H4 → ∀ m n : ℕ, cr (completeBipartiteGraph (Fin m) (Fin n)) = (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) := by
  intro h1 h2 h3 h4 m n
  exact le_antisymm (cr_completeBipartiteGraph_le m n) (lower_all h1 h2 h3 h4 m n)

end OMA.R_wp_turan_s_brick_factory_problem_R1

end R1Part

-- ===== Step H1 (credit: @julianibarz) =====

section H1Part

open OMA.S_wp_turan_s_brick_factory_problem Set

namespace OMA.H1Proof

lemma dist_sq_affine_comb (p a b : P) (t : ℝ) :
    (dist ((1 - t) • a + t • b) p) ^ 2 =
      (1 - t) * (dist a p) ^ 2 + t * (dist b p) ^ 2 - t * (1 - t) * (dist a b) ^ 2 := by
  have hsq : ∀ x y : P, (dist x y) ^ 2 =
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq]
  rw [hsq, hsq, hsq, hsq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma dist_convex_lt_of_sphere {p a b : P} {r t : ℝ}
    (ha : dist a p = r) (hb : dist b p = r) (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    dist ((1 - t) • a + t • b) p < r := by
  have hr : 0 < r := by
    have hpos : 0 < dist a b := dist_pos.mpr hab
    have htri : dist a b ≤ dist a p + dist b p := dist_triangle_right a b p
    linarith
  have hcomb : (dist ((1 - t) • a + t • b) p) ^ 2 < r ^ 2 := by
    rw [dist_sq_affine_comb, ha, hb]
    have hpos : 0 < (dist a b) ^ 2 := sq_pos_of_pos (dist_pos.mpr hab)
    have ht_prod : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    nlinarith
  nlinarith [dist_nonneg (x := (1 - t) • a + t • b) (y := p)]

lemma dist_convex_le_of_sphere {p a b : P} {r t : ℝ}
    (ha : dist a p = r) (hb : dist b p = r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist ((1 - t) • a + t • b) p ≤ r := by
  have hr : 0 ≤ r := by rw [← ha]; exact dist_nonneg
  have hcomb : (dist ((1 - t) • a + t • b) p) ^ 2 ≤ r ^ 2 := by
    rw [dist_sq_affine_comb, ha, hb]
    have hnn : 0 ≤ t * (1 - t) * (dist a b) ^ 2 := by positivity
    nlinarith
  nlinarith [dist_nonneg (x := (1 - t) • a + t • b) (y := p)]

/-- Two chords of a circle with 4 pairwise distinct endpoints intersect in at most one point. -/
lemma segment_inter_subsingleton_of_sphere {p a1 b1 a2 b2 : P} {r : ℝ}
    (ha1 : dist a1 p = r) (hb1 : dist b1 p = r) (ha2 : dist a2 p = r)
    (h12 : a1 ≠ b1) (h13 : a1 ≠ a2) (h23 : b1 ≠ a2) :
    (segment ℝ a1 b1 ∩ segment ℝ a2 b2).Subsingleton := by
  rintro q1 ⟨hq11, hq12⟩ q2 ⟨hq21, hq22⟩
  by_contra hne
  rw [segment_eq_image] at hq11 hq12 hq21 hq22
  rcases hq11 with ⟨s1, _, hs1⟩
  rcases hq12 with ⟨t1, _, ht1⟩
  rcases hq21 with ⟨s2, _, hs2⟩
  rcases hq22 with ⟨t2, _, ht2⟩
  have hts : t1 ≠ t2 := by
    intro h; subst h; exact hne (ht1.symm.trans ht2)
  have hdiff : t2 - t1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hts)
  let c : ℝ := (s2 - s1) / (t2 - t1)
  let u : ℝ := s1 - t1 * c
  have ha2_comb : (1 - u) • a1 + u • b1 = a2 := by
    have heq1 : (1 - s1) • a1 + s1 • b1 = (1 - t1) • a2 + t1 • b2 := hs1.trans ht1.symm
    have heq2 : (1 - s2) • a1 + s2 • b1 = (1 - t2) • a2 + t2 • b2 := hs2.trans ht2.symm
    ext k
    have h1k := congrArg (fun v : P => v.ofLp k) heq1
    have h2k := congrArg (fun v : P => v.ofLp k) heq2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1k h2k ⊢
    dsimp only [u, c]
    field_simp [hdiff]
    linear_combination t2 * h1k - t1 * h2k
  have hsq := dist_sq_affine_comb p a1 b1 u
  rw [ha2_comb, ha1, hb1, ha2] at hsq
  have hprod : u * (1 - u) * (dist a1 b1) ^ 2 = 0 := by linarith
  have hd_pos : (dist a1 b1) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (dist_pos.mpr h12))
  have hu01 : u * (1 - u) = 0 := (mul_eq_zero.mp hprod).resolve_right hd_pos
  rcases mul_eq_zero.mp hu01 with hu0 | hu1
  · rw [hu0] at ha2_comb; simp at ha2_comb; exact h13 ha2_comb
  · have hu1' : u = 1 := by linarith
    rw [hu1'] at ha2_comb
    simp at ha2_comb
    exact h23 ha2_comb

/-- 4-point circle chord lemma: for four pairwise distinct points on a circle, at least one of the
two chord pairings `(a1, b1), (a2, b2)` or `(a1, b2), (a2, b1)` consists of disjoint segments. -/
lemma chord_disjoint_of_sphere {p a1 b1 a2 b2 : P} {r : ℝ}
    (ha1 : dist a1 p = r) (hb1 : dist b1 p = r) (ha2 : dist a2 p = r) (hb2 : dist b2 p = r)
    (h12 : a1 ≠ b1) (h13 : a1 ≠ a2) (h14 : a1 ≠ b2)
    (h23 : b1 ≠ a2) (h24 : b1 ≠ b2) (h34 : a2 ≠ b2) :
    Disjoint (segment ℝ a1 b1) (segment ℝ a2 b2) ∨
    Disjoint (segment ℝ a1 b2) (segment ℝ a2 b1) := by
  by_contra hboth
  rw [not_or, Set.not_disjoint_iff, Set.not_disjoint_iff] at hboth
  rcases hboth with ⟨⟨q, hq1, hq2⟩, ⟨q', hq1', hq2'⟩⟩
  rw [segment_eq_image] at hq1 hq2 hq1' hq2'
  rcases hq1 with ⟨s, ⟨hs0, hs1⟩, hqs⟩
  rcases hq2 with ⟨t, ⟨ht0, ht1⟩, hqt⟩
  rcases hq1' with ⟨s', ⟨hs'0, hs'1⟩, hqs'⟩
  rcases hq2' with ⟨t', ⟨ht'0, ht'1⟩, hqt'⟩
  have strict_param : ∀ {x y z w : P} {u v : ℝ},
      dist x p = r → dist y p = r → dist z p = r → dist w p = r →
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      (1 - u) • x + u • y = (1 - v) • z + v • w →
      0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 := by
    intro x y z w u v hx hy hz hw hxy hxz hxw hyz hyw hzw hu0 hu1 hv0 hv1 heq
    have hu0' : 0 < u := by
      rcases eq_or_lt_of_le hu0 with rfl | hlt
      · exfalso
        simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
        rcases eq_or_lt_of_le hv0 with rfl | hv0'
        · simp at heq; exact hxz heq
        · rcases eq_or_lt_of_le hv1 with rfl | hv1'
          · simp at heq; exact hxw heq
          · have := dist_convex_lt_of_sphere hz hw hzw hv0' hv1'
            rw [← heq, hx] at this; exact lt_irrefl r this
      · exact hlt
    have hu1' : u < 1 := by
      rcases eq_or_lt_of_le hu1 with rfl | hlt
      · exfalso
        simp only [sub_self, zero_smul, one_smul, zero_add] at heq
        rcases eq_or_lt_of_le hv0 with rfl | hv0'
        · simp at heq; exact hyz heq
        · rcases eq_or_lt_of_le hv1 with rfl | hv1'
          · simp at heq; exact hyw heq
          · have := dist_convex_lt_of_sphere hz hw hzw hv0' hv1'
            rw [← heq, hy] at this; exact lt_irrefl r this
      · exact hlt
    have hv0' : 0 < v := by
      rcases eq_or_lt_of_le hv0 with rfl | hlt
      · exfalso
        simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
        have := dist_convex_lt_of_sphere hx hy hxy hu0' hu1'
        rw [heq, hz] at this; exact lt_irrefl r this
      · exact hlt
    have hv1' : v < 1 := by
      rcases eq_or_lt_of_le hv1 with rfl | hlt
      · exfalso
        simp only [sub_self, zero_smul, one_smul, zero_add] at heq
        have := dist_convex_lt_of_sphere hx hy hxy hu0' hu1'
        rw [heq, hw] at this; exact lt_irrefl r this
      · exact hlt
    exact ⟨hu0', hu1', hv0', hv1'⟩
  have hq_eq : (1 - s) • a1 + s • b1 = (1 - t) • a2 + t • b2 := hqs.trans hqt.symm
  have hq'_eq : (1 - s') • a1 + s' • b2 = (1 - t') • a2 + t' • b1 := hqs'.trans hqt'.symm
  obtain ⟨hs0', hs1', ht0', ht1'⟩ :=
    strict_param ha1 hb1 ha2 hb2 h12 h13 h14 h23 h24 h34 hs0 hs1 ht0 ht1 hq_eq
  obtain ⟨hs'0', hs'1', ht'0', ht'1'⟩ :=
    strict_param ha1 hb2 ha2 hb1 h14 h13 h12 h34.symm h24.symm h23.symm
      hs'0 hs'1 ht'0 ht'1 hq'_eq
  let α : ℝ := s' * (1 - s) + t * (1 - s')
  let β : ℝ := s' * s - t * t'
  let γ : ℝ := s' * (1 - t) + t * (1 - t')
  have hα : 0 < α := by dsimp only [α]; nlinarith
  have hγ : 0 < γ := by dsimp only [γ]; nlinarith
  have hsum : α + β = γ := by dsimp only [α, β, γ]; ring
  have hlin : α • a1 + β • b1 = γ • a2 := by
    have h1 := congrArg (fun v : P => s' • v) hq_eq
    have h2 := congrArg (fun v : P => t • v) hq'_eq
    ext k
    have h1k := congrArg (fun v : P => v.ofLp k) h1
    have h2k := congrArg (fun v : P => v.ofLp k) h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1k h2k ⊢
    dsimp only [α, β, γ]
    linarith
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · have hcomb : (1 - (-β) / α) • a2 + ((-β) / α) • b1 = a1 := by
      have h1 : 1 - (-β) / α = γ / α := by
        rw [one_sub_div (ne_of_gt hα)]
        exact congrArg (· / α) (by linarith)
      rw [h1]
      ext k
      have hk := congrArg (fun v : P => v.ofLp k) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      field_simp [ne_of_gt hα]
      linarith
    have hlt := dist_convex_lt_of_sphere (t := (-β) / α) ha2 hb1 h23.symm
      (div_pos (by linarith) hα) (by rw [div_lt_one hα]; linarith)
    rw [hcomb, ha1] at hlt
    exact lt_irrefl r hlt
  · have hαγ : α = γ := by linarith
    rw [hβ, zero_smul, add_zero, hαγ] at hlin
    exact h13 (smul_right_injective P (ne_of_gt hγ) hlin)
  · have hcomb : (1 - β / γ) • a1 + (β / γ) • b1 = a2 := by
      have h1 : 1 - β / γ = α / γ := by
        rw [one_sub_div (ne_of_gt hγ)]
        exact congrArg (· / γ) (by linarith)
      rw [h1]
      ext k
      have hk := congrArg (fun v : P => v.ofLp k) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      field_simp [ne_of_gt hγ]
      linarith
    have hlt := dist_convex_lt_of_sphere (t := β / γ) ha1 hb1 h12
      (div_pos hβ hγ) (by rw [div_lt_one hγ]; linarith)
    rw [hcomb, ha2] at hlt
    exact lt_irrefl r hlt

/-- First entry time and last exit time of an arc through a ball around an interior point `p`. -/
lemma exists_entry_exit_ball {x y p : P} {r : ℝ} (hr : 0 < r)
    (γ : Path x y) (t0 : unitInterval) (ht0 : γ t0 = p)
    (hx : r < dist x p) (hy : r < dist y p) :
    ∃ s1 s2 : unitInterval,
      0 < (s1 : ℝ) ∧ s1 < t0 ∧ t0 < s2 ∧ (s2 : ℝ) < 1 ∧
      dist (γ s1) p = r ∧ dist (γ s2) p = r ∧
      (∀ t : unitInterval, t < s1 → r < dist (γ t) p) ∧
      (∀ t : unitInterval, s2 < t → r < dist (γ t) p) := by
  have hcont : Continuous fun t : unitInterval => dist (γ t) p :=
    γ.continuous.dist continuous_const
  -- Entry time s1
  let S1 : Set unitInterval := {t | t ≤ t0 ∧ dist (γ t) p ≤ r}
  have hS1_closed : IsClosed S1 :=
    isClosed_Iic.inter (isClosed_le hcont continuous_const)
  have hS1_compact : IsCompact S1 := hS1_closed.isCompact
  have hS1_ne : S1.Nonempty := ⟨t0, le_rfl, by rw [ht0, dist_self]; linarith⟩
  obtain ⟨s1, hs1_mem, hs1_min⟩ := hS1_compact.exists_isLeast hS1_ne
  have hs1_gt0 : 0 < (s1 : ℝ) := by
    refine lt_of_le_of_ne s1.2.1 ?_
    intro h0
    have hs1_0 : s1 = 0 := Subtype.ext h0.symm
    have hle := hs1_mem.2
    rw [hs1_0, γ.source] at hle
    linarith
  have hs1_dist : dist (γ s1) p = r := by
    refine le_antisymm hs1_mem.2 ?_
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {t : unitInterval | dist (γ t) p < r} :=
      isOpen_lt hcont continuous_const
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen s1 hlt
    let δ : ℝ := min ((s1 : ℝ) / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let t' : unitInterval := ⟨(s1 : ℝ) - δ,
      ⟨by have : δ ≤ (s1 : ℝ) / 2 := min_le_left _ _; linarith,
       by linarith [s1.2.2]⟩⟩
    have ht'_lt : t' < s1 := show (s1 : ℝ) - δ < (s1 : ℝ) by linarith
    have ht'_ball : t' ∈ Metric.ball s1 ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : δ ≤ ε / 2 := min_le_right _ _
      show |((s1 : ℝ) - δ) - (s1 : ℝ)| < ε
      rw [show ((s1 : ℝ) - δ) - (s1 : ℝ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      linarith
    have ht'_dist : dist (γ t') p < r := hball ht'_ball
    have ht'_mem : t' ∈ S1 := ⟨le_trans (le_of_lt ht'_lt) hs1_mem.1, le_of_lt ht'_dist⟩
    exact not_lt_of_ge (hs1_min ht'_mem) ht'_lt
  have hs1_lt_t0 : s1 < t0 := by
    refine lt_of_le_of_ne hs1_mem.1 ?_
    intro h
    rw [h, ht0, dist_self] at hs1_dist
    linarith
  -- Exit time s2
  let S2 : Set unitInterval := {t | t0 ≤ t ∧ dist (γ t) p ≤ r}
  have hS2_closed : IsClosed S2 :=
    isClosed_Ici.inter (isClosed_le hcont continuous_const)
  have hS2_compact : IsCompact S2 := hS2_closed.isCompact
  have hS2_ne : S2.Nonempty := ⟨t0, le_rfl, by rw [ht0, dist_self]; linarith⟩
  obtain ⟨s2, hs2_mem, hs2_max⟩ := hS2_compact.exists_isGreatest hS2_ne
  have hs2_lt1 : (s2 : ℝ) < 1 := by
    refine lt_of_le_of_ne s2.2.2 ?_
    intro h1
    have hs2_1 : s2 = 1 := Subtype.ext h1
    have hle := hs2_mem.2
    rw [hs2_1, γ.target] at hle
    linarith
  have hs2_dist : dist (γ s2) p = r := by
    refine le_antisymm hs2_mem.2 ?_
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {t : unitInterval | dist (γ t) p < r} :=
      isOpen_lt hcont continuous_const
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen s2 hlt
    let δ : ℝ := min ((1 - (s2 : ℝ)) / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let t' : unitInterval := ⟨(s2 : ℝ) + δ,
      ⟨by linarith [s2.2.1],
       by have : δ ≤ (1 - (s2 : ℝ)) / 2 := min_le_left _ _; linarith⟩⟩
    have ht'_gt : s2 < t' := show (s2 : ℝ) < (s2 : ℝ) + δ by linarith
    have ht'_ball : t' ∈ Metric.ball s2 ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : δ ≤ ε / 2 := min_le_right _ _
      show |((s2 : ℝ) + δ) - (s2 : ℝ)| < ε
      rw [show ((s2 : ℝ) + δ) - (s2 : ℝ) = δ by ring, abs_of_pos hδ_pos]
      linarith
    have ht'_dist : dist (γ t') p < r := hball ht'_ball
    have ht'_mem : t' ∈ S2 := ⟨le_trans hs2_mem.1 (le_of_lt ht'_gt), le_of_lt ht'_dist⟩
    exact not_lt_of_ge (hs2_max ht'_mem) ht'_gt
  have ht0_lt_s2 : t0 < s2 := by
    refine lt_of_le_of_ne hs2_mem.1 ?_
    intro h
    rw [← h, ht0, dist_self] at hs2_dist
    linarith
  refine ⟨s1, s2, hs1_gt0, hs1_lt_t0, ht0_lt_s2, hs2_lt1, hs1_dist, hs2_dist, ?_, ?_⟩
  · intro t ht
    by_contra hle
    push Not at hle
    have hmem : t ∈ S1 := ⟨le_trans (le_of_lt ht) hs1_mem.1, hle⟩
    exact not_lt_of_ge (hs1_min hmem) ht
  · intro t ht
    by_contra hle
    push Not at hle
    have hmem : t ∈ S2 := ⟨le_trans hs2_mem.1 (le_of_lt ht), hle⟩
    exact not_lt_of_ge (hs2_max hmem) ht

/-- Splice prefix of `γ1` up to `s1`, straight segment `[γ1 s1, γ2 s2]`, and suffix of `γ2` from `s2`. -/
noncomputable def splicePath {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) : Path x1 y2 :=
  let p1 : Path x1 (γ1 s1) := {
    toFun := fun t => γ1 ⟨(t : ℝ) * (s1 : ℝ),
      ⟨mul_nonneg t.2.1 s1.2.1, by nlinarith [t.2.1, t.2.2, s1.2.1, s1.2.2]⟩⟩
    continuous_toFun := γ1.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
    source' := by
      convert γ1.source using 1
      congr 1; apply Subtype.ext; simp
    target' := by
      congr 1; apply Subtype.ext; simp
  }
  let p2 : Path (γ1 s1) (γ2 s2) := {
    toFun := fun t => (1 - (t : ℝ)) • γ1 s1 + (t : ℝ) • γ2 s2
    continuous_toFun :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    source' := by simp
    target' := by simp
  }
  let p3 : Path (γ2 s2) y2 := {
    toFun := fun t => γ2 ⟨(s2 : ℝ) + (t : ℝ) * (1 - (s2 : ℝ)),
      ⟨by nlinarith [t.2.1, s2.2.1, s2.2.2], by nlinarith [t.2.2, s2.2.2]⟩⟩
    continuous_toFun := γ2.continuous.comp
      (Continuous.subtype_mk
        (continuous_const.add (continuous_subtype_val.mul continuous_const)) _)
    source' := by
      congr 1; apply Subtype.ext; simp
    target' := by
      convert γ2.target using 1
      congr 1; apply Subtype.ext; simp
  }
  (p1.trans p2).trans p3

lemma splicePath_lt_quarter {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 4) :
    splicePath γ1 s1 γ2 s2 t =
      γ1 ⟨4 * (t : ℝ) * (s1 : ℝ),
        ⟨by nlinarith [t.2.1, s1.2.1], by nlinarith [t.2.1, s1.2.1, s1.2.2]⟩⟩ := by
  dsimp only [splicePath]
  have h1 : (t : ℝ) ≤ 1 / 2 := by linarith
  rw [Path.trans_apply, dif_pos h1]
  have h2 : (⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ : unitInterval).val ≤ 1 / 2 := by
    change 2 * (t : ℝ) ≤ 1 / 2; linarith
  rw [Path.trans_apply, dif_pos h2]
  show γ1 _ = γ1 _
  congr 1
  apply Subtype.ext
  change 2 * (2 * (t : ℝ)) * (s1 : ℝ) = 4 * (t : ℝ) * (s1 : ℝ)
  ring

lemma splicePath_mid {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) (t : unitInterval)
    (ht1 : 1 / 4 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 1 / 2) :
    splicePath γ1 s1 γ2 s2 t =
      (1 - (4 * (t : ℝ) - 1)) • γ1 s1 + (4 * (t : ℝ) - 1) • γ2 s2 := by
  rcases eq_or_lt_of_le ht1 with h14 | h14
  · rw [splicePath_lt_quarter γ1 s1 γ2 s2 t (le_of_eq h14.symm)]
    have hs : (⟨4 * (t : ℝ) * (s1 : ℝ),
        ⟨by nlinarith [t.2.1, s1.2.1], by nlinarith [t.2.1, s1.2.1, s1.2.2]⟩⟩ : unitInterval) = s1 :=
      Subtype.ext (show 4 * (t : ℝ) * (s1 : ℝ) = (s1 : ℝ) by rw [← h14]; ring)
    rw [hs, ← h14]
    norm_num
  · dsimp only [splicePath]
    rw [Path.trans_apply, dif_pos ht2]
    have h2 : ¬ ((⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ : unitInterval).val ≤ 1 / 2) := by
      change ¬ (2 * (t : ℝ) ≤ 1 / 2); linarith
    rw [Path.trans_apply, dif_neg h2]
    show (1 - (2 * (2 * (t : ℝ)) - 1)) • γ1 s1 + (2 * (2 * (t : ℝ)) - 1) • γ2 s2 = _
    have : 2 * (2 * (t : ℝ)) - 1 = 4 * (t : ℝ) - 1 := by ring
    rw [this]

lemma splicePath_gt_half {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) (t : unitInterval) (ht : 1 / 2 < (t : ℝ)) :
    splicePath γ1 s1 γ2 s2 t =
      γ2 ⟨(s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)),
        ⟨by nlinarith [s2.2.1, s2.2.2], by nlinarith [t.2.2, s2.2.2]⟩⟩ := by
  dsimp only [splicePath]
  rw [Path.trans_apply, dif_neg (not_le.mpr ht)]
  rfl

lemma splicePath_image_Ioo {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) (hs1 : 0 < (s1 : ℝ)) (hs2 : (s2 : ℝ) < 1) :
    (splicePath γ1 s1 γ2 s2) '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} ⊆
      (γ1 '' {t : unitInterval | 0 < (t : ℝ) ∧ t < s1}) ∪
      segment ℝ (γ1 s1) (γ2 s2) ∪
      (γ2 '' {t : unitInterval | s2 < t ∧ (t : ℝ) < 1}) := by
  rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
  by_cases h14 : (t : ℝ) < 1 / 4
  · left; left
    rw [splicePath_lt_quarter γ1 s1 γ2 s2 t (le_of_lt h14)]
    refine ⟨⟨4 * (t : ℝ) * (s1 : ℝ),
      ⟨by nlinarith [t.2.1, s1.2.1], by nlinarith [s1.2.2]⟩⟩, ⟨?_, ?_⟩, rfl⟩
    · show (0 : ℝ) < 4 * (t : ℝ) * (s1 : ℝ); nlinarith
    · show 4 * (t : ℝ) * (s1 : ℝ) < (s1 : ℝ); nlinarith
  · by_cases h12 : (t : ℝ) ≤ 1 / 2
    · left; right
      rw [splicePath_mid γ1 s1 γ2 s2 t (not_lt.mp h14) h12, segment_eq_image]
      refine ⟨4 * (t : ℝ) - 1, ⟨by linarith, by linarith⟩, rfl⟩
    · right
      rw [splicePath_gt_half γ1 s1 γ2 s2 t (not_le.mp h12)]
      refine ⟨⟨(s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)),
        ⟨by nlinarith [s2.2.1, s2.2.2], by nlinarith [s2.2.2]⟩⟩, ⟨?_, ?_⟩, rfl⟩
      · show (s2 : ℝ) < (s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)); nlinarith
      · show (s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)) < 1; nlinarith

lemma splicePath_self_inter_finite {x1 y1 x2 y2 p : P} {r : ℝ}
    (γ1 : Path x1 y1) (hγ1 : Function.Injective γ1) (s1 : unitInterval) (hs1 : 0 < (s1 : ℝ))
    (γ2 : Path x2 y2) (hγ2 : Function.Injective γ2) (s2 : unitInterval) (hs2 : (s2 : ℝ) < 1)
    (ha : dist (γ1 s1) p = r) (hb : dist (γ2 s2) p = r) (hab : γ1 s1 ≠ γ2 s2)
    (hout1 : ∀ t : unitInterval, t < s1 → r < dist (γ1 t) p)
    (hout2 : ∀ t : unitInterval, s2 < t → r < dist (γ2 t) p)
    (hfin_inter : ((γ1 '' {t : unitInterval | t < s1}) ∩
      (γ2 '' {t : unitInterval | s2 < t})).Finite) :
    {q : unitInterval × unitInterval |
      q.1 < q.2 ∧ splicePath γ1 s1 γ2 s2 q.1 = splicePath γ1 s1 γ2 s2 q.2}.Finite := by
  let γ := splicePath γ1 s1 γ2 s2
  let S := {q : unitInterval × unitInterval | q.1 < q.2 ∧ γ q.1 = γ q.2}
  let I := (γ1 '' {t : unitInterval | t < s1}) ∩ (γ2 '' {t : unitInterval | s2 < t})
  have hdist_lt : ∀ t : unitInterval, (t : ℝ) < 1 / 4 → r < dist (γ t) p := by
    intro t ht
    change r < dist (splicePath γ1 s1 γ2 s2 t) p
    rw [splicePath_lt_quarter γ1 s1 γ2 s2 t (le_of_lt ht)]
    exact hout1 _ (show 4 * (t : ℝ) * (s1 : ℝ) < (s1 : ℝ) by nlinarith)
  have hdist_gt : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → r < dist (γ t) p := by
    intro t ht
    change r < dist (splicePath γ1 s1 γ2 s2 t) p
    rw [splicePath_gt_half γ1 s1 γ2 s2 t ht]
    exact hout2 _ (show (s2 : ℝ) < (s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)) by nlinarith)
  have hdist_mid : ∀ t : unitInterval, 1 / 4 < (t : ℝ) → (t : ℝ) < 1 / 2 → dist (γ t) p < r := by
    intro t h1 h2
    change dist (splicePath γ1 s1 γ2 s2 t) p < r
    rw [splicePath_mid γ1 s1 γ2 s2 t (le_of_lt h1) (le_of_lt h2)]
    exact dist_convex_lt_of_sphere ha hb hab (by linarith) (by linarith)
  have hdist_14 : ∀ t : unitInterval, (t : ℝ) = 1 / 4 → γ t = γ1 s1 := by
    intro t ht
    change splicePath γ1 s1 γ2 s2 t = γ1 s1
    rw [splicePath_mid γ1 s1 γ2 s2 t (by linarith) (by linarith), ht]
    norm_num
  have hdist_12 : ∀ t : unitInterval, (t : ℝ) = 1 / 2 → γ t = γ2 s2 := by
    intro t ht
    change splicePath γ1 s1 γ2 s2 t = γ2 s2
    rw [splicePath_mid γ1 s1 γ2 s2 t (by linarith) (by linarith), ht]
    norm_num
  have hinj_L : ∀ a b : unitInterval, (a : ℝ) < 1 / 4 → (b : ℝ) < 1 / 4 → γ a = γ b → a = b := by
    intro a b ha' hb' heq
    change splicePath γ1 s1 γ2 s2 a = splicePath γ1 s1 γ2 s2 b at heq
    rw [splicePath_lt_quarter γ1 s1 γ2 s2 a (le_of_lt ha'),
      splicePath_lt_quarter γ1 s1 γ2 s2 b (le_of_lt hb')] at heq
    have hsub := congrArg Subtype.val (hγ1 heq)
    dsimp only at hsub
    exact Subtype.ext (by nlinarith)
  have hinj_M : ∀ a b : unitInterval, 1 / 4 ≤ (a : ℝ) → (a : ℝ) ≤ 1 / 2 →
      1 / 4 ≤ (b : ℝ) → (b : ℝ) ≤ 1 / 2 → γ a = γ b → a = b := by
    intro a b ha1 ha2 hb1 hb2 heq
    change splicePath γ1 s1 γ2 s2 a = splicePath γ1 s1 γ2 s2 b at heq
    rw [splicePath_mid γ1 s1 γ2 s2 a ha1 ha2, splicePath_mid γ1 s1 γ2 s2 b hb1 hb2] at heq
    have hdiff : ((4 * (a : ℝ) - 1) - (4 * (b : ℝ) - 1)) • (γ2 s2 - γ1 s1) = 0 := by
      have h1 : (1 - (4 * (a : ℝ) - 1)) • γ1 s1 + (4 * (a : ℝ) - 1) • γ2 s2 =
          γ1 s1 + (4 * (a : ℝ) - 1) • (γ2 s2 - γ1 s1) := by module
      have h2 : (1 - (4 * (b : ℝ) - 1)) • γ1 s1 + (4 * (b : ℝ) - 1) • γ2 s2 =
          γ1 s1 + (4 * (b : ℝ) - 1) • (γ2 s2 - γ1 s1) := by module
      rw [h1, h2] at heq
      have h3 := add_left_cancel heq
      rw [sub_smul, h3, sub_self]
    have hne : γ2 s2 - γ1 s1 ≠ 0 := sub_ne_zero.mpr hab.symm
    have h0 : (4 * (a : ℝ) - 1) - (4 * (b : ℝ) - 1) = 0 :=
      (smul_eq_zero.mp hdiff).resolve_right hne
    exact Subtype.ext (by linarith)
  have hinj_R : ∀ a b : unitInterval, 1 / 2 < (a : ℝ) → 1 / 2 < (b : ℝ) → γ a = γ b → a = b := by
    intro a b ha' hb' heq
    change splicePath γ1 s1 γ2 s2 a = splicePath γ1 s1 γ2 s2 b at heq
    rw [splicePath_gt_half γ1 s1 γ2 s2 a ha', splicePath_gt_half γ1 s1 γ2 s2 b hb'] at heq
    have hsub := congrArg Subtype.val (hγ2 heq)
    dsimp only at hsub
    exact Subtype.ext (by nlinarith)
  have hsplit : ∀ q ∈ S, (q.1 : ℝ) < 1 / 4 ∧ 1 / 2 < (q.2 : ℝ) := by
    rintro ⟨a, b⟩ ⟨hab, heq⟩
    have hab' : (a : ℝ) < (b : ℝ) := hab
    by_cases ha14 : (a : ℝ) < 1 / 4
    · refine ⟨ha14, ?_⟩
      by_contra hle
      push Not at hle
      have hda := hdist_lt a ha14
      by_cases hb14 : (b : ℝ) < 1 / 4
      · exact ne_of_lt hab (hinj_L a b ha14 hb14 heq)
      · have hdb : dist (γ b) p ≤ r := by
          change dist (splicePath γ1 s1 γ2 s2 b) p ≤ r
          rw [splicePath_mid γ1 s1 γ2 s2 b (not_lt.mp hb14) hle]
          exact dist_convex_le_of_sphere ha hb (by linarith [not_lt.mp hb14]) (by linarith)
        rw [← heq] at hdb
        linarith
    · exfalso
      have ha_ge : 1 / 4 ≤ (a : ℝ) := not_lt.mp ha14
      by_cases ha12 : (a : ℝ) ≤ 1 / 2
      · by_cases hb12 : (b : ℝ) ≤ 1 / 2
        · exact ne_of_lt hab (hinj_M a b ha_ge ha12 (by linarith) hb12 heq)
        · have hdb := hdist_gt b (not_le.mp hb12)
          have hda : dist (γ a) p ≤ r := by
            change dist (splicePath γ1 s1 γ2 s2 a) p ≤ r
            rw [splicePath_mid γ1 s1 γ2 s2 a ha_ge ha12]
            exact dist_convex_le_of_sphere ha hb (by linarith) (by linarith)
          rw [heq] at hda
          linarith
      · exact ne_of_lt hab (hinj_R a b (not_le.mp ha12) (by linarith [not_le.mp ha12]) heq)
  let f : unitInterval × unitInterval → P := fun q => γ q.1
  have hmaps : f '' S ⊆ I := by
    rintro _ ⟨⟨a, b⟩, hmem, rfl⟩
    obtain ⟨ha14, hb12⟩ := hsplit (a, b) hmem
    refine ⟨?_, ?_⟩
    · change splicePath γ1 s1 γ2 s2 a ∈ _
      rw [splicePath_lt_quarter γ1 s1 γ2 s2 a (le_of_lt ha14)]
      exact ⟨_, show 4 * (a : ℝ) * (s1 : ℝ) < (s1 : ℝ) by nlinarith, rfl⟩
    · change γ a ∈ _
      rw [hmem.2]
      change splicePath γ1 s1 γ2 s2 b ∈ _
      rw [splicePath_gt_half γ1 s1 γ2 s2 b hb12]
      exact ⟨_, show (s2 : ℝ) < (s2 : ℝ) + (2 * (b : ℝ) - 1) * (1 - (s2 : ℝ)) by nlinarith, rfl⟩
  have hinj : Set.InjOn f S := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hfeq
    obtain ⟨ha1, hb1⟩ := hsplit (a1, b1) h1
    obtain ⟨ha2, hb2⟩ := hsplit (a2, b2) h2
    have ha : a1 = a2 := hinj_L a1 a2 ha1 ha2 hfeq
    have hb : b1 = b2 := hinj_R b1 b2 hb1 hb2 (h1.2.symm.trans (hfeq.trans h2.2))
    exact Prod.ext ha hb
  exact (hfin_inter.subset hmaps).of_finite_image hinj

/-- Shortcutting a path with finitely many self-intersections produces an injective path with
interior image contained in the original interior image. -/
lemma shortcut_path {x y : P} (hxy : x ≠ y) (γ : Path x y)
    (hfin : {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}.Finite) :
    ∃ γ' : Path x y, Function.Injective γ' ∧
      γ' '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} ⊆
        γ '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  generalize hk : {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}.ncard = k
  induction k using Nat.strong_induction_on generalizing γ with
  | h k ih =>
    by_cases hempty : {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2} = ∅
    · refine ⟨γ, ?_, subset_rfl⟩
      intro t1 t2 heq
      rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
      · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hempty (t1, t2) ⟨hlt, heq⟩
      · rfl
      · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hempty (t2, t1) ⟨hgt, heq.symm⟩
    · obtain ⟨⟨s1, s2⟩, hs12, hγs⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have hs1_lt_s2 : (s1 : ℝ) < (s2 : ℝ) := hs12
      have hnot01 : ¬ ((s1 : ℝ) = 0 ∧ (s2 : ℝ) = 1) := by
        rintro ⟨h0, h1⟩
        have hs1' : s1 = 0 := Subtype.ext h0
        have hs2' : s2 = 1 := Subtype.ext h1
        rw [hs1', hs2', γ.source, γ.target] at hγs
        exact hxy hγs
      by_cases hs10 : (s1 : ℝ) = 0
      · have hs2_lt1 : (s2 : ℝ) < 1 := lt_of_le_of_ne s2.2.2 (fun h => hnot01 ⟨hs10, h⟩)
        let φ : unitInterval → unitInterval := fun t =>
          ⟨(s2 : ℝ) + (t : ℝ) * (1 - (s2 : ℝ)),
            ⟨by nlinarith [t.2.1, s2.2.1], by nlinarith [t.2.2, s2.2.2]⟩⟩
        have hφ_cont : Continuous φ :=
          Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
        have hφ_strict : StrictMono φ := by
          intro a b hab
          show (s2 : ℝ) + (a : ℝ) * (1 - (s2 : ℝ)) < (s2 : ℝ) + (b : ℝ) * (1 - (s2 : ℝ))
          have : (a : ℝ) < (b : ℝ) := hab
          nlinarith
        let γ1 : Path x y := {
          toFun := fun t => γ (φ t)
          continuous_toFun := γ.continuous.comp hφ_cont
          source' := by
            have h0 : φ 0 = s2 := Subtype.ext (by simp [φ])
            have hs1' : s1 = 0 := Subtype.ext hs10
            rw [h0, ← hγs, hs1', γ.source]
          target' := by
            have h1 : φ 1 = 1 := Subtype.ext (by simp [φ])
            rw [h1, γ.target]
        }
        let emb : unitInterval × unitInterval → unitInterval × unitInterval :=
          fun p => (φ p.1, φ p.2)
        have hemb_inj : Function.Injective emb := by
          intro p q h
          simp only [emb, Prod.mk.injEq] at h
          exact Prod.ext (hφ_strict.injective h.1) (hφ_strict.injective h.2)
        let S := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}
        let S1 := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ1 p.1 = γ1 p.2}
        have hsub : emb '' S1 ⊆ S \ {(s1, s2)} := by
          rintro _ ⟨⟨a, b⟩, ⟨hab, heq⟩, rfl⟩
          refine ⟨⟨hφ_strict hab, heq⟩, ?_⟩
          intro hpair
          have h1 := congrArg (fun p : unitInterval × unitInterval => (p.1 : ℝ)) hpair
          simp only [emb, φ] at h1
          have : (0 : ℝ) ≤ (a : ℝ) * (1 - (s2 : ℝ)) := mul_nonneg a.2.1 (by linarith)
          linarith
        have hfin1 : S1.Finite :=
          (hfin.subset (hsub.trans sdiff_subset)).of_finite_image hemb_inj.injOn
        have hlt_k : S1.ncard < k := by
          have hk' : S.ncard = k := hk
          have h1 : S1.ncard = (emb '' S1).ncard := (Set.ncard_image_of_injective S1 hemb_inj).symm
          have hmem : (s1, s2) ∈ S := ⟨hs12, hγs⟩
          have h2 : (emb '' S1).ncard ≤ (S \ {(s1, s2)}).ncard :=
            Set.ncard_le_ncard hsub hfin.sdiff
          have h3 : (S \ {(s1, s2)}).ncard < S.ncard := by
            rw [Set.ncard_sdiff_singleton_of_mem hmem]
            have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨(s1, s2), hmem⟩
            omega
          omega
        obtain ⟨γ', hγ'_inj, hγ'_sub⟩ := ih S1.ncard hlt_k γ1 hfin1 rfl
        refine ⟨γ', hγ'_inj, hγ'_sub.trans ?_⟩
        rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨φ t, ⟨?_, ?_⟩, rfl⟩
        · show (0 : ℝ) < (s2 : ℝ) + (t : ℝ) * (1 - (s2 : ℝ)); nlinarith [s1.2.1]
        · show (s2 : ℝ) + (t : ℝ) * (1 - (s2 : ℝ)) < 1; nlinarith
      · by_cases hs21 : (s2 : ℝ) = 1
        · have hs1_gt0 : 0 < (s1 : ℝ) := lt_of_le_of_ne s1.2.1 (Ne.symm hs10)
          let φ : unitInterval → unitInterval := fun t =>
            ⟨(t : ℝ) * (s1 : ℝ),
              ⟨mul_nonneg t.2.1 s1.2.1, by nlinarith [t.2.2, s1.2.2]⟩⟩
          have hφ_cont : Continuous φ :=
            Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
          have hφ_strict : StrictMono φ := by
            intro a b hab
            show (a : ℝ) * (s1 : ℝ) < (b : ℝ) * (s1 : ℝ)
            have : (a : ℝ) < (b : ℝ) := hab
            nlinarith
          let γ1 : Path x y := {
            toFun := fun t => γ (φ t)
            continuous_toFun := γ.continuous.comp hφ_cont
            source' := by
              have h0 : φ 0 = 0 := Subtype.ext (by simp [φ])
              rw [h0, γ.source]
            target' := by
              have h1 : φ 1 = s1 := Subtype.ext (by simp [φ])
              have hs2' : s2 = 1 := Subtype.ext hs21
              rw [h1, hγs, hs2', γ.target]
          }
          let emb : unitInterval × unitInterval → unitInterval × unitInterval :=
            fun p => (φ p.1, φ p.2)
          have hemb_inj : Function.Injective emb := by
            intro p q h
            simp only [emb, Prod.mk.injEq] at h
            exact Prod.ext (hφ_strict.injective h.1) (hφ_strict.injective h.2)
          let S := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}
          let S1 := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ1 p.1 = γ1 p.2}
          have hsub : emb '' S1 ⊆ S \ {(s1, s2)} := by
            rintro _ ⟨⟨a, b⟩, ⟨hab, heq⟩, rfl⟩
            refine ⟨⟨hφ_strict hab, heq⟩, ?_⟩
            intro hpair
            have h2 := congrArg (fun p : unitInterval × unitInterval => (p.2 : ℝ)) hpair
            simp only [emb, φ] at h2
            nlinarith [b.2.2]
          have hfin1 : S1.Finite :=
            (hfin.subset (hsub.trans sdiff_subset)).of_finite_image hemb_inj.injOn
          have hlt_k : S1.ncard < k := by
            have hk' : S.ncard = k := hk
            have h1 : S1.ncard = (emb '' S1).ncard := (Set.ncard_image_of_injective S1 hemb_inj).symm
            have hmem : (s1, s2) ∈ S := ⟨hs12, hγs⟩
            have h2 : (emb '' S1).ncard ≤ (S \ {(s1, s2)}).ncard :=
              Set.ncard_le_ncard hsub hfin.sdiff
            have h3 : (S \ {(s1, s2)}).ncard < S.ncard := by
              rw [Set.ncard_sdiff_singleton_of_mem hmem]
              have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨(s1, s2), hmem⟩
              omega
            omega
          obtain ⟨γ', hγ'_inj, hγ'_sub⟩ := ih S1.ncard hlt_k γ1 hfin1 rfl
          refine ⟨γ', hγ'_inj, hγ'_sub.trans ?_⟩
          rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
          refine ⟨φ t, ⟨?_, ?_⟩, rfl⟩
          · show (0 : ℝ) < (t : ℝ) * (s1 : ℝ); nlinarith
          · show (t : ℝ) * (s1 : ℝ) < 1; nlinarith [s1.2.2]
        · have hs1_gt0 : 0 < (s1 : ℝ) := lt_of_le_of_ne s1.2.1 (Ne.symm hs10)
          have hs2_lt1 : (s2 : ℝ) < 1 := lt_of_le_of_ne s2.2.2 hs21
          let φL : unitInterval → unitInterval := fun t =>
            ⟨min 1 (2 * (t : ℝ) * (s1 : ℝ)),
              ⟨le_min (by norm_num) (by nlinarith [t.2.1, s1.2.1]), min_le_left _ _⟩⟩
          let φR : unitInterval → unitInterval := fun t =>
            ⟨max 0 ((s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ))),
              ⟨le_max_left _ _, max_le (by norm_num) (by nlinarith [t.2.2, s2.2.2])⟩⟩
          let γ1_fun : unitInterval → P := fun t =>
            if (t : ℝ) ≤ 1 / 2 then γ (φL t) else γ (φR t)
          have hmatch : ∀ t : unitInterval, (t : ℝ) = 1 / 2 → γ (φL t) = γ (φR t) := by
            intro t ht
            have hL : φL t = s1 := Subtype.ext (by
              show min 1 (2 * (t : ℝ) * (s1 : ℝ)) = (s1 : ℝ)
              rw [ht]; have : 2 * (1 / 2 : ℝ) * (s1 : ℝ) = (s1 : ℝ) := by ring
              rw [this, min_eq_right s1.2.2])
            have hR : φR t = s2 := Subtype.ext (by
              show max 0 ((s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ))) = (s2 : ℝ)
              rw [ht]; have : (s2 : ℝ) + (2 * (1 / 2 : ℝ) - 1) * (1 - (s2 : ℝ)) = (s2 : ℝ) := by ring
              rw [this, max_eq_right s2.2.1])
            rw [hL, hR, hγs]
          have hcontL : Continuous (fun t : unitInterval => γ (φL t)) := by
            refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
            exact continuous_const.min ((continuous_const.mul continuous_subtype_val).mul continuous_const)
          have hcontR : Continuous (fun t : unitInterval => γ (φR t)) := by
            refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
            exact continuous_const.max (continuous_const.add
              (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const))
          have hγ1_cont : Continuous γ1_fun := by
            refine Continuous.if_le hcontL hcontR continuous_subtype_val continuous_const ?_
            intro t ht; exact hmatch t ht
          let γ1 : Path x y := {
            toFun := γ1_fun
            continuous_toFun := hγ1_cont
            source' := by
              have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
              simp only [γ1_fun, if_pos hle]
              have h0 : φL 0 = 0 := Subtype.ext (by simp [φL])
              rw [h0, γ.source]
            target' := by
              have hgt : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
              simp only [γ1_fun, if_neg hgt]
              have h1 : φR 1 = 1 := Subtype.ext (by
                show max 0 ((s2 : ℝ) + (2 * 1 - 1) * (1 - (s2 : ℝ))) = 1
                have : (s2 : ℝ) + (2 * 1 - 1) * (1 - (s2 : ℝ)) = 1 := by ring
                rw [this]; norm_num)
              rw [h1, γ.target]
          }
          let ψ : unitInterval → unitInterval := fun t =>
            if (t : ℝ) < 1 / 2 then φL t else φR t
          have hψ_val : ∀ t : unitInterval, γ1 t = γ (ψ t) := by
            intro t
            by_cases hlt : (t : ℝ) < 1 / 2
            · simp only [γ1, Path.coe_mk_mk, γ1_fun, if_pos (le_of_lt hlt), ψ, if_pos hlt]
            · by_cases heq : (t : ℝ) = 1 / 2
              · simp only [γ1, Path.coe_mk_mk, γ1_fun, if_pos (le_of_eq heq), ψ, if_neg hlt]
                exact hmatch t heq
              · have hgt : ¬ ((t : ℝ) ≤ 1 / 2) := fun h => hlt (lt_of_le_of_ne h heq)
                simp only [γ1, Path.coe_mk_mk, γ1_fun, if_neg hgt, ψ, if_neg hlt]
          have hψ_strict : StrictMono ψ := by
            intro a b hab
            have hab' : (a : ℝ) < (b : ℝ) := hab
            by_cases ha : (a : ℝ) < 1 / 2 <;> by_cases hb : (b : ℝ) < 1 / 2
            · simp only [ψ, if_pos ha, if_pos hb]
              show min 1 (2 * (a : ℝ) * (s1 : ℝ)) < min 1 (2 * (b : ℝ) * (s1 : ℝ))
              rw [min_eq_right (by nlinarith [s1.2.2]), min_eq_right (by nlinarith [s1.2.2])]
              nlinarith
            · simp only [ψ, if_pos ha, if_neg hb]
              show min 1 (2 * (a : ℝ) * (s1 : ℝ)) < max 0 ((s2 : ℝ) + (2 * (b : ℝ) - 1) * (1 - (s2 : ℝ)))
              rw [min_eq_right (by nlinarith [s1.2.2]), max_eq_right (by nlinarith [s2.2.1])]
              nlinarith
            · exfalso; linarith
            · simp only [ψ, if_neg ha, if_neg hb]
              show max 0 ((s2 : ℝ) + (2 * (a : ℝ) - 1) * (1 - (s2 : ℝ))) <
                   max 0 ((s2 : ℝ) + (2 * (b : ℝ) - 1) * (1 - (s2 : ℝ)))
              rw [max_eq_right (by nlinarith [s2.2.1]), max_eq_right (by nlinarith [s2.2.1])]
              nlinarith
          have hψ_ne_s1 : ∀ t : unitInterval, ψ t ≠ s1 := by
            intro t h
            have hv := congrArg Subtype.val h
            by_cases ht : (t : ℝ) < 1 / 2
            · simp only [ψ, if_pos ht, φL] at hv
              rw [min_eq_right (by nlinarith [s1.2.2])] at hv
              nlinarith
            · simp only [ψ, if_neg ht, φR] at hv
              rw [max_eq_right (by nlinarith [s2.2.1])] at hv
              nlinarith
          let emb : unitInterval × unitInterval → unitInterval × unitInterval :=
            fun p => (ψ p.1, ψ p.2)
          have hemb_inj : Function.Injective emb := by
            intro p q h
            simp only [emb, Prod.mk.injEq] at h
            exact Prod.ext (hψ_strict.injective h.1) (hψ_strict.injective h.2)
          let S := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}
          let S1 := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ1 p.1 = γ1 p.2}
          have hsub : emb '' S1 ⊆ S \ {(s1, s2)} := by
            rintro _ ⟨⟨a, b⟩, ⟨hab, heq⟩, rfl⟩
            refine ⟨⟨hψ_strict hab, (hψ_val a).symm.trans (heq.trans (hψ_val b))⟩, ?_⟩
            intro hpair
            exact hψ_ne_s1 a (congrArg Prod.fst hpair)
          have hfin1 : S1.Finite :=
            (hfin.subset (hsub.trans sdiff_subset)).of_finite_image hemb_inj.injOn
          have hlt_k : S1.ncard < k := by
            have hk' : S.ncard = k := hk
            have h1 : S1.ncard = (emb '' S1).ncard := (Set.ncard_image_of_injective S1 hemb_inj).symm
            have hmem : (s1, s2) ∈ S := ⟨hs12, hγs⟩
            have h2 : (emb '' S1).ncard ≤ (S \ {(s1, s2)}).ncard :=
              Set.ncard_le_ncard hsub hfin.sdiff
            have h3 : (S \ {(s1, s2)}).ncard < S.ncard := by
              rw [Set.ncard_sdiff_singleton_of_mem hmem]
              have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨(s1, s2), hmem⟩
              omega
            omega
          obtain ⟨γ', hγ'_inj, hγ'_sub⟩ := ih S1.ncard hlt_k γ1 hfin1 rfl
          refine ⟨γ', hγ'_inj, hγ'_sub.trans ?_⟩
          rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
          refine ⟨ψ t, ⟨?_, ?_⟩, (hψ_val t).symm⟩
          · by_cases ht : (t : ℝ) < 1 / 2
            · simp only [ψ, if_pos ht, φL]
              rw [min_eq_right (by nlinarith [s1.2.2])]; nlinarith
            · simp only [ψ, if_neg ht, φR]
              rw [max_eq_right (by nlinarith [s2.2.1])]; nlinarith
          · by_cases ht : (t : ℝ) < 1 / 2
            · simp only [ψ, if_pos ht, φL]
              rw [min_eq_right (by nlinarith [s1.2.2])]; nlinarith [s1.2.2]
            · simp only [ψ, if_neg ht, φR]
              rw [max_eq_right (by nlinarith [s2.2.1])]; nlinarith

lemma exists_injective_splice {x1 y1 x2 y2 p : P} {r : ℝ} (hne : x1 ≠ y2)
    (γ1 : Path x1 y1) (hγ1 : Function.Injective γ1) (s1 : unitInterval) (hs1 : 0 < (s1 : ℝ))
    (γ2 : Path x2 y2) (hγ2 : Function.Injective γ2) (s2 : unitInterval) (hs2 : (s2 : ℝ) < 1)
    (ha : dist (γ1 s1) p = r) (hb : dist (γ2 s2) p = r) (hab : γ1 s1 ≠ γ2 s2)
    (hout1 : ∀ t : unitInterval, t < s1 → r < dist (γ1 t) p)
    (hout2 : ∀ t : unitInterval, s2 < t → r < dist (γ2 t) p)
    (hfin_inter : ((γ1 '' {t : unitInterval | t < s1}) ∩
      (γ2 '' {t : unitInterval | s2 < t})).Finite) :
    ∃ γ' : Path x1 y2, Function.Injective γ' ∧
      γ' '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} ⊆
        (γ1 '' {t : unitInterval | 0 < (t : ℝ) ∧ t < s1}) ∪
        segment ℝ (γ1 s1) (γ2 s2) ∪
        (γ2 '' {t : unitInterval | s2 < t ∧ (t : ℝ) < 1}) := by
  have hfin := splicePath_self_inter_finite γ1 hγ1 s1 hs1 γ2 hγ2 s2 hs2 ha hb hab hout1 hout2 hfin_inter
  obtain ⟨γ', hγ'_inj, hγ'_sub⟩ := shortcut_path hne (splicePath γ1 s1 γ2 s2) hfin
  exact ⟨γ', hγ'_inj, hγ'_sub.trans (splicePath_image_Ioo γ1 s1 γ2 s2 hs1 hs2)⟩


/-- Cast a path across equal endpoints while keeping its underlying function definitionally equal. -/
def pathCast {x1 y1 x2 y2 : P} (γ : Path x1 y1) (hx : x1 = x2) (hy : y1 = y2) : Path x2 y2 where
  toFun := γ
  continuous_toFun := γ.continuous
  source' := hx ▸ γ.source
  target' := hy ▸ γ.target

lemma pathCast_inj {x1 y1 x2 y2 : P} (γ : Path x1 y1) (hx : x1 = x2) (hy : y1 = y2)
    (h : Function.Injective γ) : Function.Injective (pathCast γ hx hy) := h

lemma pathCast_symm {x1 y1 x2 y2 : P} (γ : Path x1 y1) (hx : x1 = x2) (hy : y1 = y2) :
    (pathCast γ hx hy).symm = pathCast γ.symm hy hx := by
  apply Path.ext; funext t; rfl

lemma dart_eq_or_eq_symm {V : Type} {G : SimpleGraph V} {d1 d2 : G.Dart}
    (h : d1.edge = d2.edge) : d1 = d2 ∨ d1 = d2.symm := by
  have hsym : s(d1.fst, d1.snd) = s(d2.fst, d2.snd) := h
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rcases d1 with ⟨⟨a1, b1⟩, adj1⟩
    rcases d2 with ⟨⟨a2, b2⟩, adj2⟩
    change a1 = a2 at h1; change b1 = b2 at h2
    subst h1; subst h2; rfl
  · right
    rcases d1 with ⟨⟨a1, b1⟩, adj1⟩
    rcases d2 with ⟨⟨a2, b2⟩, adj2⟩
    change a1 = b2 at h1; change b1 = a2 at h2
    subst h1; subst h2; rfl

lemma dart_ne_symm {V : Type} {G : SimpleGraph V} (d : G.Dart) : d ≠ d.symm := by
  intro h
  have hfst : d.fst = d.symm.fst := congrArg (fun x : G.Dart => x.fst) h
  exact d.adj.ne hfst

lemma inner_eq_image_dart {V : Type} {G : SimpleGraph V} (D : Drawing G) (d : G.Dart) :
    D.inner d.edge = (D.arc d) '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  ext x
  simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨d', hd', t, ⟨ht0, ht1⟩, rfl⟩
    rcases dart_eq_or_eq_symm hd' with rfl | rfl
    · exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
      · show (0 : ℝ) < 1 - (t : ℝ); linarith
      · show 1 - (t : ℝ) < 1; linarith
      · rw [D.arc_symm d]; rfl
  · rintro ⟨t, ht, rfl⟩
    exact ⟨d, rfl, t, ht, rfl⟩

lemma exists_pos_lt_finset {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ r : ℝ, 0 < r ∧ ∀ a ∈ s, r < f a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, hlt⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    refine ⟨min (f a / 2) r, lt_min (by linarith) hr, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (hlt x hx')

lemma exists_ball_radius {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : Drawing G) (hD : D.Good) {p : P} (hp_avoid : p ∉ range D.pos) :
    ∃ r : ℝ, 0 < r ∧
      (∀ v : V, r < dist (D.pos v) p) ∧
      (∀ e ∈ G.edgeSet, p ∉ D.inner e → ∀ x ∈ D.inner e, r < dist x p) ∧
      (∀ c ∈ D.crossings, c.2.2 ≠ p → r < dist c.2.2 p) := by
  classical
  have hDfin : D.crossings.Finite := hD
  obtain ⟨r1, hr1, h1⟩ := exists_pos_lt_finset (Finset.univ : Finset V) (fun v => dist (D.pos v) p)
    (fun v _ => dist_pos.mpr (fun h => hp_avoid ⟨v, h⟩))
  let Eother : Finset (Sym2 V) :=
    Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ p ∉ D.inner e)
  have hmin_edge : ∀ e ∈ Eother, ∃ m : ℝ, 0 < m ∧ ∀ x ∈ D.inner e, m ≤ dist x p := by
    intro e he
    simp only [Eother, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨d, hd⟩ : ∃ d : G.Dart, d.edge = e := by
      induction e using Sym2.ind with
      | _ a b => exact ⟨⟨(a, b), he.1⟩, rfl⟩
    have hcont : Continuous fun t : unitInterval => dist (D.arc d t) p :=
      (D.arc d).continuous.dist continuous_const
    obtain ⟨tmin, _, htmin⟩ :=
      isCompact_univ.exists_isMinOn ⟨(0 : unitInterval), mem_univ _⟩ hcont.continuousOn
    refine ⟨dist (D.arc d tmin) p, ?_, ?_⟩
    · refine dist_pos.mpr ?_
      intro heq
      by_cases ht0 : (tmin : ℝ) = 0
      · have h0 : tmin = 0 := Subtype.ext ht0
        rw [h0, (D.arc d).source] at heq
        exact hp_avoid ⟨d.fst, heq⟩
      · by_cases ht1 : (tmin : ℝ) = 1
        · have h1' : tmin = 1 := Subtype.ext ht1
          rw [h1', (D.arc d).target] at heq
          exact hp_avoid ⟨d.snd, heq⟩
        · have hmem : D.arc d tmin ∈ D.inner e := by
            rw [← hd, inner_eq_image_dart]
            exact ⟨tmin, ⟨lt_of_le_of_ne tmin.2.1 (Ne.symm ht0),
              lt_of_le_of_ne tmin.2.2 ht1⟩, rfl⟩
          rw [heq] at hmem
          exact he.2 hmem
    · intro x hx
      rw [← hd, inner_eq_image_dart] at hx
      rcases hx with ⟨t, _, rfl⟩
      exact htmin (mem_univ t)
  choose mE hmE_pos hmE_le using hmin_edge
  obtain ⟨r2, hr2, h2⟩ := exists_pos_lt_finset Eother
    (fun e => if h : e ∈ Eother then mE e h else 1)
    (fun e he => by rw [dif_pos he]; exact hmE_pos e he)
  let Cother := hDfin.toFinset.filter (fun c => c.2.2 ≠ p)
  obtain ⟨r3, hr3, h3⟩ := exists_pos_lt_finset Cother (fun c => dist c.2.2 p)
    (fun c hc => by
      simp only [Cother, Finset.mem_filter] at hc
      exact dist_pos.mpr hc.2)
  refine ⟨min r1 (min r2 r3), lt_min hr1 (lt_min hr2 hr3), ?_, ?_, ?_⟩
  · intro v
    exact lt_of_le_of_lt (min_le_left _ _) (h1 v (Finset.mem_univ v))
  · intro e he hpnot x hx
    have hmem : e ∈ Eother := by simp [Eother, he, hpnot]
    have hlt := h2 e hmem
    rw [dif_pos hmem] at hlt
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      (lt_of_lt_of_le hlt (hmE_le e hmem x hx))
  · intro c hc hne
    have hmem : c ∈ Cother := by
      simp only [Cother, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hc, hne⟩
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (h3 c hmem)

/-- Replace arcs on a finite set of edges `K` using canonical darts `cDart`, preserving `Drawing`. -/
lemma build_modified_drawing {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (D : Drawing G) (K : Finset (Sym2 V))
    (cDart : (e : Sym2 V) → e ∈ G.edgeSet → G.Dart)
    (hcDart_edge : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet), (cDart e he).edge = e)
    (hK_edge : ∀ {e}, e ∈ K → e ∈ G.edgeSet)
    (newArc : (e : Sym2 V) → (he : e ∈ K) →
      Path (D.pos (cDart e (hK_edge he)).fst) (D.pos (cDart e (hK_edge he)).snd))
    (hnew_inj : ∀ e he, Function.Injective (newArc e he))
    (hnew_avoids : ∀ e he (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 → newArc e he t ∉ range D.pos) :
    ∃ D' : Drawing G,
      (∀ e (he : e ∈ K),
        D'.inner e = (newArc e he) '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1}) ∧
      (∀ e ∈ G.edgeSet, e ∉ K → D'.inner e = D.inner e) := by
  classical
  have hnew_congr : ∀ {e1 e2} (h1 : e1 ∈ K) (h2 : e2 ∈ K), e1 = e2 →
      ∀ t : unitInterval, newArc e1 h1 t = newArc e2 h2 t := by
    rintro e _ h1 h2 rfl t; rfl
  let arc' : (d : G.Dart) → Path (D.pos d.fst) (D.pos d.snd) := fun d =>
    if hdK : d.edge ∈ K then
      if h : d = cDart d.edge d.edge_mem then
        pathCast (newArc d.edge hdK)
          (congrArg (fun x : G.Dart => D.pos x.fst) h.symm)
          (congrArg (fun x : G.Dart => D.pos x.snd) h.symm)
      else
        have hsym : d = (cDart d.edge d.edge_mem).symm :=
          (dart_eq_or_eq_symm (hcDart_edge d.edge d.edge_mem).symm).resolve_left h
        pathCast (newArc d.edge hdK).symm
          (congrArg (fun x : G.Dart => D.pos x.fst) hsym.symm)
          (congrArg (fun x : G.Dart => D.pos x.snd) hsym.symm)
    else D.arc d
  have harc'_symm : ∀ d : G.Dart, arc' d.symm = (arc' d).symm := by
    intro d
    dsimp only [arc']
    have hedge : d.symm.edge = d.edge := d.edge_symm
    by_cases hdK : d.edge ∈ K
    · have hdK' : d.symm.edge ∈ K := hedge ▸ hdK
      rw [dif_pos hdK', dif_pos hdK]
      have hc_eq : cDart d.symm.edge d.symm.edge_mem = cDart d.edge d.edge_mem := by
        simp only [hedge]
      by_cases h : d = cDart d.edge d.edge_mem
      · have hne : d.symm ≠ cDart d.symm.edge d.symm.edge_mem := by
          rw [hc_eq, ← h]; exact (dart_ne_symm d).symm
        rw [dif_pos h, dif_neg hne, pathCast_symm]
        apply Path.ext; funext t
        exact hnew_congr hdK' hdK hedge (unitInterval.symm t)
      · have hsym : d = (cDart d.edge d.edge_mem).symm :=
          (dart_eq_or_eq_symm (hcDart_edge d.edge d.edge_mem).symm).resolve_left h
        have hsym' : d.symm = cDart d.symm.edge d.symm.edge_mem := by
          rw [hc_eq]
          calc d.symm = (cDart d.edge d.edge_mem).symm.symm := congrArg SimpleGraph.Dart.symm hsym
            _ = cDart d.edge d.edge_mem := SimpleGraph.Dart.symm_symm _
        rw [dif_neg h, dif_pos hsym']
        apply Path.ext; funext t
        change newArc d.symm.edge hdK' t = (newArc d.edge hdK).symm.symm t
        rw [Path.symm_symm]
        exact hnew_congr hdK' hdK hedge t
    · have hdK' : d.symm.edge ∉ K := hedge ▸ hdK
      rw [dif_neg hdK', dif_neg hdK]
      exact D.arc_symm d
  have harc'_inj : ∀ d : G.Dart, Function.Injective (arc' d) := by
    intro d
    dsimp only [arc']
    split_ifs with hdK h
    · exact pathCast_inj _ _ _ (hnew_inj _ hdK)
    · exact pathCast_inj _ _ _ (by
        intro t1 t2 heq
        have h1 := hnew_inj _ hdK heq
        have hval := congrArg Subtype.val h1
        change 1 - (t1 : ℝ) = 1 - (t2 : ℝ) at hval
        exact Subtype.ext (by linarith))
    · exact D.arc_inj d
  have harc'_avoids : ∀ d (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 → arc' d t ∉ range D.pos := by
    intro d t ht
    dsimp only [arc']
    split_ifs with hdK h
    · exact hnew_avoids d.edge hdK t ht
    · have ht' : ((unitInterval.symm t : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨show (0 : ℝ) < 1 - (t : ℝ) by linarith [ht.2],
         show 1 - (t : ℝ) < 1 by linarith [ht.1]⟩
      exact hnew_avoids d.edge hdK (unitInterval.symm t) ht'
    · exact D.arc_avoids d t ht
  let D' : Drawing G := {
    pos := D.pos
    pos_inj := D.pos_inj
    arc := arc'
    arc_inj := harc'_inj
    arc_symm := harc'_symm
    arc_avoids := harc'_avoids
  }
  refine ⟨D', ?_, ?_⟩
  · intro e he
    let d0 := cDart e (hK_edge he)
    have hed0 : d0.edge = e := hcDart_edge e (hK_edge he)
    have hinner := inner_eq_image_dart D' d0
    rw [hed0] at hinner
    rw [hinner]
    have hd0K : d0.edge ∈ K := hed0 ▸ he
    have hd0_eq : d0 = cDart d0.edge d0.edge_mem := by
      simp only [hed0]; rfl
    ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      change newArc e he t = arc' d0 t
      dsimp only [arc']
      rw [dif_pos hd0K, dif_pos hd0_eq]
      exact (hnew_congr hd0K he hed0 t).symm
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      change arc' d0 t = newArc e he t
      dsimp only [arc']
      rw [dif_pos hd0K, dif_pos hd0_eq]
      exact hnew_congr hd0K he hed0 t
  · intro e he hnotK
    let d0 := cDart e he
    have hed0 : d0.edge = e := hcDart_edge e he
    rw [← hed0, inner_eq_image_dart, inner_eq_image_dart]
    have hneK : d0.edge ∉ K := hed0 ▸ hnotK
    congr 1
    funext t
    change arc' d0 t = D.arc d0 t
    dsimp only [arc']
    rw [dif_neg hneK]

/-- Crossing-count drop lemma once the locally chord-replaced drawing `D'` has been built. -/
lemma crossings_drop_of_chord_replacement
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D D' : Drawing G) (hD : D.Good) {p : P} {r : ℝ} (hr_pos : 0 < r)
    (e1 e2 : Sym2 V) (he12 : e1 ≠ e2)
    (K : Finset (Sym2 V)) (he1_K : e1 ∈ K) (he2_K : e2 ∈ K)
    (hK_edge : ∀ {e}, e ∈ K → e ∈ G.edgeSet)
    (hK_inner : ∀ {e}, e ∈ K → p ∈ D.inner e)
    (hr_other : ∀ e ∈ G.edgeSet, e ∉ K → ∀ x ∈ D.inner e, r < dist x p)
    (a b : Sym2 V → P) (A B : Sym2 V → Set P)
    (τ : Equiv.Perm (Sym2 V)) (hτ_case : τ = 1 ∨ τ = Equiv.swap e1 e2)
    (hτ_disj : Disjoint (segment ℝ (a (τ e1)) (b e1)) (segment ℝ (a (τ e2)) (b e2)))
    (hdist_a : ∀ {e}, e ∈ K → dist (a e) p = r)
    (hdist_b : ∀ {e}, e ∈ K → dist (b e) p = r)
    (hab_ne : ∀ {e}, e ∈ K → a e ≠ b e)
    (hcircle_disj : ∀ {e e' : Sym2 V}, e ∈ K → e' ∈ K → e ≠ e' →
      a e ≠ a e' ∧ a e ≠ b e' ∧ b e ≠ a e' ∧ b e ≠ b e')
    (hA_sub : ∀ {e}, e ∈ K → A e ⊆ D.inner e)
    (hB_sub : ∀ {e}, e ∈ K → B e ⊆ D.inner e)
    (hA_out : ∀ {e}, e ∈ K → ∀ x ∈ A e, r < dist x p)
    (hB_out : ∀ {e}, e ∈ K → ∀ x ∈ B e, r < dist x p)
    (hAB_disj : ∀ {e}, e ∈ K → Disjoint (A e) (B e))
    (hD'_inner_K : ∀ {e}, e ∈ K → D'.inner e ⊆ A (τ e) ∪ segment ℝ (a (τ e)) (b e) ∪ B e)
    (hD'_inner_notK : ∀ {e}, e ∈ G.edgeSet → e ∉ K → D'.inner e = D.inner e) :
    D'.Good ∧ D'.crossings.ncard + 2 ≤ D.crossings.ncard := by
  classical
  have hDfin : D.crossings.Finite := hD
  have hτ_K : ∀ {e}, e ∈ K → τ e ∈ K := by
    intro e he
    rcases hτ_case with rfl | rfl
    · exact he
    · by_cases h1 : e = e1
      · subst h1; simpa using he2_K
      · by_cases h2 : e = e2
        · subst h2; simpa using he1_K
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact he
  have hτ_edge : ∀ {e}, e ∈ G.edgeSet → τ e ∈ G.edgeSet := by
    intro e he
    rcases hτ_case with rfl | rfl
    · exact he
    · by_cases h1 : e = e1
      · subst h1; simpa using hK_edge he2_K
      · by_cases h2 : e = e2
        · subst h2; simpa using hK_edge he1_K
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact he
  have hτ_out : ∀ {e}, e ≠ e1 → e ≠ e2 → τ e = e := by
    intro e h1 h2
    rcases hτ_case with rfl | rfl
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hD'_inner_inBall : ∀ {e}, e ∈ K →
      D'.inner e ∩ Metric.closedBall p r ⊆ segment ℝ (a (τ e)) (b e) := by
    intro e he x ⟨hx, hxball⟩
    have hxdist : dist x p ≤ r := Metric.mem_closedBall.mp hxball
    rcases hD'_inner_K he hx with (hxA | hxS) | hxB
    · exfalso; linarith [hA_out (hτ_K he) x hxA]
    · exact hxS
    · exfalso; linarith [hB_out he x hxB]
  have hD'_inner_outBall : ∀ {e}, e ∈ K →
      D'.inner e \ Metric.closedBall p r ⊆ A (τ e) ∪ B e := by
    intro e he x ⟨hx, hxnot⟩
    have hxdist : r < dist x p := not_le.mp (fun h => hxnot (Metric.mem_closedBall.mpr h))
    rcases hD'_inner_K he hx with (hxA | hxS) | hxB
    · exact Or.inl hxA
    · exfalso
      rw [segment_eq_image] at hxS
      rcases hxS with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      linarith [dist_convex_le_of_sphere (hdist_a (hτ_K he)) (hdist_b he) ht0 ht1]
    · exact Or.inr hxB
  let Out' := {c ∈ D'.crossings | c.2.2 ∉ Metric.closedBall p r}
  let In' := {c ∈ D'.crossings | c.2.2 ∈ Metric.closedBall p r}
  let Out := {c ∈ D.crossings | c.2.2 ∉ Metric.closedBall p r}
  let In := {c ∈ D.crossings | c.2.2 ∈ Metric.closedBall p r}
  let σ : P → Equiv.Perm (Sym2 V) := fun x => if x ∈ A e1 ∪ A e2 then τ else 1
  have hσ_inner : ∀ {x : P} {e : Sym2 V}, x ∉ Metric.closedBall p r → e ∈ G.edgeSet →
      x ∈ D'.inner e → x ∈ D.inner (σ x e) := by
    intro x e hxnot he hxD'
    by_cases heK : e ∈ K
    · have hxAB : x ∈ A (τ e) ∪ B e := hD'_inner_outBall heK ⟨hxD', hxnot⟩
      by_cases hxA12 : x ∈ A e1 ∪ A e2
      · have hσe : σ x e = τ e := by dsimp only [σ]; rw [if_pos hxA12]
        rw [hσe]
        rcases hxAB with hxA | hxB
        · exact hA_sub (hτ_K heK) hxA
        · rcases hτ_case with rfl | rfl
          · exact hB_sub heK hxB
          · by_cases h1 : e = e1
            · rw [h1] at hxB ⊢
              have hnotA1 : x ∉ A e1 := Set.disjoint_right.mp (hAB_disj he1_K) hxB
              have hxA2 : x ∈ A e2 := hxA12.resolve_left hnotA1
              simpa [Equiv.swap_apply_left] using hA_sub he2_K hxA2
            · by_cases h2 : e = e2
              · rw [h2] at hxB ⊢
                have hnotA2 : x ∉ A e2 := Set.disjoint_right.mp (hAB_disj he2_K) hxB
                have hxA1 : x ∈ A e1 := hxA12.resolve_right hnotA2
                simpa [Equiv.swap_apply_right] using hA_sub he1_K hxA1
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                exact hB_sub heK hxB
      · have hσe : σ x e = e := by dsimp only [σ]; rw [if_neg hxA12]; rfl
        rw [hσe]
        rcases hxAB with hxA | hxB
        · by_cases h1 : e = e1
          · subst h1
            rcases hτ_case with rfl | rfl
            · exact absurd (Or.inl hxA) hxA12
            · simp only [Equiv.swap_apply_left] at hxA; exact absurd (Or.inr hxA) hxA12
          · by_cases h2 : e = e2
            · subst h2
              rcases hτ_case with rfl | rfl
              · exact absurd (Or.inr hxA) hxA12
              · simp only [Equiv.swap_apply_right] at hxA; exact absurd (Or.inl hxA) hxA12
            · rw [hτ_out h1 h2] at hxA
              exact hA_sub heK hxA
        · exact hB_sub heK hxB
    · have hxD : x ∈ D.inner e := by rwa [hD'_inner_notK he heK] at hxD'
      have hne1 : e ≠ e1 := fun h => heK (h ▸ he1_K)
      have hne2 : e ≠ e2 := fun h => heK (h ▸ he2_K)
      have hσe : σ x e = e := by
        dsimp only [σ]
        split_ifs
        · exact hτ_out hne1 hne2
        · rfl
      rw [hσe]; exact hxD
  let Φ : Sym2 V × Sym2 V × P → Sym2 V × Sym2 V × P :=
    fun c => (σ c.2.2 c.1, σ c.2.2 c.2.1, c.2.2)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨a1, b1, x1⟩ ⟨a2, b2, x2⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, rfl⟩
    exact Prod.ext ((σ x1).injective h1) (Prod.ext ((σ x1).injective h2) rfl)
  have hΦ_maps : MapsTo Φ Out' Out := by
    rintro ⟨ea, eb, x⟩ ⟨⟨hea, heb, hne, hxa, hxb⟩, hxnot⟩
    have hσ_edge : ∀ e ∈ G.edgeSet, σ x e ∈ G.edgeSet := by
      intro e he; dsimp only [σ]; split_ifs
      · exact hτ_edge he
      · exact he
    refine ⟨⟨hσ_edge ea hea, hσ_edge eb heb, ?_,
      hσ_inner hxnot hea hxa, hσ_inner hxnot heb hxb⟩, hxnot⟩
    intro h; exact hne ((σ x).injective h)
  have hOut_fin : Out.Finite := hDfin.subset (fun _ hc => hc.1)
  have hOut'_fin : Out'.Finite :=
    (hOut_fin.subset hΦ_maps.image_subset).of_finite_image hΦ_inj.injOn
  have hOut'_le : Out'.ncard ≤ Out.ncard := by
    calc Out'.ncard
        = (Φ '' Out').ncard := (Set.ncard_image_of_injective _ hΦ_inj).symm
      _ ≤ Out.ncard := Set.ncard_le_ncard hΦ_maps.image_subset hOut_fin
  -- Region B: inside closedBall p r
  let Q_in : Finset (Sym2 V × Sym2 V) := (K ×ˢ K).filter (fun q => q.1 ≠ q.2)
  let P_in : Finset (Sym2 V × Sym2 V) := (Q_in.erase (e1, e2)).erase (e2, e1)
  let proj : Sym2 V × Sym2 V × P → Sym2 V × Sym2 V := fun c => (c.1, c.2.1)
  have hIn'_in_K : ∀ c ∈ In', c.1 ∈ K ∧ c.2.1 ∈ K := by
    rintro ⟨ea, eb, x⟩ ⟨⟨hea, heb, _, hxa, hxb⟩, hxball⟩
    have hmemK : ∀ e ∈ G.edgeSet, x ∈ D'.inner e → e ∈ K := by
      intro e he hx
      by_contra hnotK
      rw [hD'_inner_notK he hnotK] at hx
      have hlt := hr_other e he hnotK x hx
      have hle := Metric.mem_closedBall.mp hxball
      linarith
    exact ⟨hmemK ea hea hxa, hmemK eb heb hxb⟩
  have hproj_maps : proj '' In' ⊆ (P_in : Set (Sym2 V × Sym2 V)) := by
    rintro _ ⟨⟨ea, eb, x⟩, hc, rfl⟩
    obtain ⟨heaK, hebK⟩ := hIn'_in_K (ea, eb, x) hc
    have hxa : x ∈ segment ℝ (a (τ ea)) (b ea) := hD'_inner_inBall heaK ⟨hc.1.2.2.2.1, hc.2⟩
    have hxb : x ∈ segment ℝ (a (τ eb)) (b eb) := hD'_inner_inBall hebK ⟨hc.1.2.2.2.2, hc.2⟩
    have hne12 : (ea, eb) ≠ (e1, e2) := by
      intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Set.disjoint_left.mp hτ_disj hxa hxb
    have hne21 : (ea, eb) ≠ (e2, e1) := by
      intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Set.disjoint_left.mp hτ_disj hxb hxa
    simp only [Finset.mem_coe, P_in, Q_in, Finset.mem_erase, Finset.mem_filter, Finset.mem_product]
    exact ⟨hne21, hne12, ⟨heaK, hebK⟩, hc.1.2.2.1⟩
  have hproj_inj : Set.InjOn proj In' := by
    rintro ⟨ea, eb, x1⟩ h1 ⟨ea', eb', x2⟩ h2 heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨heaK, hebK⟩ := hIn'_in_K (ea, eb, x1) h1
    have hne : ea ≠ eb := h1.1.2.2.1
    have hτne : τ ea ≠ τ eb := fun h => hne (τ.injective h)
    have h12 : a (τ ea) ≠ b ea := by
      by_cases hEq : τ ea = ea
      · rw [hEq]; exact hab_ne heaK
      · exact (hcircle_disj (hτ_K heaK) heaK hEq).2.1
    have h13 : a (τ ea) ≠ a (τ eb) := (hcircle_disj (hτ_K heaK) (hτ_K hebK) hτne).1
    have h23 : b ea ≠ a (τ eb) := by
      by_cases hEq : ea = τ eb
      · rw [← hEq]; exact (hab_ne heaK).symm
      · exact (hcircle_disj heaK (hτ_K hebK) hEq).2.2.1
    have hsub := segment_inter_subsingleton_of_sphere (b2 := b eb)
      (hdist_a (hτ_K heaK)) (hdist_b heaK) (hdist_a (hτ_K hebK)) h12 h13 h23
    have hx1 : x1 ∈ segment ℝ (a (τ ea)) (b ea) ∩ segment ℝ (a (τ eb)) (b eb) :=
      ⟨hD'_inner_inBall heaK ⟨h1.1.2.2.2.1, h1.2⟩, hD'_inner_inBall hebK ⟨h1.1.2.2.2.2, h1.2⟩⟩
    have hx2 : x2 ∈ segment ℝ (a (τ ea)) (b ea) ∩ segment ℝ (a (τ eb)) (b eb) :=
      ⟨hD'_inner_inBall heaK ⟨h2.1.2.2.2.1, h2.2⟩, hD'_inner_inBall hebK ⟨h2.1.2.2.2.2, h2.2⟩⟩
    rw [hsub hx1 hx2]
  have hIn'_fin : In'.Finite :=
    (P_in.finite_toSet.subset hproj_maps).of_finite_image hproj_inj
  have hIn'_le : In'.ncard ≤ P_in.card := by
    calc In'.ncard
        = (proj '' In').ncard := hproj_inj.ncard_image.symm
      _ ≤ (P_in : Set (Sym2 V × Sym2 V)).ncard := Set.ncard_le_ncard hproj_maps P_in.finite_toSet
      _ = P_in.card := Set.ncard_coe_finset P_in
  have hQ_card : P_in.card + 2 = Q_in.card := by
    have h12_mem : (e1, e2) ∈ Q_in := by simp [Q_in, he1_K, he2_K, he12]
    have h21_mem : (e2, e1) ∈ Q_in.erase (e1, e2) := by
      refine Finset.mem_erase.mpr ⟨?_, by simp [Q_in, he1_K, he2_K, he12.symm]⟩
      intro h; exact he12 (congrArg Prod.fst h).symm
    have hc1 : P_in.card + 1 = (Q_in.erase (e1, e2)).card := Finset.card_erase_add_one h21_mem
    have hc2 : (Q_in.erase (e1, e2)).card + 1 = Q_in.card := Finset.card_erase_add_one h12_mem
    omega
  have hIn_fin : In.Finite := hDfin.subset (fun _ hc => hc.1)
  have hQ_le_In : Q_in.card ≤ In.ncard := by
    let emb : Sym2 V × Sym2 V → Sym2 V × Sym2 V × P := fun q => (q.1, q.2, p)
    have hemb_inj : Function.Injective emb := by
      intro q1 q2 h
      simp only [emb, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    have hmaps : emb '' (Q_in : Set (Sym2 V × Sym2 V)) ⊆ In := by
      rintro _ ⟨⟨ea, eb⟩, hq, rfl⟩
      simp only [Finset.mem_coe, Q_in, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨⟨hK_edge hq.1.1, hK_edge hq.1.2, hq.2, hK_inner hq.1.1, hK_inner hq.1.2⟩,
        Metric.mem_closedBall_self (le_of_lt hr_pos)⟩
    calc Q_in.card
        = (Q_in : Set (Sym2 V × Sym2 V)).ncard := (Set.ncard_coe_finset Q_in).symm
      _ = (emb '' (Q_in : Set (Sym2 V × Sym2 V))).ncard := (Set.ncard_image_of_injective _ hemb_inj).symm
      _ ≤ In.ncard := Set.ncard_le_ncard hmaps hIn_fin
  have hD'_union : D'.crossings = Out' ∪ In' := by
    ext c
    by_cases h : c.2.2 ∈ Metric.closedBall p r
    · simp only [Out', In', mem_union, mem_ofPred_eq, h, not_true_eq_false, and_false, false_or, and_true]
    · simp only [Out', In', mem_union, mem_ofPred_eq, h, not_false_eq_true, and_true, and_false, or_false]
  have hD_union : D.crossings = Out ∪ In := by
    ext c
    by_cases h : c.2.2 ∈ Metric.closedBall p r
    · simp only [Out, In, mem_union, mem_ofPred_eq, h, not_true_eq_false, and_false, false_or, and_true]
    · simp only [Out, In, mem_union, mem_ofPred_eq, h, not_false_eq_true, and_true, and_false, or_false]
  have hD'_disj : Disjoint Out' In' := by
    rw [Set.disjoint_left]; rintro c hc1 hc2; exact hc1.2 hc2.2
  have hD_disj : Disjoint Out In := by
    rw [Set.disjoint_left]; rintro c hc1 hc2; exact hc1.2 hc2.2
  have hD'_good : D'.Good := by
    show D'.crossings.Finite
    rw [hD'_union]
    exact hOut'_fin.union hIn'_fin
  have hD'_card : D'.crossings.ncard = Out'.ncard + In'.ncard := by
    rw [hD'_union, Set.ncard_union_eq hD'_disj hOut'_fin hIn'_fin]
  have hD_card : D.crossings.ncard = Out.ncard + In.ncard := by
    rw [hD_union, Set.ncard_union_eq hD_disj hOut_fin hIn_fin]
  refine ⟨hD'_good, ?_⟩
  omega

/-- Local uncrossing of two adjacent edges at a common interior point `p`, even in the presence
of arbitrary multiple crossings through `p`. -/
lemma exists_fewer_crossings_of_adj_crossing
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : Drawing G) (hD : D.Good)
    {u v1 v2 : V} (hadj1 : G.Adj u v1) (hadj2 : G.Adj u v2) (hv12 : v1 ≠ v2)
    {p : P} (hp1 : p ∈ D.inner s(u, v1)) (hp2 : p ∈ D.inner s(u, v2)) :
    ∃ D' : Drawing G, D'.Good ∧ D'.crossings.ncard + 2 ≤ D.crossings.ncard := by
  classical
  have hDfin : D.crossings.Finite := hD
  let d1 : G.Dart := ⟨(u, v1), hadj1⟩
  let d2 : G.Dart := ⟨(u, v2), hadj2⟩
  let e1 : Sym2 V := s(u, v1)
  let e2 : Sym2 V := s(u, v2)
  have he1_mem : e1 ∈ G.edgeSet := hadj1
  have he2_mem : e2 ∈ G.edgeSet := hadj2
  have he12 : e1 ≠ e2 := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hv12 h2
    · exact hadj2.ne h1
  have hp_avoid : p ∉ range D.pos := by
    have hp1' : p ∈ D.inner d1.edge := hp1
    rw [inner_eq_image_dart] at hp1'
    rcases hp1' with ⟨t, ht, rfl⟩
    exact D.arc_avoids d1 t ht
  obtain ⟨r, hr_pos, hr_vert, hr_other, hr_cross⟩ := exists_ball_radius D hD hp_avoid
  let K : Finset (Sym2 V) := Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ p ∈ D.inner e)
  have he1_K : e1 ∈ K := by simp [K, he1_mem, e1, hp1]
  have he2_K : e2 ∈ K := by simp [K, he2_mem, e2, hp2]
  have hK_edge : ∀ {e}, e ∈ K → e ∈ G.edgeSet := fun he => (Finset.mem_filter.mp he).2.1
  have hK_inner : ∀ {e}, e ∈ K → p ∈ D.inner e := fun he => (Finset.mem_filter.mp he).2.2
  have hK_iff : ∀ {e}, e ∈ G.edgeSet → p ∈ D.inner e → e ∈ K := fun h1 h2 => by simp [K, h1, h2]
  have hex_dart : ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ d : G.Dart, d.edge = e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x, y), he⟩, rfl⟩
  let cDart : (e : Sym2 V) → e ∈ G.edgeSet → G.Dart := fun e he =>
    if e = e1 then d1 else if e = e2 then d2 else Classical.choose (hex_dart e he)
  have hcDart_edge : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet), (cDart e he).edge = e := by
    intro e he
    dsimp only [cDart]
    split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [h2]; rfl
    · exact Classical.choose_spec (hex_dart e he)
  have hcDart_e1 : cDart e1 he1_mem = d1 := by simp [cDart]
  have hcDart_e2 : cDart e2 he2_mem = d2 := by simp [cDart, he12.symm]
  have hex_ee : ∀ e : Sym2 V, ∃ s1 s2 : unitInterval,
      ∀ he : e ∈ K,
        0 < (s1 : ℝ) ∧ s1 < s2 ∧ (s2 : ℝ) < 1 ∧
        dist (D.arc (cDart e (hK_edge he)) s1) p = r ∧
        dist (D.arc (cDart e (hK_edge he)) s2) p = r ∧
        (∀ t : unitInterval, t < s1 → r < dist (D.arc (cDart e (hK_edge he)) t) p) ∧
        (∀ t : unitInterval, s2 < t → r < dist (D.arc (cDart e (hK_edge he)) t) p) := by
    intro e
    by_cases he : e ∈ K
    · let d := cDart e (hK_edge he)
      have hp_d : p ∈ D.inner d.edge := by rw [hcDart_edge e (hK_edge he)]; exact hK_inner he
      rw [inner_eq_image_dart] at hp_d
      obtain ⟨t0, _, ht0⟩ := hp_d
      obtain ⟨s1, s2, hs10, hs1t, hts2, hs21, hd1, hd2, ho1, ho2⟩ :=
        exists_entry_exit_ball hr_pos (D.arc d) t0 ht0 (hr_vert d.fst) (hr_vert d.snd)
      exact ⟨s1, s2, fun _ => ⟨hs10, lt_trans hs1t hts2, hs21, hd1, hd2, ho1, ho2⟩⟩
    · exact ⟨0, 0, fun h => absurd h he⟩
  choose s1 s2 hee using hex_ee
  let a : Sym2 V → P := fun e =>
    if he : e ∈ K then D.arc (cDart e (hK_edge he)) (s1 e) else p
  let b : Sym2 V → P := fun e =>
    if he : e ∈ K then D.arc (cDart e (hK_edge he)) (s2 e) else p
  let A : Sym2 V → Set P := fun e =>
    if he : e ∈ K then
      (D.arc (cDart e (hK_edge he))) '' {t : unitInterval | 0 < (t : ℝ) ∧ t < s1 e}
    else ∅
  let B : Sym2 V → Set P := fun e =>
    if he : e ∈ K then
      (D.arc (cDart e (hK_edge he))) '' {t : unitInterval | s2 e < t ∧ (t : ℝ) < 1}
    else ∅
  have ha_eq : ∀ {e} (he : e ∈ K), a e = D.arc (cDart e (hK_edge he)) (s1 e) :=
    fun he => dif_pos he
  have hb_eq : ∀ {e} (he : e ∈ K), b e = D.arc (cDart e (hK_edge he)) (s2 e) :=
    fun he => dif_pos he
  have hA_eq : ∀ {e} (he : e ∈ K),
      A e = (D.arc (cDart e (hK_edge he))) '' {t : unitInterval | 0 < (t : ℝ) ∧ t < s1 e} :=
    fun he => dif_pos he
  have hB_eq : ∀ {e} (he : e ∈ K),
      B e = (D.arc (cDart e (hK_edge he))) '' {t : unitInterval | s2 e < t ∧ (t : ℝ) < 1} :=
    fun he => dif_pos he
  have hdist_a : ∀ {e}, e ∈ K → dist (a e) p = r := fun he => by
    rw [ha_eq he]; exact (hee _ he).2.2.2.1
  have hdist_b : ∀ {e}, e ∈ K → dist (b e) p = r := fun he => by
    rw [hb_eq he]; exact (hee _ he).2.2.2.2.1
  have ha_mem : ∀ {e}, e ∈ K → a e ∈ D.inner e := by
    intro e he
    let d := cDart e (hK_edge he)
    have hmem : D.arc d (s1 e) ∈ D.inner d.edge := by
      rw [inner_eq_image_dart]
      exact ⟨s1 e, ⟨(hee e he).1, lt_trans (hee e he).2.1 (hee e he).2.2.1⟩, rfl⟩
    rw [ha_eq he]; rwa [hcDart_edge e (hK_edge he)] at hmem
  have hb_mem : ∀ {e}, e ∈ K → b e ∈ D.inner e := by
    intro e he
    let d := cDart e (hK_edge he)
    have hmem : D.arc d (s2 e) ∈ D.inner d.edge := by
      rw [inner_eq_image_dart]
      exact ⟨s2 e, ⟨lt_trans (hee e he).1 (hee e he).2.1, (hee e he).2.2.1⟩, rfl⟩
    rw [hb_eq he]; rwa [hcDart_edge e (hK_edge he)] at hmem
  have hA_sub : ∀ {e}, e ∈ K → A e ⊆ D.inner e := by
    intro e he x hx
    rw [hA_eq he] at hx
    rcases hx with ⟨t, ⟨ht0, hts⟩, rfl⟩
    let d := cDart e (hK_edge he)
    have hmem : D.arc d t ∈ D.inner d.edge := by
      rw [inner_eq_image_dart]
      exact ⟨t, ⟨ht0, lt_trans hts (lt_trans (hee e he).2.1 (hee e he).2.2.1)⟩, rfl⟩
    rwa [hcDart_edge e (hK_edge he)] at hmem
  have hB_sub : ∀ {e}, e ∈ K → B e ⊆ D.inner e := by
    intro e he x hx
    rw [hB_eq he] at hx
    rcases hx with ⟨t, ⟨hts, ht1⟩, rfl⟩
    let d := cDart e (hK_edge he)
    have hmem : D.arc d t ∈ D.inner d.edge := by
      rw [inner_eq_image_dart]
      exact ⟨t, ⟨lt_trans (lt_trans (hee e he).1 (hee e he).2.1) hts, ht1⟩, rfl⟩
    rwa [hcDart_edge e (hK_edge he)] at hmem
  have hA_out : ∀ {e}, e ∈ K → ∀ x ∈ A e, r < dist x p := by
    intro e he x hx
    rw [hA_eq he] at hx
    rcases hx with ⟨t, ⟨_, hts⟩, rfl⟩
    exact (hee e he).2.2.2.2.2.1 t hts
  have hB_out : ∀ {e}, e ∈ K → ∀ x ∈ B e, r < dist x p := by
    intro e he x hx
    rw [hB_eq he] at hx
    rcases hx with ⟨t, ⟨hts, _⟩, rfl⟩
    exact (hee e he).2.2.2.2.2.2 t hts
  have hAB_disj : ∀ {e}, e ∈ K → Disjoint (A e) (B e) := by
    intro e he
    rw [Set.disjoint_left]
    intro x hxA hxB
    rw [hA_eq he] at hxA; rw [hB_eq he] at hxB
    rcases hxA with ⟨t1, ⟨_, ht1⟩, rfl⟩
    rcases hxB with ⟨t2, ⟨ht2, _⟩, heq⟩
    have ht12 : t1 = t2 := D.arc_inj _ heq.symm
    subst ht12
    exact not_lt_of_gt (lt_trans ht1 (hee e he).2.1) ht2
  have hab_ne : ∀ {e}, e ∈ K → a e ≠ b e := by
    intro e he h
    rw [ha_eq he, hb_eq he] at h
    exact ne_of_lt (hee e he).2.1 (D.arc_inj _ h)
  have hcircle_disj : ∀ {e e' : Sym2 V}, e ∈ K → e' ∈ K → e ≠ e' →
      a e ≠ a e' ∧ a e ≠ b e' ∧ b e ≠ a e' ∧ b e ≠ b e' := by
    intro e e' he he' hne
    have hkill : ∀ x, dist x p = r → x ∈ D.inner e → x ∈ D.inner e' → False := by
      intro x hdx hx1 hx2
      have hc : (e, e', x) ∈ D.crossings := ⟨hK_edge he, hK_edge he', hne, hx1, hx2⟩
      have hxp : x ≠ p := fun h => by rw [h, dist_self] at hdx; linarith
      have hlt := hr_cross (e, e', x) hc hxp
      linarith
    refine ⟨fun h => hkill _ (hdist_a he) (ha_mem he) (h ▸ ha_mem he'),
            fun h => hkill _ (hdist_a he) (ha_mem he) (h ▸ hb_mem he'),
            fun h => hkill _ (hdist_b he) (hb_mem he) (h ▸ ha_mem he'),
            fun h => hkill _ (hdist_b he) (hb_mem he) (h ▸ hb_mem he')⟩
  have h4 := hcircle_disj he1_K he2_K he12
  have hchord_cases := chord_disjoint_of_sphere
    (hdist_a he1_K) (hdist_b he1_K) (hdist_a he2_K) (hdist_b he2_K)
    (hab_ne he1_K) h4.1 h4.2.1 h4.2.2.1 h4.2.2.2 (hab_ne he2_K)
  have hex_tau : ∃ τ : Equiv.Perm (Sym2 V),
      (τ = 1 ∨ τ = Equiv.swap e1 e2) ∧
      Disjoint (segment ℝ (a (τ e1)) (b e1)) (segment ℝ (a (τ e2)) (b e2)) := by
    rcases hchord_cases with hdisj | hdisj
    · exact ⟨1, Or.inl rfl, hdisj⟩
    · refine ⟨Equiv.swap e1 e2, Or.inr rfl, ?_⟩
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hdisj.symm
  obtain ⟨τ, hτ_case, hτ_disj⟩ := hex_tau
  have hτ_K : ∀ {e}, e ∈ K → τ e ∈ K := by
    intro e he
    rcases hτ_case with rfl | rfl
    · exact he
    · by_cases h1 : e = e1
      · subst h1; simpa using he2_K
      · by_cases h2 : e = e2
        · subst h2; simpa using he1_K
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact he
  have hτ_fst : ∀ (e : Sym2 V) (he : e ∈ K),
      (cDart (τ e) (hK_edge (hτ_K he))).fst = (cDart e (hK_edge he)).fst := by
    intro e he
    rcases hτ_case with rfl | rfl
    · rfl
    · by_cases h1 : e = e1
      · subst h1
        have hswap : Equiv.swap e1 e2 e1 = e2 := Equiv.swap_apply_left e1 e2
        simp only [hswap, hcDart_e1, hcDart_e2]; rfl
      · by_cases h2 : e = e2
        · subst h2
          have hswap : Equiv.swap e1 e2 e2 = e1 := Equiv.swap_apply_right e1 e2
          simp only [hswap, hcDart_e1, hcDart_e2]; rfl
        · have hswap : Equiv.swap e1 e2 e = e := Equiv.swap_apply_of_ne_of_ne h1 h2
          simp only [hswap]
  have hex_new : ∀ (e : Sym2 V) (he : e ∈ K),
      ∃ γ : Path (D.pos (cDart e (hK_edge he)).fst) (D.pos (cDart e (hK_edge he)).snd),
        Function.Injective γ ∧
        γ '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} ⊆
          A (τ e) ∪ segment ℝ (a (τ e)) (b e) ∪ B e := by
    intro e he
    have heτ : τ e ∈ K := hτ_K he
    let d_src := cDart (τ e) (hK_edge heτ)
    let d_dst := cDart e (hK_edge he)
    have hfst : D.pos d_src.fst = D.pos d_dst.fst := congrArg D.pos (hτ_fst e he)
    have hne_end : D.pos d_src.fst ≠ D.pos d_dst.snd := by
      rw [hfst]; exact D.pos_inj.ne d_dst.adj.ne
    have hab_τ : D.arc d_src (s1 (τ e)) ≠ D.arc d_dst (s2 e) := by
      rw [← ha_eq heτ, ← hb_eq he]
      by_cases hEq : τ e = e
      · rw [hEq]; exact hab_ne he
      · exact (hcircle_disj heτ he hEq).2.1
    have hfin_inter : ((D.arc d_src '' {t : unitInterval | t < s1 (τ e)}) ∩
        (D.arc d_dst '' {t : unitInterval | s2 e < t})).Finite := by
      by_cases hEq : τ e = e
      · have hempty : ((D.arc d_src '' {t : unitInterval | t < s1 (τ e)}) ∩
            (D.arc d_dst '' {t : unitInterval | s2 e < t})) = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          rintro ⟨t1, ht1, rfl⟩ ⟨t2, ht2, heq⟩
          have hd_eq : d_src = d_dst := by
            dsimp only [d_src, d_dst]; simp only [hEq]
          rw [hd_eq] at heq
          have ht12 : t1 = t2 := D.arc_inj d_dst heq.symm
          subst ht12
          rw [hEq] at ht1
          exact not_lt_of_gt (lt_trans ht1 (hee e he).2.1) ht2
        rw [hempty]; exact finite_empty
      · have hsub : ((D.arc d_src '' {t : unitInterval | t < s1 (τ e)}) ∩
            (D.arc d_dst '' {t : unitInterval | s2 e < t})) ⊆
            range D.pos ∪ (fun c : Sym2 V × Sym2 V × P => c.2.2) '' D.crossings := by
          rintro x ⟨⟨t1, ht1, rfl⟩, ⟨t2, ht2, heq⟩⟩
          by_cases ht10 : (t1 : ℝ) = 0
          · left
            have h0 : t1 = 0 := Subtype.ext ht10
            rw [h0, (D.arc d_src).source]; exact mem_range_self _
          · by_cases ht21 : (t2 : ℝ) = 1
            · left
              have h1 : t2 = 1 := Subtype.ext ht21
              rw [← heq, h1, (D.arc d_dst).target]; exact mem_range_self _
            · right
              have hx1 : D.arc d_src t1 ∈ D.inner (τ e) := by
                have hm : D.arc d_src t1 ∈ D.inner d_src.edge := by
                  rw [inner_eq_image_dart]
                  exact ⟨t1, ⟨lt_of_le_of_ne t1.2.1 (Ne.symm ht10),
                    lt_trans ht1 (lt_trans (hee _ heτ).2.1 (hee _ heτ).2.2.1)⟩, rfl⟩
                rwa [hcDart_edge (τ e) (hK_edge heτ)] at hm
              have hx2 : D.arc d_src t1 ∈ D.inner e := by
                have hm : D.arc d_dst t2 ∈ D.inner d_dst.edge := by
                  rw [inner_eq_image_dart]
                  exact ⟨t2, ⟨lt_trans (lt_trans (hee _ he).1 (hee _ he).2.1) ht2,
                    lt_of_le_of_ne t2.2.2 ht21⟩, rfl⟩
                rw [heq] at hm
                rwa [hcDart_edge e (hK_edge he)] at hm
              exact ⟨(τ e, e, D.arc d_src t1), ⟨hK_edge heτ, hK_edge he, hEq, hx1, hx2⟩, rfl⟩
        exact ((Set.finite_range D.pos).union (hDfin.image _)).subset hsub
    obtain ⟨γ0, hγ0_inj, hγ0_sub⟩ := exists_injective_splice hne_end
      (D.arc d_src) (D.arc_inj d_src) (s1 (τ e)) (hee _ heτ).1
      (D.arc d_dst) (D.arc_inj d_dst) (s2 e) (hee _ he).2.2.1
      (hee _ heτ).2.2.2.1 (hee _ he).2.2.2.2.1 hab_τ
      (hee _ heτ).2.2.2.2.2.1 (hee _ he).2.2.2.2.2.2 hfin_inter
    refine ⟨pathCast γ0 hfst rfl, pathCast_inj γ0 hfst rfl hγ0_inj, ?_⟩
    rw [hA_eq heτ, ha_eq heτ, hb_eq he, hB_eq he]
    exact hγ0_sub
  choose newArc hnew_inj hnew_sub using hex_new
  have hnew_avoids : ∀ e (he : e ∈ K) (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      newArc e he t ∉ range D.pos := by
    intro e he t ht
    have hx := hnew_sub e he ⟨t, ht, rfl⟩
    rcases hx with (hxA | hxS) | hxB
    · have hxD := hA_sub (hτ_K he) hxA
      simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hxD
      rcases hxD with ⟨d', _, t', ht', heq⟩
      rw [← heq]; exact D.arc_avoids d' t' ht'
    · rintro ⟨v, hv⟩
      rw [segment_eq_image] at hxS
      rcases hxS with ⟨u', ⟨hu0, hu1⟩, hu_eq⟩
      dsimp only at hu_eq
      have hle := dist_convex_le_of_sphere (hdist_a (hτ_K he)) (hdist_b he) hu0 hu1
      rw [hu_eq, ← hv] at hle
      linarith [hr_vert v]
    · have hxD := hB_sub he hxB
      simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hxD
      rcases hxD with ⟨d', _, t', ht', heq⟩
      rw [← heq]; exact D.arc_avoids d' t' ht'
  obtain ⟨D', hD'_K_eq, hD'_notK⟩ :=
    build_modified_drawing D K cDart hcDart_edge hK_edge newArc hnew_inj hnew_avoids
  have hD'_K_sub : ∀ {e}, e ∈ K → D'.inner e ⊆ A (τ e) ∪ segment ℝ (a (τ e)) (b e) ∪ B e := by
    intro e he; rw [hD'_K_eq e he]; exact hnew_sub e he
  have hr_other_K : ∀ e ∈ G.edgeSet, e ∉ K → ∀ x ∈ D.inner e, r < dist x p := by
    intro e he hnotK x hx
    exact hr_other e he (fun hp => hnotK (hK_iff he hp)) x hx
  have hdrop := crossings_drop_of_chord_replacement D D' hD hr_pos e1 e2 he12 K he1_K he2_K
    hK_edge hK_inner hr_other_K
    a b A B τ hτ_case hτ_disj hdist_a hdist_b hab_ne hcircle_disj
    hA_sub hB_sub hA_out hB_out hAB_disj hD'_K_sub (fun {e} he hnotK => hD'_notK e he hnotK)
  exact ⟨D', hdrop.1, hdrop.2⟩



lemma even_card_of_fpf_invol {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  generalize hk : s.card = k
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hempty : s = ∅
    · subst hempty; simp [← hk]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let s' := (s.erase x).erase (f x)
      have hfx : f x ∈ s := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      have hfx_mem' : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_mem'
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have heven' : Even s'.card := by
        refine ih s'.card (by omega) s' ?_ ?_ ?_ rfl
        · intro y hy
          have hy1 := Finset.mem_erase.mp hy
          have hy2 := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
          · intro heq
            have : y = x := by rw [← hinv y hy2.2, heq, hinv x hx]
            exact hy2.1 this
          · intro heq
            have : y = f x := by rw [← hinv y hy2.2, heq]
            exact hy1.1 this
        · intro y hy
          exact hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy
          exact hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      rcases heven' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

lemma even_crossings_ncard {V : Type} {G : SimpleGraph V} (D : Drawing G) (hD : D.Good) :
    Even D.crossings.ncard := by
  classical
  have hfin : D.crossings.Finite := hD
  rw [Set.ncard_eq_toFinset_card D.crossings hfin]
  refine even_card_of_fpf_invol hfin.toFinset (fun c => (c.2.1, c.1, c.2.2)) ?_ ?_ ?_
  · intro c hc
    rw [Set.Finite.mem_toFinset] at hc ⊢
    exact ⟨hc.2.1, hc.1, hc.2.2.1.symm, hc.2.2.2.2, hc.2.2.2.1⟩
  · intro c _; rfl
  · intro c hc heq
    rw [Set.Finite.mem_toFinset] at hc
    exact hc.2.2.1 (congrArg Prod.fst heq).symm

lemma exists_good_drawing_completeBipartiteGraph (m n : ℕ) :
    ∃ D : Drawing (completeBipartiteGraph (Fin m) (Fin n)), D.Good := by
  let pos : Fin m ⊕ Fin n → P := fun v =>
    match v with
    | Sum.inl i => WithLp.toLp 2 ![((i.val + 1 : ℕ) : ℝ), 0]
    | Sum.inr j => WithLp.toLp 2 ![0, ((j.val + 1 : ℕ) : ℝ)]
  have hpos_inj : Function.Injective pos := by
    intro v1 v2 h
    cases v1 with
    | inl i1 =>
      cases v2 with
      | inl i2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        change ((i1.val + 1 : ℕ) : ℝ) = ((i2.val + 1 : ℕ) : ℝ) at h0
        have : i1.val + 1 = i2.val + 1 := by exact_mod_cast h0
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        have hpos : (0 : ℝ) < ((i1.val + 1 : ℕ) : ℝ) := by positivity
        change ((i1.val + 1 : ℕ) : ℝ) = 0 at h0
        linarith
    | inr j1 =>
      cases v2 with
      | inl i2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        have hpos : (0 : ℝ) < ((i2.val + 1 : ℕ) : ℝ) := by positivity
        change (0 : ℝ) = ((i2.val + 1 : ℕ) : ℝ) at h0
        linarith
      | inr j2 =>
        have h1 := congrArg (fun p : P => p.ofLp 1) h
        change ((j1.val + 1 : ℕ) : ℝ) = ((j2.val + 1 : ℕ) : ℝ) at h1
        have : j1.val + 1 = j2.val + 1 := by exact_mod_cast h1
        exact congrArg Sum.inr (Fin.ext (by omega))
  let D : Drawing (completeBipartiteGraph (Fin m) (Fin n)) := {
    pos := pos
    pos_inj := hpos_inj
    arc := fun d => {
      toFun := fun t => (1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp
    }
    arc_inj := fun d t1 t2 heq => by
      have hne : pos d.snd - pos d.fst ≠ 0 := sub_ne_zero.mpr (hpos_inj.ne d.adj.ne.symm)
      have hsub : ((t1 : ℝ) - (t2 : ℝ)) • (pos d.snd - pos d.fst) = 0 := by
        have h1 : (1 - (t1 : ℝ)) • pos d.fst + (t1 : ℝ) • pos d.snd =
            pos d.fst + (t1 : ℝ) • (pos d.snd - pos d.fst) := by module
        have h2 : (1 - (t2 : ℝ)) • pos d.fst + (t2 : ℝ) • pos d.snd =
            pos d.fst + (t2 : ℝ) • (pos d.snd - pos d.fst) := by module
        dsimp only [Path.coe_mk_mk] at heq
        rw [h1, h2] at heq
        have h3 := add_left_cancel heq
        rw [sub_smul, h3, sub_self]
      have h0 : (t1 : ℝ) - (t2 : ℝ) = 0 := (smul_eq_zero.mp hsub).resolve_right hne
      exact Subtype.ext (sub_eq_zero.mp h0)
    arc_symm := fun d => by
      apply Path.ext; funext t
      change (1 - (t : ℝ)) • pos d.snd + (t : ℝ) • pos d.fst =
        (1 - (1 - (t : ℝ))) • pos d.fst + (1 - (t : ℝ)) • pos d.snd
      module
    arc_avoids := fun d t ⟨ht0, ht1⟩ ⟨v, hv⟩ => by
      have hpos_x : 0 < ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 0 := by
        rcases d with ⟨⟨u, w⟩, hadj⟩
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [completeBipartiteGraph] at hadj
          | inr j =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
            have : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
            nlinarith
        | inr j =>
          cases w with
          | inl i =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
            have : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
            nlinarith
          | inr _ => simp [completeBipartiteGraph] at hadj
      have hpos_y : 0 < ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 1 := by
        rcases d with ⟨⟨u, w⟩, hadj⟩
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [completeBipartiteGraph] at hadj
          | inr j =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            have : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
            nlinarith
        | inr j =>
          cases w with
          | inl i =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            have : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
            nlinarith
          | inr _ => simp [completeBipartiteGraph] at hadj
      cases v with
      | inl i =>
        have h1 := congrArg (fun p : P => p.ofLp 1) hv
        dsimp only [Path.coe_mk_mk] at h1
        change (0 : ℝ) = _ at h1
        linarith
      | inr j =>
        have h0 := congrArg (fun p : P => p.ofLp 0) hv
        dsimp only [Path.coe_mk_mk] at h0
        change (0 : ℝ) = _ at h0
        linarith
  }
  have hedge_form : ∀ e : Sym2 (Fin m ⊕ Fin n),
      e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet →
        ∃ i : Fin m, ∃ j : Fin n, e = s(Sum.inl i, Sum.inr j) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      cases u with
      | inl i =>
        cases w with
        | inl _ => simp [completeBipartiteGraph] at he
        | inr j => exact ⟨i, j, rfl⟩
      | inr j =>
        cases w with
        | inl i => exact ⟨i, j, Sym2.eq_swap⟩
        | inr _ => simp [completeBipartiteGraph] at he
  have hinner_eq : ∀ (i : Fin m) (j : Fin n) (p : P),
      p ∈ D.inner s(Sum.inl i, Sum.inr j) →
        ∃ u : ℝ, 0 < u ∧ u < 1 ∧
          p.ofLp 0 = u * ((i.val + 1 : ℕ) : ℝ) ∧
          p.ofLp 1 = (1 - u) * ((j.val + 1 : ℕ) : ℝ) := by
    intro i j p hp
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hp
    rcases hp with ⟨d, hd, t, ⟨ht0, ht1⟩, rfl⟩
    have hedge : s(d.fst, d.snd) = s(Sum.inl i, Sum.inr j) := hd
    rw [Sym2.eq_iff] at hedge
    rcases hedge with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · refine ⟨1 - (t : ℝ), by linarith, by linarith, ?_, ?_⟩ <;> simp [D, pos, hfst, hsnd]
    · refine ⟨(t : ℝ), ht0, ht1, ?_, ?_⟩ <;> simp [D, pos, hfst, hsnd]
  let proj : Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) × P →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) := fun q => (q.1, q.2.1)
  have hproj_inj : Set.InjOn proj D.crossings := by
    rintro ⟨e1, e2, p1⟩ hp1 ⟨e1', e2', p2⟩ hp2 heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨i1, j1, rfl⟩ := hedge_form e1 hp1.1
    obtain ⟨i2, j2, rfl⟩ := hedge_form e2 hp1.2.1
    have huniq : ∀ p : P, p ∈ D.inner s(Sum.inl i1, Sum.inr j1) →
        p ∈ D.inner s(Sum.inl i2, Sum.inr j2) →
        p.ofLp 0 = (((i1.val + 1 : ℕ) : ℝ) * ((i2.val + 1 : ℕ) : ℝ) *
          (((j2.val + 1 : ℕ) : ℝ) - ((j1.val + 1 : ℕ) : ℝ))) /
          (((i1.val + 1 : ℕ) : ℝ) * ((j2.val + 1 : ℕ) : ℝ) -
           ((i2.val + 1 : ℕ) : ℝ) * ((j1.val + 1 : ℕ) : ℝ)) ∧
        p.ofLp 1 = (((j1.val + 1 : ℕ) : ℝ) * ((j2.val + 1 : ℕ) : ℝ) *
          (((i1.val + 1 : ℕ) : ℝ) - ((i2.val + 1 : ℕ) : ℝ))) /
          (((i1.val + 1 : ℕ) : ℝ) * ((j2.val + 1 : ℕ) : ℝ) -
           ((i2.val + 1 : ℕ) : ℝ) * ((j1.val + 1 : ℕ) : ℝ)) := by
      intro p hpa hpb
      obtain ⟨u1, hu10, hu11, hx1, hy1⟩ := hinner_eq i1 j1 p hpa
      obtain ⟨u2, hu20, hu21, hx2, hy2⟩ := hinner_eq i2 j2 p hpb
      set a1 : ℝ := ((i1.val + 1 : ℕ) : ℝ)
      set b1 : ℝ := ((j1.val + 1 : ℕ) : ℝ)
      set a2 : ℝ := ((i2.val + 1 : ℕ) : ℝ)
      set b2 : ℝ := ((j2.val + 1 : ℕ) : ℝ)
      have ha1 : 0 < a1 := by positivity
      have hb1 : 0 < b1 := by positivity
      have ha2 : 0 < a2 := by positivity
      have hb2 : 0 < b2 := by positivity
      have heqx : u1 * a1 = u2 * a2 := hx1.symm.trans hx2
      have heqy : (1 - u1) * b1 = (1 - u2) * b2 := hy1.symm.trans hy2
      have hu1_eq : u1 * (a1 * b2 - a2 * b1) = a2 * (b2 - b1) := by
        linear_combination b2 * heqx + a2 * heqy
      have hdet : a1 * b2 - a2 * b1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hu1_eq
        have hb : b2 = b1 := by
          have : b2 - b1 = 0 := (mul_eq_zero.mp hu1_eq.symm).resolve_left (ne_of_gt ha2)
          linarith
        have ha : a1 = a2 := by
          have : (a1 - a2) * b1 = 0 := by linear_combination h0 - a1 * hb
          have : a1 - a2 = 0 := (mul_eq_zero.mp this).resolve_right (ne_of_gt hb1)
          linarith
        have hi : i1 = i2 := Fin.ext (by
          have ha' : ((i1.val + 1 : ℕ) : ℝ) = ((i2.val + 1 : ℕ) : ℝ) := ha
          have : i1.val + 1 = i2.val + 1 := by exact_mod_cast ha'
          omega)
        have hj : j1 = j2 := Fin.ext (by
          have hb' : ((j2.val + 1 : ℕ) : ℝ) = ((j1.val + 1 : ℕ) : ℝ) := hb
          have : j2.val + 1 = j1.val + 1 := by exact_mod_cast hb'
          omega)
        exact hp1.2.2.1 (by rw [hi, hj])
      have hu1_val : u1 = a2 * (b2 - b1) / (a1 * b2 - a2 * b1) :=
        eq_div_of_mul_eq hdet hu1_eq
      constructor
      · rw [hx1, hu1_val]; ring
      · rw [hy1, hu1_val, one_sub_div hdet]; ring
    obtain ⟨h1x, h1y⟩ := huniq p1 hp1.2.2.2.1 hp1.2.2.2.2
    obtain ⟨h2x, h2y⟩ := huniq p2 hp2.2.2.2.1 hp2.2.2.2.2
    have hp : p1 = p2 := by
      ext k; fin_cases k
      · exact h1x.trans h2x.symm
      · exact h1y.trans h2y.symm
    rw [hp]
  exact ⟨D, (Set.toFinite (proj '' D.crossings)).of_finite_image hproj_inj⟩

lemma exists_drawing_pullback_emb {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (D : Drawing H) (hD : D.Good) :
    ∃ D' : Drawing G, D'.Good ∧
      D'.crossings.ncard ≤
        {c ∈ D.crossings | c.1 ∈ (Sym2.map e) '' G.edgeSet ∧
          c.2.1 ∈ (Sym2.map e) '' G.edgeSet}.ncard := by
  let mapD : G.Dart → H.Dart := fun d => ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
  let D' : Drawing G := {
    pos := fun v => D.pos (e v)
    pos_inj := D.pos_inj.comp e.injective
    arc := fun d => D.arc (mapD d)
    arc_inj := fun d => D.arc_inj (mapD d)
    arc_symm := fun d => D.arc_symm (mapD d)
    arc_avoids := fun d t ht ⟨v, hv⟩ => D.arc_avoids (mapD d) t ht ⟨e v, hv⟩
  }
  let f : Sym2 V × Sym2 V × P → Sym2 W × Sym2 W × P :=
    fun p => (Sym2.map e p.1, Sym2.map e p.2.1, p.2.2)
  have hf_inj : Function.Injective f := by
    intro p q h
    rcases p with ⟨a1, b1, x1⟩
    rcases q with ⟨a2, b2, x2⟩
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Sym2.map.injective e.injective h.1)
      (Prod.ext (Sym2.map.injective e.injective h.2.1) h.2.2)
  have hinner : ∀ u : Sym2 V, D'.inner u ⊆ D.inner (Sym2.map e u) := by
    intro u x hx
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨d, hd, t, ht, rfl⟩
    refine ⟨mapD d, ?_, t, ht, rfl⟩
    rw [← hd]; rfl
  have hedge : ∀ u : Sym2 V, u ∈ G.edgeSet → Sym2.map e u ∈ H.edgeSet := by
    intro u hu
    induction u using Sym2.ind with
    | _ a b => exact e.map_rel_iff.mpr hu
  let T := {c ∈ D.crossings | c.1 ∈ (Sym2.map e) '' G.edgeSet ∧ c.2.1 ∈ (Sym2.map e) '' G.edgeSet}
  have hmaps : MapsTo f D'.crossings T := by
    rintro ⟨e1, e2, x⟩ ⟨he1, he2, hne, hx1, hx2⟩
    refine ⟨⟨hedge e1 he1, hedge e2 he2, ?_, hinner e1 hx1, hinner e2 hx2⟩,
      ⟨e1, he1, rfl⟩, ⟨e2, he2, rfl⟩⟩
    intro h; exact hne (Sym2.map.injective e.injective h)
  have hT_fin : T.Finite := hD.subset (fun _ hc => hc.1)
  have hfin : D'.crossings.Finite :=
    (hT_fin.subset hmaps.image_subset).of_finite_image hf_inj.injOn
  have hcard : D'.crossings.ncard ≤ T.ncard := by
    calc D'.crossings.ncard
        = (f '' D'.crossings).ncard := (Set.ncard_image_of_injective _ hf_inj).symm
      _ ≤ T.ncard := Set.ncard_le_ncard hmaps.image_subset hT_fin
  exact ⟨D', hfin, hcard⟩

lemma kleitman_H1_of_no_adj
    (hno_adj : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      (D : Drawing G), D.Good →
      ∀ {u v1 v2 : V}, G.Adj u v1 → G.Adj u v2 → v1 ≠ v2 →
      ∀ {p : P}, p ∈ D.inner s(u, v1) → p ∈ D.inner s(u, v2) →
      ∃ D' : Drawing G, D'.Good ∧ D'.crossings.ncard + 2 ≤ D.crossings.ncard) :
    OMA.R_wp_turan_s_brick_factory_problem_R1.H1 := by
  classical
  intro m n hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hsub1 : k + 1 - 1 = k := by omega
  rw [hsub1]
  let G := completeBipartiteGraph (Fin (k + 1)) (Fin n)
  let G' := completeBipartiteGraph (Fin k) (Fin n)
  obtain ⟨D0, hD0⟩ := exists_good_drawing_completeBipartiteGraph (k + 1) n
  have hne : {c | ∃ D : Drawing G, D.Good ∧ c = D.crossings.ncard / 2}.Nonempty :=
    ⟨_, D0, hD0, rfl⟩
  obtain ⟨D, hD, hcr⟩ := Nat.sInf_mem hne
  have hDfin : D.crossings.Finite := hD
  change cr G = D.crossings.ncard / 2 at hcr
  have heven : Even D.crossings.ncard := even_crossings_ncard D hD
  have h2cr : 2 * cr G = D.crossings.ncard := by
    rcases heven with ⟨r, hr⟩
    rw [hcr, hr]; omega
  -- No two adjacent edges cross in D
  have hno_adj_D : ∀ c ∈ D.crossings, ∀ v : Fin (k + 1) ⊕ Fin n, ¬ (v ∈ c.1 ∧ v ∈ c.2.1) := by
    rintro ⟨e1, e2, p⟩ hc v ⟨hv1, hv2⟩
    obtain ⟨v1, rfl⟩ := Sym2.mem_iff_exists.mp hv1
    obtain ⟨v2, rfl⟩ := Sym2.mem_iff_exists.mp hv2
    have hv12 : v1 ≠ v2 := by
      intro h; subst h; exact hc.2.2.1 rfl
    obtain ⟨D', hD', hlt⟩ := hno_adj D hD hc.1 hc.2.1 hv12 hc.2.2.2.1 hc.2.2.2.2
    have hle : cr G ≤ D'.crossings.ncard / 2 := Nat.sInf_le ⟨D', hD', rfl⟩
    omega
  -- For each i : Fin (k + 1), deleting Sum.inl i gives a Good drawing of G'
  have hdel : ∀ i : Fin (k + 1),
      2 * cr G' ≤ (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card := by
    intro i
    let f : Fin k ⊕ Fin n → Fin (k + 1) ⊕ Fin n := fun x =>
      match x with
      | Sum.inl a => Sum.inl (i.succAbove a)
      | Sum.inr b => Sum.inr b
    let emb : G' ↪g G := {
      toFun := f
      inj' := by
        intro x y h
        cases x <;> cases y <;> simp [f] at h
        · exact congrArg Sum.inl h
        · exact congrArg Sum.inr h
      map_rel_iff' := by
        intro x y
        change G.Adj (f x) (f y) ↔ G'.Adj x y
        cases x <;> cases y <;> simp [f, G, G', completeBipartiteGraph]
    }
    obtain ⟨Di, hDi, hcard⟩ := exists_drawing_pullback_emb emb D hD
    have hcr_le : cr G' ≤ Di.crossings.ncard / 2 := Nat.sInf_le ⟨Di, hDi, rfl⟩
    have h2le : 2 * cr G' ≤ Di.crossings.ncard := by omega
    let T := {c ∈ D.crossings | c.1 ∈ (Sym2.map emb) '' G'.edgeSet ∧
      c.2.1 ∈ (Sym2.map emb) '' G'.edgeSet}
    let U := {c ∈ D.crossings | Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1}
    change Di.crossings.ncard ≤ T.ncard at hcard
    have hTU : T ⊆ U := by
      rintro c ⟨hc, ⟨e1, _, he1⟩, ⟨e2, _, he2⟩⟩
      refine ⟨hc, ?_, ?_⟩
      · rw [← he1, Sym2.mem_map]
        rintro ⟨x, _, hx⟩
        cases x with
        | inl a =>
          simp only [emb, RelEmbedding.coe_mk] at hx
          exact Fin.succAbove_ne i a (Sum.inl.inj hx)
        | inr b => simp [emb] at hx
      · rw [← he2, Sym2.mem_map]
        rintro ⟨x, _, hx⟩
        cases x with
        | inl a =>
          simp only [emb, RelEmbedding.coe_mk] at hx
          exact Fin.succAbove_ne i a (Sum.inl.inj hx)
        | inr b => simp [emb] at hx
    have hU_fin : U.Finite := hDfin.subset (fun _ hc => hc.1)
    have hle_U : T.ncard ≤ U.ncard := Set.ncard_le_ncard hTU hU_fin
    have hU_card : U.ncard = (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card := by
      rw [Set.ncard_eq_toFinset_card U hU_fin]
      congr 1
      ext c
      simp [U]
      tauto
    omega
  -- Sum over all i : Fin (k + 1)
  have hsum_le : (k + 1) * (2 * cr G') ≤
      ∑ i : Fin (k + 1), (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card := by
    calc (k + 1) * (2 * cr G')
        = ∑ _i : Fin (k + 1), (2 * cr G') := by simp
      _ ≤ ∑ i : Fin (k + 1), (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card :=
          Finset.sum_le_sum (fun i _ => hdel i)
  have hswap :
      ∑ i : Fin (k + 1), (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card =
      ∑ c ∈ hDfin.toFinset, (Finset.univ.filter (fun i : Fin (k + 1) => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hfiber : ∀ c ∈ hDfin.toFinset,
      (Finset.univ.filter (fun i : Fin (k + 1) => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card =
        k + 1 - 2 := by
    intro c hc
    rw [Set.Finite.mem_toFinset] at hc
    have hedge_form : ∀ e : Sym2 (Fin (k + 1) ⊕ Fin n), e ∈ G.edgeSet →
        ∃ i : Fin (k + 1), ∃ j : Fin n, e = s(Sum.inl i, Sum.inr j) := by
      intro e he
      induction e using Sym2.ind with
      | _ u w =>
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [G, completeBipartiteGraph] at he
          | inr j => exact ⟨i, j, rfl⟩
        | inr j =>
          cases w with
          | inl i => exact ⟨i, j, Sym2.eq_swap⟩
          | inr _ => simp [G, completeBipartiteGraph] at he
    obtain ⟨i1, j1, he1⟩ := hedge_form c.1 hc.1
    obtain ⟨i2, j2, he2⟩ := hedge_form c.2.1 hc.2.1
    have hi12 : i1 ≠ i2 := by
      intro h; subst h
      exact hno_adj_D c hc (Sum.inl i1) ⟨by rw [he1]; simp, by rw [he2]; simp⟩
    have hfilt : (Finset.univ.filter (fun i : Fin (k + 1) => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)) =
        (Finset.univ.erase i1).erase i2 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, he1, he2,
        Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false]
      tauto
    rw [hfilt]
    have hi2_mem : i2 ∈ (Finset.univ : Finset (Fin (k + 1))).erase i1 :=
      Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩
    have h1 : ((Finset.univ : Finset (Fin (k + 1))).erase i1 |>.erase i2).card + 1 =
        ((Finset.univ : Finset (Fin (k + 1))).erase i1).card := Finset.card_erase_add_one hi2_mem
    have h2 : ((Finset.univ : Finset (Fin (k + 1))).erase i1).card + 1 =
        (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_erase_add_one (Finset.mem_univ i1)
    rw [Finset.card_fin] at h2
    omega
  have hsum_eq :
      ∑ c ∈ hDfin.toFinset, (Finset.univ.filter (fun i : Fin (k + 1) => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card =
      (k + 1 - 2) * (2 * cr G) := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card D.crossings hDfin, ← h2cr, Nat.mul_comm]
  have hfinal : (k + 1) * (2 * cr G') ≤ (k + 1 - 2) * (2 * cr G) := by
    omega
  have hfinal2 : 2 * ((k + 1) * cr G') ≤ 2 * ((k + 1 - 2) * cr G) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hfinal2 (by norm_num)

end OMA.H1Proof

theorem OMAProof.step_H1 : OMA.R_wp_turan_s_brick_factory_problem_R1.H1 := by
  exact OMA.H1Proof.kleitman_H1_of_no_adj OMA.H1Proof.exists_fewer_crossings_of_adj_crossing

end H1Part

-- ===== Step H3 (credit: @julianibarz) =====

section H3Part

namespace OMA.H3Proof

section Topo
open OMA.S_wp_turan_s_brick_factory_problem Set

noncomputable def toComplex (p : P) : ℂ :=
  (p.ofLp 0 : ℂ) + (p.ofLp 1 : ℂ) * Complex.I

lemma continuous_toComplex : Continuous toComplex := by
  have h0 : Continuous fun p : P => p.ofLp 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).continuous
  have h1 : Continuous fun p : P => p.ofLp 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).continuous
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

lemma toComplex_injective : Function.Injective toComplex := by
  intro p q h
  have hre : p.ofLp 0 = q.ofLp 0 := by
    have := congrArg Complex.re h
    simpa [toComplex] using this
  have him : p.ofLp 1 = q.ofLp 1 := by
    have := congrArg Complex.im h
    simpa [toComplex] using this
  ext k
  fin_cases k
  · exact hre
  · exact him

lemma exists_exp_lift_path (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0) :
    ∃ Γ : C(unitInterval, ℂ), ∀ t, Complex.exp (Γ t) = γ t := by
  let γ' : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk hγ⟩
  have h0 : γ' 0 = ⟨Complex.exp (Complex.log (γ 0)), Complex.exp_ne_zero _⟩ :=
    Subtype.ext (Complex.exp_log (hγ 0)).symm
  obtain ⟨Γ, hΓ, _⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ' (Complex.log (γ 0)) h0
  exact ⟨Γ, fun t => congrArg Subtype.val (congrFun hΓ t)⟩

lemma exists_exp_lift_square (F : C(unitInterval × unitInterval, ℂ)) (hF : ∀ p, F p ≠ 0) :
    ∃ Φ : C(unitInterval × unitInterval, ℂ), ∀ s t, Complex.exp (Φ (s, t)) = F (s, t) := by
  let F' : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨F p, hF p⟩, F.continuous.subtype_mk hF⟩
  let γ₀ : C(unitInterval, ℂ) :=
    ⟨fun t => F (0, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨f, hf⟩ := exists_exp_lift_path γ₀ (fun t => hF (0, t))
  have h0 : ∀ t, F' (0, t) = ⟨Complex.exp (f t), Complex.exp_ne_zero _⟩ :=
    fun t => Subtype.ext (hf t).symm
  let Φ := Complex.isCoveringMap_exp.liftHomotopy F' f h0
  have hΦ := Complex.isCoveringMap_exp.liftHomotopy_lifts F' f h0
  exact ⟨Φ, fun s t => congrArg Subtype.val (congrFun hΦ (s, t))⟩

lemma exp_lift_diff_eq (Γ₁ Γ₂ : C(unitInterval, ℂ))
    (h : ∀ t, Complex.exp (Γ₁ t) = Complex.exp (Γ₂ t)) :
    Γ₁ 1 - Γ₁ 0 = Γ₂ 1 - Γ₂ 0 := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h 0)
  let c : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
  let Γ₂' : C(unitInterval, ℂ) := ⟨fun t => Γ₂ t + c, Γ₂.continuous.add continuous_const⟩
  have hcomp : (fun z : ℂ => (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ Γ₁ =
      (fun z : ℂ => (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ Γ₂' := by
    funext t
    apply Subtype.ext
    change Complex.exp (Γ₁ t) = Complex.exp (Γ₂ t + (k : ℂ) * (2 * Real.pi * Complex.I))
    rw [h t, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have heq : (Γ₁ : unitInterval → ℂ) = Γ₂' :=
    Complex.isCoveringMap_exp.eq_of_comp_eq Γ₁.continuous Γ₂'.continuous hcomp 0 hk
  have h1 : Γ₁ 1 = Γ₂ 1 + c := congrFun heq 1
  have h0 : Γ₁ 0 = Γ₂ 0 + c := congrFun heq 0
  rw [h1, h0]
  ring

noncomputable def logDelta (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0) : ℂ :=
  let Γ := (exists_exp_lift_path γ hγ).choose
  Γ 1 - Γ 0

lemma logDelta_eq_of_lift (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0)
    (Γ : C(unitInterval, ℂ)) (hΓ : ∀ t, Complex.exp (Γ t) = γ t) :
    logDelta γ hγ = Γ 1 - Γ 0 := by
  unfold logDelta
  exact exp_lift_diff_eq _ Γ (fun t => by
    rw [(exists_exp_lift_path γ hγ).choose_spec t, hΓ t])

lemma logDelta_congr {γ₁ γ₂ : C(unitInterval, ℂ)} (h₁ : ∀ t, γ₁ t ≠ 0) (h₂ : ∀ t, γ₂ t ≠ 0)
    (heq : ∀ t, γ₁ t = γ₂ t) : logDelta γ₁ h₁ = logDelta γ₂ h₂ := by
  obtain ⟨Γ, hΓ⟩ := exists_exp_lift_path γ₁ h₁
  rw [logDelta_eq_of_lift γ₁ h₁ Γ hΓ]
  rw [logDelta_eq_of_lift γ₂ h₂ Γ (fun t => (hΓ t).trans (heq t))]

lemma logDelta_neg (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0) :
    logDelta ⟨fun t => -γ t, γ.continuous.neg⟩ (fun t => neg_ne_zero.mpr (hγ t)) =
      logDelta γ hγ := by
  obtain ⟨Γ, hΓ⟩ := exists_exp_lift_path γ hγ
  have h1 : logDelta γ hγ = Γ 1 - Γ 0 := logDelta_eq_of_lift γ hγ Γ hΓ
  let Γ' : C(unitInterval, ℂ) :=
    ⟨fun t => Γ t + Real.pi * Complex.I, Γ.continuous.add continuous_const⟩
  have hΓ' : ∀ t, Complex.exp (Γ' t) = -γ t := by
    intro t
    change Complex.exp (Γ t + Real.pi * Complex.I) = -γ t
    rw [Complex.exp_add, Complex.exp_pi_mul_I, hΓ t]
    ring
  have h2 := logDelta_eq_of_lift ⟨fun t => -γ t, γ.continuous.neg⟩
    (fun t => neg_ne_zero.mpr (hγ t)) Γ' hΓ'
  rw [h1, h2]
  change (Γ 1 + Real.pi * Complex.I) - (Γ 0 + Real.pi * Complex.I) = Γ 1 - Γ 0
  ring

lemma logDelta_square (F : C(unitInterval × unitInterval, ℂ)) (hF : ∀ p, F p ≠ 0) :
    logDelta ⟨fun s => F (s, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hF (s, 0)) +
    logDelta ⟨fun t => F (1, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hF (1, t)) -
    logDelta ⟨fun s => F (s, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hF (s, 1)) -
    logDelta ⟨fun t => F (0, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hF (0, t)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_exp_lift_square F hF
  rw [logDelta_eq_of_lift _ _ ⟨fun s => Φ (s, 0), Φ.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hΦ s 0)]
  rw [logDelta_eq_of_lift _ _ ⟨fun t => Φ (1, t), Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hΦ 1 t)]
  rw [logDelta_eq_of_lift _ _ ⟨fun s => Φ (s, 1), Φ.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hΦ s 1)]
  rw [logDelta_eq_of_lift _ _ ⟨fun t => Φ (0, t), Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hΦ 0 t)]
  simp only [ContinuousMap.coe_mk]
  ring

lemma unitInterval_cases (t : unitInterval) :
    t = 0 ∨ t = 1 ∨ (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · left; exact Subtype.ext h0.symm
  · rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · right; left; exact Subtype.ext h1
    · right; right; exact ⟨h0, h1⟩

def X {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2)
    (i i' : Fin m) (j j' : Fin n) : ZMod 2 :=
  (if i < i' then (if j < j' then 1 else 0) else (if j' < j then 1 else 0)) +
  A i j i' + A i' j' i + B i j j' + B i' j' j

lemma X_symm {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2)
    {i i' : Fin m} {j j' : Fin n} (hi : i ≠ i') :
    X A B i' i j' j = X A B i i' j j' := by
  unfold X
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]
    ring
  · rw [if_pos hgt, if_neg (not_lt.mpr hgt.le)]
    ring

def wt {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2) : ℕ :=
  ((Finset.univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))).filter fun q =>
    q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1).card

lemma exists_AB_of_drawing {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n))) :
    ∃ (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2),
      ∀ (i i' : Fin m) (j j' : Fin n), i < i' → j ≠ j' →
        X A B i i' j j' = 1 →
        (D.inner s(Sum.inl i, Sum.inr j) ∩ D.inner s(Sum.inl i', Sum.inr j')).Nonempty := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let V := Fin m ⊕ Fin n
  let p : V → ℂ := fun v => toComplex (D.pos v)
  have hp_inj : Function.Injective p := toComplex_injective.comp D.pos_inj
  let dart_ij : Fin m → Fin n → G.Dart := fun i j =>
    ⟨(Sum.inl i, Sum.inr j), by simp [G, completeBipartiteGraph]⟩
  let γ : Fin m → Fin n → C(unitInterval, ℂ) := fun i j =>
    ⟨fun s => toComplex (D.arc (dart_ij i j) s),
      continuous_toComplex.comp (D.arc (dart_ij i j)).continuous⟩
  have hγ0 : ∀ i j, γ i j 0 = p (Sum.inl i) := fun i j => by
    change toComplex (D.arc (dart_ij i j) 0) = toComplex (D.pos (Sum.inl i))
    rw [(D.arc (dart_ij i j)).source]
  have hγ1 : ∀ i j, γ i j 1 = p (Sum.inr j) := fun i j => by
    change toComplex (D.arc (dart_ij i j) 1) = toComplex (D.pos (Sum.inr j))
    rw [(D.arc (dart_ij i j)).target]
  have havoid : ∀ (i : Fin m) (j : Fin n) (v : V), v ≠ Sum.inl i → v ≠ Sum.inr j →
      ∀ s : unitInterval, γ i j s - p v ≠ 0 := by
    intro i j v hv1 hv2 s hsub
    have heq : D.arc (dart_ij i j) s = D.pos v :=
      toComplex_injective (sub_eq_zero.mp hsub)
    rcases unitInterval_cases s with rfl | rfl | hs
    · rw [(D.arc (dart_ij i j)).source] at heq
      exact hv1 (D.pos_inj heq.symm)
    · rw [(D.arc (dart_ij i j)).target] at heq
      exact hv2 (D.pos_inj heq.symm)
    · exact D.arc_avoids (dart_ij i j) s hs ⟨v, heq.symm⟩
  let θ : V → V → ℂ := fun u v => Complex.log (p u - p v)
  have hexp_θ : ∀ {u v : V}, u ≠ v → Complex.exp (θ u v) = p u - p v := fun huv =>
    Complex.exp_log (sub_ne_zero.mpr (hp_inj.ne huv))
  have hex_d : ∀ u v : V, u ≠ v →
      ∃ k : ℤ, θ u v - θ v u = ((2 * k + 1 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    intro u v huv
    have hexp : Complex.exp (θ u v) = Complex.exp (θ v u + Real.pi * Complex.I) := by
      rw [hexp_θ huv, Complex.exp_add, hexp_θ huv.symm, Complex.exp_pi_mul_I]
      ring
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨k, ?_⟩
    push_cast
    linear_combination hk
  let d : V → V → ℤ := fun u v =>
    if h : u ≠ v then 2 * (hex_d u v h).choose + 1 else 0
  have hd_eq : ∀ {u v : V}, u ≠ v → θ u v - θ v u = (d u v : ℂ) * (Real.pi * Complex.I) := by
    intro u v huv
    simp only [d, dif_pos huv]
    exact (hex_d u v huv).choose_spec
  have hd_odd : ∀ {u v : V}, u ≠ v → d u v % 2 = 1 := by
    intro u v huv
    simp only [d, dif_pos huv]
    omega
  have hpiI_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  let L : ∀ (i : Fin m) (j : Fin n) (v : V), v ≠ Sum.inl i → v ≠ Sum.inr j → ℂ :=
    fun i j v hv1 hv2 =>
      logDelta ⟨fun s => γ i j s - p v, (γ i j).continuous.sub continuous_const⟩
        (havoid i j v hv1 hv2)
  have hex_N : ∀ (i : Fin m) (j : Fin n) (v : V) (h : v ≠ Sum.inl i ∧ v ≠ Sum.inr j),
      ∃ k : ℤ, L i j v h.1 h.2 =
        θ (Sum.inr j) v - θ (Sum.inl i) v + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro i j v ⟨hv1, hv2⟩
    obtain ⟨Γ, hΓ⟩ := exists_exp_lift_path
      ⟨fun s => γ i j s - p v, (γ i j).continuous.sub continuous_const⟩ (havoid i j v hv1 hv2)
    have hL : L i j v hv1 hv2 = Γ 1 - Γ 0 := logDelta_eq_of_lift _ _ Γ hΓ
    have hΓ0 : Complex.exp (Γ 0) = p (Sum.inl i) - p v := by
      simpa [hγ0] using hΓ 0
    have hΓ1 : Complex.exp (Γ 1) = p (Sum.inr j) - p v := by
      simpa [hγ1] using hΓ 1
    have hexp : Complex.exp (Γ 1 - Γ 0) = Complex.exp (θ (Sum.inr j) v - θ (Sum.inl i) v) := by
      rw [Complex.exp_sub, Complex.exp_sub, hΓ1, hΓ0, hexp_θ hv2.symm, hexp_θ hv1.symm]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    exact ⟨k, hL.trans hk⟩
  let N : Fin m → Fin n → V → ℤ := fun i j v =>
    if h : v ≠ Sum.inl i ∧ v ≠ Sum.inr j then (hex_N i j v h).choose else 0
  have hL_eq : ∀ (i : Fin m) (j : Fin n) (v : V) (hv1 : v ≠ Sum.inl i) (hv2 : v ≠ Sum.inr j),
      L i j v hv1 hv2 = θ (Sum.inr j) v - θ (Sum.inl i) v + (N i j v : ℂ) * (2 * Real.pi * Complex.I) := by
    intro i j v hv1 hv2
    have h : v ≠ Sum.inl i ∧ v ≠ Sum.inr j := ⟨hv1, hv2⟩
    simp only [N, dif_pos h]
    exact (hex_N i j v h).choose_spec
  -- Base odd antisymmetric d0: key (inl i) = i, key (inr j) = m + j
  let key : V → ℕ := fun v => match v with | Sum.inl i => i.val | Sum.inr j => m + j.val
  let d0 : V → V → ℤ := fun u v => if key u < key v then 1 else if key v < key u then -1 else 0
  let δ : V → V → ℤ := fun u v => (d u v - d0 u v) / 2
  have hd_split : ∀ {u v : V}, u ≠ v → d u v = d0 u v + 2 * δ u v := by
    intro u v huv
    have hodd := hd_odd huv
    have hkey : key u ≠ key v := by
      cases u <;> cases v <;> simp only [key] <;> intro h <;> apply huv
      · exact congrArg Sum.inl (Fin.ext h)
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    have hd0_odd : d0 u v = 1 ∨ d0 u v = -1 := by
      dsimp only [d0]
      rcases lt_or_gt_of_ne hkey with hlt | hgt
      · left; rw [if_pos hlt]
      · right; rw [if_neg (not_lt.mpr hgt.le), if_pos hgt]
    dsimp only [δ]
    omega
  -- Define A and B absorbing δ into N mod 2!
  let A : Fin m → Fin n → Fin m → ZMod 2 := fun i j i' =>
    ((N i j (Sum.inl i') + (if i < i' then δ (Sum.inl i') (Sum.inl i) else 0) : ℤ) : ZMod 2)
  let B : Fin m → Fin n → Fin n → ZMod 2 := fun i j j' =>
    ((N i j (Sum.inr j') + δ (Sum.inl i) (Sum.inr j') +
      (if j < j' then δ (Sum.inr j') (Sum.inr j) else 0) +
      (if j' < j then δ (Sum.inr j) (Sum.inr j') else 0) : ℤ) : ZMod 2)
  -- Wait: check symmetry of δ(inr j', inr j) and δ(inr j, inl i')!
  have hd_antisymm : ∀ u v : V, d v u = -d u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [d]
    · have h1 := hd_eq huv
      have h2 := hd_eq (Ne.symm huv)
      have hsum : ((d u v + d v u : ℤ) : ℂ) * (Real.pi * Complex.I) = 0 := by
        push_cast
        linear_combination -h1 - h2
      have h0 : ((d u v + d v u : ℤ) : ℂ) = 0 := (mul_eq_zero.mp hsum).resolve_right hpiI_ne
      have hint : d u v + d v u = 0 := Int.cast_eq_zero.mp h0
      omega
  have hd0_antisymm : ∀ u v : V, d0 v u = -d0 u v := by
    intro u v
    dsimp only [d0]
    rcases lt_trichotomy (key u) (key v) with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le), if_pos h]
    · rw [h, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; ring
    · rw [if_pos h, if_neg (not_lt.mpr h.le), if_pos h]; ring
  have hδ_antisymm : ∀ u v : V, δ v u = -δ u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [δ, d, d0]
    · have h1 := hd_split huv
      have h2 := hd_split (Ne.symm huv)
      have h3 := hd_antisymm u v
      have h4 := hd0_antisymm u v
      omega
  -- Wait: redefine B cleanly without double-counting δ(inr j', inr j)!
  let B' : Fin m → Fin n → Fin n → ZMod 2 := fun i j j' =>
    ((N i j (Sum.inr j') + δ (Sum.inl i) (Sum.inr j') +
      (if j < j' then δ (Sum.inr j') (Sum.inr j) else 0) : ℤ) : ZMod 2)
  refine ⟨A, B', ?_⟩
  intro i i' j j' hi hj hX1
  by_contra hnot
  have hsep : ∀ q : unitInterval × unitInterval, γ i j q.1 - γ i' j' q.2 ≠ 0 := by
    rintro ⟨s, t⟩ hsub
    have harc : D.arc (dart_ij i j) s = D.arc (dart_ij i' j') t :=
      toComplex_injective (sub_eq_zero.mp hsub)
    rcases unitInterval_cases s with rfl | rfl | hs
    · rw [(D.arc (dart_ij i j)).source] at harc
      have := havoid i' j' (Sum.inl i) (Sum.inl_injective.ne hi.ne) (by simp) t
      exact this (sub_eq_zero.mpr (congrArg toComplex harc.symm))
    · rw [(D.arc (dart_ij i j)).target] at harc
      have := havoid i' j' (Sum.inr j) (by simp) (Sum.inr_injective.ne hj) t
      exact this (sub_eq_zero.mpr (congrArg toComplex harc.symm))
    · rcases unitInterval_cases t with rfl | rfl | ht
      · rw [(D.arc (dart_ij i' j')).source] at harc
        exact D.arc_avoids (dart_ij i j) s hs ⟨Sum.inl i', harc.symm⟩
      · rw [(D.arc (dart_ij i' j')).target] at harc
        exact D.arc_avoids (dart_ij i j) s hs ⟨Sum.inr j', harc.symm⟩
      · apply hnot
        refine ⟨D.arc (dart_ij i j) s, ?_, ?_⟩
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
          exact ⟨dart_ij i j, rfl, s, hs, rfl⟩
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
          exact ⟨dart_ij i' j', rfl, t, ht, harc.symm⟩
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun q => γ i j q.1 - γ i' j' q.2,
      ((γ i j).continuous.comp continuous_fst).sub ((γ i' j').continuous.comp continuous_snd)⟩
  have hsq0 := logDelta_square F hsep
  have hside1 : logDelta ⟨fun s => F (s, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (fun s => hsep (s, 0)) =
      L i j (Sum.inl i') (Sum.inl_injective.ne hi.ne.symm) (by simp) := by
    apply logDelta_congr
    intro s
    change γ i j s - γ i' j' 0 = γ i j s - p (Sum.inl i')
    rw [hγ0]
  have hside2 : logDelta ⟨fun t => F (1, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (fun t => hsep (1, t)) =
      L i' j' (Sum.inr j) (by simp) (Sum.inr_injective.ne hj) := by
    rw [← logDelta_neg]
    apply logDelta_congr
    intro t
    change -(γ i j 1 - γ i' j' t) = γ i' j' t - p (Sum.inr j)
    rw [hγ1]; ring
  have hside3 : logDelta ⟨fun s => F (s, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (fun s => hsep (s, 1)) =
      L i j (Sum.inr j') (by simp) (Sum.inr_injective.ne hj.symm) := by
    apply logDelta_congr
    intro s
    change γ i j s - γ i' j' 1 = γ i j s - p (Sum.inr j')
    rw [hγ1]
  have hside4 : logDelta ⟨fun t => F (0, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (fun t => hsep (0, t)) =
      L i' j' (Sum.inl i) (Sum.inl_injective.ne hi.ne) (by simp) := by
    rw [← logDelta_neg]
    apply logDelta_congr
    intro t
    change -(γ i j 0 - γ i' j' t) = γ i' j' t - p (Sum.inl i)
    rw [hγ0]; ring
  rw [hside1, hside2, hside3, hside4] at hsq0
  rw [hL_eq i j (Sum.inl i') (Sum.inl_injective.ne hi.ne.symm) (by simp),
      hL_eq i' j' (Sum.inr j) (by simp) (Sum.inr_injective.ne hj),
      hL_eq i j (Sum.inr j') (by simp) (Sum.inr_injective.ne hj.symm),
      hL_eq i' j' (Sum.inl i) (Sum.inl_injective.ne hi.ne) (by simp)] at hsq0
  have hd1 := hd_eq (u := Sum.inr j) (v := Sum.inl i') (by simp)
  have hd2 := hd_eq (u := Sum.inl i') (v := Sum.inl i) (Sum.inl_injective.ne hi.ne.symm)
  have hd3 := hd_eq (u := Sum.inr j') (v := Sum.inr j) (Sum.inr_injective.ne hj.symm)
  have hd4 := hd_eq (u := Sum.inl i) (v := Sum.inr j') (by simp)
  have hcomb : ((d (Sum.inr j) (Sum.inl i') + d (Sum.inl i') (Sum.inl i) +
      d (Sum.inr j') (Sum.inr j) + d (Sum.inl i) (Sum.inr j') +
      2 * (N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i)) : ℤ) : ℂ) *
      (Real.pi * Complex.I) = 0 := by
    push_cast
    linear_combination hsq0 - hd1 - hd2 - hd3 - hd4
  have hint : d (Sum.inr j) (Sum.inl i') + d (Sum.inl i') (Sum.inl i) +
      d (Sum.inr j') (Sum.inr j) + d (Sum.inl i) (Sum.inr j') +
      2 * (N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i)) = 0 :=
    Int.cast_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hpiI_ne)
  rw [hd_split (u := Sum.inr j) (v := Sum.inl i') (by simp),
      hd_split (u := Sum.inl i') (v := Sum.inl i) (Sum.inl_injective.ne hi.ne.symm),
      hd_split (u := Sum.inr j') (v := Sum.inr j) (Sum.inr_injective.ne hj.symm),
      hd_split (u := Sum.inl i) (v := Sum.inr j') (by simp)] at hint
  have hd0_1 : d0 (Sum.inr j) (Sum.inl i') = -1 := by
    dsimp only [d0, key]; rw [if_neg (by omega), if_pos (by omega)]
  have hd0_2 : d0 (Sum.inl i') (Sum.inl i) = -1 := by
    dsimp only [d0, key]; rw [if_neg (by omega), if_pos (by omega)]
  have hd0_4 : d0 (Sum.inl i) (Sum.inr j') = 1 := by
    dsimp only [d0, key]; rw [if_pos (by omega)]
  have hδ_ji' : δ (Sum.inr j) (Sum.inl i') = -δ (Sum.inl i') (Sum.inr j) := hδ_antisymm _ _
  have hδ_jj' : δ (Sum.inr j) (Sum.inr j') = -δ (Sum.inr j') (Sum.inr j) := hδ_antisymm _ _
  -- Reduce mod 2!
  have hX0 : X A B' i i' j j' = 0 := by
    unfold X
    rw [if_pos hi]
    dsimp only [A, B']
    rw [if_pos hi, if_neg (not_lt.mpr hi.le)]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hd0_3 : d0 (Sum.inr j') (Sum.inr j) = -1 := by
        dsimp only [d0, key]; rw [if_neg (by omega), if_pos (by omega)]
      rw [if_pos hlt, if_pos hlt, if_neg (not_lt.mpr hlt.le)]
      have hdiv : (-1 : ℤ) + δ (Sum.inr j) (Sum.inl i') + δ (Sum.inl i') (Sum.inl i) +
          δ (Sum.inr j') (Sum.inr j) + δ (Sum.inl i) (Sum.inr j') +
          N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i) = 0 := by
        omega
      have hmod := congrArg (Int.cast (R := ZMod 2)) hdiv
      push_cast at hmod
      have hchar : ∀ z : ZMod 2, -z = z := fun z => by fin_cases z <;> rfl
      have hsub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
        rw [sub_eq_add_neg, hchar]
      have hδ1 : ((δ (Sum.inr j) (Sum.inl i') : ℤ) : ZMod 2) =
          ((δ (Sum.inl i') (Sum.inr j) : ℤ) : ZMod 2) := by
        rw [hδ_ji']; push_cast; exact hchar _
      rw [hδ1] at hmod
      push_cast
      simp only [hchar, hsub, add_zero] at hmod ⊢
      linear_combination hmod
    · have hd0_3 : d0 (Sum.inr j') (Sum.inr j) = 1 := by
        dsimp only [d0, key]; rw [if_pos (by omega)]
      rw [if_neg (not_lt.mpr hgt.le), if_neg (not_lt.mpr hgt.le), if_pos hgt]
      have hdiv : δ (Sum.inr j) (Sum.inl i') + δ (Sum.inl i') (Sum.inl i) +
          δ (Sum.inr j') (Sum.inr j) + δ (Sum.inl i) (Sum.inr j') +
          N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i) = 0 := by
        omega
      have hmod := congrArg (Int.cast (R := ZMod 2)) hdiv
      push_cast at hmod
      have hchar : ∀ z : ZMod 2, -z = z := fun z => by fin_cases z <;> rfl
      have hsub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
        rw [sub_eq_add_neg, hchar]
      have hδ1 : ((δ (Sum.inr j) (Sum.inl i') : ℤ) : ZMod 2) =
          ((δ (Sum.inl i') (Sum.inr j) : ℤ) : ZMod 2) := by
        rw [hδ_ji']; push_cast; exact hchar _
      have hδ2 : ((δ (Sum.inr j) (Sum.inr j') : ℤ) : ZMod 2) =
          ((δ (Sum.inr j') (Sum.inr j) : ℤ) : ZMod 2) := by
        rw [hδ_jj']; push_cast; exact hchar _
      rw [hδ1, ← hδ2] at hmod
      push_cast
      simp only [hsub, add_zero, zero_add] at hmod ⊢
      linear_combination hmod
  rw [hX0] at hX1
  exact zero_ne_one hX1

lemma exists_wt_le_crossings_div_two {m n : ℕ}
    (D : Drawing (completeBipartiteGraph (Fin m) (Fin n))) (hD : D.Good) :
    ∃ (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2),
      wt A B ≤ D.crossings.ncard / 2 := by
  obtain ⟨A, B, hAB⟩ := exists_AB_of_drawing D
  refine ⟨A, B, ?_⟩
  let S := (Finset.univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))).filter fun q =>
    q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1
  have hpt : ∀ q ∈ S, ∃ p : P,
      p ∈ D.inner s(Sum.inl q.1.1, Sum.inr q.2.1) ∩ D.inner s(Sum.inl q.1.2, Sum.inr q.2.2) := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hAB q.1.1 q.1.2 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2
  let f : ((Fin m × Fin m) × (Fin n × Fin n)) × Bool →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) × P := fun qb =>
    if hq : qb.1 ∈ S then
      let p := (hpt qb.1 hq).choose
      let e1 : Sym2 (Fin m ⊕ Fin n) := s(Sum.inl qb.1.1.1, Sum.inr qb.1.2.1)
      let e2 : Sym2 (Fin m ⊕ Fin n) := s(Sum.inl qb.1.1.2, Sum.inr qb.1.2.2)
      if qb.2 then (e1, e2, p) else (e2, e1, p)
    else (s(Sum.inl qb.1.1.1, Sum.inr qb.1.2.1), s(Sum.inl qb.1.1.2, Sum.inr qb.1.2.2), 0)
  let T := S ×ˢ (Finset.univ : Finset Bool)
  have hmaps : MapsTo f (T : Set _) D.crossings := by
    rintro ⟨q, b⟩ hqb
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hqb
    have hq_spec := hqb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq_spec
    have hp := (hpt q hqb).choose_spec
    have he1 : s(Sum.inl q.1.1, Sum.inr q.2.1) ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet := by
      simp [completeBipartiteGraph]
    have he2 : s(Sum.inl q.1.2, Sum.inr q.2.2) ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet := by
      simp [completeBipartiteGraph]
    have hne : s(Sum.inl q.1.1, Sum.inr q.2.1) ≠ s(Sum.inl q.1.2, Sum.inr q.2.2) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hq_spec.1.ne (Sum.inl.inj h1)
      · exact Sum.inl_ne_inr h1
    dsimp only [f]
    rw [dif_pos hqb]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨he2, he1, hne.symm, hp.2, hp.1⟩
    · simp only [↓reduceIte]
      exact ⟨he1, he2, hne, hp.1, hp.2⟩
  have hinj : Set.InjOn f (T : Set _) := by
    rintro ⟨q1, b1⟩ h1 ⟨q2, b2⟩ h2 heq
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
    have h1s := h1
    have h2s := h2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1s h2s
    dsimp only [f] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    have extract : ∀ (i1 i2 : Fin m) (j1 j2 : Fin n),
        s(Sum.inl i1, Sum.inr j1) = s(Sum.inl i2, Sum.inr j2) → i1 = i2 ∧ j1 = j2 := by
      intro i1 i2 j1 j2 h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, _⟩
      · exact ⟨Sum.inl.inj ha, Sum.inr.inj hb⟩
      · exact absurd ha Sum.inl_ne_inr
    cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
    · obtain ⟨hi2, hj2⟩ := extract _ _ _ _ heq.1
      obtain ⟨hi1, hj1⟩ := extract _ _ _ _ heq.2.1
      exact Prod.ext (Prod.ext (Prod.ext hi1 hi2) (Prod.ext hj1 hj2)) rfl
    · obtain ⟨hi1, _⟩ := extract _ _ _ _ heq.1
      obtain ⟨hi2, _⟩ := extract _ _ _ _ heq.2.1
      exfalso; have := h1s.1; have := h2s.1; omega
    · obtain ⟨hi1, _⟩ := extract _ _ _ _ heq.1
      obtain ⟨hi2, _⟩ := extract _ _ _ _ heq.2.1
      exfalso; have := h1s.1; have := h2s.1; omega
    · obtain ⟨hi1, hj1⟩ := extract _ _ _ _ heq.1
      obtain ⟨hi2, hj2⟩ := extract _ _ _ _ heq.2.1
      exact Prod.ext (Prod.ext (Prod.ext hi1 hi2) (Prod.ext hj1 hj2)) rfl
  have hcard : 2 * wt A B ≤ D.crossings.ncard := by
    have hT : T.card = 2 * wt A B := by
      simp [T, wt, S, Finset.card_product, mul_comm]
    calc 2 * wt A B = T.card := hT.symm
      _ = (T : Set (((Fin m × Fin m) × (Fin n × Fin n)) × Bool)).ncard := (Set.ncard_coe_finset T).symm
      _ = (f '' (T : Set _)).ncard := hinj.ncard_image.symm
      _ ≤ D.crossings.ncard := Set.ncard_le_ncard hmaps.image_subset hD
  omega

lemma exists_good_drawing_Kmn (m n : ℕ) :
    ∃ D : Drawing (completeBipartiteGraph (Fin m) (Fin n)), D.Good := by
  -- Use straight-line drawing on positive axes: inl i -> (i+1, 0), inr j -> (0, j+1).
  let pos : Fin m ⊕ Fin n → P := fun v =>
    match v with
    | Sum.inl i => WithLp.toLp 2 ![((i.val + 1 : ℕ) : ℝ), 0]
    | Sum.inr j => WithLp.toLp 2 ![0, ((j.val + 1 : ℕ) : ℝ)]
  have hpos_inj : Function.Injective pos := by
    intro v1 v2 h
    cases v1 with
    | inl i1 =>
      cases v2 with
      | inl i2 =>
        have h0 : ((i1.val + 1 : ℕ) : ℝ) = ((i2.val + 1 : ℕ) : ℝ) :=
          congrArg (fun p : P => p.ofLp 0) h
        exact congrArg Sum.inl (Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast h0)))
      | inr j2 =>
        have h0 : ((i1.val + 1 : ℕ) : ℝ) = 0 := congrArg (fun p : P => p.ofLp 0) h
        linarith [show (0 : ℝ) < ((i1.val + 1 : ℕ) : ℝ) by positivity]
    | inr j1 =>
      cases v2 with
      | inl i2 =>
        have h0 : (0 : ℝ) = ((i2.val + 1 : ℕ) : ℝ) := congrArg (fun p : P => p.ofLp 0) h
        linarith [show (0 : ℝ) < ((i2.val + 1 : ℕ) : ℝ) by positivity]
      | inr j2 =>
        have h1 : ((j1.val + 1 : ℕ) : ℝ) = ((j2.val + 1 : ℕ) : ℝ) :=
          congrArg (fun p : P => p.ofLp 1) h
        exact congrArg Sum.inr (Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast h1)))
  let D : Drawing (completeBipartiteGraph (Fin m) (Fin n)) := {
    pos := pos
    pos_inj := hpos_inj
    arc := fun d => {
      toFun := fun t => (1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp
    }
    arc_inj := fun d t1 t2 heq => by
      have hne : pos d.snd - pos d.fst ≠ 0 := sub_ne_zero.mpr (hpos_inj.ne d.adj.ne.symm)
      have hsub : ((t1 : ℝ) - (t2 : ℝ)) • (pos d.snd - pos d.fst) = 0 := by
        have h1 : (1 - (t1 : ℝ)) • pos d.fst + (t1 : ℝ) • pos d.snd =
            pos d.fst + (t1 : ℝ) • (pos d.snd - pos d.fst) := by module
        have h2 : (1 - (t2 : ℝ)) • pos d.fst + (t2 : ℝ) • pos d.snd =
            pos d.fst + (t2 : ℝ) • (pos d.snd - pos d.fst) := by module
        dsimp only [Path.coe_mk_mk] at heq
        rw [h1, h2] at heq
        have h3 := add_left_cancel heq
        rw [sub_smul, h3, sub_self]
      exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne))
    arc_symm := fun d => by
      apply Path.ext; funext t
      change (1 - (t : ℝ)) • pos d.snd + (t : ℝ) • pos d.fst =
        (1 - (1 - (t : ℝ))) • pos d.fst + (1 - (t : ℝ)) • pos d.snd
      module
    arc_avoids := fun d t ⟨ht0, ht1⟩ ⟨v, hv⟩ => by
      rcases d with ⟨⟨u, w⟩, hadj⟩
      have h0 : ((1 - (t : ℝ)) • pos u + (t : ℝ) • pos w).ofLp 0 > 0 := by
        cases u <;> cases w <;> simp [completeBipartiteGraph] at hadj
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
          have : (0 : ℝ) < 1 - (t : ℝ) := by linarith
          positivity
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
          positivity
      have h1 : ((1 - (t : ℝ)) • pos u + (t : ℝ) • pos w).ofLp 1 > 0 := by
        cases u <;> cases w <;> simp [completeBipartiteGraph] at hadj
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          positivity
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          have : (0 : ℝ) < 1 - (t : ℝ) := by linarith
          positivity
      cases v with
      | inl i =>
        have hv1 : (pos (Sum.inl i)).ofLp 1 = ((1 - (t : ℝ)) • pos u + (t : ℝ) • pos w).ofLp 1 :=
          congrArg (fun p : P => p.ofLp 1) hv
        simp only [pos, Matrix.cons_val_one, Matrix.cons_val_zero] at hv1
        linarith
      | inr j =>
        have hv0 : (pos (Sum.inr j)).ofLp 0 = ((1 - (t : ℝ)) • pos u + (t : ℝ) • pos w).ofLp 0 :=
          congrArg (fun p : P => p.ofLp 0) hv
        simp only [pos, Matrix.cons_val_zero] at hv0
        linarith
  }
  refine ⟨D, ?_⟩
  let proj : Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) × P →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) := fun q => (q.1, q.2.1)
  have hinner_eq : ∀ (i : Fin m) (j : Fin n) (p : P),
      p ∈ D.inner s(Sum.inl i, Sum.inr j) →
        ∃ u : ℝ, 0 < u ∧ u < 1 ∧
          p.ofLp 0 = u * ((i.val + 1 : ℕ) : ℝ) ∧ p.ofLp 1 = (1 - u) * ((j.val + 1 : ℕ) : ℝ) := by
    intro i j p hp
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hp
    rcases hp with ⟨d, hd, t, ⟨ht0, ht1⟩, rfl⟩
    have hedge : s(d.fst, d.snd) = s(Sum.inl i, Sum.inr j) := hd
    rw [Sym2.eq_iff] at hedge
    rcases hedge with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · refine ⟨1 - (t : ℝ), by linarith, by linarith, ?_, ?_⟩ <;> simp [D, pos, hfst, hsnd]
    · refine ⟨(t : ℝ), ht0, ht1, ?_, ?_⟩ <;> simp [D, pos, hfst, hsnd]
  have hedge_form : ∀ e : Sym2 (Fin m ⊕ Fin n),
      e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet →
        ∃ i : Fin m, ∃ j : Fin n, e = s(Sum.inl i, Sum.inr j) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      cases u <;> cases w <;> simp [completeBipartiteGraph] at he
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, Sym2.eq_swap⟩
  have hproj_inj : Set.InjOn proj D.crossings := by
    rintro ⟨e1, e2, p1⟩ hp1 ⟨e1', e2', p2⟩ hp2 heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨i1, j1, rfl⟩ := hedge_form e1 hp1.1
    obtain ⟨i2, j2, rfl⟩ := hedge_form e2 hp1.2.1
    obtain ⟨u1, hu10, hu11, hx1, hy1⟩ := hinner_eq i1 j1 p1 hp1.2.2.2.1
    obtain ⟨v1, hv10, hv11, hx2, hy2⟩ := hinner_eq i2 j2 p1 hp1.2.2.2.2
    obtain ⟨u2, hu20, hu21, hx1', hy1'⟩ := hinner_eq i1 j1 p2 hp2.2.2.2.1
    obtain ⟨v2, hv20, hv21, hx2', hy2'⟩ := hinner_eq i2 j2 p2 hp2.2.2.2.2
    have hne : i1 ≠ i2 ∧ j1 ≠ j2 := by
      constructor
      · intro hi; subst hi
        have hxi : ((i1.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hu : u1 = v1 := mul_right_cancel₀ hxi (hx1.symm.trans hx2)
        rw [hu] at hy1
        have hj : ((j1.val + 1 : ℕ) : ℝ) = ((j2.val + 1 : ℕ) : ℝ) :=
          mul_left_cancel₀ (by linarith : 1 - v1 ≠ 0) (hy1.symm.trans hy2)
        have : j1 = j2 := Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast hj))
        exact hp1.2.2.1 (by rw [this])
      · intro hj; subst hj
        have hyj : ((j1.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hu : 1 - u1 = 1 - v1 := mul_right_cancel₀ hyj (hy1.symm.trans hy2)
        have hu' : u1 = v1 := by linarith
        rw [hu'] at hx1
        have hi : ((i1.val + 1 : ℕ) : ℝ) = ((i2.val + 1 : ℕ) : ℝ) :=
          mul_left_cancel₀ (by linarith : v1 ≠ 0) (hx1.symm.trans hx2)
        have : i1 = i2 := Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast hi))
        exact hp1.2.2.1 (by rw [this])
    let x1 : ℝ := ((i1.val + 1 : ℕ) : ℝ)
    let x2 : ℝ := ((i2.val + 1 : ℕ) : ℝ)
    let y1 : ℝ := ((j1.val + 1 : ℕ) : ℝ)
    let y2 : ℝ := ((j2.val + 1 : ℕ) : ℝ)
    have hdet : x1 * y2 - x2 * y1 ≠ 0 := by
      intro h0
      have eq1 : u1 * x1 = v1 * x2 := hx1.symm.trans hx2
      have eq2 : (1 - u1) * y1 = (1 - v1) * y2 := hy1.symm.trans hy2
      have hmul : u1 * (x1 * y2 - x2 * y1) = x2 * (y2 - y1) := by
        linear_combination y2 * eq1 + x2 * eq2
      rw [h0, mul_zero] at hmul
      have hx2_ne : x2 ≠ 0 := by positivity
      have hy_eq : y2 - y1 = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hx2_ne
      have : j1 = j2 := Fin.ext (by
        have : ((j2.val + 1 : ℕ) : ℝ) = ((j1.val + 1 : ℕ) : ℝ) := by linarith
        have : j2.val + 1 = j1.val + 1 := by exact_mod_cast this
        omega)
      exact hne.2 this
    have hu_eq : u1 = u2 := by
      have eq1x : u1 * x1 = v1 * x2 := hx1.symm.trans hx2
      have eq1y : (1 - u1) * y1 = (1 - v1) * y2 := hy1.symm.trans hy2
      have eq2x : u2 * x1 = v2 * x2 := hx1'.symm.trans hx2'
      have eq2y : (1 - u2) * y1 = (1 - v2) * y2 := hy1'.symm.trans hy2'
      have eq1 : u1 * (x1 * y2 - x2 * y1) = x2 * (y2 - y1) := by
        linear_combination y2 * eq1x + x2 * eq1y
      have eq2 : u2 * (x1 * y2 - x2 * y1) = x2 * (y2 - y1) := by
        linear_combination y2 * eq2x + x2 * eq2y
      exact mul_right_cancel₀ hdet (eq1.trans eq2.symm)
    have hp : p1 = p2 := by
      ext k; fin_cases k
      · change p1.ofLp 0 = p2.ofLp 0; rw [hx1, hx1', hu_eq]
      · change p1.ofLp 1 = p2.ofLp 1; rw [hy1, hy1', hu_eq]
    rw [hp]
  exact (Set.toFinite (proj '' D.crossings)).of_finite_image hproj_inj

lemma cr_ge_of_wt_ge {m n c : ℕ}
    (h : ∀ (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2), c ≤ wt A B) :
    c ≤ cr (completeBipartiteGraph (Fin m) (Fin n)) := by
  obtain ⟨D₀, hD₀⟩ := exists_good_drawing_Kmn m n
  have hne : {k | ∃ D : Drawing (completeBipartiteGraph (Fin m) (Fin n)),
      D.Good ∧ k = D.crossings.ncard / 2}.Nonempty := ⟨_, D₀, hD₀, rfl⟩
  obtain ⟨D, hD, hcr⟩ := Nat.sInf_mem hne
  change cr (completeBipartiteGraph (Fin m) (Fin n)) = D.crossings.ncard / 2 at hcr
  obtain ⟨A, B, hle⟩ := exists_wt_le_crossings_div_two D hD
  rw [hcr]
  exact le_trans (h A B) hle


end Topo

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_two : (2 : ZMod 2) = 0 := rfl
lemma zmod2_four : (4 : ZMod 2) = 0 := rfl
lemma zmod2_nine : (9 : ZMod 2) = 1 := rfl
lemma zmod2_ten : (10 : ZMod 2) = 0 := rfl

def baseX {m n : ℕ} (i i' : Fin m) (j j' : Fin n) : ZMod 2 :=
  if i < i' then (if j < j' then 1 else 0) else (if j' < j then 1 else 0)

lemma baseX_swap_right {m n : ℕ} {i i' : Fin m} {j j' : Fin n} (hj : j ≠ j') :
    baseX i i' j j' + baseX i i' j' j = 1 := by
  unfold baseX
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · by_cases hi : i < i'
    · simp only [if_pos hi, if_pos hlt, if_neg (not_lt.mpr hlt.le), add_zero]
    · simp only [if_neg hi, if_neg (not_lt.mpr hlt.le), if_pos hlt, zero_add]
  · by_cases hi : i < i'
    · simp only [if_pos hi, if_neg (not_lt.mpr hgt.le), if_pos hgt, zero_add]
    · simp only [if_neg hi, if_pos hgt, if_neg (not_lt.mpr hgt.le), add_zero]

lemma baseX_K33 {m n : ℕ} {a0 a1 a2 : Fin m} {b0 b1 b2 : Fin n}
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2) :
    (baseX a0 a1 b0 b1 + baseX a0 a1 b1 b0 + baseX a0 a1 b0 b2 + baseX a0 a1 b2 b0 +
      baseX a0 a1 b1 b2 + baseX a0 a1 b2 b1) +
    (baseX a0 a2 b0 b1 + baseX a0 a2 b1 b0 + baseX a0 a2 b0 b2 + baseX a0 a2 b2 b0 +
      baseX a0 a2 b1 b2 + baseX a0 a2 b2 b1) +
    (baseX a1 a2 b0 b1 + baseX a1 a2 b1 b0 + baseX a1 a2 b0 b2 + baseX a1 a2 b2 b0 +
      baseX a1 a2 b1 b2 + baseX a1 a2 b2 b1) = 1 := by
  have h1 := baseX_swap_right (i := a0) (i' := a1) hb01
  have h2 := baseX_swap_right (i := a0) (i' := a1) hb02
  have h3 := baseX_swap_right (i := a0) (i' := a1) hb12
  have h4 := baseX_swap_right (i := a0) (i' := a2) hb01
  have h5 := baseX_swap_right (i := a0) (i' := a2) hb02
  have h6 := baseX_swap_right (i := a0) (i' := a2) hb12
  have h7 := baseX_swap_right (i := a1) (i' := a2) hb01
  have h8 := baseX_swap_right (i := a1) (i' := a2) hb02
  have h9 := baseX_swap_right (i := a1) (i' := a2) hb12
  linear_combination h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 + zmod2_nine

lemma K33_odd {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2)
    {a0 a1 a2 : Fin m} {b0 b1 b2 : Fin n}
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2) :
    (X A B a0 a1 b0 b1 + X A B a0 a1 b1 b0 + X A B a0 a1 b0 b2 + X A B a0 a1 b2 b0 +
      X A B a0 a1 b1 b2 + X A B a0 a1 b2 b1) +
    (X A B a0 a2 b0 b1 + X A B a0 a2 b1 b0 + X A B a0 a2 b0 b2 + X A B a0 a2 b2 b0 +
      X A B a0 a2 b1 b2 + X A B a0 a2 b2 b1) +
    (X A B a1 a2 b0 b1 + X A B a1 a2 b1 b0 + X A B a1 a2 b0 b2 + X A B a1 a2 b2 b0 +
      X A B a1 a2 b1 b2 + X A B a1 a2 b2 b1) = 1 := by
  have hb := baseX_K33 (a0 := a0) (a1 := a1) (a2 := a2) hb01 hb02 hb12
  unfold X
  change (baseX a0 a1 b0 b1 + A a0 b0 a1 + A a1 b1 a0 + B a0 b0 b1 + B a1 b1 b0 +
      (baseX a0 a1 b1 b0 + A a0 b1 a1 + A a1 b0 a0 + B a0 b1 b0 + B a1 b0 b1) +
      (baseX a0 a1 b0 b2 + A a0 b0 a1 + A a1 b2 a0 + B a0 b0 b2 + B a1 b2 b0) +
      (baseX a0 a1 b2 b0 + A a0 b2 a1 + A a1 b0 a0 + B a0 b2 b0 + B a1 b0 b2) +
      (baseX a0 a1 b1 b2 + A a0 b1 a1 + A a1 b2 a0 + B a0 b1 b2 + B a1 b2 b1) +
      (baseX a0 a1 b2 b1 + A a0 b2 a1 + A a1 b1 a0 + B a0 b2 b1 + B a1 b1 b2)) +
    (baseX a0 a2 b0 b1 + A a0 b0 a2 + A a2 b1 a0 + B a0 b0 b1 + B a2 b1 b0 +
      (baseX a0 a2 b1 b0 + A a0 b1 a2 + A a2 b0 a0 + B a0 b1 b0 + B a2 b0 b1) +
      (baseX a0 a2 b0 b2 + A a0 b0 a2 + A a2 b2 a0 + B a0 b0 b2 + B a2 b2 b0) +
      (baseX a0 a2 b2 b0 + A a0 b2 a2 + A a2 b0 a0 + B a0 b2 b0 + B a2 b0 b2) +
      (baseX a0 a2 b1 b2 + A a0 b1 a2 + A a2 b2 a0 + B a0 b1 b2 + B a2 b2 b1) +
      (baseX a0 a2 b2 b1 + A a0 b2 a2 + A a2 b1 a0 + B a0 b2 b1 + B a2 b1 b2)) +
    (baseX a1 a2 b0 b1 + A a1 b0 a2 + A a2 b1 a1 + B a1 b0 b1 + B a2 b1 b0 +
      (baseX a1 a2 b1 b0 + A a1 b1 a2 + A a2 b0 a1 + B a1 b1 b0 + B a2 b0 b1) +
      (baseX a1 a2 b0 b2 + A a1 b0 a2 + A a2 b2 a1 + B a1 b0 b2 + B a2 b2 b0) +
      (baseX a1 a2 b2 b0 + A a1 b2 a2 + A a2 b0 a1 + B a1 b2 b0 + B a2 b0 b2) +
      (baseX a1 a2 b1 b2 + A a1 b1 a2 + A a2 b2 a1 + B a1 b1 b2 + B a2 b2 b1) +
      (baseX a1 a2 b2 b1 + A a1 b2 a2 + A a2 b1 a1 + B a1 b2 b1 + B a2 b1 b2)) = 1
  calc _ = ((baseX a0 a1 b0 b1 + baseX a0 a1 b1 b0 + baseX a0 a1 b0 b2 + baseX a0 a1 b2 b0 +
            baseX a0 a1 b1 b2 + baseX a0 a1 b2 b1) +
           (baseX a0 a2 b0 b1 + baseX a0 a2 b1 b0 + baseX a0 a2 b0 b2 + baseX a0 a2 b2 b0 +
            baseX a0 a2 b1 b2 + baseX a0 a2 b2 b1) +
           (baseX a1 a2 b0 b1 + baseX a1 a2 b1 b0 + baseX a1 a2 b0 b2 + baseX a1 a2 b2 b0 +
            baseX a1 a2 b1 b2 + baseX a1 a2 b2 b1)) +
          2 * (A a0 b0 a1 + A a0 b1 a1 + A a0 b2 a1 + A a1 b0 a0 + A a1 b1 a0 + A a1 b2 a0 +
               A a0 b0 a2 + A a0 b1 a2 + A a0 b2 a2 + A a2 b0 a0 + A a2 b1 a0 + A a2 b2 a0 +
               A a1 b0 a2 + A a1 b1 a2 + A a1 b2 a2 + A a2 b0 a1 + A a2 b1 a1 + A a2 b2 a1 +
               B a0 b0 b1 + B a0 b1 b0 + B a0 b0 b2 + B a0 b2 b0 + B a0 b1 b2 + B a0 b2 b1 +
               B a1 b0 b1 + B a1 b1 b0 + B a1 b0 b2 + B a1 b2 b0 + B a1 b1 b2 + B a1 b2 b1 +
               B a2 b0 b1 + B a2 b1 b0 + B a2 b0 b2 + B a2 b2 b0 + B a2 b1 b2 + B a2 b2 b1) := by ring
    _ = 1 := by rw [hb, zmod2_two, zero_mul, add_zero]

lemma baseX_C4_sum {m n : ℕ} {a a' : Fin m} {b0 b1 b2 b3 : Fin n}
    (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3) (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) :
    baseX a a' b0 b2 + baseX a a' b0 b3 + baseX a a' b1 b2 + baseX a a' b1 b3 =
    (if b0 < b2 then 1 else 0) + (if b0 < b3 then 1 else 0) +
    (if b1 < b2 then 1 else 0) + (if b1 < b3 then 1 else 0) := by
  unfold baseX
  by_cases h : a < a'
  · rw [if_pos h, if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, if_neg h]
    have sw : ∀ x y : Fin n, x ≠ y → (if y < x then (1 : ZMod 2) else 0) =
        1 + (if x < y then 1 else 0) := by
      intro x y hxy
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]; rfl
      · rw [if_pos hgt, if_neg (not_lt.mpr hgt.le)]; rfl
    rw [sw b0 b2 hb02, sw b0 b3 hb03, sw b1 b2 hb12, sw b1 b3 hb13]
    linear_combination zmod2_four

lemma C4_disjoint_even {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2)
    (B : Fin m → Fin n → Fin n → ZMod 2)
    {a0 a1 a2 a3 : Fin m} {b0 b1 b2 b3 : Fin n}
    (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3) (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) :
    (X A B a0 a2 b0 b2 + X A B a0 a2 b0 b3 + X A B a0 a2 b1 b2 + X A B a0 a2 b1 b3) +
    (X A B a0 a3 b0 b2 + X A B a0 a3 b0 b3 + X A B a0 a3 b1 b2 + X A B a0 a3 b1 b3) +
    (X A B a1 a2 b0 b2 + X A B a1 a2 b0 b3 + X A B a1 a2 b1 b2 + X A B a1 a2 b1 b3) +
    (X A B a1 a3 b0 b2 + X A B a1 a3 b0 b3 + X A B a1 a3 b1 b2 + X A B a1 a3 b1 b3) = 0 := by
  have h1 := baseX_C4_sum (a := a0) (a' := a2) hb02 hb03 hb12 hb13
  have h2 := baseX_C4_sum (a := a0) (a' := a3) hb02 hb03 hb12 hb13
  have h3 := baseX_C4_sum (a := a1) (a' := a2) hb02 hb03 hb12 hb13
  have h4 := baseX_C4_sum (a := a1) (a' := a3) hb02 hb03 hb12 hb13
  unfold X
  change (baseX a0 a2 b0 b2 + A a0 b0 a2 + A a2 b2 a0 + B a0 b0 b2 + B a2 b2 b0 +
      (baseX a0 a2 b0 b3 + A a0 b0 a2 + A a2 b3 a0 + B a0 b0 b3 + B a2 b3 b0) +
      (baseX a0 a2 b1 b2 + A a0 b1 a2 + A a2 b2 a0 + B a0 b1 b2 + B a2 b2 b1) +
      (baseX a0 a2 b1 b3 + A a0 b1 a2 + A a2 b3 a0 + B a0 b1 b3 + B a2 b3 b1)) +
    (baseX a0 a3 b0 b2 + A a0 b0 a3 + A a3 b2 a0 + B a0 b0 b2 + B a3 b2 b0 +
      (baseX a0 a3 b0 b3 + A a0 b0 a3 + A a3 b3 a0 + B a0 b0 b3 + B a3 b3 b0) +
      (baseX a0 a3 b1 b2 + A a0 b1 a3 + A a3 b2 a0 + B a0 b1 b2 + B a3 b2 b1) +
      (baseX a0 a3 b1 b3 + A a0 b1 a3 + A a3 b3 a0 + B a0 b1 b3 + B a3 b3 b1)) +
    (baseX a1 a2 b0 b2 + A a1 b0 a2 + A a2 b2 a1 + B a1 b0 b2 + B a2 b2 b0 +
      (baseX a1 a2 b0 b3 + A a1 b0 a2 + A a2 b3 a1 + B a1 b0 b3 + B a2 b3 b0) +
      (baseX a1 a2 b1 b2 + A a1 b1 a2 + A a2 b2 a1 + B a1 b1 b2 + B a2 b2 b1) +
      (baseX a1 a2 b1 b3 + A a1 b1 a2 + A a2 b3 a1 + B a1 b1 b3 + B a2 b3 b1)) +
    (baseX a1 a3 b0 b2 + A a1 b0 a3 + A a3 b2 a1 + B a1 b0 b2 + B a3 b2 b0 +
      (baseX a1 a3 b0 b3 + A a1 b0 a3 + A a3 b3 a1 + B a1 b0 b3 + B a3 b3 b0) +
      (baseX a1 a3 b1 b2 + A a1 b1 a3 + A a3 b2 a1 + B a1 b1 b2 + B a3 b2 b1) +
      (baseX a1 a3 b1 b3 + A a1 b1 a3 + A a3 b3 a1 + B a1 b1 b3 + B a3 b3 b1)) = 0
  calc _ = ((baseX a0 a2 b0 b2 + baseX a0 a2 b0 b3 + baseX a0 a2 b1 b2 + baseX a0 a2 b1 b3) +
            (baseX a0 a3 b0 b2 + baseX a0 a3 b0 b3 + baseX a0 a3 b1 b2 + baseX a0 a3 b1 b3) +
            (baseX a1 a2 b0 b2 + baseX a1 a2 b0 b3 + baseX a1 a2 b1 b2 + baseX a1 a2 b1 b3) +
            (baseX a1 a3 b0 b2 + baseX a1 a3 b0 b3 + baseX a1 a3 b1 b2 + baseX a1 a3 b1 b3)) +
          2 * (A a0 b0 a2 + A a0 b1 a2 + A a2 b2 a0 + A a2 b3 a0 +
               A a0 b0 a3 + A a0 b1 a3 + A a3 b2 a0 + A a3 b3 a0 +
               A a1 b0 a2 + A a1 b1 a2 + A a2 b2 a1 + A a2 b3 a1 +
               A a1 b0 a3 + A a1 b1 a3 + A a3 b2 a1 + A a3 b3 a1 +
               B a0 b0 b2 + B a0 b0 b3 + B a0 b1 b2 + B a0 b1 b3 +
               B a1 b0 b2 + B a1 b0 b3 + B a1 b1 b2 + B a1 b1 b3 +
               B a2 b2 b0 + B a2 b3 b0 + B a2 b2 b1 + B a2 b3 b1 +
               B a3 b2 b0 + B a3 b3 b0 + B a3 b2 b1 + B a3 b3 b1) := by ring
    _ = 0 := by
      rw [h1, h2, h3, h4, zmod2_two, zero_mul, add_zero]
      calc _ = 4 * ((if b0 < b2 then (1 : ZMod 2) else 0) + (if b0 < b3 then 1 else 0) +
                    (if b1 < b2 then 1 else 0) + (if b1 < b3 then 1 else 0)) := by ring
        _ = 0 := by rw [zmod2_four, zero_mul]

/-- Pairwise crossing count between two right-side vertices `u, v` for `m = 5`. -/
def pairC {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p =>
    p.1 ≠ p.2 ∧ X A B p.1 p.2 u v = 1).card

lemma pairC_comm {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) : pairC A B u v = pairC A B v u := by
  unfold pairC
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1.symm, (X_symm A B hp.1).trans hp.2⟩
  · intro p1 _ p2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hq.1.symm, (X_symm A B hq.1).trans hq.2⟩

lemma two_mul_wt_eq_sum_pairC {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2) :
    2 * wt A B = ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v := by
  have hL : 2 * wt A B =
      ((Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))).filter fun q =>
        q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1).card := by
    let S_lt := (Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))).filter fun q =>
      q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1
    let S_gt := (Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))).filter fun q =>
      q.1.2 < q.1.1 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1
    have hunion : S_lt ∪ S_gt =
        (Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))).filter fun q =>
          q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1 := by
      ext q
      simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1.ne, h2, h3⟩
        · exact ⟨h1.ne.symm, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · left; exact ⟨hlt, h2, h3⟩
        · right; exact ⟨hgt, h2, h3⟩
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
      omega
    have hgt_eq : S_gt.card = S_lt.card := by
      refine Finset.card_bij (fun q _ => ((q.1.2, q.1.1), (q.2.2, q.2.1))) ?_ ?_ ?_
      · intro q hq
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq.1, hq.2.1.symm, (X_symm A B hq.1.ne.symm).trans hq.2.2⟩
      · intro q1 _ q2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.2 h.1.1) (Prod.ext h.2.2 h.2.1)
      · intro q hq
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨((q.1.2, q.1.1), (q.2.2, q.2.1)), ?_, rfl⟩
        simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq.1, hq.2.1.symm, (X_symm A B hq.1.ne).trans hq.2.2⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hgt_eq]
    change 2 * S_lt.card = S_lt.card + S_lt.card
    omega
  rw [hL]
  have hR : (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v) =
      ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then pairC A B u v else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : u = v <;> simp [h, ne_comm]
  rw [hR]
  simp only [pairC, Finset.card_filter]
  rw [show (Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))) =
      (Finset.univ : Finset (Fin 5 × Fin 5)) ×ˢ (Finset.univ : Finset (Fin n × Fin n)) from rfl]
  rw [Finset.sum_product_right]
  rw [show (Finset.univ : Finset (Fin n × Fin n)) =
      (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) from rfl]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u ≠ v
  · rw [if_pos huv]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [huv]
  · rw [if_neg huv]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [huv]

/-- Kleitman's parity theorem for `K_{5, n}`: `(pairC u v : ZMod 2) = f u + f v`. -/
lemma K5_pairC_parity {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2) :
    ∃ f : Fin n → ZMod 2, ∀ u v : Fin n, u ≠ v → (pairC A B u v : ZMod 2) = f u + f v := by
  let f : Fin n → ZMod 2 := fun u =>
    ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2), A p.1 u p.2
  refine ⟨f, fun u v _ => ?_⟩
  have hcast : (pairC A B u v : ZMod 2) =
      ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2),
        X A B p.1 p.2 u v := by
    unfold pairC
    rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hne : p.1 ≠ p.2
    · rw [if_pos hne]
      rcases zmod2_eq_zero_or_one (X A B p.1 p.2 u v) with h0 | h1
      · simp [hne, h0]
      · simp [hne, h1]
    · simp [hne]
  rw [hcast]
  let P5 := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2)
  have hsplit : ∑ p ∈ P5, X A B p.1 p.2 u v =
      (∑ p ∈ P5, baseX p.1 p.2 u v) +
      (∑ p ∈ P5, A p.1 u p.2) +
      (∑ p ∈ P5, A p.2 v p.1) +
      (∑ p ∈ P5, B p.1 u v) +
      (∑ p ∈ P5, B p.2 v u) := by
    simp only [X, baseX, Finset.sum_add_distrib]
  rw [hsplit]
  have hbase : ∑ p ∈ P5, baseX p.1 p.2 u v = 0 := by
    have hlt_gt : P5 = (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.2 < p.1) := by
      ext p; simp only [P5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2)
        (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.2 < p.1) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
    rw [hlt_gt, Finset.sum_union hdisj]
    have hc1 : (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2).card = 10 := by
      have h := OMA.R_wp_turan_s_brick_factory_problem_R1.card_lt_pairs 0 5
      have heq : (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2).card =
          ((Finset.Ico 0 5 ×ˢ Finset.Ico 0 5).filter fun p => p.1 < p.2).card := by
        refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp]
        · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hq
          refine ⟨(⟨q.1, hq.1.1.2⟩, ⟨q.2, hq.1.2.2⟩), ?_, rfl⟩
          simp [hq.2]
      rw [heq, h]; rfl
    have hc2 : (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.2 < p.1).card = 10 := by
      rw [← hc1]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp at hp ⊢; exact hp
      · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro q hq; simp at hq; exact ⟨(q.2, q.1), by simp [hq], rfl⟩
    have hs1 : ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), baseX p.1 p.2 u v =
        (10 : ZMod 2) * (if u < v then 1 else 0) := by
      have : ∀ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2),
          baseX p.1 p.2 u v = if u < v then 1 else 0 := by
        intro p hp; simp only [Finset.mem_filter] at hp; simp [baseX, hp.2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul]; rfl
    have hs2 : ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.2 < p.1), baseX p.1 p.2 u v =
        (10 : ZMod 2) * (if v < u then 1 else 0) := by
      have : ∀ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.2 < p.1),
          baseX p.1 p.2 u v = if v < u then 1 else 0 := by
        intro p hp; simp only [Finset.mem_filter] at hp
        simp [baseX, not_lt.mpr hp.2.le]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc2, nsmul_eq_mul]; rfl
    rw [hs1, hs2, zmod2_ten, zero_mul, zero_mul, add_zero]
  have hA2 : ∑ p ∈ P5, A p.2 v p.1 = f v := by
    dsimp only [f]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [P5, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm
    · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [P5, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm
    · intro _ _; rfl
  have hB1 : ∑ p ∈ P5, B p.1 u v = 0 := by
    have : ∑ p ∈ P5, B p.1 u v = ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i ≠ j), B i u v := by
      rw [Finset.sum_filter]
      rw [show (Finset.univ : Finset (Fin 5 × Fin 5)) = Finset.univ ×ˢ Finset.univ from rfl,
          Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    rw [this]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hc : (Finset.univ.filter (fun j : Fin 5 => i ≠ j)).card = 4 := by
      have hcomp : Finset.univ.filter (fun j : Fin 5 => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hc, nsmul_eq_mul]
    rw [show (4 : ℕ) = (4 : ZMod 2) from rfl, zmod2_four, zero_mul]
  have hB2 : ∑ p ∈ P5, B p.2 v u = 0 := by
    have : ∑ p ∈ P5, B p.2 v u = ∑ j : Fin 5, ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i ≠ j), B j v u := by
      rw [Finset.sum_filter]
      rw [show (Finset.univ : Finset (Fin 5 × Fin 5)) = Finset.univ ×ˢ Finset.univ from rfl,
          Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
    rw [this]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hc : (Finset.univ.filter (fun i : Fin 5 => i ≠ j)).card = 4 := by
      have hcomp : Finset.univ.filter (fun i : Fin 5 => i ≠ j) = Finset.univ.erase j := by
        ext i; simp
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hc, nsmul_eq_mul]
    rw [show (4 : ℕ) = (4 : ZMod 2) from rfl, zmod2_four, zero_mul]
  rw [hbase, hA2, hB1, hB2]
  change 0 + f u + f v + 0 + 0 = f u + f v
  ring

/-- Restriction of `(A, B)` by deleting one vertex on the right (`Fin (n+1) → Fin n`). -/
def dropRightA {m n : ℕ} (k : Fin (n + 1)) (A : Fin m → Fin (n + 1) → Fin m → ZMod 2) :
    Fin m → Fin n → Fin m → ZMod 2 :=
  fun i j i' => A i (k.succAbove j) i'

def dropRightB {m n : ℕ} (k : Fin (n + 1)) (B : Fin m → Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    Fin m → Fin n → Fin n → ZMod 2 :=
  fun i j j' => B i (k.succAbove j) (k.succAbove j')

lemma X_dropRight {m n : ℕ} (k : Fin (n + 1))
    (A : Fin m → Fin (n + 1) → Fin m → ZMod 2) (B : Fin m → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (i i' : Fin m) (j j' : Fin n) :
    X (dropRightA k A) (dropRightB k B) i i' j j' = X A B i i' (k.succAbove j) (k.succAbove j') := by
  unfold X dropRightA dropRightB
  have hlt1 : (j < j') ↔ (k.succAbove j < k.succAbove j') := Fin.succAbove_lt_succAbove_iff.symm
  have hlt2 : (j' < j) ↔ (k.succAbove j' < k.succAbove j) := Fin.succAbove_lt_succAbove_iff.symm
  simp only [hlt1, hlt2]

lemma sum_wt_dropRight {m n : ℕ} (hn : 2 ≤ n)
    (A : Fin m → Fin (n + 1) → Fin m → ZMod 2) (B : Fin m → Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    ∑ k : Fin (n + 1), wt (dropRightA k A) (dropRightB k B) = (n - 1) * wt A B := by
  have hterm : ∀ k : Fin (n + 1),
      wt (dropRightA k A) (dropRightB k B) =
      ((Finset.univ : Finset ((Fin m × Fin m) × (Fin (n + 1) × Fin (n + 1)))).filter fun q =>
        q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1 ∧
        q.2.1 ≠ k ∧ q.2.2 ≠ k).card := by
    intro k
    unfold wt
    refine Finset.card_bij (fun q _ => (q.1, (k.succAbove q.2.1, k.succAbove q.2.2))) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨hq.1, (Fin.succAbove_right_injective).ne hq.2.1, ?_,
        Fin.succAbove_ne k q.2.1, Fin.succAbove_ne k q.2.2⟩
      rw [← X_dropRight]; exact hq.2.2
    · intro q1 _ q2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (Fin.succAbove_right_injective h.2.1) (Fin.succAbove_right_injective h.2.2))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨j1, hj1⟩ := Fin.exists_succAbove_eq hq.2.2.2.1
      obtain ⟨j2, hj2⟩ := Fin.exists_succAbove_eq hq.2.2.2.2
      refine ⟨(q.1, (j1, j2)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hq.1, fun h => hq.2.1 (by rw [← hj1, ← hj2, h]), ?_⟩
        rw [X_dropRight, hj1, hj2]; exact hq.2.2.1
      · exact Prod.ext rfl (Prod.ext hj1 hj2)
  simp_rw [hterm, Finset.card_filter]
  rw [Finset.sum_comm]
  unfold wt
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1
  · rw [if_pos hq, mul_one]
    have : (∑ k : Fin (n + 1), if q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
        X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1 ∧ q.2.1 ≠ k ∧ q.2.2 ≠ k then 1 else 0) =
        (Finset.univ.filter fun k : Fin (n + 1) => k ≠ q.2.1 ∧ k ≠ q.2.2).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : k ≠ q.2.1 <;> by_cases h2 : k ≠ q.2.2 <;> simp [hq, h1, h2, ne_comm]
    rw [this]
    have hcomp : Finset.univ.filter (fun k : Fin (n + 1) => k ≠ q.2.1 ∧ k ≠ q.2.2) =
        (Finset.univ : Finset (Fin (n + 1))) \ {q.2.1, q.2.2} := by
      ext k; simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hq.2.1]
    omega
  · rw [if_neg hq, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ¬ (q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1 ∧
        q.2.1 ≠ k ∧ q.2.2 ≠ k) := fun h => hq ⟨h.1, h.2.1, h.2.2.1⟩
    rw [if_neg this]

lemma wt_double_count_right {m n L : ℕ} (hn : 2 ≤ n)
    (hL : ∀ (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2), L ≤ wt A B)
    (A : Fin m → Fin (n + 1) → Fin m → ZMod 2) (B : Fin m → Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    (n + 1) * L ≤ (n - 1) * wt A B := by
  calc (n + 1) * L = ∑ _k : Fin (n + 1), L := by simp
    _ ≤ ∑ k : Fin (n + 1), wt (dropRightA k A) (dropRightB k B) :=
        Finset.sum_le_sum fun k _ => hL _ _
    _ = (n - 1) * wt A B := sum_wt_dropRight hn A B

lemma wt_comm {m n : ℕ}
    (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2) :
    wt A B = wt (fun j i j' => B i j j') (fun j i i' => A i j i') := by
  let A' : Fin n → Fin m → Fin n → ZMod 2 := fun j i j' => B i j j'
  let B' : Fin n → Fin m → Fin m → ZMod 2 := fun j i i' => A i j i'
  have hX : ∀ (i i' : Fin m) (j j' : Fin n), i ≠ i' → j ≠ j' →
      X A B i i' j j' = X A' B' j j' i i' := by
    intro i i' j j' hi hj
    unfold X A' B'
    rcases lt_or_gt_of_ne hi with hi1 | hi2 <;> rcases lt_or_gt_of_ne hj with hj1 | hj2
    · rw [if_pos hi1, if_pos hj1, if_pos hj1, if_pos hi1]; ring
    · rw [if_pos hi1, if_neg (not_lt.mpr hj2.le), if_neg (not_lt.mpr hj2.le), if_neg (not_lt.mpr hi1.le)]; ring
    · rw [if_neg (not_lt.mpr hi2.le), if_neg (not_lt.mpr hj1.le), if_pos hj1, if_neg (not_lt.mpr hi2.le)]; ring
    · rw [if_neg (not_lt.mpr hi2.le), if_pos hj2, if_neg (not_lt.mpr hj2.le), if_pos hi2]; ring
  change wt A B = wt A' B'
  unfold wt
  refine Finset.card_bij
    (fun q _ => if q.2.1 < q.2.2 then ((q.2.1, q.2.2), (q.1.1, q.1.2))
                else ((q.2.2, q.2.1), (q.1.2, q.1.1))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases lt_or_gt_of_ne hq.2.1 with hlt | hgt
    · simp only [if_pos hlt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, hq.1.ne, (hX _ _ _ _ hq.1.ne hlt.ne).symm.trans hq.2.2⟩
    · simp only [if_neg (not_lt.mpr hgt.le), Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hgt, hq.1.ne.symm, ?_⟩
      exact (X_symm A' B' hgt.ne.symm).trans ((hX _ _ _ _ hq.1.ne hgt.ne.symm).symm.trans hq.2.2)
  · intro q1 h1 q2 h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    split_ifs at heq with c1 c2 c2
    · simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Prod.ext heq.2.1 heq.2.2) (Prod.ext heq.1.1 heq.1.2)
    · simp only [Prod.mk.injEq] at heq
      exfalso; have := h1.1; have := h2.1; omega
    · simp only [Prod.mk.injEq] at heq
      exfalso; have := h1.1; have := h2.1; omega
    · simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Prod.ext heq.2.2 heq.2.1) (Prod.ext heq.1.2 heq.1.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases lt_or_gt_of_ne hq.2.1 with hlt | hgt
    · refine ⟨((q.2.1, q.2.2), (q.1.1, q.1.2)), ?_, by simp [hq.1]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, hq.1.ne, (hX _ _ _ _ hlt.ne hq.1.ne).trans hq.2.2⟩
    · refine ⟨((q.2.2, q.2.1), (q.1.2, q.1.1)), ?_, by simp [not_lt.mpr hq.1.le]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hgt, hq.1.ne.symm, ?_⟩
      exact (hX _ _ _ _ hgt.ne hq.1.ne.symm).trans ((X_symm A' B' hq.1.ne).trans hq.2.2)

lemma wt_K33_ge_one
    (A : Fin 3 → Fin 3 → Fin 3 → ZMod 2) (B : Fin 3 → Fin 3 → Fin 3 → ZMod 2) :
    1 ≤ wt A B := by
  by_contra hlt
  have h0 : wt A B = 0 := by omega
  unfold wt at h0
  rw [Finset.card_eq_zero] at h0
  have hall : ∀ (i i' : Fin 3) (j j' : Fin 3), i < i' → j ≠ j' → X A B i i' j j' = 0 := by
    intro i i' j j' hi hj
    rcases zmod2_eq_zero_or_one (X A B i i' j j') with hz | h1
    · exact hz
    · exfalso
      have hmem : ((i, i'), (j, j')) ∈ (Finset.univ.filter fun q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
          q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1) := by
        simp [hi, hj, h1]
      rw [h0] at hmem; exact Finset.notMem_empty _ hmem
  have h01 : (0 : Fin 3) < 1 := by omega
  have h02 : (0 : Fin 3) < 2 := by omega
  have h12 : (1 : Fin 3) < 2 := by omega
  have hk := K33_odd A B (a0 := (0 : Fin 3)) (a1 := 1) (a2 := 2)
    (b0 := (0 : Fin 3)) (b1 := 1) (b2 := 2) h01.ne h02.ne h12.ne
  rw [hall 0 1 0 1 h01 h01.ne, hall 0 1 1 0 h01 h01.ne.symm,
      hall 0 1 0 2 h01 h02.ne, hall 0 1 2 0 h01 h02.ne.symm,
      hall 0 1 1 2 h01 h12.ne, hall 0 1 2 1 h01 h12.ne.symm,
      hall 0 2 0 1 h02 h01.ne, hall 0 2 1 0 h02 h01.ne.symm,
      hall 0 2 0 2 h02 h02.ne, hall 0 2 2 0 h02 h02.ne.symm,
      hall 0 2 1 2 h02 h12.ne, hall 0 2 2 1 h02 h12.ne.symm,
      hall 1 2 0 1 h12 h01.ne, hall 1 2 1 0 h12 h01.ne.symm,
      hall 1 2 0 2 h12 h02.ne, hall 1 2 2 0 h12 h02.ne.symm,
      hall 1 2 1 2 h12 h12.ne, hall 1 2 2 1 h12 h12.ne.symm] at hk
  norm_num at hk

lemma wt_K34_ge_two
    (A : Fin 3 → Fin 4 → Fin 3 → ZMod 2) (B : Fin 3 → Fin 4 → Fin 4 → ZMod 2) :
    2 ≤ wt A B := by
  have h := wt_double_count_right (m := 3) (n := 3) (L := 1) (by omega) wt_K33_ge_one A B
  omega

lemma wt_K35_ge_four
    (A : Fin 3 → Fin 5 → Fin 3 → ZMod 2) (B : Fin 3 → Fin 5 → Fin 5 → ZMod 2) :
    4 ≤ wt A B := by
  have h := wt_double_count_right (m := 3) (n := 4) (L := 2) (by omega) wt_K34_ge_two A B
  omega

lemma wt_K53_ge_four
    (A : Fin 5 → Fin 3 → Fin 5 → ZMod 2) (B : Fin 5 → Fin 3 → Fin 3 → ZMod 2) :
    4 ≤ wt A B := by
  rw [wt_comm]
  exact wt_K35_ge_four _ _


/-- The 10 edges of `K_5` as non-diagonal elements of `Sym2 (Fin 5)`. -/
def E5 : Finset (Sym2 (Fin 5)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag

lemma card_E5 : E5.card = 10 := by
  have hbij : E5.card = ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2).card := by
    symm
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [E5, Sym2.mk_isDiag_iff, hp.ne]
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; omega
    · intro e he
      simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff] at he
        rcases lt_or_gt_of_ne he with hlt | hgt
        · exact ⟨(a, b), by simp [hlt], rfl⟩
        · exact ⟨(b, a), by simp [hgt], Sym2.eq_swap⟩
  rw [hbij]
  have h := OMA.R_wp_turan_s_brick_factory_problem_R1.card_lt_pairs 0 5
  have heq : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2).card =
      ((Finset.Ico 0 5 ×ˢ Finset.Ico 0 5).filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hq
      refine ⟨(⟨q.1, hq.1.1.2⟩, ⟨q.2, hq.1.2.2⟩), ?_, rfl⟩
      simp [hq.2]
  rw [heq, h]; rfl

lemma mem_E5_pair {a b : Fin 5} (hab : a ≠ b) : s(a, b) ∈ E5 := by
  simp [E5, Sym2.mk_isDiag_iff, hab]

def supp5 (h : Sym2 (Fin 5) → ZMod 2) : Finset (Sym2 (Fin 5)) :=
  E5.filter fun e => h e = 1

lemma even_triSum_is_cut (h : Sym2 (Fin 5) → ZMod 2)
    (htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → h s(a, b) + h s(b, c) + h s(a, c) = 0) :
    ∃ c : Fin 5 → ZMod 2, ∀ a b : Fin 5, a ≠ b → h s(a, b) = c a + c b := by
  let c : Fin 5 → ZMod 2 := fun x => if x = 0 then 0 else h s(0, x)
  refine ⟨c, fun a b hab => ?_⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.symm
    simp [c, hb]
  · by_cases hb : b = 0
    · subst hb
      simp [c, ha, Sym2.eq_swap]
    · have ht := htri 0 a b (Ne.symm ha) (Ne.symm hb) hab
      simp only [c, if_neg ha, if_neg hb]
      linear_combination ht - zmod2_two * (h s(0, a) + h s(0, b))

lemma card_cut_E5 (c : Fin 5 → ZMod 2) :
    (E5.filter fun e => e.lift ⟨fun a b => c a + c b, fun a b => add_comm _ _⟩ = 1).card =
      (Finset.univ.filter fun x : Fin 5 => c x = 0).card *
      (Finset.univ.filter fun x : Fin 5 => c x = 1).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := by intro h; rw [h, hp.2] at hp; exact one_ne_zero hp.1
    simp only [Finset.mem_filter, mem_E5_pair hne, true_and, Sym2.lift_mk]
    rw [hp.1, hp.2, zero_add]
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, hp2.2] at hp1; exact one_ne_zero hp1.1
  · intro e he
    simp only [Finset.mem_filter, E5] at he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk] at he
      rcases zmod2_eq_zero_or_one (c a) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (c b) with hb | hb
      · rw [ha, hb, zero_add] at he; exact absurd he.2 zero_ne_one
      · exact ⟨(a, b), by simp [ha, hb], rfl⟩
      · exact ⟨(b, a), by simp [ha, hb], Sym2.eq_swap⟩
      · rw [ha, hb] at he
        have : (1 : ZMod 2) + 1 = 0 := rfl
        rw [this] at he; exact absurd he.2 zero_ne_one

lemma cut_card_cases (c : Fin 5 → ZMod 2) :
    let S := E5.filter fun e => e.lift ⟨fun a b => c a + c b, fun a b => add_comm _ _⟩ = 1
    S.card = 0 ∨ (S.card = 4 ∧ ∃ v : Fin 5, ∀ a b : Fin 5, a ≠ b →
        (s(a, b) ∈ S ↔ a = v ∨ b = v)) ∨ S.card = 6 := by
  intro S
  have hcard := card_cut_E5 c
  let S0 := Finset.univ.filter fun x : Fin 5 => c x = 0
  let S1 := Finset.univ.filter fun x : Fin 5 => c x = 1
  have hsum : S0.card + S1.card = 5 := by
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod2_eq_zero_or_one (c x)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro x h0 h1
      simp only [S0, S1, Finset.mem_filter] at h0 h1
      rw [h0.2] at h1; exact zero_ne_one h1.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hS : S.card = S0.card * S1.card := hcard
  have hcases : (S0.card = 0 ∨ S0.card = 5) ∨ S0.card = 1 ∨ S1.card = 1 ∨
      (S0.card = 2 ∨ S0.card = 3) := by omega
  rcases hcases with (h0 | h5) | h1 | h1' | (h2 | h3)
  · left; rw [hS, h0, zero_mul]
  · left; rw [hS]; have h1z : S1.card = 0 := by omega
    rw [h1z, mul_zero]
  · right; left
    refine ⟨by rw [hS, h1]; omega, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
    refine ⟨v, fun a b hab => ?_⟩
    have hv0 : c v = 0 := by
      have : v ∈ S0 := by rw [hv]; exact Finset.mem_singleton_self v
      exact (Finset.mem_filter.mp this).2
    have hother : ∀ x : Fin 5, x ≠ v → c x = 1 := by
      intro x hxv
      rcases zmod2_eq_zero_or_one (c x) with hx0 | hx1
      · exfalso
        have : x ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩
        rw [hv, Finset.mem_singleton] at this
        exact hxv this
      · exact hx1
    simp only [S, Finset.mem_filter, mem_E5_pair hab, true_and, Sym2.lift_mk]
    constructor
    · intro hsum1
      by_contra hnor
      push_neg at hnor
      rw [hother a hnor.1, hother b hnor.2] at hsum1
      exact zero_ne_one hsum1
    · rintro (rfl | rfl)
      · rw [hv0, hother b hab.symm, zero_add]
      · rw [hother a hab, hv0, add_zero]
  · right; left
    refine ⟨by rw [hS, h1']; omega, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1'
    refine ⟨v, fun a b hab => ?_⟩
    have hv1 : c v = 1 := by
      have : v ∈ S1 := by rw [hv]; exact Finset.mem_singleton_self v
      exact (Finset.mem_filter.mp this).2
    have hother : ∀ x : Fin 5, x ≠ v → c x = 0 := by
      intro x hxv
      rcases zmod2_eq_zero_or_one (c x) with hx0 | hx1
      · exact hx0
      · exfalso
        have : x ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩
        rw [hv, Finset.mem_singleton] at this
        exact hxv this
    simp only [S, Finset.mem_filter, mem_E5_pair hab, true_and, Sym2.lift_mk]
    constructor
    · intro hsum1
      by_contra hnor
      push_neg at hnor
      rw [hother a hnor.1, hother b hnor.2, zero_add] at hsum1
      exact zero_ne_one hsum1
    · rintro (rfl | rfl)
      · rw [hv1, hother b hab.symm, add_zero]
      · rw [hother a hab, hv1, zero_add]
  · right; right; rw [hS, h2]; omega
  · right; right; rw [hS, h3]; omega

lemma even_triSum_supp_cases (h : Sym2 (Fin 5) → ZMod 2)
    (htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → h s(a, b) + h s(b, c) + h s(a, c) = 0) :
    (supp5 h).card = 0 ∨
    ((supp5 h).card = 4 ∧ ∃ v : Fin 5, ∀ a b : Fin 5, a ≠ b →
      (h s(a, b) = 1 ↔ a = v ∨ b = v)) ∨
    (supp5 h).card = 6 := by
  obtain ⟨c, hc⟩ := even_triSum_is_cut h htri
  have hEq : supp5 h = E5.filter fun e => e.lift ⟨fun a b => c a + c b, fun a b => add_comm _ _⟩ = 1 := by
    ext e
    simp only [supp5, Finset.mem_filter]
    constructor
    · rintro ⟨he, hh⟩
      refine ⟨he, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        simpa [Sym2.lift_mk, hc a b he] using hh
    · rintro ⟨he, hh⟩
      refine ⟨he, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        simpa [Sym2.lift_mk, hc a b he] using hh
  rw [hEq]
  have hcas := cut_card_cases c
  rcases hcas with h0 | ⟨h4, v, hv⟩ | h6
  · left; exact h0
  · right; left
    refine ⟨h4, v, fun a b hab => ?_⟩
    have := hv a b hab
    rw [← hEq] at this
    simpa [supp5, mem_E5_pair hab] using this
  · right; right; exact h6

lemma odd_triSum_card_ge_four (h : Sym2 (Fin 5) → ZMod 2)
    (htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → h s(a, b) + h s(b, c) + h s(a, c) = 1) :
    4 ≤ (supp5 h).card ∧
    ((supp5 h).card = 4 → ∃ c : Fin 5 → ZMod 2, ∀ a b : Fin 5, a ≠ b →
      (h s(a, b) = 1 ↔ c a = c b)) := by
  let h' : Sym2 (Fin 5) → ZMod 2 := fun e => 1 + h e
  have htri' : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      h' s(a, b) + h' s(b, c) + h' s(a, c) = 0 := by
    intro a b c hab hac hbc
    dsimp only [h']
    have ht := htri a b c hab hac hbc
    linear_combination ht + zmod2_four
  have hcomp : (supp5 h).card + (supp5 h').card = 10 := by
    have hunion : supp5 h ∪ supp5 h' = E5 := by
      ext e
      simp only [supp5, h', Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        rcases zmod2_eq_zero_or_one (h e) with h0 | h1
        · right; exact ⟨he, by rw [h0, add_zero]⟩
        · left; exact ⟨he, h1⟩
    have hdisj : Disjoint (supp5 h) (supp5 h') := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [supp5, h', Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      have : (1 : ZMod 2) + 1 = 0 := rfl
      rw [this] at h2; exact zero_ne_one h2.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_E5]
  have hcas := even_triSum_supp_cases h' htri'
  constructor
  · rcases hcas with h0 | ⟨h4, _⟩ | h6 <;> omega
  · intro h4
    obtain ⟨c, hc⟩ := even_triSum_is_cut h' htri'
    refine ⟨c, fun a b hab => ?_⟩
    have h1 := hc a b hab
    dsimp only [h'] at h1
    rcases zmod2_eq_zero_or_one (c a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (c b) with hb | hb <;>
      rcases zmod2_eq_zero_or_one (h s(a, b)) with hh | hh <;>
      simp_all

lemma fin5_exhaust {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4) (x : Fin 5) :
    x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 := by
  have huniv : ({a0, a1, a2, a3, a4} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  have hx : x ∈ ({a0, a1, a2, a3, a4} : Finset (Fin 5)) := by rw [huniv]; exact Finset.mem_univ x
  simpa using hx

lemma card_four_color_split {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    {h : Sym2 (Fin 5) → ZMod 2} {c : Fin 5 → ZMod 2}
    (hc : ∀ x y : Fin 5, x ≠ y → (h s(x, y) = 1 ↔ c x = c y))
    (hcard4 : (supp5 h).card = 4)
    (hc01 : c a0 = c a1) (hc02 : c a0 = c a2) :
    c a3 ≠ c a0 ∧ c a4 ≠ c a0 ∧ c a3 = c a4 := by
  have hno4 : ∀ z : Fin 5, z ≠ a0 → z ≠ a1 → z ≠ a2 → c z ≠ c a0 := by
    intro z hz0 hz1 hz2 hcz
    have h6 : ({s(a0, a1), s(a0, a2), s(a0, z), s(a1, a2), s(a1, z), s(a2, z)} : Finset (Sym2 (Fin 5))) ⊆
        supp5 h := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [supp5, Finset.mem_filter]
      · exact ⟨mem_E5_pair h01, (hc a0 a1 h01).mpr hc01⟩
      · exact ⟨mem_E5_pair h02, (hc a0 a2 h02).mpr hc02⟩
      · exact ⟨mem_E5_pair hz0.symm, (hc a0 z hz0.symm).mpr hcz.symm⟩
      · exact ⟨mem_E5_pair h12, (hc a1 a2 h12).mpr (hc01.symm.trans hc02)⟩
      · exact ⟨mem_E5_pair hz1.symm, (hc a1 z hz1.symm).mpr (hc01.symm.trans hcz.symm)⟩
      · exact ⟨mem_E5_pair hz2.symm, (hc a2 z hz2.symm).mpr (hc02.symm.trans hcz.symm)⟩
    have hc6 : ({s(a0, a1), s(a0, a2), s(a0, z), s(a1, a2), s(a1, z), s(a2, z)} : Finset (Sym2 (Fin 5))).card = 6 := by
      repeat rw [Finset.card_insert_of_notMem]
      · simp
      all_goals simp [Sym2.eq_iff, h01, h02, h12, hz0, hz1, hz2,
        h01.symm, h02.symm, h12.symm, hz0.symm, hz1.symm, hz2.symm]
    have := Finset.card_le_card h6
    omega
  have hc3 : c a3 ≠ c a0 := hno4 a3 h03.symm h13.symm h23.symm
  have hc4 : c a4 ≠ c a0 := hno4 a4 h04.symm h14.symm h24.symm
  have hc34 : c a3 = c a4 := by
    rcases zmod2_eq_zero_or_one (c a0) with h0c | h0c <;>
      rcases zmod2_eq_zero_or_one (c a3) with h3c | h3c <;>
      rcases zmod2_eq_zero_or_one (c a4) with h4c | h4c <;>
      simp_all
  exact ⟨hc3, hc4, hc34⟩

/-- Clean K2+K3 classification: given `c a0 = c a1 = c a2 ≠ c a3 = c a4`, for any `x ≠ y`,
`c x = c y ↔ s(x, y) ∈ {s(a0,a1), s(a0,a2), s(a1,a2), s(a3,a4)}`. -/
lemma color_eq_iff_K2K3 {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    {c : Fin 5 → ZMod 2}
    (hc01 : c a0 = c a1) (hc02 : c a0 = c a2)
    (hc3 : c a3 ≠ c a0) (hc4 : c a4 ≠ c a0) (hc34 : c a3 = c a4)
    {x y : Fin 5} (hxy : x ≠ y) :
    c x = c y ↔ s(x, y) = s(a0, a1) ∨ s(x, y) = s(a0, a2) ∨ s(x, y) = s(a1, a2) ∨ s(x, y) = s(a3, a4) := by
  have hx := fin5_exhaust h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 x
  have hy := fin5_exhaust h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 y
  constructor
  · intro heq
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd heq.symm hc3
    · exact absurd heq.symm hc4
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (heq.symm.trans hc01.symm) hc3
    · exact absurd (heq.symm.trans hc01.symm) hc4
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact absurd rfl hxy
    · exact absurd (heq.symm.trans hc02.symm) hc3
    · exact absurd (heq.symm.trans hc02.symm) hc4
    · exact absurd heq hc3
    · exact absurd (heq.trans hc01.symm) hc3
    · exact absurd (heq.trans hc02.symm) hc3
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd heq hc4
    · exact absurd (heq.trans hc01.symm) hc4
    · exact absurd (heq.trans hc02.symm) hc4
    · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    · exact absurd rfl hxy
  · intro hor
    rcases hor with heq | heq | heq | heq <;> rw [Sym2.eq_iff] at heq <;>
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc01
    · exact hc01.symm
    · exact hc02
    · exact hc02.symm
    · exact hc01.symm.trans hc02
    · exact hc02.symm.trans hc01
    · exact hc34
    · exact hc34.symm

lemma K2K3_step_setup {e1 e2 : Sym2 (Fin 5)} (hne12 : e1 ≠ e2) (h0 : Sym2 (Fin 5) → ZMod 2)
    (hcard : (supp5 h0).card ≤ 2)
    (htri : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      (h0 s(x, y) + (if s(x, y) = e1 then 1 else 0) + (if s(x, y) = e2 then 1 else 0)) +
      (h0 s(y, z) + (if s(y, z) = e1 then 1 else 0) + (if s(y, z) = e2 then 1 else 0)) +
      (h0 s(x, z) + (if s(x, z) = e1 then 1 else 0) + (if s(x, z) = e2 then 1 else 0)) = 1) :
    let h : Sym2 (Fin 5) → ZMod 2 := fun e =>
      h0 e + (if e = e1 then 1 else 0) + (if e = e2 then 1 else 0)
    (supp5 h).card = 4 ∧ h0 e1 = 0 ∧ h0 e2 = 0 ∧
    ∃ c : Fin 5 → ZMod 2, ∀ x y : Fin 5, x ≠ y → (h s(x, y) = 1 ↔ c x = c y) := by
  intro h
  have hsub : supp5 h ⊆ supp5 h0 ∪ {e1, e2} := by
    intro e he
    simp only [supp5, h, Finset.mem_filter] at he
    simp only [Finset.mem_union, supp5, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : e = e1
    · right; left; exact h1
    · by_cases h2 : e = e2
      · right; right; exact h2
      · left; exact ⟨he.1, by simpa [h1, h2] using he.2⟩
  obtain ⟨hge4, h4imp⟩ := odd_triSum_card_ge_four h htri
  have hle4 : (supp5 h).card ≤ 4 := by
    calc (supp5 h).card ≤ (supp5 h0 ∪ {e1, e2}).card := Finset.card_le_card hsub
      _ ≤ (supp5 h0).card + ({e1, e2} : Finset _).card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add hcard Finset.card_le_two
      _ = 4 := rfl
  have heq4 : (supp5 h).card = 4 := by omega
  have hdisj1 : h0 e1 = 0 := by
    rcases zmod2_eq_zero_or_one (h0 e1) with hz | h1
    · exact hz
    · exfalso
      have hnot : e1 ∉ supp5 h := by
        simp only [supp5, h, Finset.mem_filter, if_neg hne12, h1, ↓reduceIte, add_zero]
        rintro ⟨_, hbad⟩; exact zero_ne_one hbad
      have hsub' : supp5 h ⊆ supp5 h0 ∪ {e2} := by
        intro e he; have hm := hsub he
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with hm0 | rfl | hm2
        · left; exact hm0
        · exact absurd he hnot
        · right; exact hm2
      have : (supp5 h).card ≤ 3 := by
        calc (supp5 h).card ≤ (supp5 h0 ∪ {e2}).card := Finset.card_le_card hsub'
          _ ≤ (supp5 h0).card + 1 := Finset.card_union_le _ _
          _ ≤ 3 := by omega
      omega
  have hdisj2 : h0 e2 = 0 := by
    rcases zmod2_eq_zero_or_one (h0 e2) with hz | h1
    · exact hz
    · exfalso
      have hnot : e2 ∉ supp5 h := by
        simp only [supp5, h, Finset.mem_filter, if_neg hne12.symm, h1, ↓reduceIte, add_zero]
        rintro ⟨_, hbad⟩; exact zero_ne_one hbad
      have hsub' : supp5 h ⊆ supp5 h0 ∪ {e1} := by
        intro e he; have hm := hsub he
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with hm0 | hm1 | rfl
        · left; exact hm0
        · right; exact hm1
        · exact absurd he hnot
      have : (supp5 h).card ≤ 3 := by
        calc (supp5 h).card ≤ (supp5 h0 ∪ {e1}).card := Finset.card_le_card hsub'
          _ ≤ (supp5 h0).card + 1 := Finset.card_union_le _ _
          _ ≤ 3 := by omega
      omega
  exact ⟨heq4, hdisj1, hdisj2, h4imp heq4⟩

lemma K2K3_adjacent {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (h0 : Sym2 (Fin 5) → ZMod 2)
    (hcard : (supp5 h0).card ≤ 2)
    (htri : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      (h0 s(x, y) + (if s(x, y) = s(a0, a1) then 1 else 0) + (if s(x, y) = s(a0, a2) then 1 else 0)) +
      (h0 s(y, z) + (if s(y, z) = s(a0, a1) then 1 else 0) + (if s(y, z) = s(a0, a2) then 1 else 0)) +
      (h0 s(x, z) + (if s(x, z) = s(a0, a1) then 1 else 0) + (if s(x, z) = s(a0, a2) then 1 else 0)) = 1) :
    ∀ x y : Fin 5, x ≠ y →
      (h0 s(x, y) = 1 ↔ s(x, y) = s(a1, a2) ∨ s(x, y) = s(a3, a4)) := by
  have hne12 : s(a0, a1) ≠ s(a0, a2) := by
    intro eq; rw [Sym2.eq_iff] at eq; rcases eq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h12 h
    · exact h02 h
  obtain ⟨heq4, hd1, hd2, c, hc⟩ := K2K3_step_setup hne12 h0 hcard htri
  have hc01 : c a0 = c a1 := (hc a0 a1 h01).mp (by simp [hd1, hne12])
  have hc02 : c a0 = c a2 := (hc a0 a2 h02).mp (by simp [hd2, hne12.symm])
  obtain ⟨hc3, hc4, hc34⟩ := card_four_color_split h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    hc heq4 hc01 hc02
  intro x y hxy
  have hiff := (hc x y hxy).trans (color_eq_iff_K2K3 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    hc01 hc02 hc3 hc4 hc34 hxy)
  by_cases h1 : s(x, y) = s(a0, a1)
  · rw [h1, hd1]
    constructor
    · intro hbad; exact absurd hbad zero_ne_one
    · rintro (heq | heq) <;>
        exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
          h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
  · by_cases h2 : s(x, y) = s(a0, a2)
    · rw [h2, hd2]
      constructor
      · intro hbad; exact absurd hbad zero_ne_one
      · rintro (heq | heq) <;>
          exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
    · simpa [h1, h2] using hiff

lemma K2K3_disjoint {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (h0 : Sym2 (Fin 5) → ZMod 2)
    (hcard : (supp5 h0).card ≤ 2)
    (htri : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      (h0 s(x, y) + (if s(x, y) = s(a1, a2) then 1 else 0) + (if s(x, y) = s(a3, a4) then 1 else 0)) +
      (h0 s(y, z) + (if s(y, z) = s(a1, a2) then 1 else 0) + (if s(y, z) = s(a3, a4) then 1 else 0)) +
      (h0 s(x, z) + (if s(x, z) = s(a1, a2) then 1 else 0) + (if s(x, z) = s(a3, a4) then 1 else 0)) = 1) :
    (∀ x y : Fin 5, x ≠ y → (h0 s(x, y) = 1 ↔ s(x, y) = s(a0, a1) ∨ s(x, y) = s(a0, a2))) ∨
    (∀ x y : Fin 5, x ≠ y → (h0 s(x, y) = 1 ↔ s(x, y) = s(a0, a3) ∨ s(x, y) = s(a0, a4))) := by
  have hne12 : s(a1, a2) ≠ s(a3, a4) := by
    intro eq; rw [Sym2.eq_iff] at eq; rcases eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h13 h1
    · exact h14 h1
  obtain ⟨heq4, hd1, hd2, c, hc⟩ := K2K3_step_setup hne12 h0 hcard htri
  have hc12 : c a1 = c a2 := (hc a1 a2 h12).mp (by simp [hd1, hne12])
  have hc34 : c a3 = c a4 := (hc a3 a4 h34).mp (by simp [hd2, hne12.symm])
  have h0case : c a0 = c a1 ∨ c a0 = c a3 := by
    by_contra hnot
    push Not at hnot
    have h13c : c a1 = c a3 := by
      rcases zmod2_eq_zero_or_one (c a0) with h0c | h0c <;>
        rcases zmod2_eq_zero_or_one (c a1) with h1c | h1c <;>
        rcases zmod2_eq_zero_or_one (c a3) with h3c | h3c <;>
        simp_all
    have h6 : ({s(a1, a2), s(a1, a3), s(a1, a4), s(a2, a3), s(a2, a4), s(a3, a4)} : Finset (Sym2 (Fin 5))) ⊆
        supp5 (fun e => h0 e + (if e = s(a1, a2) then 1 else 0) + (if e = s(a3, a4) then 1 else 0)) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h12, (hc a1 a2 h12).mpr hc12⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h13, (hc a1 a3 h13).mpr h13c⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h14, (hc a1 a4 h14).mpr (h13c.trans hc34)⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h23, (hc a2 a3 h23).mpr (hc12.symm.trans h13c)⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h24, (hc a2 a4 h24).mpr (hc12.symm.trans (h13c.trans hc34))⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h34, (hc a3 a4 h34).mpr hc34⟩
    have hc6 : ({s(a1, a2), s(a1, a3), s(a1, a4), s(a2, a3), s(a2, a4), s(a3, a4)} : Finset (Sym2 (Fin 5))).card = 6 := by
      repeat rw [Finset.card_insert_of_notMem]
      · simp
      all_goals simp [Sym2.eq_iff, h12, h13, h14, h23, h24, h34,
        h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
    have := Finset.card_le_card h6
    omega
  rcases h0case with h01c | h03c
  · left
    obtain ⟨hc3, hc4, _⟩ := card_four_color_split h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      hc heq4 h01c (h01c.trans hc12)
    intro x y hxy
    have hiff := (hc x y hxy).trans (color_eq_iff_K2K3 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      h01c (h01c.trans hc12) hc3 hc4 hc34 hxy)
    by_cases h1 : s(x, y) = s(a1, a2)
    · rw [h1, hd1]
      constructor
      · intro hbad; exact absurd hbad zero_ne_one
      · rintro (heq | heq) <;>
          exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
    · by_cases h2 : s(x, y) = s(a3, a4)
      · rw [h2, hd2]
        constructor
        · intro hbad; exact absurd hbad zero_ne_one
        · rintro (heq | heq) <;>
            exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
              h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
      · simpa [h1, h2] using hiff
  · right
    obtain ⟨hc1, hc2, _⟩ := card_four_color_split h03 h04 h01 h02 h34 h13.symm h23.symm h14.symm h24.symm h12
      hc heq4 h03c (h03c.trans hc34)
    intro x y hxy
    have hiff := (hc x y hxy).trans (color_eq_iff_K2K3 h03 h04 h01 h02 h34 h13.symm h23.symm h14.symm h24.symm h12
      h03c (h03c.trans hc34) hc1 hc2 hc12 hxy)
    by_cases h1 : s(x, y) = s(a1, a2)
    · rw [h1, hd1]
      constructor
      · intro hbad; exact absurd hbad zero_ne_one
      · rintro (heq | heq) <;>
          exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
    · by_cases h2 : s(x, y) = s(a3, a4)
      · rw [h2, hd2]
        constructor
        · intro hbad; exact absurd hbad zero_ne_one
        · rintro (heq | heq) <;>
            exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
              h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
      · simpa [h1, h2] using hiff


lemma fin5_distinct_five (a0 a1 a2 : Fin 5) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∃ a3 a4 : Fin 5,
      a0 ≠ a3 ∧ a0 ≠ a4 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 := by
  let R : Finset (Fin 5) := Finset.univ \ {a0, a1, a2}
  have hRcard : R.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h3 : ({a0, a1, a2} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    rw [h3]
  obtain ⟨a3, a4, h34, hReq⟩ := Finset.card_eq_two.mp hRcard
  have ha3 : a3 ∈ R := by rw [hReq]; simp
  have ha4 : a4 ∈ R := by rw [hReq]; simp
  simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at ha3 ha4
  exact ⟨a3, a4, Ne.symm ha3.1, Ne.symm ha4.1, Ne.symm ha3.2.1, Ne.symm ha4.2.1,
    Ne.symm ha3.2.2, Ne.symm ha4.2.2, h34⟩

lemma fin5_distinct_four (a0 a1 a2 a3 : Fin 5)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    ∃ a4 : Fin 5, a0 ≠ a4 ∧ a1 ≠ a4 ∧ a2 ≠ a4 ∧ a3 ≠ a4 := by
  let R : Finset (Fin 5) := Finset.univ \ {a0, a1, a2, a3}
  have hRcard : R.card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h4 : ({a0, a1, a2, a3} : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair h23]
    rw [h4]
  obtain ⟨a4, hReq⟩ := Finset.card_eq_one.mp hRcard
  have ha4 : a4 ∈ R := by rw [hReq]; simp
  simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at ha4
  exact ⟨a4, Ne.symm ha4.1, Ne.symm ha4.2.1, Ne.symm ha4.2.2.1, Ne.symm ha4.2.2.2⟩

/-- Every subgraph `S ⊆ E5` of `K_5` with at least 5 edges contains either a 3-star (claw)
or a `P_3` plus a disjoint edge. -/
lemma graph5_has_claw_or_P3_edge (S : Finset (Sym2 (Fin 5))) (hS : S ⊆ E5) (hcard : 5 ≤ S.card) :
    (∃ a0 a1 a2 a3 a4 : Fin 5,
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 ∧
      s(a0, a1) ∈ S ∧ s(a0, a2) ∈ S ∧ s(a0, a3) ∈ S) ∨
    (∃ a0 a1 a2 a3 a4 : Fin 5,
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 ∧
      s(a0, a1) ∈ S ∧ s(a1, a2) ∈ S ∧ s(a3, a4) ∈ S) := by
  let nbr : Fin 5 → Finset (Fin 5) := fun v => Finset.univ.filter fun w => w ≠ v ∧ s(v, w) ∈ S
  have hdeg_sum : ∑ v : Fin 5, (nbr v).card = 2 * S.card := by
    have hL : ∑ v : Fin 5, (nbr v).card =
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ S).card := by
      simp only [nbr, Finset.card_filter]
      rw [show (Finset.univ : Finset (Fin 5 × Fin 5)) = Finset.univ ×ˢ Finset.univ from rfl,
          Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h : v = w <;> simp [h, ne_comm]
    rw [hL]
    have hlt : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2 ∧ s(p.1, p.2) ∈ S).card =
        S.card := by
      refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; omega
      · intro e he
        have heE5 := hS he
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and] at heE5
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mk_isDiag_iff] at heE5
          rcases lt_or_gt_of_ne heE5 with h1 | h2
          · exact ⟨(a, b), by simp [h1, he], rfl⟩
          · exact ⟨(b, a), by simp [h2, Sym2.eq_swap, he], Sym2.eq_swap⟩
    have hgt : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.2 < p.1 ∧ s(p.1, p.2) ∈ S).card =
        S.card := by
      rw [← hlt]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, by rw [Sym2.eq_swap]; exact hp.2⟩
      · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(q.2, q.1), by simp [hq.1, Sym2.eq_swap, hq.2], rfl⟩
    have hunion :
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ S) =
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2 ∧ s(p.1, p.2) ∈ S) ∪
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.2 < p.1 ∧ s(p.1, p.2) ∈ S) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hm⟩; rcases lt_or_gt_of_ne hne with h1 | h2
        · left; exact ⟨h1, hm⟩
        · right; exact ⟨h2, hm⟩
      · rintro (⟨h1, hm⟩ | ⟨h2, hm⟩)
        · exact ⟨h1.ne, hm⟩
        · exact ⟨h2.ne.symm, hm⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2 ∧ s(p.1, p.2) ∈ S)
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.2 < p.1 ∧ s(p.1, p.2) ∈ S) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hlt, hgt]; omega
  by_cases h3 : ∃ a0 : Fin 5, 3 ≤ (nbr a0).card
  · left
    obtain ⟨a0, ha0⟩ := h3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq ha0
    obtain ⟨a1, a2, a3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have m1 : a1 ∈ nbr a0 := hTsub (by rw [hTeq]; simp)
    have m2 : a2 ∈ nbr a0 := hTsub (by rw [hTeq]; simp)
    have m3 : a3 ∈ nbr a0 := hTsub (by rw [hTeq]; simp)
    simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2 m3
    obtain ⟨a4, h04, h14, h24, h34⟩ :=
      fin5_distinct_four a0 a1 a2 a3 m1.1.symm m2.1.symm m3.1.symm h12 h13 h23
    exact ⟨a0, a1, a2, a3, a4, m1.1.symm, m2.1.symm, m3.1.symm, h04,
      h12, h13, h14, h23, h24, h34, m1.2, m2.2, m3.2⟩
  · right
    push Not at h3
    have hall2 : ∀ v : Fin 5, (nbr v).card = 2 := by
      intro v
      have hle : ∀ w : Fin 5, (nbr w).card ≤ 2 := fun w => by have := h3 w; omega
      have hsum_le : ∑ w ∈ Finset.univ.erase v, (nbr w).card ≤ 8 := by
        calc ∑ w ∈ Finset.univ.erase v, (nbr w).card
            ≤ ∑ _w ∈ Finset.univ.erase v, 2 := Finset.sum_le_sum fun w _ => hle w
          _ = 8 := by simp
      have hadd := Finset.add_sum_erase Finset.univ (fun w : Fin 5 => (nbr w).card) (Finset.mem_univ v)
      have := hle v
      omega
    obtain ⟨a0, a2, h02, hnbr1⟩ := Finset.card_eq_two.mp (hall2 0)
    have m0 : a0 ∈ nbr 0 := by rw [hnbr1]; simp
    have m2 : a2 ∈ nbr 0 := by rw [hnbr1]; simp
    simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at m0 m2
    obtain ⟨a3, a4, h13, h14, h03, h04, h23, h24, h34⟩ :=
      fin5_distinct_five (0 : Fin 5) a0 a2 m0.1.symm m2.1.symm h02
    have h34_mem : s(a3, a4) ∈ S := by
      by_contra hnot
      have hsub3 : nbr a3 ⊆ {a0, a2} := by
        intro x hx
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hnot0 : x ≠ 0 := by
          intro hx0; subst hx0
          have : a3 ∈ nbr 0 := by
            simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨h13.symm, by rw [Sym2.eq_swap]; exact hx.2⟩
          rw [hnbr1] at this; simp [h03.symm, h23.symm] at this
        have hnot4 : x ≠ a4 := by
          intro hx4; subst hx4; exact hnot hx.2
        have huniv : ({0, a0, a2, a3, a4} : Finset (Fin 5)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          repeat rw [Finset.card_insert_of_notMem]
          · simp
          all_goals simp [m0.1.symm, m2.1.symm, h13, h14, h02, h03, h04, h23, h24, h34]
        have hxmem : x ∈ ({0, a0, a2, a3, a4} : Finset (Fin 5)) := by rw [huniv]; exact Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem ⊢
        rcases hxmem with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hnot0
        · left; rfl
        · right; rfl
        · exact absurd rfl hx.1
        · exact absurd rfl hnot4
      have hsub4 : nbr a4 ⊆ {a0, a2} := by
        intro x hx
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hnot0 : x ≠ 0 := by
          intro hx0; subst hx0
          have : a4 ∈ nbr 0 := by
            simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨h14.symm, by rw [Sym2.eq_swap]; exact hx.2⟩
          rw [hnbr1] at this; simp [h04.symm, h24.symm] at this
        have hnot3 : x ≠ a3 := by
          intro hx3; subst hx3; exact hnot (by rw [Sym2.eq_swap]; exact hx.2)
        have huniv : ({0, a0, a2, a3, a4} : Finset (Fin 5)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          repeat rw [Finset.card_insert_of_notMem]
          · simp
          all_goals simp [m0.1.symm, m2.1.symm, h13, h14, h02, h03, h04, h23, h24, h34]
        have hxmem : x ∈ ({0, a0, a2, a3, a4} : Finset (Fin 5)) := by rw [huniv]; exact Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem ⊢
        rcases hxmem with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hnot0
        · left; rfl
        · right; rfl
        · exact absurd rfl hnot3
        · exact absurd rfl hx.1
      have heq3 : nbr a3 = {a0, a2} :=
        Finset.eq_of_subset_of_card_le hsub3 (by rw [hall2 a3, Finset.card_pair h02])
      have heq4 : nbr a4 = {a0, a2} :=
        Finset.eq_of_subset_of_card_le hsub4 (by rw [hall2 a4, Finset.card_pair h02])
      have h30 : s(a0, a3) ∈ S := by
        have : a0 ∈ nbr a3 := by rw [heq3]; simp
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at this
        rw [Sym2.eq_swap]; exact this.2
      have h40 : s(a0, a4) ∈ S := by
        have : a0 ∈ nbr a4 := by rw [heq4]; simp
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at this
        rw [Sym2.eq_swap]; exact this.2
      have hsub0 : ({0, a3, a4} : Finset (Fin 5)) ⊆ nbr a0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl
        · exact ⟨m0.1.symm, by rw [Sym2.eq_swap]; exact m0.2⟩
        · exact ⟨h03.symm, h30⟩
        · exact ⟨h04.symm, h40⟩
      have hc3 : ({0, a3, a4} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h13, h14]), Finset.card_pair h34]
      have := Finset.card_le_card hsub0
      have := hall2 a0
      omega
    exact ⟨a0, 0, a2, a3, a4, m0.1, h02, h03, h04, m2.1.symm, h13, h14, h23, h24, h34,
      by rw [Sym2.eq_swap]; exact m0.2, m2.2, h34_mem⟩


-- Part 5: edgeH, no_three_star, no_P3_plus_edge

def edgeH {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) : Sym2 (Fin 5) → ZMod 2 :=
  Sym2.lift ⟨fun a b => X A B a b u v + X A B b a u v, fun a b => add_comm _ _⟩

lemma edgeH_mk {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) (a b : Fin 5) :
    edgeH A B u v s(a, b) = X A B a b u v + X A B b a u v := rfl

lemma edgeH_comm {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) {a b : Fin 5} (hab : a ≠ b) :
    edgeH A B u v s(a, b) = edgeH A B v u s(a, b) := by
  simp only [edgeH_mk]
  rw [← X_symm A B hab (j := u) (j' := v), ← X_symm A B hab.symm (j := u) (j' := v), add_comm]

lemma sym2_ne_left {α : Type*} {a b c d : α} (hac : a ≠ c) (had : a ≠ d) : s(a, b) ≠ s(c, d) := by
  intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hac h1
  · exact had h1

lemma sym2_ne_right {α : Type*} {a b c d : α} (hbc : b ≠ c) (hbd : b ≠ d) : s(a, b) ≠ s(c, d) := by
  rw [Sym2.eq_swap]; exact sym2_ne_left hbc hbd

lemma card_supp5_edgeH_le_pairC {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2) (u v : Fin n) :
    (supp5 (edgeH A B u v)).card ≤ pairC A B u v := by
  let P := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ X A B p.1 p.2 u v = 1
  have hsub : supp5 (edgeH A B u v) ⊆ P.image fun p => s(p.1, p.2) := by
    intro e he
    simp only [supp5, E5, Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at he
      rw [edgeH_mk] at he
      rw [Finset.mem_image]
      rcases zmod2_eq_zero_or_one (X A B a b u v) with h1 | h1
      · rcases zmod2_eq_zero_or_one (X A B b a u v) with h2 | h2
        · rw [h1, h2, add_zero] at he; exact absurd he.2 zero_ne_one
        · exact ⟨(b, a), by simp [P, Ne.symm he.1, h2], Sym2.eq_swap⟩
      · exact ⟨(a, b), by simp [P, he.1, h1], rfl⟩
  calc (supp5 (edgeH A B u v)).card
      ≤ (P.image fun p => s(p.1, p.2)).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = pairC A B u v := rfl

lemma pairC_eq_one_spec {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u v : Fin n} (h1 : pairC A B u v = 1) :
    ∃ e ∈ E5,
      (∀ a b : Fin 5, a ≠ b → edgeH A B u v s(a, b) = if s(a, b) = e then 1 else 0) ∧
      (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e → X A B a b u v = 0) := by
  let P := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ X A B p.1 p.2 u v = 1
  have hP1 : P.card = 1 := h1
  obtain ⟨⟨a0, b0⟩, hPeq⟩ := Finset.card_eq_one.mp hP1
  have hmem0 : (a0, b0) ∈ P := by rw [hPeq]; simp
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hmem0
  have hzero : ∀ a b : Fin 5, a ≠ b → (a, b) ≠ (a0, b0) → X A B a b u v = 0 := by
    intro a b hab hne
    rcases zmod2_eq_zero_or_one (X A B a b u v) with hz | h1'
    · exact hz
    · exfalso
      have hm : (a, b) ∈ P := by simp [P, hab, h1']
      rw [hPeq, Finset.mem_singleton] at hm
      exact hne hm
  refine ⟨s(a0, b0), mem_E5_pair hmem0.1, ?_, ?_⟩
  · intro a b hab
    rw [edgeH_mk]
    by_cases he : s(a, b) = s(a0, b0)
    · rw [if_pos he]
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hba : X A B b a u v = 0 := hzero b a hab.symm (fun h => hab (Prod.mk.inj h).1.symm)
        rw [hmem0.2, hba, add_zero]
      · have hab0 : X A B a b u v = 0 := hzero a b hab (fun h => hab (Prod.mk.inj h).1)
        rw [hab0, hmem0.2, zero_add]
    · rw [if_neg he]
      have hne1 : (a, b) ≠ (a0, b0) := fun h => he (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
      have hne2 : (b, a) ≠ (a0, b0) := fun h => he (by
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, Sym2.eq_swap])
      rw [hzero a b hab hne1, hzero b a hab.symm hne2, add_zero]
  · intro a b hab hne
    exact hzero a b hab (fun h => hne (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]))

lemma pairC_eq_two_of_supp5 {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u v : Fin n} (h2 : pairC A B u v = 2) {e1 e2 : Sym2 (Fin 5)}
    (he1 : e1 ∈ E5) (he2 : e2 ∈ E5) (hne12 : e1 ≠ e2)
    (hiff : ∀ a b : Fin 5, a ≠ b → (edgeH A B u v s(a, b) = 1 ↔ s(a, b) = e1 ∨ s(a, b) = e2)) :
    ∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e1 → s(a, b) ≠ e2 → X A B a b u v = 0 := by
  let P := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ X A B p.1 p.2 u v = 1
  have hsupp_eq : supp5 (edgeH A B u v) = {e1, e2} := by
    ext e
    simp only [supp5, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hh⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        exact (hiff a b he).mp hh
    · intro hor
      have heE5 : e ∈ E5 := by rcases hor with rfl | rfl <;> assumption
      refine ⟨heE5, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at heE5
        exact (hiff a b heE5).mpr hor
  have hsub : {e1, e2} ⊆ P.image fun p => s(p.1, p.2) := by
    rw [← hsupp_eq]
    intro e he
    simp only [supp5, E5, Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at he
      rw [edgeH_mk] at he
      rw [Finset.mem_image]
      rcases zmod2_eq_zero_or_one (X A B a b u v) with h0 | h1'
      · rcases zmod2_eq_zero_or_one (X A B b a u v) with h0' | h1''
        · rw [h0, h0', add_zero] at he; exact absurd he.2 zero_ne_one
        · exact ⟨(b, a), by simp [P, Ne.symm he.1, h1''], Sym2.eq_swap⟩
      · exact ⟨(a, b), by simp [P, he.1, h1'], rfl⟩
  have himg_eq : P.image (fun p => s(p.1, p.2)) = {e1, e2} := by
    symm
    refine Finset.eq_of_subset_of_card_le hsub ?_
    calc (P.image fun p => s(p.1, p.2)).card ≤ P.card := Finset.card_image_le
      _ = 2 := h2
      _ = ({e1, e2} : Finset _).card := (Finset.card_pair hne12).symm
  intro a b hab hne1 hne2
  rcases zmod2_eq_zero_or_one (X A B a b u v) with hz | h1'
  · exact hz
  · exfalso
    have hm : s(a, b) ∈ P.image (fun p => s(p.1, p.2)) :=
      Finset.mem_image.mpr ⟨(a, b), by simp [P, hab, h1'], rfl⟩
    rw [himg_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hne1 h
    · exact hne2 h

lemma triSum_edgeH {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (edgeH A B u v s(a, b) + edgeH A B u v s(b, c) + edgeH A B u v s(a, c)) +
    (edgeH A B u w s(a, b) + edgeH A B u w s(b, c) + edgeH A B u w s(a, c)) +
    (edgeH A B v w s(a, b) + edgeH A B v w s(b, c) + edgeH A B v w s(a, c)) = 1 := by
  have hk := K33_odd A B (a0 := a) (a1 := b) (a2 := c) (b0 := u) (b1 := v) (b2 := w) huv huw hvw
  simp only [edgeH_mk]
  rw [X_symm A B hab (j := v) (j' := u),
      X_symm A B hbc (j := v) (j' := u),
      X_symm A B hac (j := v) (j' := u),
      X_symm A B hab (j := w) (j' := u),
      X_symm A B hbc (j := w) (j' := u),
      X_symm A B hac (j := w) (j' := u),
      X_symm A B hab (j := w) (j' := v),
      X_symm A B hbc (j := w) (j' := v),
      X_symm A B hac (j := w) (j' := v)]
  linear_combination hk

/-- 3-Star impossibility lemma on `K_{5, 4}`: two `C4_disjoint_even` equations kill it in 5 lines. -/
lemma no_three_star {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u w1 w2 w3 : Fin n}
    (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu3 : u ≠ w3)
    (hw12 : w1 ≠ w2) (hw13 : w1 ≠ w3) (hw23 : w2 ≠ w3)
    {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (h1_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w1 s(x, y) = if s(x, y) = s(a0, a1) then 1 else 0)
    (h1_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a0, a1) → X A B x y u w1 = 0)
    (h2_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w2 s(x, y) = if s(x, y) = s(a0, a2) then 1 else 0)
    (h2_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a0, a2) → X A B x y u w2 = 0)
    (h3_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w3 s(x, y) = if s(x, y) = s(a0, a3) then 1 else 0)
    (h3_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a0, a3) → X A B x y u w3 = 0)
    (hc12 : pairC A B w1 w2 = 2) (hc13 : pairC A B w1 w3 = 2) (hc23 : pairC A B w2 w3 = 2) :
    False := by
  have hiff12 : ∀ x y : Fin 5, x ≠ y →
      (edgeH A B w1 w2 s(x, y) = 1 ↔ s(x, y) = s(a1, a2) ∨ s(x, y) = s(a3, a4)) := by
    apply K2K3_adjacent h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (edgeH A B w1 w2)
    · calc (supp5 (edgeH A B w1 w2)).card ≤ pairC A B w1 w2 := card_supp5_edgeH_le_pairC A B w1 w2
        _ = 2 := hc12
    · intro x y z hxy hxz hyz
      have ht := triSum_edgeH A B hu1 hu2 hw12 hxy hxz hyz
      rw [h1_e x y hxy, h1_e y z hyz, h1_e x z hxz,
          h2_e x y hxy, h2_e y z hyz, h2_e x z hxz] at ht
      linear_combination ht
  have hiff13 : ∀ x y : Fin 5, x ≠ y →
      (edgeH A B w1 w3 s(x, y) = 1 ↔ s(x, y) = s(a1, a3) ∨ s(x, y) = s(a2, a4)) := by
    apply K2K3_adjacent h01 h03 h02 h04 h13 h12 h14 h23.symm h34 h24 (edgeH A B w1 w3)
    · calc (supp5 (edgeH A B w1 w3)).card ≤ pairC A B w1 w3 := card_supp5_edgeH_le_pairC A B w1 w3
        _ = 2 := hc13
    · intro x y z hxy hxz hyz
      have ht := triSum_edgeH A B hu1 hu3 hw13 hxy hxz hyz
      rw [h1_e x y hxy, h1_e y z hyz, h1_e x z hxz,
          h3_e x y hxy, h3_e y z hyz, h3_e x z hxz] at ht
      linear_combination ht
  have hiff23 : ∀ x y : Fin 5, x ≠ y →
      (edgeH A B w2 w3 s(x, y) = 1 ↔ s(x, y) = s(a2, a3) ∨ s(x, y) = s(a1, a4)) := by
    apply K2K3_adjacent h02 h03 h01 h04 h23 h12.symm h24 h13.symm h34 h14 (edgeH A B w2 w3)
    · calc (supp5 (edgeH A B w2 w3)).card ≤ pairC A B w2 w3 := card_supp5_edgeH_le_pairC A B w2 w3
        _ = 2 := hc23
    · intro x y z hxy hxz hyz
      have ht := triSum_edgeH A B hu2 hu3 hw23 hxy hxz hyz
      rw [h2_e x y hxy, h2_e y z hyz, h2_e x z hxz,
          h3_e x y hxy, h3_e y z hyz, h3_e x z hxz] at ht
      linear_combination ht
  have hz12 := pairC_eq_two_of_supp5 A B hc12 (mem_E5_pair h12) (mem_E5_pair h34)
    (sym2_ne_left h13 h14) hiff12
  have hz13 := pairC_eq_two_of_supp5 A B hc13 (mem_E5_pair h13) (mem_E5_pair h24)
    (sym2_ne_left h12 h14) hiff13
  have hz23 := pairC_eq_two_of_supp5 A B hc23 (mem_E5_pair h23) (mem_E5_pair h14)
    (sym2_ne_left h12.symm h24) hiff23
  -- Equation 1: C4({a0, a4}, {u, w2}) disjoint C4({a1, a2}, {w1, w3})
  have eq1 := C4_disjoint_even A B (a0 := a0) (a1 := a4) (a2 := a1) (a3 := a2)
    (b0 := u) (b1 := w2) (b2 := w1) (b3 := w3) hu1 hu3 hw12.symm hw23
  have z1 : X A B a0 a1 u w3 = 0 := h3_z a0 a1 h01 (sym2_ne_right h01.symm h13)
  have z2 : X A B a0 a1 w2 w1 = 0 := by
    rw [X_symm A B h01.symm]
    exact hz12 a1 a0 h01.symm (sym2_ne_right h01 h02) (sym2_ne_left h13 h14)
  have z3 : X A B a0 a1 w2 w3 = 0 :=
    hz23 a0 a1 h01 (sym2_ne_left h02 h03) (sym2_ne_left h01 h04)
  have z4 : X A B a0 a2 u w1 = 0 := h1_z a0 a2 h02 (sym2_ne_right h02.symm h12.symm)
  have z5 : X A B a0 a2 u w3 = 0 := h3_z a0 a2 h02 (sym2_ne_right h02.symm h23)
  have z6 : X A B a0 a2 w2 w1 = 0 := by
    rw [X_symm A B h02.symm]
    exact hz12 a2 a0 h02.symm (sym2_ne_right h01 h02) (sym2_ne_left h23 h24)
  have z7 : X A B a0 a2 w2 w3 = 0 :=
    hz23 a0 a2 h02 (sym2_ne_left h02 h03) (sym2_ne_left h01 h04)
  have z8 : X A B a4 a1 u w1 = 0 := h1_z a4 a1 h14.symm (sym2_ne_left h04.symm h14.symm)
  have z9 : X A B a4 a1 u w3 = 0 := h3_z a4 a1 h14.symm (sym2_ne_left h04.symm h34.symm)
  have z10 : X A B a4 a1 w2 w1 = 0 := by
    rw [X_symm A B h14]
    exact hz12 a1 a4 h14 (sym2_ne_right h14.symm h24.symm) (sym2_ne_left h13 h14)
  have z11 : X A B a4 a2 u w1 = 0 := h1_z a4 a2 h24.symm (sym2_ne_left h04.symm h14.symm)
  have z12 : X A B a4 a2 u w3 = 0 := h3_z a4 a2 h24.symm (sym2_ne_left h04.symm h34.symm)
  have z13 : X A B a4 a2 w2 w1 = 0 := by
    rw [X_symm A B h24]
    exact hz12 a2 a4 h24 (sym2_ne_right h14.symm h24.symm) (sym2_ne_left h23 h24)
  have z14 : X A B a4 a2 w2 w3 = 0 :=
    hz23 a4 a2 h24.symm (sym2_ne_left h24.symm h34.symm) (sym2_ne_right h12.symm h24)
  rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at eq1
  -- Equation 2: C4({a0, a4}, {u, w3}) disjoint C4({a1, a3}, {w1, w2})
  have eq2 := C4_disjoint_even A B (a0 := a0) (a1 := a4) (a2 := a1) (a3 := a3)
    (b0 := u) (b1 := w3) (b2 := w1) (b3 := w2) hu1 hu2 hw13.symm hw23.symm
  have y1 : X A B a0 a1 u w2 = 0 := h2_z a0 a1 h01 (sym2_ne_right h01.symm h12)
  have y2 : X A B a0 a1 w3 w1 = 0 := by
    rw [X_symm A B h01.symm]
    exact hz13 a1 a0 h01.symm (sym2_ne_right h01 h03) (sym2_ne_left h12 h14)
  have y3 : X A B a0 a1 w3 w2 = 0 := by
    rw [X_symm A B h01.symm]
    exact hz23 a1 a0 h01.symm (sym2_ne_left h12 h13) (sym2_ne_right h01 h04)
  have y4 : X A B a0 a3 u w1 = 0 := h1_z a0 a3 h03 (sym2_ne_right h03.symm h13.symm)
  have y5 : X A B a0 a3 u w2 = 0 := h2_z a0 a3 h03 (sym2_ne_right h03.symm h23.symm)
  have y6 : X A B a0 a3 w3 w1 = 0 := by
    rw [X_symm A B h03.symm]
    exact hz13 a3 a0 h03.symm (sym2_ne_right h01 h03) (sym2_ne_left h23.symm h34)
  have y7 : X A B a0 a3 w3 w2 = 0 := by
    rw [X_symm A B h03.symm]
    exact hz23 a3 a0 h03.symm (sym2_ne_right h02 h03) (sym2_ne_left h13.symm h34)
  have y8 : X A B a4 a1 u w1 = 0 := h1_z a4 a1 h14.symm (sym2_ne_left h04.symm h14.symm)
  have y9 : X A B a4 a1 u w2 = 0 := h2_z a4 a1 h14.symm (sym2_ne_left h04.symm h24.symm)
  have y10 : X A B a4 a1 w3 w1 = 0 := by
    rw [X_symm A B h14]
    exact hz13 a1 a4 h14 (sym2_ne_right h14.symm h34.symm) (sym2_ne_left h12 h14)
  have y11 : X A B a4 a3 u w1 = 0 := h1_z a4 a3 h34.symm (sym2_ne_left h04.symm h14.symm)
  have y12 : X A B a4 a3 u w2 = 0 := h2_z a4 a3 h34.symm (sym2_ne_left h04.symm h24.symm)
  have y13 : X A B a4 a3 w3 w1 = 0 := by
    rw [X_symm A B h34]
    exact hz13 a3 a4 h34 (sym2_ne_right h14.symm h34.symm) (sym2_ne_left h23.symm h34)
  have y14 : X A B a4 a3 w3 w2 = 0 := by
    rw [X_symm A B h34]
    exact hz23 a3 a4 h34 (sym2_ne_right h24.symm h34.symm) (sym2_ne_left h13.symm h34)
  rw [y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] at eq2
  have hsym : X A B a4 a1 w3 w2 = X A B a1 a4 w2 w3 := X_symm A B h14
  rw [hsym] at eq2
  have hedge : X A B a1 a4 w2 w3 + X A B a4 a1 w2 w3 = 1 :=
    (hiff23 a1 a4 h14).mpr (Or.inr rfl)
  have hsum : (1 : ZMod 2) = 0 := by
    linear_combination eq1 + eq2 - hedge - zmod2_two * X A B a0 a1 u w1
  exact one_ne_zero hsum

/-- `P_3` + disjoint edge impossibility lemma on `K_{5, 4}`: two `C4_disjoint_even` equations kill it. -/
lemma no_P3_plus_edge {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u w1 w2 w4 : Fin n}
    (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu4 : u ≠ w4)
    (hw12 : w1 ≠ w2) (hw14 : w1 ≠ w4) (hw24 : w2 ≠ w4)
    {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (h1_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w1 s(x, y) = if s(x, y) = s(a0, a1) then 1 else 0)
    (h1_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a0, a1) → X A B x y u w1 = 0)
    (h2_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w2 s(x, y) = if s(x, y) = s(a1, a2) then 1 else 0)
    (h2_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a1, a2) → X A B x y u w2 = 0)
    (h4_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w4 s(x, y) = if s(x, y) = s(a3, a4) then 1 else 0)
    (h4_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a3, a4) → X A B x y u w4 = 0)
    (hc12 : pairC A B w1 w2 = 2) (hc14 : pairC A B w1 w4 = 2) (hc24 : pairC A B w2 w4 = 2) :
    False := by
  have hiff12 : ∀ x y : Fin 5, x ≠ y →
      (edgeH A B w1 w2 s(x, y) = 1 ↔ s(x, y) = s(a0, a2) ∨ s(x, y) = s(a3, a4)) := by
    apply K2K3_adjacent h01.symm h12 h13 h14 h02 h03 h04 h23 h24 h34 (edgeH A B w1 w2)
    · calc (supp5 (edgeH A B w1 w2)).card ≤ pairC A B w1 w2 := card_supp5_edgeH_le_pairC A B w1 w2
        _ = 2 := hc12
    · intro x y z hxy hxz hyz
      have ht := triSum_edgeH A B hu1 hu2 hw12 hxy hxz hyz
      rw [h1_e x y hxy, h1_e y z hyz, h1_e x z hxz,
          h2_e x y hxy, h2_e y z hyz, h2_e x z hxz] at ht
      have hsw : s(a1, a0) = s(a0, a1) := Sym2.eq_swap
      rw [hsw]
      linear_combination ht
  have hz12 := pairC_eq_two_of_supp5 A B hc12 (mem_E5_pair h02) (mem_E5_pair h34)
    (by simp [h03, h04]) hiff12
  -- For (w1, w4): missing vertex a2, so every crossed pair contains a2!
  have hdisj14 := K2K3_disjoint h02.symm h12.symm h23 h24 h01 h03 h04 h13 h14 h34 (edgeH A B w1 w4)
    (by calc (supp5 (edgeH A B w1 w4)).card ≤ pairC A B w1 w4 := card_supp5_edgeH_le_pairC A B w1 w4
          _ = 2 := hc14)
    (by intro x y z hxy hxz hyz
        have ht := triSum_edgeH A B hu1 hu4 hw14 hxy hxz hyz
        rw [h1_e x y hxy, h1_e y z hyz, h1_e x z hxz,
            h4_e x y hxy, h4_e y z hyz, h4_e x z hxz] at ht
        linear_combination ht)
  have hz14_no2 : ∀ x y : Fin 5, x ≠ y → x ≠ a2 → y ≠ a2 → X A B x y w1 w4 = 0 := by
    intro x y hxy hx2 hy2
    rcases hdisj14 with hA | hB
    · exact pairC_eq_two_of_supp5 A B hc14 (mem_E5_pair h02.symm) (mem_E5_pair h12.symm)
        (by simp [h01, h02.symm, h12.symm]) hA x y hxy
        (by simp [hx2, hy2]) (by simp [hx2, hy2])
    · exact pairC_eq_two_of_supp5 A B hc14 (mem_E5_pair h23) (mem_E5_pair h24)
        (by simp [h34, h24]) hB x y hxy
        (by simp [hx2, hy2]) (by simp [hx2, hy2])
  -- For (w2, w4): missing vertex a0 -> either {s(a0,a1), s(a0,a2)} or {s(a0,a3), s(a0,a4)}!
  have hdisj24 := K2K3_disjoint h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (edgeH A B w2 w4)
    (by calc (supp5 (edgeH A B w2 w4)).card ≤ pairC A B w2 w4 := card_supp5_edgeH_le_pairC A B w2 w4
          _ = 2 := hc24)
    (by intro x y z hxy hxz hyz
        have ht := triSum_edgeH A B hu2 hu4 hw24 hxy hxz hyz
        rw [h2_e x y hxy, h2_e y z hyz, h2_e x z hxz,
            h4_e x y hxy, h4_e y z hyz, h4_e x z hxz] at ht
        linear_combination ht)
  -- Equation 1: C4({a0, a2}, {u, w2}) disjoint C4({a1, a4}, {w1, w4})
  have eq1 := C4_disjoint_even A B (a0 := a0) (a1 := a2) (a2 := a1) (a3 := a4)
    (b0 := u) (b1 := w2) (b2 := w1) (b3 := w4) hu1 hu4 hw12.symm hw24
  -- Equation 2: C4({a0, a3}, {u, w4}) disjoint C4({a1, a4}, {w1, w2})
  have eq2 := C4_disjoint_even A B (a0 := a0) (a1 := a3) (a2 := a1) (a3 := a4)
    (b0 := u) (b1 := w4) (b2 := w1) (b3 := w2) hu1 hu2 hw14.symm hw24.symm
  -- Common zeros in eq1:
  have p1 : X A B a0 a1 u w4 = 0 := h4_z a0 a1 h01 (by simp [h03, h04])
  have p2 : X A B a0 a1 w2 w1 = 0 := by
    rw [X_symm A B h01.symm]
    exact hz12 a1 a0 h01.symm (by simp [h12, h01.symm]) (by simp [h13, h14])
  have p3 : X A B a0 a4 u w1 = 0 := h1_z a0 a4 h04 (by simp [h01, h14.symm])
  have p4 : X A B a0 a4 u w4 = 0 := h4_z a0 a4 h04 (by simp [h03, h04])
  have p5 : X A B a0 a4 w2 w1 = 0 := by
    rw [X_symm A B h04.symm]
    exact hz12 a4 a0 h04.symm (by simp [h04.symm, h24.symm]) (by simp [h03, h04])
  have p6 : X A B a2 a1 u w1 = 0 := h1_z a2 a1 h12.symm (by simp [h02.symm, h12.symm])
  have p7 : X A B a2 a1 u w4 = 0 := h4_z a2 a1 h12.symm (by simp [h23, h24])
  have p8 : X A B a2 a1 w2 w1 = 0 := by
    rw [X_symm A B h12]
    exact hz12 a1 a2 h12 (by simp [h01.symm, h12]) (by simp [h13, h14])
  have p9 : X A B a2 a4 u w1 = 0 := h1_z a2 a4 h24 (by simp [h02.symm, h12.symm])
  have p10 : X A B a2 a4 u w4 = 0 := h4_z a2 a4 h24 (by simp [h23, h24])
  have p11 : X A B a2 a4 w2 w1 = 0 := by
    rw [X_symm A B h24.symm]
    exact hz12 a4 a2 h24.symm (sym2_ne_left h04.symm h24.symm) (sym2_ne_right h23 h24)
  rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] at eq1
  -- Common zeros in eq2:
  have q1 : X A B a0 a1 u w2 = 0 := h2_z a0 a1 h01 (sym2_ne_left h01 h02)
  have q2 : X A B a0 a1 w4 w1 = 0 := by rw [X_symm A B h01.symm]; exact hz14_no2 a1 a0 h01.symm h12 h02
  have q3 : X A B a0 a4 u w1 = 0 := p3
  have q4 : X A B a0 a4 u w2 = 0 := h2_z a0 a4 h04 (sym2_ne_left h01 h02)
  have q5 : X A B a0 a4 w4 w1 = 0 := by rw [X_symm A B h04.symm]; exact hz14_no2 a4 a0 h04.symm h24.symm h02
  have q6 : X A B a3 a1 u w1 = 0 := h1_z a3 a1 h13.symm (sym2_ne_left h03.symm h13.symm)
  have q7 : X A B a3 a1 u w2 = 0 := h2_z a3 a1 h13.symm (sym2_ne_left h13.symm h23.symm)
  have q8 : X A B a3 a1 w4 w1 = 0 := by rw [X_symm A B h13]; exact hz14_no2 a1 a3 h13 h12 h23.symm
  have q9 : X A B a3 a4 u w1 = 0 := h1_z a3 a4 h34 (sym2_ne_left h03.symm h13.symm)
  have q10 : X A B a3 a4 u w2 = 0 := h2_z a3 a4 h34 (sym2_ne_left h13.symm h23.symm)
  have q11 : X A B a3 a4 w4 w1 = 0 := by rw [X_symm A B h34.symm]; exact hz14_no2 a4 a3 h34.symm h24.symm h23.symm
  rw [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11] at eq2
  rcases hdisj24 with hA | hB
  · have hz24 := pairC_eq_two_of_supp5 A B hc24 (mem_E5_pair h01) (mem_E5_pair h02)
      (sym2_ne_right h01.symm h12) hA
    have r1 : X A B a0 a4 w2 w4 = 0 := hz24 a0 a4 h04 (sym2_ne_right h04.symm h14.symm) (sym2_ne_right h04.symm h24.symm)
    have r2 : X A B a2 a1 w2 w4 = 0 := hz24 a2 a1 h12.symm (sym2_ne_left h02.symm h12.symm) (sym2_ne_right h01.symm h12)
    have r3 : X A B a2 a4 w2 w4 = 0 := hz24 a2 a4 h24 (sym2_ne_left h02.symm h12.symm) (sym2_ne_right h04.symm h24.symm)
    have s1 : X A B a0 a4 w4 w2 = 0 := by
      rw [X_symm A B h04.symm]
      exact hz24 a4 a0 h04.symm (sym2_ne_left h04.symm h14.symm) (sym2_ne_left h04.symm h24.symm)
    have s2 : X A B a3 a1 w4 w2 = 0 := by
      rw [X_symm A B h13]
      exact hz24 a1 a3 h13 (sym2_ne_right h03.symm h13.symm) (sym2_ne_right h03.symm h23.symm)
    have s3 : X A B a3 a4 w4 w2 = 0 := by
      rw [X_symm A B h34.symm]
      exact hz24 a4 a3 h34.symm (sym2_ne_left h04.symm h14.symm) (sym2_ne_left h04.symm h24.symm)
    rw [r1, r2, r3] at eq1
    rw [s1, s2, s3] at eq2
    rw [← X_symm A B h01 (j := w4) (j' := w2)] at eq2
    have hedge : X A B a0 a1 w2 w4 + X A B a1 a0 w2 w4 = 1 := (hA a0 a1 h01).mpr (Or.inl rfl)
    have hsum : (1 : ZMod 2) = 0 := by
      linear_combination eq1 + eq2 - hedge - zmod2_two * X A B a0 a1 u w1
    exact one_ne_zero hsum
  · have hz24 := pairC_eq_two_of_supp5 A B hc24 (mem_E5_pair h03) (mem_E5_pair h04)
      (sym2_ne_right h03.symm h34) hB
    have r1 : X A B a0 a1 w2 w4 = 0 := hz24 a0 a1 h01 (sym2_ne_right h01.symm h13) (sym2_ne_right h01.symm h14)
    have r2 : X A B a2 a1 w2 w4 = 0 := hz24 a2 a1 h12.symm (sym2_ne_left h02.symm h23) (sym2_ne_left h02.symm h24)
    have r3 : X A B a2 a4 w2 w4 = 0 := hz24 a2 a4 h24 (sym2_ne_left h02.symm h23) (sym2_ne_left h02.symm h24)
    have s1 : X A B a0 a1 w4 w2 = 0 := by
      rw [X_symm A B h01.symm]
      exact hz24 a1 a0 h01.symm (sym2_ne_left h01.symm h13) (sym2_ne_left h01.symm h14)
    have s2 : X A B a3 a1 w4 w2 = 0 := by
      rw [X_symm A B h13]
      exact hz24 a1 a3 h13 (sym2_ne_left h01.symm h13) (sym2_ne_left h01.symm h14)
    have s3 : X A B a3 a4 w4 w2 = 0 := by
      rw [X_symm A B h34.symm]
      exact hz24 a4 a3 h34.symm (sym2_ne_left h04.symm h34.symm) (sym2_ne_right h03.symm h34)
    rw [r1, r2, r3] at eq1
    rw [s1, s2, s3] at eq2
    rw [← X_symm A B h04 (j := w4) (j' := w2)] at eq2
    have hedge : X A B a0 a4 w2 w4 + X A B a4 a0 w2 w4 = 1 := (hB a0 a4 h04).mpr (Or.inr rfl)
    have hsum : (1 : ZMod 2) = 0 := by
      linear_combination eq1 + eq2 - hedge - zmod2_two * X A B a0 a1 u w1
    exact one_ne_zero hsum

-- Part 6: The odd-n induction `wt_K5_odd`

lemma wt_dropRight_add_deg {n : ℕ}
    (A : Fin 5 → Fin (n + 1) → Fin 5 → ZMod 2) (B : Fin 5 → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (u : Fin (n + 1)) :
    wt A B = wt (dropRightA u A) (dropRightB u B) +
      ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v := by
  have h2 := two_mul_wt_eq_sum_pairC A B
  have h2' := two_mul_wt_eq_sum_pairC (dropRightA u A) (dropRightB u B)
  have hpair_drop : ∀ x y : Fin n,
      pairC (dropRightA u A) (dropRightB u B) x y = pairC A B (u.succAbove x) (u.succAbove y) := by
    intro x y; unfold pairC; congr 1; ext p; simp [X_dropRight]
  have hsum_drop :
      (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (· ≠ x), pairC (dropRightA u A) (dropRightB u B) x y) =
      ∑ a ∈ Finset.univ.filter (· ≠ u), ∑ b ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ a), pairC A B a b := by
    simp_rw [hpair_drop]
    refine Finset.sum_bij (fun x _ => u.succAbove x) ?_ ?_ ?_ ?_
    · intro x _; simp [Fin.succAbove_ne]
    · intro x1 _ x2 _ h; exact Fin.succAbove_right_injective h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq ha
      exact ⟨x, Finset.mem_univ x, rfl⟩
    · intro x _
      refine Finset.sum_bij (fun y _ => u.succAbove y) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨Fin.succAbove_ne u y, Fin.succAbove_right_injective.ne hy⟩
      · intro y1 _ y2 _ h; exact Fin.succAbove_right_injective h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hb.1
        refine ⟨y, ?_, hy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hxy; exact hb.2 (by rw [← hy, hxy])
      · intro _ _; rfl
  have hsplit_all :
      (∑ a : Fin (n + 1), ∑ b ∈ Finset.univ.filter (· ≠ a), pairC A B a b) =
      (∑ b ∈ Finset.univ.filter (· ≠ u), pairC A B u b) +
      ∑ a ∈ Finset.univ.filter (· ≠ u),
        (pairC A B a u + ∑ b ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ a), pairC A B a b) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun a => ∑ b ∈ Finset.univ.filter (· ≠ a), pairC A B a b) (Finset.mem_univ u)]
    have her : (Finset.univ : Finset (Fin (n + 1))).erase u = Finset.univ.filter (· ≠ u) := by
      ext a; simp
    rw [her]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hfa : Finset.univ.filter (· ≠ a) = insert u ((Finset.univ.filter (· ≠ u)).filter (· ≠ a)) := by
      ext b; by_cases hb : b = u
      · subst hb; simp [ha.symm]
      · simp [hb]
    rw [hfa, Finset.sum_insert (by simp)]
  have hsym_sum :
      (∑ a ∈ Finset.univ.filter (· ≠ u), pairC A B a u) =
      ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v :=
    Finset.sum_congr rfl fun a _ => pairC_comm A B a u
  rw [Finset.sum_add_distrib, hsym_sum] at hsplit_all
  rw [← hsum_drop, ← h2'] at hsplit_all
  omega

lemma pairC_triple_ge_four {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    4 ≤ pairC A B u v + pairC A B u w + pairC A B v w := by
  -- Sort {u, v, w} into an order-preserving embedding φ : Fin 3 → Fin n!
  have hsort : ∃ φ : Fin 3 → Fin n, StrictMono φ ∧
      ({φ 0, φ 1, φ 2} : Finset (Fin n)) = {u, v, w} := by
    let S : Finset (Fin n) := {u, v, w}
    have hcard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
    let e := S.orderIsoOfFin hcard
    refine ⟨fun i => (e i).val, fun i j hij => e.strictMono hij, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · simpa only [S, Finset.mem_insert, Finset.mem_singleton] using (e 0).property
      · simpa only [S, Finset.mem_insert, Finset.mem_singleton] using (e 1).property
      · simpa only [S, Finset.mem_insert, Finset.mem_singleton] using (e 2).property
    · intro hx
      have hxS : x ∈ S := by simpa [S] using hx
      let k : Fin 3 := e.symm ⟨x, hxS⟩
      have hk : (e k).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk3 with h0 | h1 | h2
      · left; rw [← h0]; exact hk.symm
      · right; left; rw [← h1]; exact hk.symm
      · right; right; rw [← h2]; exact hk.symm
  obtain ⟨φ, hφ_mono, hφ_set⟩ := hsort
  let A3 : Fin 5 → Fin 3 → Fin 5 → ZMod 2 := fun i j i' => A i (φ j) i'
  let B3 : Fin 5 → Fin 3 → Fin 3 → ZMod 2 := fun i j j' => B i (φ j) (φ j')
  have hX3 : ∀ i i' j j', X A3 B3 i i' j j' = X A B i i' (φ j) (φ j') := by
    intro i i' j j'; unfold X A3 B3
    have h1 : (j < j') ↔ (φ j < φ j') := hφ_mono.lt_iff_lt.symm
    have h2 : (j' < j) ↔ (φ j' < φ j) := hφ_mono.lt_iff_lt.symm
    simp only [h1, h2]
  have hpair3 : ∀ j j' : Fin 3, pairC A3 B3 j j' = pairC A B (φ j) (φ j') := by
    intro j j'; unfold pairC; congr 1; ext p; simp [hX3]
  have h4 := wt_K53_ge_four A3 B3
  have h2wt := two_mul_wt_eq_sum_pairC A3 B3
  have hfin3 : (∑ x : Fin 3, ∑ y ∈ Finset.univ.filter (· ≠ x), pairC A3 B3 x y) =
      2 * (pairC A3 B3 0 1 + pairC A3 B3 0 2 + pairC A3 B3 1 2) := by
    rw [Fin.sum_univ_three]
    have f0 : (Finset.univ.filter (· ≠ (0 : Fin 3))) = {1, 2} := by ext x; fin_cases x <;> simp
    have f1 : (Finset.univ.filter (· ≠ (1 : Fin 3))) = {0, 2} := by ext x; fin_cases x <;> simp
    have f2 : (Finset.univ.filter (· ≠ (2 : Fin 3))) = {0, 1} := by ext x; fin_cases x <;> simp
    rw [f0, f1, f2, Finset.sum_pair (by omega : (1 : Fin 3) ≠ 2),
        Finset.sum_pair (by omega : (0 : Fin 3) ≠ 2),
        Finset.sum_pair (by omega : (0 : Fin 3) ≠ 1)]
    rw [pairC_comm A3 B3 1 0, pairC_comm A3 B3 2 0, pairC_comm A3 B3 2 1]
    omega
  have hge : 4 ≤ pairC A B (φ 0) (φ 1) + pairC A B (φ 0) (φ 2) + pairC A B (φ 1) (φ 2) := by
    rw [← hpair3 0 1, ← hpair3 0 2, ← hpair3 1 2]; omega
  -- Show the unordered triple {φ 0, φ 1, φ 2} = {u, v, w} gives the same sum!
  have hsum_eq :
      pairC A B (φ 0) (φ 1) + pairC A B (φ 0) (φ 2) + pairC A B (φ 1) (φ 2) =
      pairC A B u v + pairC A B u w + pairC A B v w := by
    have hm0 : φ 0 ∈ ({u, v, w} : Finset (Fin n)) := by rw [← hφ_set]; simp
    have hm1 : φ 1 ∈ ({u, v, w} : Finset (Fin n)) := by rw [← hφ_set]; simp
    have hm2 : φ 2 ∈ ({u, v, w} : Finset (Fin n)) := by rw [← hφ_set]; simp
    have h01 : φ 0 ≠ φ 1 := (hφ_mono (by omega : (0 : Fin 3) < 1)).ne
    have h02 : φ 0 ≠ φ 2 := (hφ_mono (by omega : (0 : Fin 3) < 2)).ne
    have h12 : φ 1 ≠ φ 2 := (hφ_mono (by omega : (1 : Fin 3) < 2)).ne
    have hc1 := pairC_comm A B v u
    have hc2 := pairC_comm A B w u
    have hc3 := pairC_comm A B w v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
    rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
    all_goals first
      | (exfalso; exact h01 (h0.trans h1.symm))
      | (exfalso; exact h02 (h0.trans h2.symm))
      | (exfalso; exact h12 (h1.trans h2.symm))
      | (rw [h0, h1, h2]; try omega)
  omega

/-- Delete two distinct right vertices `u ≠ v` from `Fin (n + 2)` and relate `wt`. -/
lemma wt_dropTwo {n : ℕ}
    (A : Fin 5 → Fin (n + 2) → Fin 5 → ZMod 2) (B : Fin 5 → Fin (n + 2) → Fin (n + 2) → ZMod 2)
    {u v : Fin (n + 2)} (huv : u ≠ v) :
    ∃ (A' : Fin 5 → Fin n → Fin 5 → ZMod 2) (B' : Fin 5 → Fin n → Fin n → ZMod 2),
      wt A B = wt A' B' + pairC A B u v +
        ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), (pairC A B u w + pairC A B v w) := by
  obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq huv.symm
  let A1 := dropRightA u A
  let B1 := dropRightB u B
  let A2 := dropRightA v' A1
  let B2 := dropRightB v' B1
  refine ⟨A2, B2, ?_⟩
  have h1 := wt_dropRight_add_deg A B u
  have h2 := wt_dropRight_add_deg A1 B1 v'
  have hdeg1 :
      (∑ x ∈ Finset.univ.filter (· ≠ u), pairC A B u x) =
      pairC A B u v + ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), pairC A B u w := by
    have hset : Finset.univ.filter (· ≠ u) =
        insert v ((Finset.univ.filter (· ≠ u)).filter (· ≠ v)) := by
      ext x; by_cases hx : x = v
      · subst hx; simp [huv.symm]
      · simp [hx]
    conv_lhs => rw [hset]
    rw [Finset.sum_insert (by simp)]
  have hdeg2 :
      (∑ y ∈ Finset.univ.filter (· ≠ v'), pairC A1 B1 v' y) =
      ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), pairC A B v w := by
    refine Finset.sum_bij (fun y _ => u.succAbove y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨Fin.succAbove_ne u y, fun h => hy ?_⟩
      exact Fin.succAbove_right_injective (h.trans hv'.symm)
    · intro y1 _ y2 _ h; exact Fin.succAbove_right_injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hw.1
      refine ⟨y, ?_, hy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact hw.2 (by rw [← hy, h, hv'])
    · intro y _
      unfold pairC A1 B1
      congr 1; ext p; simp [X_dropRight, hv']
  rw [Finset.sum_add_distrib, h1, hdeg1]
  change wt A1 B1 + (pairC A B u v + ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), pairC A B u w) = _
  rw [h2, hdeg2]
  dsimp only [A2, B2]
  ring

/-- Parity of `wt A B` for `m = 5` and odd `n`: `2 ∣ wt A B`. -/
lemma even_wt_K5_odd {k : ℕ}
    (A : Fin 5 → Fin (2 * k + 1) → Fin 5 → ZMod 2)
    (B : Fin 5 → Fin (2 * k + 1) → Fin (2 * k + 1) → ZMod 2) :
    2 ∣ wt A B := by
  obtain ⟨f, hf⟩ := K5_pairC_parity A B
  have hwt_lt : wt A B =
      ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
        pairC A B p.1 p.2 := by
    have h2 := two_mul_wt_eq_sum_pairC A B
    have hsum : (∑ u : Fin (2 * k + 1), ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v) =
        2 * ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
          pairC A B p.1 p.2 := by
      have h1 : (∑ u : Fin (2 * k + 1), ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v) =
          ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 ≠ p.2),
            pairC A B p.1 p.2 := by
        rw [Finset.sum_filter]
        rw [show (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))) = Finset.univ ×ˢ Finset.univ from rfl,
            Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => by by_cases h : u = v <;> simp [h, ne_comm]
      rw [h1]
      have hunion :
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.1 ≠ p.2) =
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.1 < p.2) ∪
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.2 < p.1) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.1 < p.2)
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.2 < p.1) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
      have hgt :
          (∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.2 < p.1),
            pairC A B p.1 p.2) =
          ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
            pairC A B p.1 p.2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp; simp at hp ⊢; exact hp
        · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro q hq; simp at hq; exact ⟨(q.2, q.1), by simp [hq], rfl⟩
        · intro p _; exact pairC_comm A B p.1 p.2
      rw [hunion, Finset.sum_union hdisj, hgt]; omega
    omega
  have hmod : (wt A B : ZMod 2) = 0 := by
    rw [hwt_lt, Nat.cast_sum]
    have hcongr :
        (∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
          (pairC A B p.1 p.2 : ZMod 2)) =
        ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
          (f p.1 + f p.2) :=
      Finset.sum_congr rfl fun p hp => hf p.1 p.2 (Finset.mem_filter.mp hp).2.ne
    rw [hcongr]
    let B0 := Finset.univ.filter fun u : Fin (2 * k + 1) => f u = 0
    let B1 := Finset.univ.filter fun u : Fin (2 * k + 1) => f u = 1
    have hsum_eq :
        (∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
          (f p.1 + f p.2)) = ((B0.card * B1.card : ℕ) : ZMod 2) := by
      have hcard : B0.card * B1.card =
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p =>
            p.1 < p.2 ∧ f p.1 + f p.2 = 1).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij
          (fun p _ => if p.1 < p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [B0, B1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hne : p.1 ≠ p.2 := by intro h; rw [h, hp.2] at hp; exact one_ne_zero hp.1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [if_pos hlt, hlt, hp.1, hp.2]
          · simp [if_neg (not_lt.mpr hgt.le), hgt, hp.1, hp.2]
        · intro p1 hp1 p2 hp2 heq
          simp only [B0, B1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          split_ifs at heq with c1 c2 c2
          · simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 heq.2
          · simp only [Prod.mk.injEq] at heq; exfalso; rw [heq.1, hp2.2] at hp1; exact one_ne_zero hp1.1
          · simp only [Prod.mk.injEq] at heq; exfalso; rw [heq.1, hp2.1] at hp1; exact zero_ne_one hp1.2
          · simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rcases zmod2_eq_zero_or_one (f q.1) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (f q.2) with h2 | h2
          · rw [h1, h2, add_zero] at hq; exact absurd hq.2 zero_ne_one
          · exact ⟨(q.1, q.2), by simp [B0, B1, h1, h2], by simp [hq.1]⟩
          · exact ⟨(q.2, q.1), by simp [B0, B1, h1, h2], by simp [not_lt.mpr hq.1.le]⟩
          · rw [h1, h2] at hq
            have : (1 : ZMod 2) + 1 = 0 := rfl
            rw [this] at hq; exact absurd hq.2 zero_ne_one
      rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hlt : p.1 < p.2
      · rw [if_pos hlt]
        rcases zmod2_eq_zero_or_one (f p.1 + f p.2) with h0 | h1
        · simp [hlt, h0]
        · simp [hlt, h1]
      · simp [hlt]
    rw [hsum_eq]
    have hsum_card : B0.card + B1.card = 2 * k + 1 := by
      have hunion : B0 ∪ B1 = Finset.univ := by
        ext u; simp only [B0, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact zmod2_eq_zero_or_one (f u)
      have hdisj : Disjoint B0 B1 := by
        rw [Finset.disjoint_left]; intro u h0 h1
        simp only [B0, B1, Finset.mem_filter] at h0 h1
        rw [h0.2] at h1; exact zero_ne_one h1.2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hdvd : 2 ∣ B0.card * B1.card := by
      rcases Nat.even_or_odd B0.card with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * B1.card, by rw [hr]; ring⟩
      · have : ∃ s, B1.card = 2 * s := ⟨k - r, by omega⟩
        rcases this with ⟨s, hs⟩
        exact ⟨B0.card * s, by rw [hs]; ring⟩
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr hdvd
  exact (ZMod.natCast_eq_zero_iff _ 2).mp hmod

/-- Main inductive theorem: for every `k ≥ 1`, `4 * k * k ≤ wt A B` on `K_{5, 2*k+1}`. -/
lemma wt_K5_odd : ∀ k : ℕ, 1 ≤ k →
    ∀ (A : Fin 5 → Fin (2 * k + 1) → Fin 5 → ZMod 2)
      (B : Fin 5 → Fin (2 * k + 1) → Fin (2 * k + 1) → ZMod 2),
      4 * k * k ≤ wt A B := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; intro A B; exact wt_K53_ge_four A B
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      -- Step 1: even bound on Fin (2 * m + 2)
      have heven : ∀ (A' : Fin 5 → Fin (2 * m + 2) → Fin 5 → ZMod 2)
          (B' : Fin 5 → Fin (2 * m + 2) → Fin (2 * m + 2) → ZMod 2),
          4 * (m + 1) * m ≤ wt A' B' := by
        intro A' B'
        have hd := wt_double_count_right (m := 5) (n := 2 * m + 1) (L := 4 * m * m)
          (by omega) hih A' B'
        have hmul : (2 * m) * (4 * (m + 1) * m) ≤ (2 * m) * wt A' B' := by
          have : (2 * m + 1 - 1) = 2 * m := by omega
          rw [this] at hd
          nlinarith
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      -- Step 2: odd step on Fin (2 * (m + 1) + 1) = Fin (2 * m + 3)
      set K := m + 1 with hK_def
      intro A B
      have hK2 : 2 ≤ K := by omega
      have hK_sq : 4 ≤ 4 * K * K := by nlinarith
      -- Double count from 2*K to 2*K+1 gives wt A B >= 4*K*K - 2
      have hd := wt_double_count_right (m := 5) (n := 2 * m + 2) (L := 4 * K * m)
        (by omega) heven A B
      by_contra hlt
      have hge2 : 4 * K * K - 2 ≤ wt A B := by
        have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
        rw [hsub] at hd
        by_contra hlt2
        have hle3 : wt A B + 3 ≤ 4 * K * K := by omega
        have h1 : (2 * m + 1) * (wt A B + 3) ≤ (2 * m + 1) * (4 * K * K) :=
          Nat.mul_le_mul_left _ hle3
        have h2 : (2 * m + 2 + 1) * (4 * K * m) + 3 * (2 * m + 1) + 1 =
            (2 * m + 1) * (4 * K * K) + 2 * m := by
          rw [hK_def]; ring
        have h3 : (2 * m + 1) * (wt A B + 3) = (2 * m + 1) * wt A B + 3 * (2 * m + 1) := by ring
        omega
      have hev_wt : 2 ∣ wt A B := even_wt_K5_odd A B
      have hwt_eq : wt A B = 4 * K * K - 2 := by
        rcases hev_wt with ⟨q, hq⟩
        have h2K : 2 ∣ 4 * K * K := ⟨2 * K * K, by ring⟩
        rcases h2K with ⟨p, hp⟩
        omega
      -- Subcase A: no antipodal pair (pairC u v = 0)
      have hpos : ∀ u v : Fin (2 * K + 1), u ≠ v → 1 ≤ pairC A B u v := by
        intro u v huv
        by_contra h0'
        have h0 : pairC A B u v = 0 := by omega
        obtain ⟨A2, B2, hdrop2⟩ := wt_dropTwo (n := 2 * m + 1) A B huv
        have hih2 : 4 * m * m ≤ wt A2 B2 := hih A2 B2
        have htrip : ∀ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v),
            4 ≤ pairC A B u w + pairC A B v w := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have h4 := pairC_triple_ge_four A B huv hw.1.symm hw.2.symm
          omega
        have hcard_rem : ((Finset.univ.filter (· ≠ u)).filter (· ≠ v)).card = 2 * m + 1 := by
          have hcomp : (Finset.univ.filter (· ≠ u)).filter (· ≠ v) =
              (Finset.univ : Finset (Fin (2 * K + 1))) \ {u, v} := by ext w; simp
          rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_pair huv]
          omega
        have hsum4 : 4 * (2 * m + 1) ≤
            ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), (pairC A B u w + pairC A B v w) := by
          calc 4 * (2 * m + 1)
              = ∑ _w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), 4 := by
                rw [Finset.sum_const, hcard_rem, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum htrip
        have h4K : 4 * K * K ≤ wt A B := by
          calc 4 * K * K = 4 * m * m + 4 * (2 * m + 1) := by rw [hK_def]; ring
            _ ≤ wt A2 B2 + ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v),
                (pairC A B u w + pairC A B v w) := Nat.add_le_add hih2 hsum4
            _ = wt A B := by
              rw [hdrop2, h0, add_zero]
              congr 1
        omega
      -- Degree of each vertex u: deg u <= 4 * K - 2
      let deg : Fin (2 * K + 1) → ℕ := fun u => ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v
      have hdeg_le : ∀ u : Fin (2 * K + 1), deg u ≤ 4 * K - 2 := by
        intro u
        have hdu := wt_dropRight_add_deg A B u
        have hdrop_ge : 4 * K * m ≤ wt (dropRightA u A) (dropRightB u B) := heven _ _
        have hdiff : 4 * K * K = 4 * K * m + 4 * K := by rw [hK_def]; ring
        have hsub_eq : 4 * K * K - 2 = 4 * K * m + (4 * K - 2) := by omega
        change ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v ≤ 4 * K - 2
        omega
      have hsum_deg : ∑ u : Fin (2 * K + 1), deg u = 8 * K * K - 4 := by
        have h2 := two_mul_wt_eq_sum_pairC A B
        have h8 : 8 * K * K = 2 * (4 * K * K) := by ring
        have h2sub : 2 * (4 * K * K - 2) = 8 * K * K - 4 := by omega
        change ∑ u : Fin (2 * K + 1), ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v = _
        omega
      have hsum_slack : ∑ u : Fin (2 * K + 1), (4 * K - 2 - deg u) = 2 := by
        have hadd : ∑ u : Fin (2 * K + 1), (4 * K - 2 - deg u) + ∑ u : Fin (2 * K + 1), deg u =
            ∑ _u : Fin (2 * K + 1), (4 * K - 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hdeg_le u)
        have hconst : ∑ _u : Fin (2 * K + 1), (4 * K - 2) = (2 * K + 1) * (4 * K - 2) := by
          simp
        rw [hconst, hsum_deg] at hadd
        have hprod : (2 * K + 1) * (4 * K - 2) = 8 * K * K - 2 := by
          zify [show 2 ≤ 4 * K by omega, show 2 ≤ 8 * K * K by nlinarith]
          ring
        have h84 : 4 ≤ 8 * K * K := by nlinarith
        omega
      -- Parity coloring f with B0.card even and B1.card odd!
      obtain ⟨f0, hf0⟩ := K5_pairC_parity A B
      have hex_f : ∃ f : Fin (2 * K + 1) → ZMod 2,
          (∀ u v, u ≠ v → (pairC A B u v : ZMod 2) = f u + f v) ∧
          Even (Finset.univ.filter fun u : Fin (2 * K + 1) => f u = 0).card := by
        let S0 := Finset.univ.filter fun u : Fin (2 * K + 1) => f0 u = 0
        let S1 := Finset.univ.filter fun u : Fin (2 * K + 1) => f0 u = 1
        have hsum_c : S0.card + S1.card = 2 * K + 1 := by
          have hunion : S0 ∪ S1 = Finset.univ := by
            ext u; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact zmod2_eq_zero_or_one (f0 u)
          have hdisj : Disjoint S0 S1 := by
            rw [Finset.disjoint_left]; intro u h0 h1
            simp only [S0, S1, Finset.mem_filter] at h0 h1
            rw [h0.2] at h1; exact zero_ne_one h1.2
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        rcases Nat.even_or_odd S0.card with hev | hodd
        · exact ⟨f0, hf0, hev⟩
        · refine ⟨fun u => 1 + f0 u, fun u v huv => ?_, ?_⟩
          · rw [hf0 u v huv]
            have h11 : (1 : ZMod 2) + f0 u + (1 + f0 v) = f0 u + f0 v + 2 := by ring
            rw [h11, zmod2_two, add_zero]
          · have hEq : (Finset.univ.filter fun u : Fin (2 * K + 1) => 1 + f0 u = 0) = S1 := by
              ext u; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases zmod2_eq_zero_or_one (f0 u) with h0 | h1
              · rw [h0, add_zero]; constructor
                · intro h; exact absurd h one_ne_zero
                · intro h; exact absurd h zero_ne_one
              · rw [h1]; constructor <;> intro _ <;> rfl
            rw [hEq]
            rcases hodd with ⟨r, hr⟩
            exact ⟨K - r, by omega⟩
      obtain ⟨f, hf, hB0_even⟩ := hex_f
      let B0 := Finset.univ.filter fun u : Fin (2 * K + 1) => f u = 0
      let B1 := Finset.univ.filter fun u : Fin (2 * K + 1) => f u = 1
      have hB_sum : B0.card + B1.card = 2 * K + 1 := by
        have hunion : B0 ∪ B1 = Finset.univ := by
          ext u; simp only [B0, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact zmod2_eq_zero_or_one (f u)
        have hdisj : Disjoint B0 B1 := by
          rw [Finset.disjoint_left]; intro u h0 h1
          simp only [B0, B1, Finset.mem_filter] at h0 h1
          rw [h0.2] at h1; exact zero_ne_one h1.2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      -- Same-part pairs have pairC >= 2!
      have hsame_ge2 : ∀ u v : Fin (2 * K + 1), u ≠ v → f u = f v → 2 ≤ pairC A B u v := by
        intro u v huv hfeq
        have h1 := hpos u v huv
        have hmod : (pairC A B u v : ZMod 2) = 0 := by
          rw [hf u v huv, hfeq]; exact zmod2_add_self _
        have hdvd : 2 ∣ pairC A B u v := (ZMod.natCast_eq_zero_iff _ 2).mp hmod
        rcases hdvd with ⟨q, hq⟩; omega
      -- Every u in B0 has odd deg u, hence 1 <= 4*K - 2 - deg u!
      have hB0_slack : ∀ u ∈ B0, 1 ≤ 4 * K - 2 - deg u := by
        intro u hu
        have hfu : f u = 0 := (Finset.mem_filter.mp hu).2
        have hdeg_mod : (deg u : ZMod 2) = 1 := by
          dsimp only [deg]
          rw [Nat.cast_sum]
          have hcongr : ∑ v ∈ Finset.univ.filter (· ≠ u), (pairC A B u v : ZMod 2) =
              ∑ v ∈ Finset.univ.filter (· ≠ u), f v :=
            Finset.sum_congr rfl fun v hv => by
              rw [hf u v (Finset.mem_filter.mp hv).2.symm, hfu, zero_add]
          rw [hcongr]
          have hfilt : ∑ v ∈ Finset.univ.filter (· ≠ u), f v = (B1.card : ZMod 2) := by
            have hsub : B1 ⊆ Finset.univ.filter (· ≠ u) := by
              intro v hv; simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              intro hvu; subst hvu; rw [hfu] at hv; exact zero_ne_one hv
            rw [← Finset.sum_subset hsub]
            · have : ∀ v ∈ B1, f v = 1 := fun v hv => (Finset.mem_filter.mp hv).2
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
            · intro v _ hv1
              rcases zmod2_eq_zero_or_one (f v) with h0 | h1
              · exact h0
              · exfalso; exact hv1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
          rw [hfilt]
          rcases hB0_even with ⟨r, hr⟩
          change B0.card = r + r at hr
          have hB1_odd : B1.card = 2 * (K - r) + 1 := by omega
          rw [hB1_odd]; push_cast; linear_combination zmod2_two * ((K - r : ℕ) : ZMod 2)
        have hodd_deg : ¬ (2 ∣ deg u) := by
          intro hdvd
          have : (deg u : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr hdvd
          rw [hdeg_mod] at this; exact one_ne_zero this
        have hle := hdeg_le u
        omega
      have hB0_le2 : B0.card ≤ 2 := by
        calc B0.card = ∑ _u ∈ B0, 1 := by simp
          _ ≤ ∑ u ∈ B0, (4 * K - 2 - deg u) := Finset.sum_le_sum hB0_slack
          _ ≤ ∑ u : Fin (2 * K + 1), (4 * K - 2 - deg u) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 := hsum_slack
      rcases hB0_even with ⟨r, hr⟩
      change B0.card = r + r at hr
      have hr_cases : B0.card = 0 ∨ B0.card = 2 := by omega
      rcases hr_cases with hB0_0 | hB0_2
      · -- Case B0.card = 0: all pairs >= 2!
        have hall1 : ∀ u : Fin (2 * K + 1), f u = 1 := by
          intro u
          rcases zmod2_eq_zero_or_one (f u) with h0 | h1
          · exfalso
            have hm : u ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0⟩
            rw [Finset.card_eq_zero.mp hB0_0] at hm; exact Finset.notMem_empty _ hm
          · exact h1
        have hdeg_ge : ∀ u : Fin (2 * K + 1), 4 * K ≤ deg u := by
          intro u
          have hc : (Finset.univ.filter (· ≠ u)).card = 2 * K := by
            have : Finset.univ.filter (· ≠ u) = Finset.univ.erase u := by ext v; simp
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
            omega
          calc 4 * K = ∑ _v ∈ Finset.univ.filter (· ≠ u), 2 := by
                rw [Finset.sum_const, hc, smul_eq_mul]; omega
            _ ≤ ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v :=
                Finset.sum_le_sum fun v hv => hsame_ge2 u v (Finset.mem_filter.mp hv).2.symm (by rw [hall1 u, hall1 v])
        have h0' := hdeg_ge ⟨0, by omega⟩
        have h1' := hdeg_le ⟨0, by omega⟩
        omega
      · -- Case B0.card = 2: B0 = {u1, u2}, B1.card = 2*K - 1!
        obtain ⟨u1, u2, hu12, hB0_eq⟩ := Finset.card_eq_two.mp hB0_2
        have hu1_B0 : u1 ∈ B0 := by rw [hB0_eq]; simp
        have hu2_B0 : u2 ∈ B0 := by rw [hB0_eq]; simp
        have hfu1 : f u1 = 0 := (Finset.mem_filter.mp hu1_B0).2
        have hfu2 : f u2 = 0 := (Finset.mem_filter.mp hu2_B0).2
        -- Zero slack on B1 and slack=1 on u1, u2!
        have hslack_u12 : (4 * K - 2 - deg u1) + (4 * K - 2 - deg u2) = 2 := by
          have hge : 2 ≤ (4 * K - 2 - deg u1) + (4 * K - 2 - deg u2) := by
            have := hB0_slack u1 hu1_B0; have := hB0_slack u2 hu2_B0; omega
          have hle : (4 * K - 2 - deg u1) + (4 * K - 2 - deg u2) ≤ 2 := by
            calc (4 * K - 2 - deg u1) + (4 * K - 2 - deg u2)
                = ∑ u ∈ B0, (4 * K - 2 - deg u) := by rw [hB0_eq, Finset.sum_pair hu12]
              _ ≤ ∑ u : Fin (2 * K + 1), (4 * K - 2 - deg u) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              _ = 2 := hsum_slack
          omega
        have hdeg_u1 : deg u1 = 4 * K - 3 := by
          have := hB0_slack u1 hu1_B0; have := hB0_slack u2 hu2_B0; have := hdeg_le u1; omega
        have hdeg_B1 : ∀ w ∈ B1, deg w = 4 * K - 2 := by
          intro w hw
          have hdisj : Disjoint B0 B1 := by
            rw [Finset.disjoint_left]; intro u h0 h1
            simp only [B0, B1, Finset.mem_filter] at h0 h1
            rw [h0.2] at h1; exact zero_ne_one h1.2
          have hw_not_B0 : w ∉ B0 := Finset.disjoint_right.mp hdisj hw
          have hsub : insert w B0 ⊆ Finset.univ := Finset.subset_univ _
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => 4 * K - 2 - deg u)
            hsub fun _ _ _ => Nat.zero_le _
          rw [Finset.sum_insert hw_not_B0, hB0_eq, Finset.sum_pair hu12, hsum_slack] at hsum_le
          have := hdeg_le w
          omega
        -- Zero slack forces pairC u1 w = 1, pairC u2 w = 1, pairC w w' = 2 for all w, w' in B1!
        have hB1_ne : ∀ w ∈ B1, w ≠ u1 ∧ w ≠ u2 := by
          intro w hw
          have hfw : f w = 1 := (Finset.mem_filter.mp hw).2
          exact ⟨fun h => by rw [h, hfu1] at hfw; exact zero_ne_one hfw,
                 fun h => by rw [h, hfu2] at hfw; exact zero_ne_one hfw⟩
        have hB1_exact : ∀ w ∈ B1, pairC A B u1 w = 1 ∧ pairC A B u2 w = 1 ∧
            ∀ w' ∈ B1, w' ≠ w → pairC A B w w' = 2 := by
          intro w hw
          have hfw : f w = 1 := (Finset.mem_filter.mp hw).2
          obtain ⟨hwu1, hwu2⟩ := hB1_ne w hw
          have hpart : Finset.univ.filter (· ≠ w) = insert u1 (insert u2 (B1.erase w)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase, B1]
            constructor
            · intro hxw
              rcases zmod2_eq_zero_or_one (f x) with h0 | h1
              · have hxB0 : x ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩
                rw [hB0_eq, Finset.mem_insert, Finset.mem_singleton] at hxB0
                rcases hxB0 with rfl | rfl
                · left; rfl
                · right; left; rfl
              · right; right; exact ⟨hxw, h1⟩
            · rintro (rfl | rfl | ⟨hxw, _⟩)
              · exact hwu1.symm
              · exact hwu2.symm
              · exact hxw
          have hdeg_split : deg w = pairC A B w u1 + pairC A B w u2 +
              ∑ w' ∈ B1.erase w, pairC A B w w' := by
            dsimp only [deg]
            rw [hpart, Finset.sum_insert (by simp [hu12, B1, hfu1]),
                Finset.sum_insert (by simp [B1, hfu2])]
            omega
          have h1 : 1 ≤ pairC A B w u1 := hpos w u1 hwu1
          have h2 : 1 ≤ pairC A B w u2 := hpos w u2 hwu2
          have hge2 : ∀ w' ∈ B1.erase w, 2 ≤ pairC A B w w' := by
            intro w' hw'
            simp only [Finset.mem_erase] at hw'
            exact hsame_ge2 w w' hw'.1.symm (hfw.trans (Finset.mem_filter.mp hw'.2).2.symm)
          have hcard_er : (B1.erase w).card = 2 * K - 2 := by
            rw [Finset.card_erase_of_mem hw]; omega
          have hsum_ge : 2 * (2 * K - 2) ≤ ∑ w' ∈ B1.erase w, pairC A B w w' := by
            calc 2 * (2 * K - 2) = ∑ _w' ∈ B1.erase w, 2 := by
                  rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_comm]
              _ ≤ ∑ w' ∈ B1.erase w, pairC A B w w' := Finset.sum_le_sum hge2
          have hdw := hdeg_B1 w hw
          have hu1_eq : pairC A B u1 w = 1 := by rw [pairC_comm]; omega
          have hu2_eq : pairC A B u2 w = 1 := by rw [pairC_comm]; omega
          have hsum_eq : ∑ w' ∈ B1.erase w, pairC A B w w' = 2 * (2 * K - 2) := by omega
          refine ⟨hu1_eq, hu2_eq, fun w' hw' hne => ?_⟩
          have hw'_mem : w' ∈ B1.erase w := Finset.mem_erase.mpr ⟨hne, hw'⟩
          have hle2 : pairC A B w w' ≤ 2 := by
            by_contra hgt2
            have h3 : 3 ≤ pairC A B w w' := by omega
            have hrest : 2 * (2 * K - 3) ≤ ∑ x ∈ (B1.erase w).erase w', pairC A B w x := by
              have hcer : ((B1.erase w).erase w').card = 2 * K - 3 := by
                rw [Finset.card_erase_of_mem hw'_mem, hcard_er]; omega
              calc 2 * (2 * K - 3) = ∑ _x ∈ (B1.erase w).erase w', 2 := by
                    rw [Finset.sum_const, hcer, smul_eq_mul, mul_comm]
                _ ≤ _ := Finset.sum_le_sum fun x hx => hge2 x (Finset.mem_of_mem_erase hx)
            have hadd := Finset.add_sum_erase (B1.erase w) (fun x => pairC A B w x) hw'_mem
            omega
          have := hge2 w' hw'_mem
          omega
        -- Also compute pairC u1 u2 = 2 * K - 2
        have hpu12 : pairC A B u1 u2 = 2 * K - 2 := by
          have hpart : Finset.univ.filter (· ≠ u1) = insert u2 B1 := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, B1]
            constructor
            · intro hxu1
              rcases zmod2_eq_zero_or_one (f x) with h0 | h1
              · have hxB0 : x ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩
                rw [hB0_eq, Finset.mem_insert, Finset.mem_singleton] at hxB0
                rcases hxB0 with rfl | rfl
                · exact absurd rfl hxu1
                · left; rfl
              · right; exact h1
            · rintro (rfl | h1)
              · exact hu12.symm
              · intro h; rw [h, hfu1] at h1; exact zero_ne_one h1
          have hsum1 : ∑ w ∈ B1, pairC A B u1 w = B1.card := by
            calc ∑ w ∈ B1, pairC A B u1 w = ∑ _w ∈ B1, 1 :=
                  Finset.sum_congr rfl fun w hw => (hB1_exact w hw).1
              _ = B1.card := by simp
          have hdu1 : deg u1 = pairC A B u1 u2 + B1.card := by
            dsimp only [deg]
            rw [hpart, Finset.sum_insert (by simp [B1, hfu2]), hsum1]
          omega
        -- Extract unique crossed edges e1(w) for (u1, w) and e2(w) for (u2, w)!
        have hex1 : ∀ w : Fin (2 * K + 1), w ∈ B1 → ∃ e ∈ E5,
            (∀ a b : Fin 5, a ≠ b → edgeH A B u1 w s(a, b) = if s(a, b) = e then 1 else 0) ∧
            (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e → X A B a b u1 w = 0) :=
          fun w hw => pairC_eq_one_spec A B (hB1_exact w hw).1
        have hex2 : ∀ w : Fin (2 * K + 1), w ∈ B1 → ∃ e ∈ E5,
            (∀ a b : Fin 5, a ≠ b → edgeH A B u2 w s(a, b) = if s(a, b) = e then 1 else 0) ∧
            (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e → X A B a b u2 w = 0) :=
          fun w hw => pairC_eq_one_spec A B (hB1_exact w hw).2.1
        let e1 : Fin (2 * K + 1) → Sym2 (Fin 5) := fun w =>
          if hw : w ∈ B1 then (hex1 w hw).choose else s(0, 1)
        let e2 : Fin (2 * K + 1) → Sym2 (Fin 5) := fun w =>
          if hw : w ∈ B1 then (hex2 w hw).choose else s(0, 1)
        have he1_spec : ∀ w (hw : w ∈ B1), e1 w ∈ E5 ∧
            (∀ a b : Fin 5, a ≠ b → edgeH A B u1 w s(a, b) = if s(a, b) = e1 w then 1 else 0) ∧
            (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e1 w → X A B a b u1 w = 0) := by
          intro w hw; simp only [e1, dif_pos hw]; exact (hex1 w hw).choose_spec
        have he2_spec : ∀ w (hw : w ∈ B1), e2 w ∈ E5 ∧
            (∀ a b : Fin 5, a ≠ b → edgeH A B u2 w s(a, b) = if s(a, b) = e2 w then 1 else 0) ∧
            (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e2 w → X A B a b u2 w = 0) := by
          intro w hw; simp only [e2, dif_pos hw]; exact (hex2 w hw).choose_spec
        -- e1 is injective on B1!
        have he1_inj : Set.InjOn e1 (B1 : Set _) := by
          intro w1 hw1 w2 hw2 heq
          by_contra hne
          have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
              edgeH A B w1 w2 s(a, b) + edgeH A B w1 w2 s(b, c) + edgeH A B w1 w2 s(a, c) = 1 := by
            intro a b c hab hac hbc
            have ht := triSum_edgeH A B (hB1_ne w1 hw1).1.symm (hB1_ne w2 hw2).1.symm hne hab hac hbc
            rw [(he1_spec w1 hw1).2.1 a b hab, (he1_spec w1 hw1).2.1 b c hbc, (he1_spec w1 hw1).2.1 a c hac,
                (he1_spec w2 hw2).2.1 a b hab, (he1_spec w2 hw2).2.1 b c hbc, (he1_spec w2 hw2).2.1 a c hac,
                heq] at ht
            linear_combination ht - zmod2_two *
              ((if s(a, b) = e1 w2 then 1 else 0) + (if s(b, c) = e1 w2 then 1 else 0) +
               (if s(a, c) = e1 w2 then 1 else 0))
          have hge4 := (odd_triSum_card_ge_four (edgeH A B w1 w2) htri).1
          have hle2 : (supp5 (edgeH A B w1 w2)).card ≤ 2 := by
            calc (supp5 (edgeH A B w1 w2)).card ≤ pairC A B w1 w2 := card_supp5_edgeH_le_pairC A B w1 w2
              _ = 2 := (hB1_exact w1 hw1).2.2 w2 hw2 (Ne.symm hne)
          omega
        -- Helper to kill a 3-star in B1.image e1!
        have hkill_claw : ∀ a0 a1 a2 a3 a4 : Fin 5,
            a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 →
            a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
            s(a0, a1) ∈ B1.image e1 → s(a0, a2) ∈ B1.image e1 → s(a0, a3) ∈ B1.image e1 → False := by
          intro a0 a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 m1 m2 m3
          rw [Finset.mem_image] at m1 m2 m3
          obtain ⟨w1, hw1, he1⟩ := m1
          obtain ⟨w2, hw2, he2⟩ := m2
          obtain ⟨w3, hw3, he3⟩ := m3
          have hw12 : w1 ≠ w2 := fun h => by
            subst h; rw [he1] at he2; simp [Sym2.eq_iff, h12, h02] at he2
          have hw13 : w1 ≠ w3 := fun h => by
            subst h; rw [he1] at he3; simp [Sym2.eq_iff, h13, h03] at he3
          have hw23 : w2 ≠ w3 := fun h => by
            subst h; rw [he2] at he3; simp [Sym2.eq_iff, h23, h03] at he3
          have s1 := he1_spec w1 hw1; rw [he1] at s1
          have s2 := he1_spec w2 hw2; rw [he2] at s2
          have s3 := he1_spec w3 hw3; rw [he3] at s3
          exact no_three_star A B (hB1_ne w1 hw1).1.symm (hB1_ne w2 hw2).1.symm (hB1_ne w3 hw3).1.symm
            hw12 hw13 hw23 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
            s1.2.1 s1.2.2 s2.2.1 s2.2.2 s3.2.1 s3.2.2
            ((hB1_exact w1 hw1).2.2 w2 hw2 hw12.symm)
            ((hB1_exact w1 hw1).2.2 w3 hw3 hw13.symm)
            ((hB1_exact w2 hw2).2.2 w3 hw3 hw23.symm)
        -- Split K >= 3 vs K = 2!
        by_cases hK3 : 3 ≤ K
        · have himg_card : 5 ≤ (B1.image e1).card := by
            rw [Finset.card_image_of_injOn he1_inj]; omega
          have himg_sub : B1.image e1 ⊆ E5 := by
            intro e he; rw [Finset.mem_image] at he; obtain ⟨w, hw, rfl⟩ := he; exact (he1_spec w hw).1
          rcases graph5_has_claw_or_P3_edge (B1.image e1) himg_sub himg_card with hclaw | hp3
          · obtain ⟨a0, a1, a2, a3, a4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, m1, m2, m3⟩ := hclaw
            exact hkill_claw a0 a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 m1 m2 m3
          · obtain ⟨a0, a1, a2, a3, a4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, m1, m2, m3⟩ := hp3
            rw [Finset.mem_image] at m1 m2 m3
            obtain ⟨w1, hw1, he1⟩ := m1
            obtain ⟨w2, hw2, he2⟩ := m2
            obtain ⟨w4, hw4, he4⟩ := m3
            have hw12 : w1 ≠ w2 := fun h => by
              subst h; rw [he1] at he2; simp [Sym2.eq_iff, h01, h02] at he2
            have hw14 : w1 ≠ w4 := fun h => by
              subst h; rw [he1] at he4; simp [Sym2.eq_iff, h03, h04] at he4
            have hw24 : w2 ≠ w4 := fun h => by
              subst h; rw [he2] at he4; simp [Sym2.eq_iff, h13, h14] at he4
            have s1 := he1_spec w1 hw1; rw [he1] at s1
            have s2 := he1_spec w2 hw2; rw [he2] at s2
            have s4 := he1_spec w4 hw4; rw [he4] at s4
            exact no_P3_plus_edge A B (hB1_ne w1 hw1).1.symm (hB1_ne w2 hw2).1.symm (hB1_ne w4 hw4).1.symm
              hw12 hw14 hw24 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
              s1.2.1 s1.2.2 s2.2.1 s2.2.2 s4.2.1 s4.2.2
              ((hB1_exact w1 hw1).2.2 w2 hw2 hw12.symm)
              ((hB1_exact w1 hw1).2.2 w4 hw4 hw14.symm)
              ((hB1_exact w2 hw2).2.2 w4 hw4 hw24.symm)
        · -- K = 2: B1.card = 3, pairC u1 u2 = 2 -> all three e1(w) share a vertex v (3-star)!
          have hK_eq2 : K = 2 := by omega
          have hB1_3 : B1.card = 3 := by omega
          have hpu12_2 : pairC A B u1 u2 = 2 := by omega
          -- First: e1 w ≠ e2 w for all w in B1!
          have he1_ne_e2 : ∀ w ∈ B1, e1 w ≠ e2 w := by
            intro w hw heq
            have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
                edgeH A B u1 u2 s(a, b) + edgeH A B u1 u2 s(b, c) + edgeH A B u1 u2 s(a, c) = 1 := by
              intro a b c hab hac hbc
              have ht := triSum_edgeH A B hu12 (hB1_ne w hw).1.symm (hB1_ne w hw).2.symm hab hac hbc
              rw [(he1_spec w hw).2.1 a b hab, (he1_spec w hw).2.1 b c hbc, (he1_spec w hw).2.1 a c hac,
                  (he2_spec w hw).2.1 a b hab, (he2_spec w hw).2.1 b c hbc, (he2_spec w hw).2.1 a c hac,
                  heq] at ht
              linear_combination ht - zmod2_two *
                ((if s(a, b) = e2 w then 1 else 0) + (if s(b, c) = e2 w then 1 else 0) +
                 (if s(a, c) = e2 w then 1 else 0))
            have hge4 := (odd_triSum_card_ge_four (edgeH A B u1 u2) htri).1
            have hle2 : (supp5 (edgeH A B u1 u2)).card ≤ 2 := by
              calc (supp5 (edgeH A B u1 u2)).card ≤ pairC A B u1 u2 := card_supp5_edgeH_le_pairC A B u1 u2
                _ = 2 := hpu12_2
            omega
          -- For any w, w' in B1, either {e1 w, e2 w} = {e1 w', e2 w'} or their union is a 4-star at some v!
          have hpair_cut : ∀ w ∈ B1, ∀ w' ∈ B1,
              ({e1 w, e2 w} : Finset (Sym2 (Fin 5))) = {e1 w', e2 w'} ∨
              ∃ v : Fin 5, ∀ x y : Fin 5, x ≠ y →
                (s(x, y) ∈ ({e1 w, e2 w, e1 w', e2 w'} : Finset (Sym2 (Fin 5))) ↔ x = v ∨ y = v) := by
            intro w hw w' hw'
            let h : Sym2 (Fin 5) → ZMod 2 := fun e =>
              (if e = e1 w then 1 else 0) + (if e = e2 w then 1 else 0) +
              (if e = e1 w' then 1 else 0) + (if e = e2 w' then 1 else 0)
            have htri0 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
                h s(a, b) + h s(b, c) + h s(a, c) = 0 := by
              intro a b c hab hac hbc
              have ht1 := triSum_edgeH A B hu12 (hB1_ne w hw).1.symm (hB1_ne w hw).2.symm hab hac hbc
              have ht2 := triSum_edgeH A B hu12 (hB1_ne w' hw').1.symm (hB1_ne w' hw').2.symm hab hac hbc
              rw [(he1_spec w hw).2.1 a b hab, (he1_spec w hw).2.1 b c hbc, (he1_spec w hw).2.1 a c hac,
                  (he2_spec w hw).2.1 a b hab, (he2_spec w hw).2.1 b c hbc, (he2_spec w hw).2.1 a c hac] at ht1
              rw [(he1_spec w' hw').2.1 a b hab, (he1_spec w' hw').2.1 b c hbc, (he1_spec w' hw').2.1 a c hac,
                  (he2_spec w' hw').2.1 a b hab, (he2_spec w' hw').2.1 b c hbc, (he2_spec w' hw').2.1 a c hac] at ht2
              dsimp only [h]
              linear_combination ht1 + ht2 - zmod2_two *
                (edgeH A B u1 u2 s(a, b) + edgeH A B u1 u2 s(b, c) + edgeH A B u1 u2 s(a, c)) + zmod2_two
            have hsub4 : supp5 h ⊆ {e1 w, e2 w, e1 w', e2 w'} := by
              intro e he
              simp only [supp5, h, Finset.mem_filter] at he
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_contra hnot
              push Not at hnot
              rcases hnot with ⟨h1, h2, h3, h4⟩
              simp [h1, h2, h3, h4] at he
            have hle4 : (supp5 h).card ≤ 4 := by
              calc (supp5 h).card ≤ ({e1 w, e2 w, e1 w', e2 w'} : Finset _).card := Finset.card_le_card hsub4
                _ ≤ 4 := by
                  calc ({e1 w, e2 w, e1 w', e2 w'} : Finset _).card
                      ≤ ({e2 w, e1 w', e2 w'} : Finset _).card + 1 := Finset.card_insert_le _ _
                    _ ≤ (({e1 w', e2 w'} : Finset _).card + 1) + 1 := by linarith [Finset.card_insert_le (e2 w) {e1 w', e2 w'}]
                    _ ≤ (2 + 1) + 1 := by linarith [Finset.card_le_two (a := e1 w') (b := e2 w')]
                    _ = 4 := rfl
            rcases even_triSum_supp_cases h htri0 with h0 | ⟨h4, v, hv⟩ | h6
            · left
              have hhe0 : ∀ e ∈ E5, h e = 0 := by
                intro e he
                rcases zmod2_eq_zero_or_one (h e) with hz | h1
                · exact hz
                · exfalso
                  have hm : e ∈ supp5 h := Finset.mem_filter.mpr ⟨he, h1⟩
                  rw [Finset.card_eq_zero.mp h0] at hm; exact Finset.notMem_empty _ hm
              ext e
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · have hz := hhe0 (e1 w) (he1_spec w hw).1
                  dsimp only [h] at hz
                  rw [if_pos rfl, if_neg (he1_ne_e2 w hw)] at hz
                  by_contra hnot; push Not at hnot
                  rw [if_neg hnot.1, if_neg hnot.2] at hz; norm_num at hz
                · have hz := hhe0 (e2 w) (he2_spec w hw).1
                  dsimp only [h] at hz
                  rw [if_neg (he1_ne_e2 w hw).symm, if_pos rfl] at hz
                  by_contra hnot; push Not at hnot
                  rw [if_neg hnot.1, if_neg hnot.2] at hz; norm_num at hz
              · rintro (rfl | rfl)
                · have hz := hhe0 (e1 w') (he1_spec w' hw').1
                  dsimp only [h] at hz
                  rw [if_pos rfl, if_neg (he1_ne_e2 w' hw')] at hz
                  by_contra hnot; push Not at hnot
                  rw [if_neg hnot.1, if_neg hnot.2] at hz; norm_num at hz
                · have hz := hhe0 (e2 w') (he2_spec w' hw').1
                  dsimp only [h] at hz
                  rw [if_neg (he1_ne_e2 w' hw').symm, if_pos rfl] at hz
                  by_contra hnot; push Not at hnot
                  rw [if_neg hnot.1, if_neg hnot.2] at hz; norm_num at hz
            · right
              have heq_set : supp5 h = {e1 w, e2 w, e1 w', e2 w'} :=
                Finset.eq_of_subset_of_card_le hsub4 (by
                  calc ({e1 w, e2 w, e1 w', e2 w'} : Finset _).card ≤ 4 := by
                        calc ({e1 w, e2 w, e1 w', e2 w'} : Finset _).card
                            ≤ ({e2 w, e1 w', e2 w'} : Finset _).card + 1 := Finset.card_insert_le _ _
                          _ ≤ (({e1 w', e2 w'} : Finset _).card + 1) + 1 := by linarith [Finset.card_insert_le (e2 w) {e1 w', e2 w'}]
                          _ ≤ (2 + 1) + 1 := by linarith [Finset.card_le_two (a := e1 w') (b := e2 w')]
                          _ = 4 := rfl
                    _ = (supp5 h).card := h4.symm)
              refine ⟨v, fun x y hxy => ?_⟩
              rw [← heq_set]
              simpa [supp5, mem_E5_pair hxy] using hv x y hxy
            · omega
          -- Now obtain the 3 distinct vertices w1, w2, w3 of B1!
          obtain ⟨w1, w2, w3, hw12, hw13, hw23, hB1_eq⟩ := Finset.card_eq_three.mp hB1_3
          have hw1 : w1 ∈ B1 := by rw [hB1_eq]; simp
          have hw2 : w2 ∈ B1 := by rw [hB1_eq]; simp
          have hw3 : w3 ∈ B1 := by rw [hB1_eq]; simp
          -- Since e1 w1, e1 w2, e1 w3 are 3 distinct edges, at least one of w2, w3 has {e1, e2} != {e1 w1, e2 w1}!
          have hne_pair : ({e1 w1, e2 w1} : Finset (Sym2 (Fin 5))) ≠ {e1 w2, e2 w2} ∨
              ({e1 w1, e2 w1} : Finset (Sym2 (Fin 5))) ≠ {e1 w3, e2 w3} := by
            by_contra hboth
            push Not at hboth
            have h2m : e1 w2 ∈ ({e1 w1, e2 w1} : Finset _) := by rw [hboth.1]; simp
            have h3m : e1 w3 ∈ ({e1 w1, e2 w1} : Finset _) := by rw [hboth.2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2m h3m
            have h12 : e1 w1 ≠ e1 w2 := fun h => hw12 (he1_inj hw1 hw2 h)
            have h13 : e1 w1 ≠ e1 w3 := fun h => hw13 (he1_inj hw1 hw3 h)
            have h23 : e1 w2 ≠ e1 w3 := fun h => hw23 (he1_inj hw2 hw3 h)
            rcases h2m with h2a | h2b <;> rcases h3m with h3a | h3b
            · exact h12 h2a.symm
            · exact h12 h2a.symm
            · exact h13 h3a.symm
            · exact h23 (h2b.trans h3b.symm)
          -- Extract common vertex v shared by all three e1 w1, e1 w2, e1 w3!
          have hex_v : ∃ v : Fin 5, v ∈ e1 w1 ∧ v ∈ e1 w2 ∧ v ∈ e1 w3 := by
            have hstep : ∀ wa ∈ B1, ∀ wb ∈ B1,
                ({e1 w1, e2 w1} : Finset (Sym2 (Fin 5))) ≠ {e1 wa, e2 wa} →
                ∃ v : Fin 5, v ∈ e1 w1 ∧ v ∈ e1 wa ∧ v ∈ e1 wb := by
              intro wa hwa wb hwb hneq_a
              rcases hpair_cut w1 hw1 wa hwa with hEq | ⟨v, hv⟩
              · exact absurd hEq hneq_a
              · have hv_mem : ∀ e ∈ ({e1 w1, e2 w1, e1 wa, e2 wa} : Finset (Sym2 (Fin 5))),
                    e ∈ E5 → v ∈ e := by
                  intro e hm heE5
                  induction e using Sym2.ind with
                  | _ x y =>
                    simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at heE5
                    rcases (hv x y heE5).mp hm with rfl | rfl <;> simp
                have hv1 : v ∈ e1 w1 := hv_mem (e1 w1) (by simp) (he1_spec w1 hw1).1
                have hv1' : v ∈ e2 w1 := hv_mem (e2 w1) (by simp) (he2_spec w1 hw1).1
                have hva : v ∈ e1 wa := hv_mem (e1 wa) (by simp) (he1_spec wa hwa).1
                have hvb : v ∈ e1 wb := by
                  rcases hpair_cut w1 hw1 wb hwb with hEqb | ⟨v', hv'⟩
                  · have hm : e1 wb ∈ ({e1 w1, e2 w1} : Finset _) := by rw [hEqb]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h | h
                    · rw [h]; exact hv1
                    · rw [h]; exact hv1'
                  · have hv'_mem : ∀ e ∈ ({e1 w1, e2 w1, e1 wb, e2 wb} : Finset (Sym2 (Fin 5))),
                        e ∈ E5 → v' ∈ e := by
                      intro e hm heE5
                      induction e using Sym2.ind with
                      | _ x y =>
                        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at heE5
                        rcases (hv' x y heE5).mp hm with rfl | rfl <;> simp
                    have hv'1 : v' ∈ e1 w1 := hv'_mem (e1 w1) (by simp) (he1_spec w1 hw1).1
                    have hv'1' : v' ∈ e2 w1 := hv'_mem (e2 w1) (by simp) (he2_spec w1 hw1).1
                    have hv'b : v' ∈ e1 wb := hv'_mem (e1 wb) (by simp) (he1_spec wb hwb).1
                    -- Since e1 w1 ≠ e2 w1 and both contain v and v', we must have v' = v!
                    have hvv' : v' = v := by
                      by_contra hne_v
                      have h1eq : e1 w1 = s(v, v') := by
                        have := (he1_spec w1 hw1).1
                        revert hv1 hv'1 this
                        induction e1 w1 using Sym2.ind with
                        | _ x y =>
                          intro h1 h2 _; simp only [Sym2.mem_iff] at h1 h2
                          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                          · exact absurd rfl hne_v
                          · rfl
                          · exact Sym2.eq_swap
                          · exact absurd rfl hne_v
                      have h2eq : e2 w1 = s(v, v') := by
                        have := (he2_spec w1 hw1).1
                        revert hv1' hv'1' this
                        induction e2 w1 using Sym2.ind with
                        | _ x y =>
                          intro h1 h2 _; simp only [Sym2.mem_iff] at h1 h2
                          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                          · exact absurd rfl hne_v
                          · rfl
                          · exact Sym2.eq_swap
                          · exact absurd rfl hne_v
                      exact he1_ne_e2 w1 hw1 (h1eq.trans h2eq.symm)
                    rw [← hvv']; exact hv'b
                exact ⟨v, hv1, hva, hvb⟩
            rcases hne_pair with h2ne | h3ne
            · exact hstep w2 hw2 w3 hw3 h2ne
            · obtain ⟨v, h1, h3, h2⟩ := hstep w3 hw3 w2 hw2 h3ne
              exact ⟨v, h1, h2, h3⟩
          obtain ⟨v, hv1, hv2, hv3⟩ := hex_v
          have hdecomp : ∀ w ∈ B1, v ∈ e1 w → ∃ a : Fin 5, v ≠ a ∧ e1 w = s(v, a) := by
            intro w hw hvw
            have heE5 := (he1_spec w hw).1
            revert hvw heE5
            induction e1 w using Sym2.ind with
            | _ x y =>
              intro hvw heE5
              simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at heE5
              simp only [Sym2.mem_iff] at hvw
              rcases hvw with rfl | rfl
              · exact ⟨y, heE5, rfl⟩
              · exact ⟨x, Ne.symm heE5, Sym2.eq_swap⟩
          obtain ⟨a1, h01, he1_1⟩ := hdecomp w1 hw1 hv1
          obtain ⟨a2, h02, he1_2⟩ := hdecomp w2 hw2 hv2
          obtain ⟨a3, h03, he1_3⟩ := hdecomp w3 hw3 hv3
          have h12 : a1 ≠ a2 := fun h => hw12 (he1_inj hw1 hw2 (by rw [he1_1, he1_2, h]))
          have h13 : a1 ≠ a3 := fun h => hw13 (he1_inj hw1 hw3 (by rw [he1_1, he1_3, h]))
          have h23 : a2 ≠ a3 := fun h => hw23 (he1_inj hw2 hw3 (by rw [he1_2, he1_3, h]))
          obtain ⟨a4, h04, h14, h24, h34⟩ := fin5_distinct_four v a1 a2 a3 h01 h02 h03 h12 h13 h23
          exact hkill_claw v a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
            (Finset.mem_image.mpr ⟨w1, hw1, he1_1⟩)
            (Finset.mem_image.mpr ⟨w2, hw2, he1_2⟩)
            (Finset.mem_image.mpr ⟨w3, hw3, he1_3⟩)

end OMA.H3Proof

theorem OMAProof.step_H3 : OMA.R_wp_turan_s_brick_factory_problem_R1.H3 := by
  intro n hodd h5
  rcases hodd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hdiv1 : (2 * k + 1) / 2 = k := by omega
  have hdiv2 : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv1, hdiv2]
  exact OMA.H3Proof.cr_ge_of_wt_ge (OMA.H3Proof.wt_K5_odd k hk)

end H3Part

-- ===== Step H2: nonplanarity of K_{3,3}, from the parity lemma of the H3 development =====

theorem OMAProof.step_H2 : OMA.R_wp_turan_s_brick_factory_problem_R1.H2 := by
  exact OMA.H3Proof.cr_ge_of_wt_ge OMA.H3Proof.wt_K33_ge_one

-- ===== Algebraic core of the OpenAI proof (CREDIT: openai/math, Apache-2.0; see the header) =====
-- Verbatim port of the import closure of IndexedMatrixRankSum, HalfOrderInvertibility, DetectorRank and
-- DetectorAnnihilation from lean/OAI/Combinatorics/Crossing (35 files), with two lemma names adapted to
-- this Mathlib version (if_neg, dif_pos).

section OAIPort

-- ---- openai/math lean/OAI/Combinatorics/Crossing/PolynomialKernel.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def Bounded (k : ℕ) (p : PolynomialModule ℝ W) : Prop :=
  ∀ n, k ≤ n → p.coeff n = 0

theorem bounded_zero (k : ℕ) : Bounded k (0 : PolynomialModule ℝ W) := by
  intro n hn
  simp

theorem bounded_mono {k l : ℕ} {p : PolynomialModule ℝ W}
    (hp : Bounded k p) (hkl : k ≤ l) : Bounded l p :=
  fun n hn => hp n (hkl.trans hn)

theorem bounded_add {k : ℕ} {p q : PolynomialModule ℝ W}
    (hp : Bounded k p) (hq : Bounded k q) : Bounded k (p + q) := by
  intro n hn
  simp [hp n hn, hq n hn]

theorem bounded_sub {k : ℕ} {p q : PolynomialModule ℝ W}
    (hp : Bounded k p) (hq : Bounded k q) : Bounded k (p - q) := by
  intro n hn
  change p.coeff n - q.coeff n = 0
  rw [hp n hn, hq n hn, sub_self]

theorem bounded_single {k n : ℕ} (hn : n < k) (w : W) :
    Bounded k (single ℝ n w) := by
  intro j hj
  simp [show n ≠ j by omega]

theorem bounded_zero_iff (p : PolynomialModule ℝ W) : Bounded 0 p ↔ p = 0 := by
  constructor
  · intro h
    ext n
    exact h n (Nat.zero_le n)
  · rintro rfl
    exact bounded_zero 0

def mulRoot (t : ℝ) (p : PolynomialModule ℝ W) : PolynomialModule ℝ W :=
  (Polynomial.X - Polynomial.C t) • p

theorem mulRoot_coeff_zero (t : ℝ) (p : PolynomialModule ℝ W) :
    (mulRoot t p).coeff 0 = -t • p.coeff 0 := by
  unfold mulRoot
  rw [sub_smul]
  change (((Polynomial.X : Polynomial ℝ) • p).coeff 0 -
    (Polynomial.C t • p).coeff 0) = _
  simp [← Polynomial.monomial_one_one_eq_X, ← Polynomial.monomial_zero_left]

theorem mulRoot_coeff_succ (t : ℝ) (p : PolynomialModule ℝ W) (n : ℕ) :
    (mulRoot t p).coeff (n+1) = p.coeff n - t • p.coeff (n+1) := by
  unfold mulRoot
  rw [sub_smul]
  change (((Polynomial.X : Polynomial ℝ) • p).coeff (n+1) -
    (Polynomial.C t • p).coeff (n+1)) = _
  simp [← Polynomial.monomial_one_one_eq_X, ← Polynomial.monomial_zero_left]

theorem eval_mulRoot (t u : ℝ) (p : PolynomialModule ℝ W) :
    eval u (mulRoot t p) = (u-t) • eval u p := by
  simp [mulRoot]

theorem bounded_mulRoot {k : ℕ} {p : PolynomialModule ℝ W}
    (t : ℝ) (hp : Bounded k p) : Bounded (k+1) (mulRoot t p) := by
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [mulRoot_coeff_succ, hp j (by omega), hp (j+1) (by omega)]
  simp

theorem eq_constant_of_bounded_one {p : PolynomialModule ℝ W} (hp : Bounded 1 p) :
    p = single ℝ 0 (p.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [hp (n+1) (by omega)]

theorem exists_mulRoot_of_eval_zero (t : ℝ) (k : ℕ) (p : PolynomialModule ℝ W)
    (hp : Bounded (k+1) p) (he : eval t p = 0) :
    ∃ q, Bounded k q ∧ mulRoot t q = p := by
  induction k generalizing p with
  | zero =>
    have hc := eq_constant_of_bounded_one hp
    have hz : p.coeff 0 = 0 := by
      rw [hc] at he
      simpa only [eval_single, pow_zero, one_smul] using he
    refine ⟨0, bounded_zero 0, ?_⟩
    have hp0 : p = 0 := hc.trans (by rw [hz, single_zero])
    simp [mulRoot, hp0]
  | succ k ih =>
    let q₀ := single ℝ k (p.coeff (k+1))
    have hq₀ : Bounded (k+1) q₀ := bounded_single (by omega) _
    let r := p - mulRoot t q₀
    have hr : Bounded (k+1) r := by
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn'
      · change p.coeff (k+1) - (mulRoot t q₀).coeff (k+1) = 0
        rw [mulRoot_coeff_succ]
        simp [q₀]
      · exact bounded_sub hp (bounded_mulRoot t hq₀) n (by omega)
    have er : eval t r = 0 := by simp [r, eval_mulRoot, he]
    obtain ⟨q, hq, eq⟩ := ih r hr er
    refine ⟨q + q₀, bounded_add (bounded_mono hq (by omega)) hq₀, ?_⟩
    change (Polynomial.X - Polynomial.C t) • (q + q₀) = p
    rw [smul_add]
    change mulRoot t q + mulRoot t q₀ = p
    rw [eq]
    exact sub_add_cancel p _

theorem eq_zero_of_mulRoot_eq_zero (t : ℝ) (k : ℕ) (p : PolynomialModule ℝ W)
    (hp : Bounded k p) (he : mulRoot t p = 0) : p = 0 := by
  induction k with
  | zero => exact (bounded_zero_iff p).mp hp
  | succ k ih =>
    have hc : p.coeff k = 0 := by
      have hh := congrArg (fun q : PolynomialModule ℝ W => q.coeff (k+1)) he
      rw [mulRoot_coeff_succ, hp (k+1) (by omega)] at hh
      simpa using hh
    apply ih
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hn'
    · exact hc
    · exact hp n (by omega)

def mulRootLinear (t : ℝ) : PolynomialModule ℝ W →ₗ[ℝ] PolynomialModule ℝ W where
  toFun := mulRoot t
  map_add' _ _ := smul_add _ _ _
  map_smul' c p := smul_comm _ c p

variable {ι : Type*}

def constrained (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
    (k : ℕ) : Submodule ℝ (PolynomialModule ℝ Z) where
  carrier := {p | Bounded k p ∧ ∀ i, Z.subtype (eval (node i) p) ∈ U i}
  zero_mem' := ⟨bounded_zero k, by simp⟩
  add_mem' := by
    intro p q hp hq
    refine ⟨bounded_add hp.1 hq.1, ?_⟩
    intro i
    simpa using (U i).add_mem (hp.2 i) (hq.2 i)
  smul_mem' := by
    intro c p hp
    refine ⟨?_, ?_⟩
    · intro n hn
      change c • p.coeff n = 0
      rw [hp.1 n hn, smul_zero]
    · intro i
      simpa using (U i).smul_mem c (hp.2 i)

variable (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)

def constrainedEval (k : ℕ) (t : ℝ) : constrained U node Z k →ₗ[ℝ] Z :=
  (eval t).comp (constrained U node Z k).subtype

def toEvalKernel (k : ℕ) (t : ℝ) :
    constrained U node Z k →ₗ[ℝ] LinearMap.ker (constrainedEval U node Z (k+1) t) where
  toFun p := ⟨⟨mulRoot t p.val, bounded_mulRoot t p.property.1, by
    intro i
    have hi := (U i).smul_mem (node i-t) (p.property.2 i)
    simpa only [eval_mulRoot, _root_.map_smul] using hi⟩, by
      change eval t (mulRoot t p.val) = 0
      simp [eval_mulRoot]⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    exact (mulRootLinear t).map_add p.val q.val
  map_smul' c p := by
    apply Subtype.ext
    apply Subtype.ext
    exact (mulRootLinear t).map_smul c p.val

theorem toEvalKernel_injective (k : ℕ) (t : ℝ) :
    Function.Injective (toEvalKernel U node Z k t) := by
  intro p q he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_mulRoot_eq_zero t k (p.val-q.val)
  · exact bounded_sub p.property.1 q.property.1
  · have hh := congrArg (fun r : LinearMap.ker (constrainedEval U node Z (k+1) t) => r.val.val) he
    change mulRoot t p.val = mulRoot t q.val at hh
    change (mulRootLinear t) (p.val-q.val) = 0
    rw [map_sub, show mulRootLinear t p.val = mulRootLinear t q.val from hh, sub_self]

theorem toEvalKernel_surjective (k : ℕ) (t : ℝ) (ht : ∀ i, node i ≠ t) :
    Function.Surjective (toEvalKernel U node Z k t) := by
  intro p
  obtain ⟨q, hq, eq⟩ := exists_mulRoot_of_eval_zero t k p.val.val p.val.property.1 p.property
  have hqU : ∀ i, Z.subtype (eval (node i) q) ∈ U i := by
    intro i
    have hp := p.val.property.2 i
    rw [← eq, eval_mulRoot] at hp
    exact (U i).smul_mem_iff (sub_ne_zero.mpr (ht i)) |>.mp hp
  refine ⟨⟨q, hq, hqU⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact eq

def evalKernelEquiv (k : ℕ) (t : ℝ) (ht : ∀ i, node i ≠ t) :
    constrained U node Z k ≃ₗ[ℝ] LinearMap.ker (constrainedEval U node Z (k+1) t) :=
  LinearEquiv.ofBijective (toEvalKernel U node Z k t)
    ⟨toEvalKernel_injective U node Z k t, toEvalKernel_surjective U node Z k t ht⟩

def constrainedCoefficients (k : ℕ) : constrained U node Z k →ₗ[ℝ] (Fin k → Z) where
  toFun p n := p.val.coeff n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constrainedCoefficients_injective (k : ℕ) :
    Function.Injective (constrainedCoefficients U node Z k) := by
  intro p q he
  apply Subtype.ext
  apply PolynomialModule.ext
  apply Finsupp.ext
  intro n
  by_cases hn : n < k
  · exact congrFun he ⟨n, hn⟩
  · rw [p.property.1 n (by omega), q.property.1 n (by omega)]

instance constrained_finiteDimensional [FiniteDimensional ℝ W] (k : ℕ) :
    FiniteDimensional ℝ (constrained U node Z k) :=
  FiniteDimensional.of_injective (constrainedCoefficients U node Z k)
    (constrainedCoefficients_injective U node Z k)

def rankIncrement (h : ℕ) : ℕ :=
  Module.finrank ℝ (constrained U node Z (h+1)) - Module.finrank ℝ (constrained U node Z h)

theorem finrank_eval_range [FiniteDimensional ℝ W] (h : ℕ) (t : ℝ)
    (ht : ∀ i, node i ≠ t) :
    Module.finrank ℝ (LinearMap.range (constrainedEval U node Z (h+1) t)) =
      rankIncrement U node Z h := by
  have he := (evalKernelEquiv U node Z h t ht).finrank_eq
  have hr := (constrainedEval U node Z (h+1) t).finrank_range_add_finrank_ker
  unfold rankIncrement
  omega

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/Interpolation.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule
open scoped BigOperators
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {ι : Type*}

theorem bounded_sum (s : Finset ι) (p : ι → PolynomialModule ℝ W) (k : ℕ)
    (hp : ∀ i ∈ s, Bounded k (p i)) : Bounded k (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_zero (W := W) k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bounded_add (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem eq_zero_of_node_roots (node : ι → ℝ) (hn : Function.Injective node)
    (s : Finset ι) (p : PolynomialModule ℝ W) (hp : Bounded s.card p)
    (he : ∀ i ∈ s, eval (node i) p = 0) : p = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => exact (bounded_zero_iff p).mp hp
  | @insert a s ha ih =>
    have hp' : Bounded (s.card+1) p := by simpa [Finset.card_insert_of_notMem ha] using hp
    obtain ⟨q, hq, eq⟩ := exists_mulRoot_of_eval_zero (node a) s.card p hp'
      (he a (Finset.mem_insert_self a s))
    have hqe : ∀ i ∈ s, eval (node i) q = 0 := by
      intro i hi
      have h := he i (Finset.mem_insert_of_mem hi)
      rw [← eq, eval_mulRoot] at h
      have hia : node i - node a ≠ 0 := sub_ne_zero.mpr (fun e => ha (hn e ▸ hi))
      exact (smul_eq_zero.mp h).resolve_left hia
    have hq0 := ih q hq hqe
    rw [← eq, hq0]
    simp [mulRoot]

variable [Fintype ι]
variable (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)

def nodeEvaluation : constrained U node Z (Fintype.card ι) →ₗ[ℝ] (∀ i, ↥(U i ⊓ Z)) where
  toFun p i := ⟨Z.subtype (eval (node i) p.val), p.property.2 i,
    (eval (node i) p.val).property⟩
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

theorem nodeEvaluation_injective (hn : Function.Injective node) :
    Function.Injective (nodeEvaluation U node Z) := by
  intro p q he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_node_roots node hn Finset.univ (p.val-q.val)
  · simpa using bounded_sub p.property.1 q.property.1
  · intro i hi
    rw [map_sub, sub_eq_zero]
    apply Subtype.ext
    exact congrArg (fun x : ↥(U i ⊓ Z) => x.val) (congrFun he i)

def vectorInterpolant (z : ∀ i, ↥(U i ⊓ Z)) : PolynomialModule ℝ Z :=
  by
    classical
    exact ∑ i, Lagrange.basis Finset.univ node i • single ℝ 0 ⟨(z i).val, (z i).property.2⟩

theorem eval_vectorInterpolant (hn : Function.Injective node) (z : ∀ i, ↥(U i ⊓ Z)) (i : ι) :
    eval (node i) (vectorInterpolant U node Z z) = ⟨(z i).val, (z i).property.2⟩ := by
  classical
  simp only [vectorInterpolant, map_sum, eval_smul, eval_single, pow_zero, one_smul]
  rw [Finset.sum_eq_single i]
  · rw [Lagrange.eval_basis_self hn.injOn (Finset.mem_univ i), one_smul]
  · intro j hj hji
    rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), zero_smul]
  · simp

theorem bounded_vectorInterpolant (hn : Function.Injective node) (z : ∀ i, ↥(U i ⊓ Z)) :
    Bounded (Fintype.card ι) (vectorInterpolant U node Z z) := by
  classical
  apply bounded_sum
  intro i hi n hge
  rw [smul_single_apply]
  simp only [Nat.zero_le, ite_true, Nat.sub_zero]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
  · exact zero_smul _ _
  · have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [Lagrange.natDegree_basis hn.injOn hi, Finset.card_univ]
    omega

theorem nodeEvaluation_surjective (hn : Function.Injective node) :
    Function.Surjective (nodeEvaluation U node Z) := by
  intro z
  have hu : ∀ i, Z.subtype (eval (node i) (vectorInterpolant U node Z z)) ∈ U i := by
    intro i
    rw [eval_vectorInterpolant U node Z hn z i]
    exact (z i).property.1
  refine ⟨⟨vectorInterpolant U node Z z, bounded_vectorInterpolant U node Z hn z, hu⟩, ?_⟩
  funext i
  apply Subtype.ext
  exact congrArg Z.subtype (eval_vectorInterpolant U node Z hn z i)

def nodeEvaluationEquiv (hn : Function.Injective node) :
    constrained U node Z (Fintype.card ι) ≃ₗ[ℝ] (∀ i, ↥(U i ⊓ Z)) :=
  LinearEquiv.ofBijective (nodeEvaluation U node Z)
    ⟨nodeEvaluation_injective U node Z hn, nodeEvaluation_surjective U node Z hn⟩

theorem finrank_constrained_zero
    {W : Type*} [AddCommGroup W] [Module ℝ W] {ι : Type*} [Fintype ι]
    (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
    : Module.finrank ℝ (constrained U node Z 0) = 0 := by
  have hz : constrained U node Z 0 = ⊥ := by
    apply le_antisymm _ bot_le
    intro p hp
    exact (Submodule.mem_bot ℝ).mpr ((bounded_zero_iff p).mp hp.1)
  rw [hz]
  simp

theorem constrained_finrank_mono
    {W : Type*} [AddCommGroup W] [Module ℝ W] {ι : Type*} [Fintype ι]
    (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
    [FiniteDimensional ℝ W] :
    Monotone (fun k => Module.finrank ℝ (constrained U node Z k)) := by
  intro k l hkl
  exact Submodule.finrank_mono (fun p hp => ⟨bounded_mono hp.1 hkl, hp.2⟩)

theorem sum_rankIncrement [FiniteDimensional ℝ W] (m : ℕ) :
    ∑ h ∈ Finset.range m, rankIncrement U node Z h =
      Module.finrank ℝ (constrained U node Z m) := by
  unfold rankIncrement
  rw [Finset.sum_range_tsub (constrained_finrank_mono U node Z), finrank_constrained_zero,
    Nat.sub_zero]

theorem interpolation_identity [FiniteDimensional ℝ W] (hn : Function.Injective node) :
    ∑ h ∈ Finset.range (Fintype.card ι), rankIncrement U node Z h =
      ∑ i, Module.finrank ℝ ↥(U i ⊓ Z) := by
  rw [sum_rankIncrement, (nodeEvaluationEquiv U node Z hn).finrank_eq,
    Module.finrank_pi_fintype]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/AdaptedFamily.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Module Submodule
open scoped BigOperators
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem exists_adapted_family (E : ℕ → Submodule ℝ W) (hE : Monotone E) (hzero : E 0 = ⊥)
    (h : ℕ) :
    ∃ (v : Fin (finrank ℝ (E h)) → W) (d : Fin (finrank ℝ (E h)) → ℕ),
      LinearIndependent ℝ v ∧ span ℝ (Set.range v) = E h ∧
      (∀ i, d i < h ∧ v i ∈ E (d i+1)) ∧
      (∑ i, d i) = ∑ e ∈ Finset.range h, e * (finrank ℝ (E (e+1)) - finrank ℝ (E e)) := by
  classical
  induction h with
  | zero =>
    have hd : finrank ℝ (E 0) = 0 := by simp [hzero]
    rw [hd]
    refine ⟨Fin.elim0, Fin.elim0, linearIndependent_empty_type, ?_, ?_, ?_⟩
    · simp [hzero]
    · intro i
      exact Fin.elim0 i
    · simp
  | succ h ih =>
    obtain ⟨v, d, hli, hspan, hmem, hsum⟩ := ih
    obtain ⟨C, hdisj, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq (hE (Nat.le_succ h))
    have hCle : C ≤ E (h+1) := by rw [← hsup]; exact le_sup_right
    have hdim : finrank ℝ (E h) + finrank ℝ C = finrank ℝ (E (h+1)) := by
      have hh := Submodule.finrank_sup_add_finrank_inf_eq (E h) C
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hh
      exact hh.symm
    have hCdim : finrank ℝ C = finrank ℝ (E (h+1)) - finrank ℝ (E h) := by omega
    let b := finBasis ℝ C
    let w : Fin (finrank ℝ C) → W := fun i => C.subtype (b i)
    have hwli : LinearIndependent ℝ w := b.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
    have hwspan : span ℝ (Set.range w) = C := by
      change span ℝ (Set.range (C.subtype ∘ b)) = C
      rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    let v' := Sum.elim v w
    let d' := Sum.elim d (fun _ : Fin (finrank ℝ C) => h)
    have hv' : LinearIndependent ℝ v' :=
      hli.sum_type hwli (by rwa [hspan, hwspan])
    let e : Fin (finrank ℝ (E (h+1))) ≃
        (Fin (finrank ℝ (E h)) ⊕ Fin (finrank ℝ C)) :=
      Fintype.equivOfCardEq (by simp [hdim])
    refine ⟨v' ∘ e, d' ∘ e, hv'.comp e e.injective, ?_, ?_, ?_⟩
    · rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
      change span ℝ (Set.range (Sum.elim v w)) = E (h+1)
      rw [Set.Sum.elim_range, span_union, hspan, hwspan, hsup]
    · intro i
      change d' (e i) < h+1 ∧ v' (e i) ∈ E (d' (e i)+1)
      cases he : e i with
      | inl j =>
        change d j < h+1 ∧ v j ∈ E (d j+1)
        exact ⟨(hmem j).1.trans (Nat.lt_succ_self h), (hmem j).2⟩
      | inr j =>
        change h < h+1 ∧ w j ∈ E (h+1)
        exact ⟨Nat.lt_succ_self h, hCle (b j).property⟩
    · change (∑ i, d' (e i)) = _
      rw [e.sum_comp, Fintype.sum_sum_type, Finset.sum_range_succ]
      change (∑ i, d i) + (∑ _ : Fin (finrank ℝ C), h) = _
      rw [hsum]
      simp [hCdim, Nat.mul_comm]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/PolynomialMinors.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Polynomial
open scoped BigOperators
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem natDegree_det_le_column_sum (M : Matrix κ κ ℝ[X]) (e : κ → ℕ)
    (he : ∀ i j, (M i j).natDegree ≤ e j) :
    M.det.natDegree ≤ ∑ j, e j := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ hσ
  apply (natDegree_smul_le _ _).trans
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => he (σ j) j)

theorem pow_card_dvd_det_of_columns_vanish (M : Matrix κ κ ℝ[X]) (t : ℝ)
    (S : Finset κ) (hv : ∀ j ∈ S, ∀ i, (M i j).eval t = 0) :
    (X - C t)^S.card ∣ M.det := by
  let v : κ → ℝ[X] := fun j => if j ∈ S then X-C t else 1
  let A : Matrix κ κ ℝ[X] := fun i j => if j ∈ S then M i j /ₘ (X-C t) else M i j
  have hM : M = Matrix.of (fun i j => v j * A i j) := by
    funext i j
    by_cases hj : j ∈ S
    · simp only [Matrix.of_apply, v, A, hj, ite_true]
      exact (mul_divByMonic_eq_iff_isRoot.mpr (hv j hj i)).symm
    · simp [v, A, hj]
  have hprod : ∏ j, v j = (X-C t)^S.card := by
    simp [v]
  rw [hM, Matrix.det_mul_row, hprod]
  exact dvd_mul_right _ _

theorem prod_pow_roots_dvd {ι : Type*} [Fintype ι] (node : ι → ℝ)
    (hn : Function.Injective node) (q : ι → ℕ) (p : ℝ[X])
    (hq : ∀ i, (X-C (node i))^(q i) ∣ p) :
    (∏ i, (X-C (node i))^(q i)) ∣ p := by
  apply Fintype.prod_dvd_of_coprime _ hq
  intro i j hij
  exact (pairwise_coprime_X_sub_C hn hij).pow

theorem sum_multiplicities_le_natDegree {ι : Type*} [Fintype ι] (node : ι → ℝ)
    (hn : Function.Injective node) (q : ι → ℕ) (p : ℝ[X]) (hp : p ≠ 0)
    (hq : ∀ i, (X-C (node i))^(q i) ∣ p) :
    ∑ i, q i ≤ p.natDegree := by
  have hd := natDegree_le_of_dvd (prod_pow_roots_dvd node hn q p hq) hp
  rw [natDegree_prod_of_monic] at hd
  · simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using hd
  · intro i hi
    exact (monic_X_sub_C (node i)).pow (q i)

theorem sum_multiplicities_le_column_sum {ι : Type*} [Fintype ι]
    (node : ι → ℝ) (hn : Function.Injective node) (q : ι → ℕ)
    (M : Matrix κ κ ℝ[X]) (e : κ → ℕ) (hM : M.det ≠ 0)
    (he : ∀ i j, (M i j).natDegree ≤ e j)
    (hq : ∀ i, (X-C (node i))^(q i) ∣ M.det) :
    ∑ i, q i ≤ ∑ j, e j :=
  (sum_multiplicities_le_natDegree node hn q M.det hM hq).trans
    (natDegree_det_le_column_sum M e he)

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/RankSpecialization.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Polynomial
open scoped BigOperators
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

theorem exists_row_minor [DecidableEq ν] (A : Matrix μ ν ℝ) (hA : LinearIndependent ℝ A.col) :
    ∃ r : ν → μ, Function.Injective r ∧ (A.submatrix r id).det ≠ 0 := by
  classical
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ A.row
  let : Fintype ι := Fintype.ofInjective a ha
  have hcard : Fintype.card ι = Fintype.card ν := by
    rw [← finrank_span_eq_card hli, hspan, ← A.rank_eq_finrank_span_row,
      A.rank_eq_finrank_span_cols, finrank_span_eq_card hA]
  let e : ν ≃ ι := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hrows : LinearIndependent ℝ (A.submatrix (a ∘ e) id).row := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem exists_rank_minor (A : Matrix μ ν ℝ) :
    ∃ (r : Fin A.rank → μ) (c : Fin A.rank → ν),
      Function.Injective r ∧ Function.Injective c ∧ (A.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ A.col
  let : Fintype ι := Fintype.ofInjective a ha
  have hcard : Fintype.card ι = A.rank := by
    rw [← finrank_span_eq_card hli, hspan, A.rank_eq_finrank_span_cols]
  let e : Fin A.rank ≃ ι := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let c : Fin A.rank → ν := a ∘ e
  have hc : LinearIndependent ℝ (A.submatrix id c).col := hli.comp e e.injective
  obtain ⟨r, hr, hd⟩ := exists_row_minor (A.submatrix id c) hc
  refine ⟨r, c, hr, ha.comp e.injective, ?_⟩
  simpa [Matrix.submatrix_submatrix] using hd

theorem polynomial_rank_specialization (M : Matrix μ ν ℝ[X]) (nodes : Finset ℝ)
    (b : ℕ) (hb : ∀ t ∉ nodes, (M.map (Polynomial.eval t)).rank ≤ b) (t₀ : ℝ) :
    (M.map (Polynomial.eval t₀)).rank ≤ b := by
  classical
  let A := M.map (Polynomial.eval t₀)
  by_contra h
  have hlt : b < A.rank := Nat.lt_of_not_ge h
  obtain ⟨r, c, hr, hc, hd⟩ := exists_rank_minor A
  let P : ℝ[X] := (M.submatrix r c).det
  have evalP (t : ℝ) : P.eval t = ((M.map (Polynomial.eval t)).submatrix r c).det := by
    exact (evalRingHom t).map_det (M.submatrix r c)
  have hP : P ≠ 0 := by
    intro hzero
    apply hd
    change ((M.map (Polynomial.eval t₀)).submatrix r c).det = 0
    rw [← evalP, hzero, eval_zero]
  obtain ⟨t, ht⟩ := (nodes ∪ P.roots.toFinset).exists_notMem
  have htN : t ∉ nodes := fun htn => ht (Finset.mem_union_left _ htn)
  have htP : P.eval t ≠ 0 := by
    intro hz
    exact ht (Finset.mem_union_right _ (by simpa [mem_roots hP] using hz))
  have hm : (((M.map (Polynomial.eval t)).submatrix r c)).rank = A.rank := by
    simpa using Matrix.rank_of_det_ne_zero (show
      ((M.map (Polynomial.eval t)).submatrix r c).det ≠ 0 by rwa [← evalP])
  have hle := Matrix.rank_submatrix_le (M.map (Polynomial.eval t)) r c
  rw [hm] at hle
  exact (not_le_of_gt hlt) (hle.trans (hb t htN))

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/PolynomialCoordinates.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule
open scoped BigOperators
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def scalarPolynomial (f : W →ₗ[ℝ] ℝ) : PolynomialModule ℝ W →ₗ[ℝ] Polynomial ℝ :=
  equivPolynomial.toLinearMap.comp (PolynomialModule.map ℝ f)

theorem scalarPolynomial_coeff (f : W →ₗ[ℝ] ℝ) (p : PolynomialModule ℝ W) (n : ℕ) :
    (scalarPolynomial f p).coeff n = f (p.coeff n) := rfl

theorem scalarPolynomial_eval (f : W →ₗ[ℝ] ℝ) (p : PolynomialModule ℝ W) (t : ℝ) :
    (scalarPolynomial f p).eval t = f (eval t p) := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | single n w =>
    simp [scalarPolynomial, PolynomialModule.map_single, Polynomial.eval_monomial,
      _root_.map_smul, smul_eq_mul, mul_comm]

theorem scalarPolynomial_natDegree_le (f : W →ₗ[ℝ] ℝ) (p : PolynomialModule ℝ W)
    (h : ℕ) (hp : Bounded (h+1) p) : (scalarPolynomial f p).natDegree ≤ h := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [scalarPolynomial_coeff, hp n (by omega), map_zero]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def polynomialColumnMatrix (b : Module.Basis ι ℝ W) (p : κ → PolynomialModule ℝ W) :
    Matrix ι κ (Polynomial ℝ) := fun i j => scalarPolynomial (b.coord i) (p j)

theorem polynomialColumnMatrix_eval
    {W : Type*} [AddCommGroup W] [Module ℝ W] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι ℝ W) (p : κ → PolynomialModule ℝ W)
    (t : ℝ) (i : ι) (j : κ) :
    (polynomialColumnMatrix b p i j).eval t = b.repr (eval t (p j)) i :=
  scalarPolynomial_eval (b.coord i) (p j) t

theorem exists_polynomial_minor (b : Module.Basis ι ℝ W) (p : κ → PolynomialModule ℝ W)
    (d : κ → ℕ) (hp : ∀ j, Bounded (d j+1) (p j)) (t : ℝ)
    (hli : LinearIndependent ℝ (fun j => eval t (p j))) :
    ∃ r : κ → ι, Function.Injective r ∧
      let Δ := ((polynomialColumnMatrix b p).submatrix r id).det
      Δ.eval t ≠ 0 ∧ Δ.natDegree ≤ ∑ j, d j := by
  classical
  let A := (polynomialColumnMatrix b p).map (Polynomial.eval t)
  have hA : LinearIndependent ℝ A.col := by
    have hh := hli.map' b.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr b.equivFun.injective)
    have hcols : A.col = b.equivFun ∘ (fun j => eval t (p j)) := by
      funext j i
      exact polynomialColumnMatrix_eval b p t i j
    rw [hcols]
    exact hh
  obtain ⟨r, hr, hd⟩ := exists_row_minor A hA
  refine ⟨r, hr, ?_, ?_⟩
  · have he := (Polynomial.evalRingHom t).map_det ((polynomialColumnMatrix b p).submatrix r id)
    exact he.trans_ne hd
  · apply natDegree_det_le_column_sum
    intro i j
    exact scalarPolynomial_natDegree_le (b.coord (r i)) (p j) (d j) (hp j)

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/PolynomialFiltration.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule Module Submodule
open scoped BigOperators
variable {W ι : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
variable (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)

def evaluationFiltration (t : ℝ) (k : ℕ) : Submodule ℝ Z :=
  LinearMap.range (constrainedEval U node Z k t)

theorem evaluationFiltration_mono
    {W ι : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
    (t : ℝ) : Monotone (evaluationFiltration U node Z t) := by
  intro k l hkl z hz
  obtain ⟨p, hp⟩ := hz
  exact ⟨⟨p.val, bounded_mono p.property.1 hkl, p.property.2⟩, hp⟩

theorem evaluationFiltration_zero
    {W ι : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
    (t : ℝ) : evaluationFiltration U node Z t 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨p, hp⟩ := hz
  have hp0 : p.val = 0 := (bounded_zero_iff p.val).mp p.property.1
  change eval t p.val = z at hp
  rw [hp0, map_zero] at hp
  exact (Submodule.mem_bot ℝ).mpr hp.symm

def columnIncrement (t : ℝ) (e : ℕ) : ℕ :=
  finrank ℝ (evaluationFiltration U node Z t (e+1)) -
    finrank ℝ (evaluationFiltration U node Z t e)

theorem columnIncrement_zero (t : ℝ) (ht : ∀ i, node i ≠ t) :
    columnIncrement U node Z t 0 = rankIncrement U node Z 0 := by
  rw [columnIncrement, evaluationFiltration_zero U node Z t, finrank_bot, Nat.sub_zero]
  exact finrank_eval_range U node Z 0 t ht

theorem columnIncrement_succ (t : ℝ) (ht : ∀ i, node i ≠ t) (e : ℕ) :
    columnIncrement U node Z t (e+1) = rankIncrement U node Z (e+1) - rankIncrement U node Z e := by
  unfold columnIncrement evaluationFiltration
  rw [finrank_eval_range U node Z (e+1) t ht, finrank_eval_range U node Z e t ht]

theorem sum_columnIncrement (t : ℝ) (m : ℕ) :
    ∑ e ∈ Finset.range m, columnIncrement U node Z t e =
      finrank ℝ (evaluationFiltration U node Z t m) := by
  unfold columnIncrement
  rw [Finset.sum_range_tsub (fun k l hkl => Submodule.finrank_mono
    (evaluationFiltration_mono U node Z t hkl)), evaluationFiltration_zero,
    finrank_bot, Nat.sub_zero]

theorem exists_adapted_polynomials (t : ℝ) (h : ℕ) :
    ∃ (p : Fin (finrank ℝ (evaluationFiltration U node Z t (h+1))) → PolynomialModule ℝ Z)
      (d : Fin (finrank ℝ (evaluationFiltration U node Z t (h+1))) → ℕ),
      (∀ j, p j ∈ constrained U node Z (d j+1) ∧ d j ≤ h) ∧
      LinearIndependent ℝ (fun j => eval t (p j)) ∧
      span ℝ (Set.range (fun j => eval t (p j))) = evaluationFiltration U node Z t (h+1) ∧
      (∑ j, d j) = ∑ e ∈ Finset.range (h+1), e * columnIncrement U node Z t e := by
  obtain ⟨v, d, hli, hspan, hmem, hsum⟩ := exists_adapted_family
    (evaluationFiltration U node Z t) (evaluationFiltration_mono U node Z t)
    (evaluationFiltration_zero U node Z t) (h+1)
  have hex : ∀ i, ∃ p : constrained U node Z (d i+1),
      constrainedEval U node Z (d i+1) t p = v i := fun i => (hmem i).2
  choose p hp using hex
  have hpv : (fun i => eval t (p i).val) = v := funext hp
  refine ⟨fun i => (p i).val, d, ?_, ?_, ?_, hsum⟩
  · intro i
    exact ⟨(p i).property, Nat.le_of_lt_succ (hmem i).1⟩
  · rw [hpv]
    exact hli
  · rw [hpv]
    exact hspan

theorem exists_adapted_minor {κ : Type*} [Fintype κ] (b : Basis κ ℝ Z)
    (t : ℝ) (_ht : ∀ i, node i ≠ t) (h : ℕ) :
    ∃ (p : Fin (finrank ℝ (evaluationFiltration U node Z t (h+1))) → PolynomialModule ℝ Z)
      (d : Fin (finrank ℝ (evaluationFiltration U node Z t (h+1))) → ℕ)
      (r : Fin (finrank ℝ (evaluationFiltration U node Z t (h+1))) → κ),
      (∀ j, p j ∈ constrained U node Z (d j+1) ∧ d j ≤ h) ∧ Function.Injective r ∧
      let Δ := ((polynomialColumnMatrix b p).submatrix r id).det
      Δ.eval t ≠ 0 ∧
      Δ.natDegree ≤ ∑ e ∈ Finset.range (h+1), e * columnIncrement U node Z t e := by
  obtain ⟨p, d, hp, hli, hspan, hsum⟩ := exists_adapted_polynomials U node Z t h
  obtain ⟨r, hr, hd, hdeg⟩ := exists_polynomial_minor b p d (fun j => (hp j).1.1) t hli
  exact ⟨p, d, r, hp, hr, hd, hsum ▸ hdeg⟩

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/EvaluationAmbient.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule Module Submodule
variable {W ι : Type*} [AddCommGroup W] [Module ℝ W]
variable (U : ι → Submodule ℝ W) (node : ι → ℝ)

def constrainedInclusion {Z₁ Z₂ : Submodule ℝ W} (hZ : Z₁ ≤ Z₂) (k : ℕ) :
    constrained U node Z₁ k →ₗ[ℝ] constrained U node Z₂ k where
  toFun p := ⟨PolynomialModule.map ℝ (Submodule.inclusion hZ) p.val, by
    constructor
    · intro n hn
      change Submodule.inclusion hZ (p.val.coeff n) = 0
      rw [p.property.1 n hn, map_zero]
    · intro i
      rw [show eval (node i) (PolynomialModule.map ℝ (Submodule.inclusion hZ) p.val) =
        Submodule.inclusion hZ (eval (node i) p.val) by
          simpa using PolynomialModule.eval_map ℝ (Submodule.inclusion hZ) p.val (node i)]
      exact p.property.2 i⟩
  map_add' p q := Subtype.ext ((PolynomialModule.map ℝ (Submodule.inclusion hZ)).map_add p.val q.val)
  map_smul' c p := Subtype.ext ((PolynomialModule.map ℝ (Submodule.inclusion hZ)).map_smul c p.val)

theorem constrainedInclusion_eval {Z₁ Z₂ : Submodule ℝ W} (hZ : Z₁ ≤ Z₂) (k : ℕ)
    (t : ℝ) (p : constrained U node Z₁ k) :
    Z₂.subtype (eval t (constrainedInclusion U node hZ k p).val) = Z₁.subtype (eval t p.val) := by
  change Z₂.subtype (eval t (PolynomialModule.map ℝ (Submodule.inclusion hZ) p.val)) = _
  rw [show eval t (PolynomialModule.map ℝ (Submodule.inclusion hZ) p.val) =
    Submodule.inclusion hZ (eval t p.val) by
      simpa using PolynomialModule.eval_map ℝ (Submodule.inclusion hZ) p.val t]
  rfl

def ambientEval (Z : Submodule ℝ W) (k : ℕ) (t : ℝ) : constrained U node Z k →ₗ[ℝ] W :=
  Z.subtype.comp (constrainedEval U node Z k t)

def ambientEvalRange (Z : Submodule ℝ W) (k : ℕ) (t : ℝ) : Submodule ℝ W :=
  LinearMap.range (ambientEval U node Z k t)

theorem finrank_ambientEvalRange (Z : Submodule ℝ W) (k : ℕ) (t : ℝ) :
    finrank ℝ (ambientEvalRange U node Z k t) = finrank ℝ (evaluationFiltration U node Z t k) := by
  unfold ambientEvalRange ambientEval evaluationFiltration
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_subtype_eq Z _

theorem finrank_ambientEvalRange_off_node [FiniteDimensional ℝ W]
    (Z : Submodule ℝ W) (h : ℕ) (t : ℝ) (ht : ∀ i, node i ≠ t) :
    finrank ℝ (ambientEvalRange U node Z (h+1) t) = rankIncrement U node Z h := by
  rw [finrank_ambientEvalRange]
  exact finrank_eval_range U node Z h t ht

theorem ambientEvalRange_mono_coeff {Z₁ Z₂ : Submodule ℝ W} (hZ : Z₁ ≤ Z₂) (k : ℕ) (t : ℝ) :
    ambientEvalRange U node Z₁ k t ≤ ambientEvalRange U node Z₂ k t := by
  intro z hz
  obtain ⟨p, hp⟩ := hz
  refine ⟨constrainedInclusion U node hZ k p, ?_⟩
  exact (constrainedInclusion_eval U node hZ k t p).trans hp

theorem ambientEvalRange_le_coeff (Z : Submodule ℝ W) (k : ℕ) (t : ℝ) :
    ambientEvalRange U node Z k t ≤ Z := by
  intro z hz
  obtain ⟨p, rfl⟩ := hz
  exact (eval t p.val).property

theorem ambientEvalRange_at_node_le (Z : Submodule ℝ W) (k : ℕ) (i : ι) :
    ambientEvalRange U node Z k (node i) ≤ U i := by
  intro z hz
  obtain ⟨p, rfl⟩ := hz
  exact p.property.2 i

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/SubspaceProjection.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Module Submodule
variable {W W' : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
variable [AddCommGroup W'] [Module ℝ W']

theorem finrank_map_add_le (f : W →ₗ[ℝ] W') (E T : Submodule ℝ W)
    (hTE : T ≤ E) (hTk : T ≤ LinearMap.ker f) :
    finrank ℝ (E.map f) + finrank ℝ T ≤ finrank ℝ E := by
  let g := f.comp E.subtype
  have hk : T.comap E.subtype ≤ LinearMap.ker g := fun x hx => hTk hx
  have hd := Submodule.finrank_mono hk
  rw [(Submodule.comapSubtypeEquivOfLe hTE).finrank_eq] at hd
  have hr := g.finrank_range_add_finrank_ker
  have he : LinearMap.range g = E.map f := by
    dsimp only [g]
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [he] at hr
  omega

theorem finrank_map_of_disjoint
    {W W' : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup W'] [Module ℝ W']
    (f : W →ₗ[ℝ] W') (E : Submodule ℝ W)
    (hE : Disjoint E (LinearMap.ker f)) : finrank ℝ (E.map f) = finrank ℝ E := by
  let g := f.comp E.subtype
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have hm : x.val ∈ E ⊓ LinearMap.ker f := ⟨x.property, hx⟩
    rw [hE.eq_bot] at hm
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext ((Submodule.mem_bot ℝ).mp hm))
  have hr := LinearMap.finrank_range_of_inj hg
  change finrank ℝ (LinearMap.range (f.comp E.subtype)) = finrank ℝ E at hr
  rw [LinearMap.range_comp, Submodule.range_subtype] at hr
  exact hr

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/PolynomialLinearMatrix.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule Module
variable {V W ι κ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable [Fintype ι] [Fintype κ] [DecidableEq κ]

def polynomialLinearMatrix (bV : Basis κ ℝ V) (bW : Basis ι ℝ W)
    (F : V →ₗ[ℝ] PolynomialModule ℝ W) : Matrix ι κ (Polynomial ℝ) :=
  polynomialColumnMatrix bW (fun j => F (bV j))

theorem polynomialLinearMatrix_eval (bV : Basis κ ℝ V) (bW : Basis ι ℝ W)
    (F : V →ₗ[ℝ] PolynomialModule ℝ W) (t : ℝ) :
    (polynomialLinearMatrix bV bW F).map (Polynomial.eval t) =
      LinearMap.toMatrix bV bW ((eval t).comp F) := by
  funext i j
  rw [LinearMap.toMatrix_apply]
  exact polynomialColumnMatrix_eval bW (fun j => F (bV j)) t i j

theorem polynomialLinearMatrix_rank (bV : Basis κ ℝ V) (bW : Basis ι ℝ W)
    (F : V →ₗ[ℝ] PolynomialModule ℝ W) (t : ℝ) :
    ((polynomialLinearMatrix bV bW F).map (Polynomial.eval t)).rank =
      finrank ℝ (LinearMap.range ((eval t).comp F)) := by
  rw [polynomialLinearMatrix_eval, Matrix.rank_eq_finrank_range_toLin _ bW bV,
    Matrix.toLin_toMatrix]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/NodeRankLoss.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule Module Submodule
variable {W ι : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
variable (U : ι → Submodule ℝ W) (node : ι → ℝ)

theorem off_node_projected_rank (V : Submodule ℝ W) (h : ℕ) (t : ℝ)
    (ht : ∀ i, node i ≠ t) :
    finrank ℝ ((ambientEvalRange U node ⊤ (h+1) t).map V.mkQ) + rankIncrement U node V h ≤
      rankIncrement U node ⊤ h := by
  have hh := finrank_map_add_le V.mkQ
    (ambientEvalRange U node ⊤ (h+1) t) (ambientEvalRange U node V (h+1) t)
    (ambientEvalRange_mono_coeff U node le_top (h+1) t)
    (by rw [Submodule.ker_mkQ]; exact ambientEvalRange_le_coeff U node V (h+1) t)
  rwa [finrank_ambientEvalRange_off_node U node V h t ht,
    finrank_ambientEvalRange_off_node U node ⊤ h t ht] at hh

theorem node_rank_loss [Fintype ι] (V : Submodule ℝ W) (j : ι)
    (hUV : Disjoint (U j) V) (h : ℕ) (tstar : ℝ) (htstar : ∀ i, node i ≠ tstar) :
    finrank ℝ (ambientEvalRange U node ⊤ (h+1) (node j)) + rankIncrement U node V h ≤
      rankIncrement U node ⊤ h := by
  classical
  let bP := finBasis ℝ (constrained U node ⊤ (h+1))
  let bQ := finBasis ℝ (W ⧸ V)
  let f : (⊤ : Submodule ℝ W) →ₗ[ℝ] (W ⧸ V) := V.mkQ.comp (⊤ : Submodule ℝ W).subtype
  let F : constrained U node ⊤ (h+1) →ₗ[ℝ] PolynomialModule ℝ (W ⧸ V) :=
    (PolynomialModule.map ℝ f).comp (constrained U node ⊤ (h+1)).subtype
  let M := polynomialLinearMatrix bP bQ F
  have heval (t : ℝ) : (eval t).comp F = V.mkQ.comp (ambientEval U node ⊤ (h+1) t) := by
    apply LinearMap.ext
    intro p
    change eval t (PolynomialModule.map ℝ f p.val) = f (eval t p.val)
    simpa using PolynomialModule.eval_map ℝ f p.val t
  have hrank (t : ℝ) : (M.map (Polynomial.eval t)).rank =
      finrank ℝ ((ambientEvalRange U node ⊤ (h+1) t).map V.mkQ) := by
    rw [polynomialLinearMatrix_rank, heval, LinearMap.range_comp]
    rfl
  let nodes := Finset.univ.image node
  have hoff (t : ℝ) (ht : t ∉ nodes) : (M.map (Polynomial.eval t)).rank ≤
      rankIncrement U node ⊤ h - rankIncrement U node V h := by
    rw [hrank]
    apply Nat.le_sub_of_add_le
    apply off_node_projected_rank U node V h t
    intro i hi
    exact ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  have hnode := polynomial_rank_specialization M nodes
    (rankIncrement U node ⊤ h - rankIncrement U node V h) hoff (node j)
  rw [hrank] at hnode
  have hdisj : Disjoint (ambientEvalRange U node ⊤ (h+1) (node j)) (LinearMap.ker V.mkQ) := by
    rw [Submodule.ker_mkQ]
    exact hUV.mono_left (ambientEvalRange_at_node_le U node ⊤ (h+1) j)
  rw [finrank_map_of_disjoint V.mkQ _ hdisj] at hnode
  have hmono := Submodule.finrank_mono
    (ambientEvalRange_mono_coeff U node (show V ≤ ⊤ from le_top) (h+1) tstar)
  rw [finrank_ambientEvalRange_off_node U node V h tstar htstar,
    finrank_ambientEvalRange_off_node U node ⊤ h tstar htstar] at hmono
  omega

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/RankMultiplicity.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Polynomial
open scoped BigOperators
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem rank_deficiency_pow_dvd_det (M : Matrix κ κ ℝ[X]) (t : ℝ) :
    (X-C t)^(Fintype.card κ - ((evalRingHom t).mapMatrix M).rank) ∣ M.det := by
  classical
  let E : Matrix κ κ ℝ := (evalRingHom t).mapMatrix M
  obtain ⟨V, U, e, hV, hU, he⟩ := Matrix.exists_rank_normal_form E
  let T : Matrix κ κ ℝ[X] := C.mapMatrix V * M * C.mapMatrix U
  let emb : Fin (Fintype.card κ-E.rank) ↪ κ :=
    ⟨fun i => e.symm (Sum.inr i), fun i j h => Sum.inr_injective (e.symm.injective h)⟩
  let S : Finset κ := Finset.univ.map emb
  have hS : S.card = Fintype.card κ-E.rank := by simp [S]
  have evalC (A : Matrix κ κ ℝ) : (evalRingHom t).mapMatrix (C.mapMatrix A) = A := by
    funext i j
    exact eval_C
  have hT : (evalRingHom t).mapMatrix T = V * E * U := by
    simp only [T, map_mul, evalC]
    rfl
  have hz : ∀ j ∈ S, ∀ i, (T i j).eval t = 0 := by
    intro j hj i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
    change ((evalRingHom t).mapMatrix T) i (emb a) = 0
    rw [hT, he]
    change (Matrix.fromBlocks 1 0 0 0) (e i) (e (e.symm (Sum.inr a))) = 0
    rw [Equiv.apply_symm_apply]
    cases e i <;> rfl
  have hd := pow_card_dvd_det_of_columns_vanish T t S hz
  rw [hS] at hd
  have hdet : T.det = C V.det * M.det * C U.det := by
    dsimp only [T]
    rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det]
  rw [hdet] at hd
  have hu : IsUnit (C U.det : ℝ[X]) := isUnit_C.mpr ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have hv : IsUnit (C V.det : ℝ[X]) := isUnit_C.mpr ((Matrix.isUnit_iff_isUnit_det V).mp hV)
  exact hv.dvd_mul_left.mp (hu.dvd_mul_right.mp hd)

theorem pow_dvd_det_of_rank_le (M : Matrix κ κ ℝ[X]) (t : ℝ) (q : ℕ)
    (hq : q + ((evalRingHom t).mapMatrix M).rank ≤ Fintype.card κ) :
    (X-C t)^q ∣ M.det := by
  apply dvd_trans _ (rank_deficiency_pow_dvd_det M t)
  exact pow_dvd_pow _ (by omega)

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/StageDegreeBound.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule Module Submodule
open scoped BigOperators
variable {W ι : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem polynomial_columns_rank_le {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
    (b : Basis κ ℝ Z) (p : ρ → PolynomialModule ℝ Z) (k : ℕ)
    (hp : ∀ j, p j ∈ constrained U node Z k) (t : ℝ) :
    ((polynomialColumnMatrix b p).map (Polynomial.eval t)).rank ≤
      finrank ℝ (evaluationFiltration U node Z t k) := by
  let A := (polynomialColumnMatrix b p).map (Polynomial.eval t)
  have hcol : A.col = b.equivFun ∘ (fun j => eval t (p j)) := by
    funext j i
    exact polynomialColumnMatrix_eval b p t i j
  have hspan : span ℝ (Set.range (fun j => eval t (p j))) ≤ evaluationFiltration U node Z t k := by
    apply span_le.mpr
    rintro z ⟨j, rfl⟩
    exact ⟨⟨p j, hp j⟩, rfl⟩
  change A.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_cols, hcol, Set.range_comp]
  calc
    _ ≤ finrank ℝ ((evaluationFiltration U node Z t k).map b.equivFun.toLinearMap) := by
      apply Submodule.finrank_mono
      apply span_le.mpr
      rintro z ⟨v, ⟨j, rfl⟩, rfl⟩
      exact ⟨eval t (p j), ⟨⟨p j, hp j⟩, rfl⟩, rfl⟩
    _ = _ := b.equivFun.finrank_map_eq _

theorem stage_degree_bound [Fintype ι] (U V : ι → Submodule ℝ W) (node : ι → ℝ)
    (hn : Function.Injective node) (hUV : ∀ i, Disjoint (U i) (V i))
    (tstar : ℝ) (htstar : ∀ i, node i ≠ tstar) (h : ℕ) :
    (∑ j, rankIncrement U node (V j) h) ≤
      ∑ e ∈ Finset.range (h+1), e * columnIncrement U node ⊤ tstar e := by
  let b := finBasis ℝ (⊤ : Submodule ℝ W)
  obtain ⟨p, d, r, hp, hr, hdt, hdeg⟩ := exists_adapted_minor U node ⊤ b tstar htstar h
  let M := (polynomialColumnMatrix b p).submatrix r id
  have hM : M.det ≠ 0 := by
    intro hz
    apply hdt
    change M.det.eval tstar = 0
    rw [hz, Polynomial.eval_zero]
  have hcard : Fintype.card (Fin (finrank ℝ (evaluationFiltration U node ⊤ tstar (h+1)))) =
      rankIncrement U node ⊤ h := by
    rw [Fintype.card_fin]
    exact finrank_eval_range U node ⊤ h tstar htstar
  have hp' : ∀ j, p j ∈ constrained U node ⊤ (h+1) := by
    intro j
    exact ⟨bounded_mono (hp j).1.1 (Nat.add_le_add_right (hp j).2 1), (hp j).1.2⟩
  have hfactor : ∀ j, (Polynomial.X-Polynomial.C (node j))^(rankIncrement U node (V j) h) ∣ M.det := by
    intro j
    have hnode := node_rank_loss U node (V j) j (hUV j) h tstar htstar
    rw [finrank_ambientEvalRange] at hnode
    have hcols := polynomial_columns_rank_le U node ⊤ b p (h+1) hp' (node j)
    have hminor := Matrix.rank_submatrix_le
      ((polynomialColumnMatrix b p).map (Polynomial.eval (node j))) r id
    have hbound : ((Polynomial.evalRingHom (node j)).mapMatrix M).rank ≤
        finrank ℝ (evaluationFiltration U node ⊤ (node j) (h+1)) :=
      hminor.trans hcols
    apply pow_dvd_det_of_rank_le
    rw [hcard]
    omega
  exact (sum_multiplicities_le_natDegree node hn (fun j => rankIncrement U node (V j) h)
    M.det hM hfactor).trans hdeg

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/DegreeCounting.lean ----
namespace OAI

namespace Zarankiewicz
open scoped BigOperators

theorem triangular_degree_sum (ell : ℕ → ℕ) (m : ℕ) :
    (∑ h ∈ Finset.range m, ∑ e ∈ Finset.range (h+1), e * ell e) =
      ∑ e ∈ Finset.range m, e * (m-e) * ell e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel_left, mul_one]
    have hc : ∀ e ∈ Finset.range m,
        e * (m+1-e) * ell e = e * (m-e) * ell e + e * ell e := by
      intro e he
      have ht : m+1-e = (m-e)+1 := by have := Finset.mem_range.mp he; omega
      rw [ht]
      ring
    simp_rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
    omega

theorem parabola_le_floor (m e : ℕ) (he : e ≤ m) : e * (m-e) ≤ m*m/4 := by
  have hm : ((m-e : ℕ) : ℤ) + (e : ℤ) = (m : ℤ) := by
    exact_mod_cast Nat.sub_add_cancel he
  have hz : (4 : ℤ) * (e : ℤ) * ((m-e : ℕ) : ℤ) ≤ (m : ℤ) * (m : ℤ) := by
    nlinarith [sq_nonneg ((e : ℤ) - ((m-e : ℕ) : ℤ))]
  have hn : 4 * e * (m-e) ≤ m*m := by exact_mod_cast hz
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  nlinarith

theorem total_degree_cost_le (ell : ℕ → ℕ) (m N : ℕ)
    (hell : ∑ e ∈ Finset.range m, ell e ≤ N) :
    (∑ h ∈ Finset.range m, ∑ e ∈ Finset.range (h+1), e * ell e) ≤ (m*m/4) * N := by
  rw [triangular_degree_sum]
  calc
    (∑ e ∈ Finset.range m, e * (m-e) * ell e) ≤
        ∑ e ∈ Finset.range m, (m*m/4) * ell e := by
      apply Finset.sum_le_sum
      intro e he
      exact Nat.mul_le_mul_right (ell e) (parabola_le_floor m e (Nat.le_of_lt (Finset.mem_range.mp he)))
    _ = (m*m/4) * ∑ e ∈ Finset.range m, ell e := (Finset.mul_sum ..).symm
    _ ≤ (m*m/4) * N := Nat.mul_le_mul_left _ hell

end Zarankiewicz

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/SubspaceIntersection.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Module Submodule
open scoped BigOperators
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem subspace_intersection_bound (m : ℕ) (U V : Fin m → Submodule ℝ W)
    (hUV : ∀ i, Disjoint (U i) (V i)) :
    (∑ i, ∑ j, finrank ℝ ↥(U i ⊓ V j)) ≤ (m*m/4) * finrank ℝ W := by
  let node : Fin m → ℝ := fun i => (i.val : ℝ)
  have hn : Function.Injective node := by
    intro i j hij
    apply Fin.ext
    dsimp only [node] at hij
    exact_mod_cast hij
  have ht : ∀ i, node i ≠ (-1 : ℝ) := by
    intro i
    have hnonneg : (0 : ℝ) ≤ node i := Nat.cast_nonneg i.val
    linarith
  let ell := columnIncrement U node ⊤ (-1)
  have hsum : (∑ i, ∑ j, finrank ℝ ↥(U i ⊓ V j)) =
      ∑ h ∈ Finset.range m, ∑ j, rankIncrement U node (V j) h := by
    rw [Finset.sum_comm]
    calc
      (∑ j, ∑ i, finrank ℝ ↥(U i ⊓ V j)) =
          ∑ j, ∑ h ∈ Finset.range m, rankIncrement U node (V j) h := by
        apply Finset.sum_congr rfl
        intro j hj
        simpa only [Fintype.card_fin] using (interpolation_identity U node (V j) hn).symm
      _ = _ := Finset.sum_comm
  have hell : (∑ e ∈ Finset.range m, ell e) ≤ finrank ℝ W := by
    change (∑ e ∈ Finset.range m, columnIncrement U node ⊤ (-1) e) ≤ _
    rw [sum_columnIncrement]
    have he := Submodule.finrank_le (evaluationFiltration U node ⊤ (-1) m)
    simpa using he
  rw [hsum]
  calc
    (∑ h ∈ Finset.range m, ∑ j, rankIncrement U node (V j) h) ≤
        ∑ h ∈ Finset.range m, ∑ e ∈ Finset.range (h+1), e * ell e := by
      apply Finset.sum_le_sum
      intro h hh
      exact stage_degree_bound U V node hn hUV (-1) ht h
    _ ≤ (m*m/4) * finrank ℝ W := total_degree_cost_le ell m (finrank ℝ W) hell

theorem lemma2_1 (m N : ℕ) (U V : Fin m → Submodule ℝ W)
    (hN : finrank ℝ W = N) (hUV : ∀ i, U i ⊓ V i = ⊥) :
    (∑ i, ∑ j, finrank ℝ ↥(U i ⊓ V j)) ≤ (m*m/4) * N := by
  rw [← hN]
  exact subspace_intersection_bound m U V (fun i => disjoint_iff.mpr (hUV i))

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/MatrixGraphs.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Module Submodule
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def graphKernelEquiv (f g : V →ₗ[ℝ] W) :
    LinearMap.ker (f-g) ≃ₗ[ℝ] ↥(f.graph ⊓ g.graph) where
  toFun v := ⟨(v.val, f v.val), rfl, (sub_eq_zero.mp v.property)⟩
  invFun z := ⟨z.val.1, by
    change f z.val.1 - g z.val.1 = 0
    rw [← z.property.1, ← z.property.2, sub_self]⟩
  left_inv v := Subtype.ext rfl
  right_inv z := Subtype.ext (Prod.ext rfl z.property.1.symm)
  map_add' v w := Subtype.ext (Prod.ext rfl (f.map_add v.val w.val))
  map_smul' c v := Subtype.ext (Prod.ext rfl (f.map_smul c v.val))

theorem matrix_graph_finrank_add_rank (d : ℕ) (X Y : Matrix (Fin d) (Fin d) ℝ) :
    finrank ℝ ↥(X.mulVecLin.graph ⊓ Y.mulVecLin.graph) + (X-Y).rank = d := by
  have hdiff : X.mulVecLin - Y.mulVecLin = (X-Y).mulVecLin :=
    (map_sub (Matrix.mulVecBilin ℝ ℝ) X Y).symm
  have he := (graphKernelEquiv X.mulVecLin Y.mulVecLin).finrank_eq
  rw [hdiff] at he
  have hr := (X-Y).mulVecLin.finrank_range_add_finrank_ker
  change (X-Y).rank + finrank ℝ (LinearMap.ker (X-Y).mulVecLin) = finrank ℝ (Fin d → ℝ) at hr
  rw [he, Module.finrank_pi, Fintype.card_fin] at hr
  omega

theorem matrix_graph_disjoint (d : ℕ) (X Y : Matrix (Fin d) (Fin d) ℝ) (h : IsUnit (X-Y)) :
    Disjoint X.mulVecLin.graph Y.mulVecLin.graph := by
  apply disjoint_iff.mpr
  apply Submodule.finrank_eq_zero.mp
  have hh := matrix_graph_finrank_add_rank d X Y
  have hr := Matrix.rank_of_isUnit (X-Y) h
  simp only [Fintype.card_fin] at hr
  omega

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/FloorArithmetic.lean ----
namespace OAI

namespace Zarankiewicz

def axisPairs (r : ℕ) : ℕ := (r/2) * ((r-1)/2)

theorem square_quarter_even (r : ℕ) : (2*r)*(2*r)/4 = r*r := by
  rw [show (2*r)*(2*r) = r*r*4 by ring, Nat.mul_div_left _ (by decide : 0<4)]

theorem square_quarter_odd (r : ℕ) : (2*r+1)*(2*r+1)/4 = r*r+r := by
  rw [show (2*r+1)*(2*r+1) = 1+(r*r+r)*4 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0<4)]
  omega

theorem axisPairs_even (r : ℕ) : axisPairs (2*r) = r*(r-1) := by
  unfold axisPairs
  have h₁ : 2*r/2 = r := by omega
  have h₂ : (2*r-1)/2 = r-1 := by omega
  rw [h₁,h₂]

theorem axisPairs_odd (r : ℕ) : axisPairs (2*r+1) = r*r := by
  unfold axisPairs
  have h₁ : (2*r+1)/2 = r := by omega
  have h₂ : (2*r+1-1)/2 = r := by omega
  rw [h₁,h₂]

theorem diagonal_floor_identity (m : ℕ) :
    2*axisPairs m + m + 2*(m*m/4) = m*m := by
  have hm : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
  rcases hm with hm | hm
  · generalize m/2 = r at hm
    subst m
    rw [axisPairs_even, square_quarter_even]
    cases r with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel]; ring
  · generalize m/2 = r at hm
    subst m
    rw [axisPairs_odd, square_quarter_odd]
    ring

end Zarankiewicz

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/MatrixRankSum.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Module Submodule
open scoped BigOperators

def offDiagonalRankSum (m d : ℕ)
    (X Y : Fin m → Matrix (Fin d) (Fin d) ℝ) : ℕ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (X i-Y j).rank

theorem matrix_rank_sum_bound (m d : ℕ)
    (X Y : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hdiag : ∀ i, IsUnit (X i-Y i)) :
    2 * axisPairs m * d ≤ offDiagonalRankSum m d X Y := by
  let U := fun i => (X i).mulVecLin.graph
  let V := fun i => (Y i).mulVecLin.graph
  have hUV : ∀ i, Disjoint (U i) (V i) := fun i => matrix_graph_disjoint d (X i) (Y i) (hdiag i)
  have hsub := subspace_intersection_bound m U V hUV
  have hdim : finrank ℝ ((Fin d → ℝ) × (Fin d → ℝ)) = 2*d := by
    simp [Module.finrank_prod, two_mul]
  rw [hdim] at hsub
  have htotal : (∑ i, ∑ j, finrank ℝ ↥(U i ⊓ V j)) +
      (∑ i, ∑ j, (X i-Y j).rank) = m*m*d := by
    dsimp only [U, V]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, matrix_graph_finrank_add_rank]
    simp [Nat.mul_assoc]
  have hremove : offDiagonalRankSum m d X Y + m*d = ∑ i, ∑ j, (X i-Y j).rank := by
    have hdiagrank : ∀ i, (X i-Y i).rank = d := by
      intro i
      simpa using Matrix.rank_of_isUnit (X i-Y i) (hdiag i)
    unfold offDiagonalRankSum
    have hm : m*d = ∑ i : Fin m, d := by simp
    rw [hm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [hdiagrank i] using
      Finset.sum_erase_add Finset.univ (fun j => (X i-Y j).rank) (Finset.mem_univ i)
  have hfloor := congrArg (fun a : ℕ => a*d) (diagonal_floor_identity m)
  nlinarith

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/IndexedMatrixRankSum.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open scoped BigOperators

theorem matrix_rank_sum_bound_indexed {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : ℕ) (X Y : Fin m → Matrix κ κ ℝ) (hdiag : ∀ i, IsUnit (X i-Y i)) :
    2*axisPairs m*Fintype.card κ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, (X i-Y j).rank := by
  let e := Fintype.equivFin κ
  let R := Matrix.reindexRingEquiv ℝ e
  have hunit : ∀ i, IsUnit (R (X i)-R (Y i)) := by
    intro i
    rw [← map_sub]
    exact (hdiag i).map R.toMonoidHom
  have hrank (i j : Fin m) : (R (X i)-R (Y j)).rank=(X i-Y j).rank := by
    rw [← map_sub]
    exact Matrix.rank_reindex e e (X i-Y j)
  have h := matrix_rank_sum_bound m (Fintype.card κ) (fun i => R (X i)) (fun i => R (Y i)) hunit
  simpa only [offDiagonalRankSum,hrank] using h

theorem matrix_rank_sum_bound_product (m s : ℕ)
    (X Y : Fin m → Matrix (Fin s × Fin s) (Fin s × Fin s) ℝ)
    (hdiag : ∀ i, IsUnit (X i-Y i)) :
    2*axisPairs m*(s*s) ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, (X i-Y j).rank := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using matrix_rank_sum_bound_indexed m X Y hdiag

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/NodeMoments.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Polynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def nodePolynomial (node : ι → ℝ) : ℝ[X] := ∏ i, (X-C (node i))

def derivativeAtNode (node : ι → ℝ) (i : ι) : ℝ :=
  (nodePolynomial node).derivative.eval (node i)

theorem derivativeAtNode_eq_prod (node : ι → ℝ) (i : ι) :
    derivativeAtNode node i = ∏ j ∈ Finset.univ.erase i, (node i-node j) := by
  unfold derivativeAtNode nodePolynomial
  change (Lagrange.nodal Finset.univ node).derivative.eval (node i) = _
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]

theorem derivativeAtNode_ne_zero (node : ι → ℝ) (hn : Function.Injective node) (i : ι) :
    derivativeAtNode node i ≠ 0 := by
  rw [derivativeAtNode_eq_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro hij
  exact (Finset.mem_erase.mp hj).1 (hn hij).symm

theorem node_polynomial_moment (node : ι → ℝ) (hn : Function.Injective node)
    (P : ℝ[X]) (hP : P.degree < (Fintype.card ι - 1 : ℕ)) :
    (∑ i, P.eval (node i) / derivativeAtNode node i) = 0 := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp
  have hp' : P.degree < (Finset.univ : Finset ι).card :=
    hP.trans_le (by exact_mod_cast Nat.sub_le (Fintype.card ι) 1)
  have he := Lagrange.coeff_eq_sum (s := Finset.univ) (v := node) hn.injOn hp'
  rw [Finset.card_univ, coeff_eq_zero_of_degree_lt hP] at he
  simpa only [Finset.card_univ, derivativeAtNode_eq_prod] using he.symm

theorem node_power_moment (node : ι → ℝ) (hn : Function.Injective node)
    (k : ℕ) (hk : k+1 < Fintype.card ι) :
    (∑ i, node i ^ k / derivativeAtNode node i) = 0 := by
  have hdeg : (X^k : ℝ[X]).degree < (Fintype.card ι - 1 : ℕ) := by
    rw [degree_X_pow]
    exact_mod_cast (show k < Fintype.card ι-1 by omega)
  simpa only [eval_pow, eval_X] using node_polynomial_moment node hn (X^k) hdeg

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/Bivariate.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule

abbrev BiPoly := PolynomialModule ℝ (PolynomialModule ℝ ℝ)

def biCoeff (p : BiPoly) (a b : ℕ) : ℝ := (p.coeff a).coeff b

def biEval (u v : ℝ) : BiPoly →ₗ[ℝ] ℝ := (eval v).comp (eval u)

def BiBounded (r s : ℕ) (p : BiPoly) : Prop :=
  Bounded r p ∧ ∀ a, Bounded s (p.coeff a)

def flattenBi : BiPoly ≃ₗ[ℝ] (ℕ × ℕ →₀ ℝ) :=
  ((coeffLinearEquiv ℝ ℝ).trans
    (Finsupp.mapRange.linearEquiv (coeffLinearEquiv ℝ ℝ))).trans
    (Finsupp.curryLinearEquiv ℝ).symm

theorem flattenBi_apply (p : BiPoly) (a b : ℕ) : flattenBi p (a,b) = biCoeff p a b := rfl

def swapBi : BiPoly ≃ₗ[ℝ] BiPoly :=
  (flattenBi.trans (Finsupp.mapDomain.linearEquiv ℝ ℝ (Equiv.prodComm ℕ ℕ))).trans
    flattenBi.symm

theorem biCoeff_swap (p : BiPoly) (a b : ℕ) : biCoeff (swapBi p) a b = biCoeff p b a := by
  rw [← flattenBi_apply]
  change flattenBi (flattenBi.symm _) (a,b) = _
  rw [LinearEquiv.apply_symm_apply]
  exact Finsupp.mapDomain_equiv_apply (flattenBi p) (a,b)

theorem bi_ext {p q : BiPoly} (h : ∀ a b, biCoeff p a b = biCoeff q a b) : p = q := by
  apply PolynomialModule.ext
  apply Finsupp.ext
  intro a
  apply PolynomialModule.ext
  apply Finsupp.ext
  exact h a

theorem swapBi_swapBi (p : BiPoly) : swapBi (swapBi p) = p := by
  apply bi_ext
  intro a b
  rw [biCoeff_swap, biCoeff_swap]

theorem swapBi_single (a b : ℕ) (c : ℝ) :
    swapBi (single ℝ a (single ℝ b c)) = single ℝ b (single ℝ a c) := by
  apply bi_ext
  intro i j
  rw [biCoeff_swap]
  simp [biCoeff, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem biEval_swap (p : BiPoly) (u v : ℝ) : biEval u v (swapBi p) = biEval v u p := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single a q =>
    induction q using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [single_add, map_add, hp, hq]
    | single b c =>
      rw [swapBi_single]
      simp [biEval, eval_single, smul_eq_mul]
      ring

theorem biBounded_swap {r s : ℕ} {p : BiPoly} (hp : BiBounded r s p) :
    BiBounded s r (swapBi p) := by
  constructor
  · intro a ha
    apply PolynomialModule.ext
    apply Finsupp.ext
    intro b
    change biCoeff (swapBi p) a b = 0
    rw [biCoeff_swap]
    exact hp.2 b a ha
  · intro a b hb
    change biCoeff (swapBi p) a b = 0
    rw [biCoeff_swap]
    simp [biCoeff, hp.1 b hb]

def boundedSpace (k : ℕ) : Submodule ℝ (PolynomialModule ℝ ℝ) where
  carrier := {p | Bounded k p}
  zero_mem' := bounded_zero k
  add_mem' := bounded_add
  smul_mem' := by
    intro c p hp n hn
    change c • p.coeff n = 0
    rw [hp n hn, smul_zero]

theorem coefficients_of_mulRoot {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Z : Submodule ℝ W) (t : ℝ) (k : ℕ) (q : PolynomialModule ℝ W)
    (hq : Bounded k q) (hc : ∀ n, (mulRoot t q).coeff n ∈ Z) :
    ∀ n, q.coeff n ∈ Z := by
  have aux : ∀ d n, k-n = d → q.coeff n ∈ Z := by
    intro d
    induction d with
    | zero =>
      intro n hn
      rw [hq n (by omega)]
      exact Z.zero_mem
    | succ d ih =>
      intro n hn
      have hh := Z.add_mem (hc (n+1)) (Z.smul_mem t (ih (n+1) (by omega)))
      simpa only [mulRoot_coeff_succ, sub_add_cancel] using hh
  intro n
  exact aux (k-n) n rfl

theorem bi_factor_row (r s : ℕ) (p : BiPoly) (hp : BiBounded (r+1) s p)
    (t : ℝ) (hz : eval t p = 0) :
    ∃ q : BiPoly, BiBounded r s q ∧ mulRoot t q = p := by
  obtain ⟨q, hq, he⟩ := exists_mulRoot_of_eval_zero t r p hp.1 hz
  refine ⟨q, ⟨hq, ?_⟩, he⟩
  apply coefficients_of_mulRoot (boundedSpace s) t r q hq
  intro n
  rw [he]
  exact hp.2 n

theorem biEval_mulRoot (t u v : ℝ) (p : BiPoly) :
    biEval u v (mulRoot t p) = (u-t) * biEval u v p := by
  change eval v (eval u (mulRoot t p)) = _
  rw [eval_mulRoot, _root_.map_smul]
  rfl

theorem bounded_eval_outer {r s : ℕ} {p : BiPoly} (hp : BiBounded r s p) (u : ℝ) :
    Bounded s (eval u p) := by
  change eval u p ∈ boundedSpace s
  change p.coeff.sum (fun a c => u^a • c) ∈ boundedSpace s
  apply Submodule.sum_mem
  intro a ha
  exact (boundedSpace s).smul_mem (u^a) (hp.2 a)

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/TwoTriangleIndices.lean ----
namespace OAI

namespace Zarankiewicz
open Finset

def lowerTriangle (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (s+1)) ×ˢ (Icc 1 (s+1))).filter (fun z => z.2 < z.1)

def upperTriangle (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc (s+2) (2*s+1)) ×ˢ (Icc (s+2) (2*s+1))).filter (fun z => z.1 < z.2)

def twoTriangle (s : ℕ) : Finset (ℕ × ℕ) := lowerTriangle s ∪ upperTriangle s

theorem mem_lowerTriangle (s p q : ℕ) :
    (p,q) ∈ lowerTriangle s ↔ 1 ≤ q ∧ q < p ∧ p ≤ s+1 := by
  simp only [lowerTriangle, mem_filter, mem_product, mem_Icc]
  omega

theorem mem_upperTriangle (s p q : ℕ) :
    (p,q) ∈ upperTriangle s ↔ s+1 < p ∧ p < q ∧ q ≤ 2*s+1 := by
  simp only [upperTriangle, mem_filter, mem_product, mem_Icc]
  omega

theorem mem_twoTriangle (s p q : ℕ) :
    (p,q) ∈ twoTriangle s ↔
      (1 ≤ q ∧ q < p ∧ p ≤ s+1) ∨ (s+1 < p ∧ p < q ∧ q ≤ 2*s+1) := by
  rw [twoTriangle, mem_union, mem_lowerTriangle, mem_upperTriangle]

theorem disjoint_triangles (s : ℕ) : Disjoint (lowerTriangle s) (upperTriangle s) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨p,q⟩ hp hq
  rw [mem_lowerTriangle] at hp
  rw [mem_upperTriangle] at hq
  omega

theorem card_lowerTriangle (s : ℕ) : (lowerTriangle s).card = (s+1).choose 2 := by
  have hswap : (lowerTriangle s).card =
      (((Icc 1 (s+1)) ×ˢ (Icc 1 (s+1))).filter (fun z => z.1 < z.2)).card :=
    Finset.card_equiv (Equiv.prodComm ℕ ℕ) (by
      intro z
      simp [lowerTriangle, and_comm, and_left_comm, and_assoc])
  rw [hswap, Finset.card_product_filter_lt]
  simp

theorem card_upperTriangle (s : ℕ) : (upperTriangle s).card = s.choose 2 := by
  have h := Finset.card_product_filter_lt (s := Icc (s+2) (2*s+1))
  have hc : (Icc (s+2) (2*s+1)).card = s := by simp; omega
  simpa [upperTriangle, hc] using h

theorem adjacent_choose_two (s : ℕ) : (s+1).choose 2 + s.choose 2 = s*s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have ha : (s+2).choose 2 = (s+1).choose 2 + (s+1) := by
      calc
        (s+2).choose 2 = (s+1).choose 1 + (s+1).choose 2 := Nat.choose_succ_succ (s+1) 1
        _ = (s+1).choose 2 + (s+1) := by rw [Nat.choose_one_right]; omega
    have hb : (s+1).choose 2 = s.choose 2 + s := by
      simpa [Nat.choose_one_right, Nat.succ_eq_add_one, Nat.add_comm] using
        (Nat.choose_succ_succ s 1)
    have : s+1+1 = s+2 := by omega
    rw [this, ha]
    nlinarith

theorem card_twoTriangle (s : ℕ) : (twoTriangle s).card = s*s := by
  rw [twoTriangle, card_union_of_disjoint (disjoint_triangles s), card_lowerTriangle,
    card_upperTriangle, adjacent_choose_two]

def triangleRelabel (s k : ℕ) : ℕ := if k ≤ s then s+1+k else k-s+1

theorem triangleRelabel_injective_on (s : ℕ) :
    Set.InjOn (triangleRelabel s) (Set.Icc 1 (2*s-1)) := by
  intro p hp q hq he
  simp only [Set.mem_Icc] at hp hq
  unfold triangleRelabel at he
  split_ifs at he <;> omega

theorem triangleRelabel_range (s k : ℕ) (hk : k ∈ Icc 1 (2*s-1)) :
    triangleRelabel s k ∈ Icc 1 (2*s+1) ∧
      triangleRelabel s k ≠ s+1 ∧ triangleRelabel s k ≠ 1 := by
  simp only [mem_Icc] at hk ⊢
  unfold triangleRelabel
  split_ifs <;> omega

theorem relabel_twoTriangle (s : ℕ) (hs : 1 ≤ s) (p q : ℕ)
    (hpq : (p,q) ∈ twoTriangle (s-1)) :
    (triangleRelabel s q, triangleRelabel s p) ∈ twoTriangle s ∧
      triangleRelabel s q ≠ s+1 ∧ triangleRelabel s p ≠ 1 := by
  rw [mem_twoTriangle] at hpq ⊢
  unfold triangleRelabel
  split_ifs <;> omega

end Zarankiewicz

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/TwoTriangleUnisolvence.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule
open Finset

theorem eq_zero_of_roots_injOn {W : Type*} [AddCommGroup W] [Module ℝ W]
    (node : ℕ → ℝ) (S : Finset ℕ) (hn : Set.InjOn node (S : Set ℕ))
    (p : PolynomialModule ℝ W) (hp : Bounded S.card p)
    (he : ∀ i ∈ S, eval (node i) p = 0) : p = 0 := by
  let x : S → ℝ := fun i => node i.val
  have hx : Function.Injective x := by
    intro i j hij
    exact Subtype.ext (hn i.property j.property hij)
  apply eq_zero_of_node_roots x hx Finset.univ p
  · simpa using hp
  · intro i hi
    exact he i.val i.property

theorem twoTriangle_unisolvent (s : ℕ) (node : ℕ → ℝ)
    (hn : Set.InjOn node (Set.Icc 1 (2*s+1))) (p : BiPoly)
    (hp : BiBounded s s p)
    (hv : ∀ a b, (a,b) ∈ twoTriangle s → biEval (node a) (node b) p = 0) : p = 0 := by
  induction s generalizing node p with
  | zero => exact (bounded_zero_iff p).mp hp.1
  | succ k ih =>
    have node_ne : ∀ a b, a ∈ Icc 1 (2*(k+1)+1) → b ∈ Icc 1 (2*(k+1)+1) →
        a ≠ b → node a ≠ node b := by
      intro a b ha hb hab he
      exact hab (hn (by simpa only [mem_Icc, Set.mem_Icc] using ha)
        (by simpa only [mem_Icc, Set.mem_Icc] using hb) he)

    have hrow : eval (node (k+2)) p = 0 := by
      apply eq_zero_of_roots_injOn node (Icc 1 (k+1))
      · intro a ha b hb he
        apply hn _ _ he <;> simp only [mem_coe, mem_Icc, Set.mem_Icc] at * <;> omega
      · simpa using bounded_eval_outer hp (node (k+2))
      · intro q hq
        apply hv (k+2) q
        rw [mem_twoTriangle]
        simp only [mem_Icc] at hq
        left
        omega
    obtain ⟨p₁, hp₁, he₁⟩ := bi_factor_row k (k+1) p hp (node (k+2)) hrow

    have hcol : eval (node 1) (swapBi p₁) = 0 := by
      apply eq_zero_of_roots_injOn node (Icc 2 (k+1))
      · intro a ha b hb he
        apply hn _ _ he <;> simp only [mem_coe, mem_Icc, Set.mem_Icc] at * <;> omega
      · simpa using bounded_eval_outer (biBounded_swap hp₁) (node 1)
      · intro a ha
        change biEval (node 1) (node a) (swapBi p₁) = 0
        rw [biEval_swap]
        have hpa : biEval (node a) (node 1) p = 0 := by
          apply hv
          rw [mem_twoTriangle]
          simp only [mem_Icc] at ha
          left
          omega
        rw [← he₁, biEval_mulRoot] at hpa
        apply (mul_eq_zero.mp hpa).resolve_left
        apply sub_ne_zero.mpr
        apply node_ne a (k+2) <;> simp only [mem_Icc] at * <;> omega
    obtain ⟨r, hr, her⟩ := bi_factor_row k k (swapBi p₁) (biBounded_swap hp₁) (node 1) hcol

    let y : ℕ → ℝ := fun i => node (triangleRelabel (k+1) i)
    have hyrange : ∀ a, a ∈ Icc 1 (2*k+1) →
        triangleRelabel (k+1) a ∈ Icc 1 (2*(k+1)+1) ∧
          triangleRelabel (k+1) a ≠ k+2 ∧ triangleRelabel (k+1) a ≠ 1 := by
      intro a ha
      simpa only [show k+1+1 = k+2 from rfl] using
        triangleRelabel_range (k+1) a (by simp only [mem_Icc] at *; omega)
    have hyn : Set.InjOn y (Set.Icc 1 (2*k+1)) := by
      intro a ha b hb he
      have ha' : a ∈ Icc 1 (2*k+1) := by simpa only [mem_Icc, Set.mem_Icc] using ha
      have hb' : b ∈ Icc 1 (2*k+1) := by simpa only [mem_Icc, Set.mem_Icc] using hb
      apply triangleRelabel_injective_on (k+1)
      · simp only [Set.mem_Icc] at *
        omega
      · simp only [Set.mem_Icc] at *
        omega
      · exact hn (by simpa only [Set.mem_Icc, mem_Icc] using (hyrange a ha').1)
          (by simpa only [Set.mem_Icc, mem_Icc] using (hyrange b hb').1) he
    have hrv : ∀ a b, (a,b) ∈ twoTriangle k → biEval (y a) (y b) r = 0 := by
      intro a b hab
      have ha : a ∈ Icc 1 (2*k+1) := by
        rw [mem_twoTriangle] at hab
        simp only [mem_Icc]
        omega
      have hb : b ∈ Icc 1 (2*k+1) := by
        rw [mem_twoTriangle] at hab
        simp only [mem_Icc]
        omega
      have hpattern := relabel_twoTriangle (k+1) (by omega) a b (by simpa using hab)
      have hval := hv (triangleRelabel (k+1) b) (triangleRelabel (k+1) a) hpattern.1
      rw [← he₁, biEval_mulRoot] at hval
      have hfirst : node (triangleRelabel (k+1) b) - node (k+2) ≠ 0 :=
        sub_ne_zero.mpr (node_ne _ _ (hyrange b hb).1 (by simp) (hyrange b hb).2.1)
      have hp₁val := (mul_eq_zero.mp hval).resolve_left hfirst
      have hswap : p₁ = swapBi (mulRoot (node 1) r) := by rw [her, swapBi_swapBi]
      rw [hswap, biEval_swap, biEval_mulRoot] at hp₁val
      apply (mul_eq_zero.mp hp₁val).resolve_left
      exact sub_ne_zero.mpr (node_ne _ _ (hyrange a ha).1 (by simp) (hyrange a ha).2.2)
    have hr0 := ih y hyn r hr hrv
    have hp₁0 : p₁ = 0 := by
      apply swapBi.injective
      rw [← her, hr0]
      simp [mulRoot]
    rw [← he₁, hp₁0]
    simp [mulRoot]

theorem twoTriangle_evaluation_injective (s : ℕ) (node : ℕ → ℝ)
    (hn : Set.InjOn node (Set.Icc 1 (2*s+1))) (p q : BiPoly)
    (hp : BiBounded s s p) (hq : BiBounded s s q)
    (he : ∀ a b, (a,b) ∈ twoTriangle s → biEval (node a) (node b) p = biEval (node a) (node b) q) :
    p = q := by
  apply sub_eq_zero.mp
  apply twoTriangle_unisolvent s node hn (p-q)
  · refine ⟨bounded_sub hp.1 hq.1, ?_⟩
    intro a
    exact bounded_sub (hp.2 a) (hq.2 a)
  · intro a b hab
    rw [map_sub, he a b hab, sub_self]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/BivariateCoefficients.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule Module
open scoped BigOperators

abbrev BiExponent (s : ℕ) := Fin s × Fin s

def biOfCoeffs (s : ℕ) (c : BiExponent s → ℝ) : BiPoly :=
  ∑ a : Fin s, single ℝ a.val (∑ b : Fin s, single ℝ b.val (c (a,b)))

theorem biCoeff_biOfCoeffs (s : ℕ) (c : BiExponent s → ℝ) (a b : Fin s) :
    biCoeff (biOfCoeffs s c) a.val b.val = c (a,b) := by
  simp [biCoeff, biOfCoeffs, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, Fin.val_inj]

theorem biOfCoeffs_injective (s : ℕ) : Function.Injective (biOfCoeffs s) := by
  intro c d h
  funext ab
  have hh := congrArg (fun p => biCoeff p ab.1.val ab.2.val) h
  simpa only [biCoeff_biOfCoeffs] using hh

theorem biOfCoeffs_bounded (s : ℕ) (c : BiExponent s → ℝ) :
    BiBounded s s (biOfCoeffs s c) := by
  constructor
  · apply bounded_sum
    intro a ha
    exact bounded_single a.isLt _
  · intro n k hk
    simp only [biOfCoeffs, coeff_sum, Finsupp.finsetSum_apply, coeff_single,
      Finsupp.single_apply]
    apply Finset.sum_eq_zero
    intro a ha
    split_ifs with hna
    · simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
      apply Finset.sum_eq_zero
      intro b hb
      rw [if_neg (by omega)]
    · rfl

theorem biEval_biOfCoeffs (s : ℕ) (c : BiExponent s → ℝ) (u v : ℝ) :
    biEval u v (biOfCoeffs s c) = ∑ a : Fin s, ∑ b : Fin s,
      (u^a.val * v^b.val) * c (a,b) := by
  simp [biOfCoeffs, biEval, eval_single, smul_eq_mul, Finset.mul_sum, mul_assoc]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/TwoTriangleBasis.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Module
open scoped BigOperators

abbrev TriangleIndex (s : ℕ) := ↥(twoTriangle s)

def triangleCoordEquiv (s : ℕ) : BiExponent s ≃ TriangleIndex s :=
  Fintype.equivOfCardEq (by simp [BiExponent, TriangleIndex, card_twoTriangle])

def monomialVector (s : ℕ) (node : ℕ → ℝ) (p q : ℕ) : BiExponent s → ℝ :=
  fun ab => node p ^ ab.1.val * node q ^ ab.2.val

def triangleMatrix (s : ℕ) (node : ℕ → ℝ) : Matrix (BiExponent s) (BiExponent s) ℝ :=
  fun ab j => monomialVector s node (triangleCoordEquiv s j).val.1
    (triangleCoordEquiv s j).val.2 ab

theorem triangleMatrix_eval (s : ℕ) (node : ℕ → ℝ) (c : BiExponent s → ℝ)
    (j : BiExponent s) :
    (triangleMatrix s node).transpose.mulVec c j =
      biEval (node (triangleCoordEquiv s j).val.1) (node (triangleCoordEquiv s j).val.2)
        (biOfCoeffs s c) := by
  rw [biEval_biOfCoeffs]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, triangleMatrix,
    monomialVector, Fintype.sum_prod_type]

theorem triangleMatrix_isUnit (s : ℕ) (node : ℕ → ℝ)
    (hn : Set.InjOn node (Set.Icc 1 (2*s+1))) : IsUnit (triangleMatrix s node) := by
  rw [← Matrix.isUnit_transpose, ← Matrix.mulVec_injective_iff_isUnit]
  intro c d hcd
  apply biOfCoeffs_injective s
  apply twoTriangle_evaluation_injective s node hn (biOfCoeffs s c) (biOfCoeffs s d)
    (biOfCoeffs_bounded s c) (biOfCoeffs_bounded s d)
  intro p q hpq
  let j := (triangleCoordEquiv s).symm ⟨(p,q), hpq⟩
  have hh := congrFun hcd j
  rw [triangleMatrix_eval, triangleMatrix_eval] at hh
  simpa only [j, Equiv.apply_symm_apply] using hh

def twoTriangleBasis (s : ℕ) (node : ℕ → ℝ)
    (hn : Set.InjOn node (Set.Icc 1 (2*s+1))) :
    Basis (BiExponent s) ℝ (BiExponent s → ℝ) :=
  (Pi.basisFun ℝ (BiExponent s)).map
    (LinearEquiv.ofBijective (triangleMatrix s node).mulVecLin
      ⟨Matrix.mulVec_injective_of_isUnit (triangleMatrix_isUnit s node hn),
        Matrix.mulVec_surjective_iff_isUnit.mpr (triangleMatrix_isUnit s node hn)⟩)

theorem twoTriangleBasis_apply (s : ℕ) (node : ℕ → ℝ)
    (hn : Set.InjOn node (Set.Icc 1 (2*s+1))) (j : BiExponent s) :
    twoTriangleBasis s node hn j =
      monomialVector s node (triangleCoordEquiv s j).val.1 (triangleCoordEquiv s j).val.2 := by
  simp only [twoTriangleBasis, Basis.map_apply, Pi.basisFun_apply]
  change (triangleMatrix s node).mulVec (Pi.single j 1) = _
  funext i
  simp [Matrix.mulVec_single, triangleMatrix]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/RankDetector.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Module
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def detectorVector (s : ℕ) (node : ι → ℝ) (p q : ι) : BiExponent s → ℝ :=
  fun ab => node p ^ ab.1.val * node q ^ ab.2.val

def detectorWeight (node : ι → ℝ) (p q : ι) : ℝ :=
  (node p-node q) / (derivativeAtNode node p * derivativeAtNode node q)

def detectorAtom (s : ℕ) (node : ι → ℝ) (p q : ι) :
    Matrix (BiExponent s) (BiExponent s) ℝ :=
  detectorWeight node p q • Matrix.vecMulVec (detectorVector s node p q) (detectorVector s node p q)

def rankDetector (s : ℕ) (node : ι → ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix (BiExponent s) (BiExponent s) ℝ where
  toFun H := ∑ p, ∑ q, H p q • detectorAtom s node p q
  map_add' H K := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c H := by simp [smul_smul, Finset.smul_sum]

theorem detectorAtom_self
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (node : ι → ℝ) (p : ι) : detectorAtom s node p p = 0 := by
  simp [detectorAtom, detectorWeight]

theorem detectorWeight_ne_zero (node : ι → ℝ) (hn : Function.Injective node)
    {p q : ι} (hpq : p ≠ q) : detectorWeight node p q ≠ 0 := by
  exact div_ne_zero (sub_ne_zero.mpr (hn.ne hpq))
    (mul_ne_zero (derivativeAtNode_ne_zero node hn p) (derivativeAtNode_ne_zero node hn q))

theorem detectorAtom_entry
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (node : ι → ℝ) (p q : ι) (ab cd : BiExponent s) :
    detectorAtom s node p q ab cd =
      (node p-node q) * node p^(ab.1.val+cd.1.val) * node q^(ab.2.val+cd.2.val) /
        (derivativeAtNode node p * derivativeAtNode node q) := by
  simp only [detectorAtom, detectorWeight, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, detectorVector, pow_add]
  ring

theorem rankDetector_diagonal (s : ℕ) (node : ι → ℝ) (d : ι → ℝ) :
    rankDetector s node (Matrix.diagonal d) = 0 := by
  change (∑ p, ∑ q, Matrix.diagonal d p q • detectorAtom s node p q) = 0
  simp [Matrix.diagonal_apply, detectorAtom_self]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/DetectorAnnihilation.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem detectorAtom_entry_split (s : ℕ) (node : ι → ℝ) (p q : ι) (ab cd : BiExponent s) :
    detectorAtom s node p q ab cd =
      (node p^(ab.1.val+cd.1.val+1) / derivativeAtNode node p) *
        (node q^(ab.2.val+cd.2.val) / derivativeAtNode node q) -
      (node p^(ab.1.val+cd.1.val) / derivativeAtNode node p) *
        (node q^(ab.2.val+cd.2.val+1) / derivativeAtNode node q) := by
  rw [detectorAtom_entry]
  simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring

theorem detectorAtom_row_sum (s : ℕ) (node : ι → ℝ) (hn : Function.Injective node)
    (hcard : Fintype.card ι = 2*s+1) (p : ι) : ∑ q, detectorAtom s node p q = 0 := by
  funext ab cd
  simp only [Matrix.sum_apply, Matrix.zero_apply, detectorAtom_entry_split,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hb := ab.2.isLt
  have hd := cd.2.isLt
  rw [node_power_moment node hn _ (by omega), node_power_moment node hn _ (by omega)]
  ring

theorem detectorAtom_column_sum (s : ℕ) (node : ι → ℝ) (hn : Function.Injective node)
    (hcard : Fintype.card ι = 2*s+1) (q : ι) : ∑ p, detectorAtom s node p q = 0 := by
  funext ab cd
  simp only [Matrix.sum_apply, Matrix.zero_apply, detectorAtom_entry_split,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  have ha := ab.1.isLt
  have hc := cd.1.isLt
  rw [node_power_moment node hn _ (by omega), node_power_moment node hn _ (by omega)]
  ring

theorem rankDetector_additive (s : ℕ) (node : ι → ℝ) (hn : Function.Injective node)
    (hcard : Fintype.card ι = 2*s+1) (r c : ι → ℝ) :
    rankDetector s node (fun p q => r p+c q) = 0 := by
  change (∑ p, ∑ q, (r p+c q) • detectorAtom s node p q) = 0
  simp only [add_smul, Finset.sum_add_distrib]
  have hr : (∑ p, ∑ q, r p • detectorAtom s node p q) = 0 := by
    simp only [← Finset.smul_sum, detectorAtom_row_sum s node hn hcard, smul_zero, Finset.sum_const_zero]
  have hc : (∑ p, ∑ q, c q • detectorAtom s node p q) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, detectorAtom_column_sum s node hn hcard, smul_zero,
      Finset.sum_const_zero]
  rw [hr, hc, add_zero]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/DetectorRelabeling.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem nodePolynomial_equiv
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (node : ι → ℝ) (e : κ ≃ ι) :
    nodePolynomial (node ∘ e) = nodePolynomial node := by
  exact e.prod_comp (fun i => Polynomial.X-Polynomial.C (node i))

theorem derivativeAtNode_equiv (node : ι → ℝ) (e : κ ≃ ι) (p : κ) :
    derivativeAtNode (node ∘ e) p = derivativeAtNode node (e p) := by
  simp only [derivativeAtNode, nodePolynomial_equiv, Function.comp_apply]

theorem detectorAtom_equiv (s : ℕ) (node : ι → ℝ) (e : κ ≃ ι) (p q : κ) :
    detectorAtom s (node ∘ e) p q = detectorAtom s node (e p) (e q) := by
  unfold detectorAtom detectorWeight
  rw [derivativeAtNode_equiv, derivativeAtNode_equiv]
  rfl

theorem rankDetector_equiv (s : ℕ) (node : ι → ℝ) (e : κ ≃ ι) (H : Matrix ι ι ℝ) :
    rankDetector s (node ∘ e) (H.submatrix e e) = rankDetector s node H := by
  change (∑ p, ∑ q, H (e p) (e q) • detectorAtom s (node ∘ e) p q) = _
  simp only [detectorAtom_equiv]
  calc
    _ = ∑ p : κ, ∑ q : ι, H (e p) q • detectorAtom s node (e p) q := by
      apply Finset.sum_congr rfl
      intro p hp
      exact e.sum_comp (fun q => H (e p) q • detectorAtom s node (e p) q)
    _ = _ := e.sum_comp (fun p => ∑ q, H p q • detectorAtom s node p q)

def halfOrderMatrix (α : Type*) [LinearOrder α] : Matrix α α ℝ :=
  fun p q => if p < q then (1/2 : ℝ) else if q < p then -1/2 else 0

theorem halfOrderMatrix_orderIso
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [LinearOrder ι] [LinearOrder κ] (e : κ ≃o ι) :
    (halfOrderMatrix ι).submatrix e e = halfOrderMatrix κ := by
  funext p q
  simp [halfOrderMatrix]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/OrderedNodeIndices.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open scoped BigOperators

abbrev OrderedNode (s : ℕ) := ↥(Finset.Icc 1 (2*s+1))

@[simp] theorem card_orderedNode (s : ℕ) : Fintype.card (OrderedNode s) = 2*s+1 := by
  simp [OrderedNode, Nat.card_Icc]

def extendOrderedNode (s : ℕ) (node : OrderedNode s → ℝ) (i : ℕ) : ℝ :=
  if hi : i ∈ Finset.Icc 1 (2*s+1) then node ⟨i,hi⟩ else 0

@[simp] theorem extendOrderedNode_apply (s : ℕ) (node : OrderedNode s → ℝ) (i : OrderedNode s) :
    extendOrderedNode s node i.val = node i := by
  simp [extendOrderedNode, i.property]

theorem extendOrderedNode_injOn (s : ℕ) (node : OrderedNode s → ℝ)
    (hn : Function.Injective node) : Set.InjOn (extendOrderedNode s node) (Set.Icc 1 (2*s+1)) := by
  intro p hp q hq he
  have hp' : p ∈ Finset.Icc 1 (2*s+1) := Finset.mem_Icc.mpr hp
  have hq' : q ∈ Finset.Icc 1 (2*s+1) := Finset.mem_Icc.mpr hq
  simp only [extendOrderedNode, dif_pos hp', dif_pos hq'] at he
  exact congrArg Subtype.val (hn he)

theorem triangle_nodes_mem {s p q : ℕ} (h : (p,q) ∈ twoTriangle s) :
    p ∈ Finset.Icc 1 (2*s+1) ∧ q ∈ Finset.Icc 1 (2*s+1) := by
  rw [mem_twoTriangle] at h
  simp only [Finset.mem_Icc]
  omega

def triangleNodePair (s : ℕ) (pq : TriangleIndex s) : OrderedNode s × OrderedNode s :=
  (⟨pq.val.1, (triangle_nodes_mem pq.property).1⟩,
    ⟨pq.val.2, (triangle_nodes_mem pq.property).2⟩)

theorem triangleNodePair_injective (s : ℕ) : Function.Injective (triangleNodePair s) := by
  intro p q he
  apply Subtype.ext
  exact congrArg (fun pq : OrderedNode s × OrderedNode s => (pq.1.val,pq.2.val)) he

def orderedTriangle (s : ℕ) : Finset (OrderedNode s × OrderedNode s) :=
  Finset.univ.filter (fun pq => (pq.1.val,pq.2.val) ∈ twoTriangle s)

def triangleNodeEquiv (s : ℕ) : TriangleIndex s ≃ ↥(orderedTriangle s) where
  toFun pq := ⟨triangleNodePair s pq, by simp [orderedTriangle, triangleNodePair, pq.property]⟩
  invFun pq := ⟨(pq.val.1.val,pq.val.2.val), by simpa [orderedTriangle] using pq.property⟩
  left_inv pq := rfl
  right_inv pq := rfl

theorem triangleMatrix_ordered_entry (s : ℕ) (node : OrderedNode s → ℝ)
    (ab j : BiExponent s) :
    triangleMatrix s (extendOrderedNode s node) ab j =
      node (triangleNodePair s (triangleCoordEquiv s j)).1 ^ ab.1.val *
      node (triangleNodePair s (triangleCoordEquiv s j)).2 ^ ab.2.val := by
  unfold triangleMatrix monomialVector
  change extendOrderedNode s node (triangleNodePair s (triangleCoordEquiv s j)).1.val ^ ab.1.val *
    extendOrderedNode s node (triangleNodePair s (triangleCoordEquiv s j)).2.val ^ ab.2.val = _
  rw [extendOrderedNode_apply, extendOrderedNode_apply]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/HalfOrderReduction.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz

variable {ι : Type*}

def strictLowerMatrix (α : Type*) [LinearOrder α] : Matrix α α ℝ :=
  fun p q => if q < p then 1 else 0

theorem halfOrder_decomposition [LinearOrder ι] :
    halfOrderMatrix ι = Matrix.of (fun (_ _ : ι) => (1/2 : ℝ)) - strictLowerMatrix ι -
      Matrix.diagonal (fun _ => (1/2 : ℝ)) := by
  funext p q
  rcases lt_trichotomy p q with h | rfl | h
  · norm_num [halfOrderMatrix, strictLowerMatrix, Matrix.diagonal_apply, Matrix.of_apply, ne_of_lt h,
      h, not_lt.mpr h.le]
  · norm_num [halfOrderMatrix, strictLowerMatrix, Matrix.diagonal_apply]
  · norm_num [halfOrderMatrix, strictLowerMatrix, Matrix.diagonal_apply, Matrix.of_apply, (ne_of_lt h).symm,
      h, not_lt.mpr h.le]

def triangleCoefficient (s : ℕ) (p q : OrderedNode s) : ℝ :=
  if p.val ≤ s+1 then (if q < p then 1 else 0) else (if p < q then -1 else 0)

def rowCut (s : ℕ) (p : OrderedNode s) : ℝ := if s+1 < p.val then 1 else 0

theorem lower_triangle_decomposition (s : ℕ) :
    strictLowerMatrix (OrderedNode s) = Matrix.of (fun p q => triangleCoefficient s p q) +
      Matrix.of (fun p (_ : OrderedNode s) => rowCut s p) + Matrix.diagonal (fun p => -rowCut s p) := by
  funext p q
  rcases lt_trichotomy p q with h | rfl | h
  · simp [strictLowerMatrix, triangleCoefficient, rowCut, Matrix.of_apply,
      h, not_lt.mpr h.le, ne_of_lt h]
    split_ifs <;> norm_num <;> omega
  · simp [strictLowerMatrix, triangleCoefficient, rowCut]
  · simp [strictLowerMatrix, triangleCoefficient, rowCut, Matrix.of_apply,
      h, not_lt.mpr h.le, (ne_of_lt h).symm]
    split_ifs <;> norm_num <;> omega

theorem triangleCoefficient_nat_nonzero (s p q : ℕ) (hp : 1 ≤ p ∧ p ≤ 2*s+1)
    (hq : 1 ≤ q ∧ q ≤ 2*s+1) :
    (if p ≤ s+1 then (if q < p then (1 : ℝ) else 0)
      else (if p < q then -1 else 0)) ≠ 0 ↔ (p,q) ∈ twoTriangle s := by
  obtain ⟨hp_lower, hp_upper⟩ := hp
  rw [mem_twoTriangle]
  split_ifs <;> norm_num <;> omega

theorem triangleCoefficient_ne_zero_iff (s : ℕ) (p q : OrderedNode s) :
    triangleCoefficient s p q ≠ 0 ↔ (p.val,q.val) ∈ twoTriangle s :=
  triangleCoefficient_nat_nonzero s p.val q.val (Finset.mem_Icc.mp p.property)
    (Finset.mem_Icc.mp q.property)

theorem rankDetector_halfOrder_reduction (s : ℕ) (node : OrderedNode s → ℝ)
    (hn : Function.Injective node) :
    rankDetector s node (halfOrderMatrix (OrderedNode s)) =
      -rankDetector s node (Matrix.of (fun p q => triangleCoefficient s p q)) := by
  have hrow := rankDetector_additive s node hn (card_orderedNode s) (rowCut s) (fun _ => 0)
  simp only [add_zero] at hrow
  change rankDetector s node (Matrix.of (fun p (_ : OrderedNode s) => rowCut s p)) = 0 at hrow
  have hconst := rankDetector_additive s node hn (card_orderedNode s) (fun _ => (1/2 : ℝ)) (fun _ => 0)
  simp only [add_zero] at hconst
  change rankDetector s node (Matrix.of (fun (_ _ : OrderedNode s) => (1/2 : ℝ))) = 0 at hconst
  have hlower : rankDetector s node (strictLowerMatrix (OrderedNode s)) =
      rankDetector s node (Matrix.of (fun p q => triangleCoefficient s p q)) := by
    rw [lower_triangle_decomposition, map_add, map_add, hrow, rankDetector_diagonal, add_zero, add_zero]
  rw [halfOrder_decomposition, map_sub, map_sub, hconst, hlower, rankDetector_diagonal,
    zero_sub, sub_zero]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/WeightedGram.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open scoped BigOperators
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem weightedGram_eq_sum (A : Matrix κ κ ℝ) (w : κ → ℝ) :
    A * Matrix.diagonal w * A.transpose =
      ∑ k, w k • Matrix.vecMulVec (fun i => A i k) (fun i => A i k) := by
  funext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem weightedGram_isUnit (A : Matrix κ κ ℝ) (w : κ → ℝ)
    (hA : IsUnit A) (hw : ∀ k, w k ≠ 0) : IsUnit (A * Matrix.diagonal w * A.transpose) := by
  have hD : IsUnit (Matrix.diagonal w) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => hw k)
  exact (hA.mul hD).mul ((Matrix.isUnit_transpose A).mpr hA)

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/TriangleFactorization.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open scoped BigOperators

def triangleDiagonalWeight (s : ℕ) (node : OrderedNode s → ℝ) (j : BiExponent s) : ℝ :=
  let pq := triangleNodePair s (triangleCoordEquiv s j)
  triangleCoefficient s pq.1 pq.2 * detectorWeight node pq.1 pq.2

theorem triangleDiagonalWeight_ne_zero (s : ℕ) (node : OrderedNode s → ℝ)
    (hn : Function.Injective node) (j : BiExponent s) : triangleDiagonalWeight s node j ≠ 0 := by
  let pq := triangleNodePair s (triangleCoordEquiv s j)
  have hmem : (pq.1.val,pq.2.val) ∈ twoTriangle s := (triangleCoordEquiv s j).property
  have hpq : pq.1 ≠ pq.2 := by
    intro he
    have hv := congrArg Subtype.val he
    rw [mem_twoTriangle] at hmem
    omega
  exact mul_ne_zero ((triangleCoefficient_ne_zero_iff s pq.1 pq.2).mpr hmem)
    (detectorWeight_ne_zero node hn hpq)

theorem rankDetector_triangle_sum (s : ℕ) (node : OrderedNode s → ℝ) :
    rankDetector s node (fun p q => triangleCoefficient s p q) =
      ∑ j : BiExponent s,
        let pq := triangleNodePair s (triangleCoordEquiv s j)
        triangleCoefficient s pq.1 pq.2 • detectorAtom s node pq.1 pq.2 := by
  let f := fun pq : OrderedNode s × OrderedNode s =>
    triangleCoefficient s pq.1 pq.2 • detectorAtom s node pq.1 pq.2
  have hfull : rankDetector s node (fun p q => triangleCoefficient s p q) = ∑ pq, f pq :=
    (Fintype.sum_prod_type f).symm
  have hfilter : (∑ pq ∈ orderedTriangle s, f pq) = ∑ pq, f pq := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro pq hpq hnot
    have hm : (pq.1.val,pq.2.val) ∉ twoTriangle s := by simpa [orderedTriangle] using hnot
    have hz : triangleCoefficient s pq.1 pq.2 = 0 :=
      not_ne_iff.mp (mt (triangleCoefficient_ne_zero_iff s pq.1 pq.2).mp hm)
    simp only [f, hz, zero_smul]
  rw [hfull, ← hfilter, ← Finset.sum_coe_sort]
  exact ((triangleCoordEquiv s).trans (triangleNodeEquiv s)).sum_comp
    (fun pq : ↥(orderedTriangle s) => f pq.val) |>.symm

theorem rankDetector_triangle_factorization (s : ℕ) (node : OrderedNode s → ℝ) :
    rankDetector s node (fun p q => triangleCoefficient s p q) =
      triangleMatrix s (extendOrderedNode s node) * Matrix.diagonal (triangleDiagonalWeight s node) *
        (triangleMatrix s (extendOrderedNode s node)).transpose := by
  rw [rankDetector_triangle_sum, weightedGram_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [triangleDiagonalWeight, detectorAtom, smul_smul]
  congr 2
  · funext ab
    exact (triangleMatrix_ordered_entry s node ab j).symm
  · funext ab
    exact (triangleMatrix_ordered_entry s node ab j).symm

theorem rankDetector_ordered_isUnit (s : ℕ) (node : OrderedNode s → ℝ)
    (hn : Function.Injective node) :
    IsUnit (rankDetector s node (halfOrderMatrix (OrderedNode s))) := by
  rw [rankDetector_halfOrder_reduction s node hn]
  apply IsUnit.neg
  change IsUnit (rankDetector s node (fun p q => triangleCoefficient s p q))
  rw [rankDetector_triangle_factorization]
  exact weightedGram_isUnit _ _
    (triangleMatrix_isUnit s (extendOrderedNode s node) (extendOrderedNode_injOn s node hn))
    (triangleDiagonalWeight_ne_zero s node hn)

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/MatrixRankBounds.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open Module
open scoped BigOperators
variable {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq ρ]

theorem matrix_rank_eq_zero_iff
    {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (A : Matrix κ ρ ℝ) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro ha
    have hf : A.mulVecLin = 0 :=
      LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp ha)
    funext i j
    have hh := congrArg (fun f : (ρ → ℝ) →ₗ[ℝ] (κ → ℝ) => f (Pi.single j 1) i) hf
    simpa [Matrix.mulVec_single] using hh
  · rintro rfl
    exact Matrix.rank_zero

theorem matrix_rank_add_le
    {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (A B : Matrix κ ρ ℝ) : (A+B).rank ≤ A.rank+B.rank := by
  change finrank ℝ (LinearMap.range (A+B).mulVecLin) ≤ _
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem matrix_rank_smul_le
    {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (c : ℝ) (A : Matrix κ ρ ℝ) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc, Matrix.rank_zero]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

theorem matrix_rank_sum_le {α : Type*} (S : Finset α) (A : α → Matrix κ ρ ℝ) :
    (∑ a ∈ S, A a).rank ≤ ∑ a ∈ S, (A a).rank := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/DetectorRank.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem detectorAtom_rank_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (node : ι → ℝ) (p q : ι) :
    (detectorAtom s node p q).rank ≤ 1 :=
  (matrix_rank_smul_le _ _).trans (Matrix.rank_vecMulVec_le _ _)

theorem detectorAtom_rank_one (s : ℕ) (hs : 0 < s) (node : ι → ℝ)
    (hn : Function.Injective node) {p q : ι} (hpq : p ≠ q) :
    (detectorAtom s node p q).rank = 1 := by
  have hw := detectorWeight_ne_zero node hn hpq
  have hne : detectorAtom s node p q ≠ 0 := by
    intro hz
    have he := congrArg (fun A : Matrix (BiExponent s) (BiExponent s) ℝ =>
      A (⟨0,hs⟩,⟨0,hs⟩) (⟨0,hs⟩,⟨0,hs⟩)) hz
    apply hw
    simpa [detectorAtom, detectorVector, Matrix.vecMulVec_apply] using he
  have hr0 := (matrix_rank_eq_zero_iff (detectorAtom s node p q)).not.mpr hne
  have hr1 := detectorAtom_rank_le_one s node p q
  omega

theorem rankDetector_single (s : ℕ) (node : ι → ℝ) (p q : ι) (c : ℝ) :
    rankDetector s node (Matrix.single p q c) = c • detectorAtom s node p q := by
  change (∑ i, ∑ j, Matrix.single p q c i j • detectorAtom s node i j) = _
  simp [Matrix.single_apply, ite_and]

theorem rankDetector_support_bound (s : ℕ) (node : ι → ℝ) (H : Matrix ι ι ℝ) :
    (rankDetector s node H).rank ≤
      (Finset.univ.filter (fun pq : ι × ι => pq.1 ≠ pq.2 ∧ H pq.1 pq.2 ≠ 0)).card := by
  let S := Finset.univ.filter (fun pq : ι × ι => pq.1 ≠ pq.2 ∧ H pq.1 pq.2 ≠ 0)
  have he : rankDetector s node H = ∑ pq ∈ S, H pq.1 pq.2 • detectorAtom s node pq.1 pq.2 := by
    change (∑ p, ∑ q, H p q • detectorAtom s node p q) = _
    rw [← Fintype.sum_prod_type (fun pq : ι × ι => H pq.1 pq.2 • detectorAtom s node pq.1 pq.2)]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro pq hpq hnot
    have hnot' : ¬(pq.1 ≠ pq.2 ∧ H pq.1 pq.2 ≠ 0) := by simpa [S] using hnot
    by_cases heq : pq.1 = pq.2
    · simp [heq, detectorAtom_self]
    · have hz : H pq.1 pq.2 = 0 := by tauto
      rw [hz, zero_smul]
  rw [he]
  calc
    _ ≤ ∑ pq ∈ S, (H pq.1 pq.2 • detectorAtom s node pq.1 pq.2).rank := matrix_rank_sum_le S _
    _ ≤ ∑ _pq ∈ S, 1 := by
      apply Finset.sum_le_sum
      intro pq hpq
      exact (matrix_rank_smul_le _ _).trans (detectorAtom_rank_le_one s node pq.1 pq.2)
    _ = _ := by simp [S]

end Zarankiewicz

end

end OAI

-- ---- openai/math lean/OAI/Combinatorics/Crossing/HalfOrderInvertibility.lean ----
namespace OAI

noncomputable section
namespace Zarankiewicz
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rankDetector_halfOrder_isUnit [LinearOrder ι] (s : ℕ) (node : ι → ℝ)
    (hn : Function.Injective node) (hcard : Fintype.card ι = 2*s+1) :
    IsUnit (rankDetector s node (halfOrderMatrix ι)) := by
  let e : OrderedNode s ≃o ι :=
    (Fintype.orderIsoFinOfCardEq (OrderedNode s) (card_orderedNode s)).symm.trans
      (Fintype.orderIsoFinOfCardEq ι hcard)
  have hunit := rankDetector_ordered_isUnit s (node ∘ e) (hn.comp e.injective)
  have he := rankDetector_equiv s node e.toEquiv (halfOrderMatrix ι)
  change rankDetector s (node ∘ e) ((halfOrderMatrix ι).submatrix e e) =
    rankDetector s node (halfOrderMatrix ι) at he
  rw [halfOrderMatrix_orderIso e] at he
  rwa [he] at hunit

theorem lemma4_2 (s : ℕ) (hs : 0 < s) (node : ι → ℝ) (hn : Function.Injective node)
    (hcard : Fintype.card ι = 2*s+1) :
    (∀ r c : ι → ℝ, rankDetector s node (fun p q => r p+c q) = 0) ∧
    (∀ d : ι → ℝ, rankDetector s node (Matrix.diagonal d) = 0) ∧
    (∀ p q : ι, p ≠ q → (rankDetector s node (Matrix.single p q 1)).rank = 1) ∧
    (∀ order : LinearOrder ι, IsUnit (rankDetector s node (@halfOrderMatrix ι order))) := by
  refine ⟨rankDetector_additive s node hn hcard, rankDetector_diagonal s node, ?_, ?_⟩
  · intro p q hpq
    rw [rankDetector_single, one_smul]
    exact detectorAtom_rank_one s hs node hn hpq
  · intro order
    let := order
    exact rankDetector_halfOrder_isUnit s node hn hcard

end Zarankiewicz

end

end OAI

end OAIPort

-- ===== Angle part: winding angles of the arcs, signed intersection matrix =====

section AnglePart

open OMA.S_wp_turan_s_brick_factory_problem Set

/-- The dart of `K_{m,n}` from the left vertex `i` to the right vertex `p`. -/
def OMAProof.dartLR {m n : ℕ} (i : Fin m) (p : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).Dart :=
  ⟨(Sum.inl i, Sum.inr p), by simp [completeBipartiteGraph]⟩

/-- The arc of the edge `(i,p)` as a continuous path in `ℂ`, from the left to the right vertex. -/
noncomputable def OMAProof.gam {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i : Fin m) (p : Fin n) : C(unitInterval, ℂ) :=
  ⟨fun s => OMA.H3Proof.toComplex (D.arc (OMAProof.dartLR i p) s),
    OMA.H3Proof.continuous_toComplex.comp (D.arc (OMAProof.dartLR i p)).continuous⟩

/-- The arc of the edge `(i,p)` seen from the vertex `v`. -/
noncomputable def OMAProof.gamRel {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i : Fin m) (p : Fin n) (v : Fin m ⊕ Fin n) : C(unitInterval, ℂ) :=
  ⟨fun s => OMAProof.gam D i p s - OMA.H3Proof.toComplex (D.pos v),
    (OMAProof.gam D i p).continuous.sub continuous_const⟩

open Classical in
/-- Winding angle, in turns, of the arc of the edge `(i,p)` around the vertex `v`
(set to `0` when the arc passes through `v`). -/
noncomputable def OMAProof.ang {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i : Fin m) (p : Fin n) (v : Fin m ⊕ Fin n) : ℝ :=
  if h : ∀ s, OMAProof.gamRel D i p v s ≠ 0 then
    (OMA.H3Proof.logDelta (OMAProof.gamRel D i p v) h).im / (2 * Real.pi)
  else 0

lemma OMAProof.gam_zero {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i : Fin m) (p : Fin n) :
    OMAProof.gam D i p 0 = OMA.H3Proof.toComplex (D.pos (Sum.inl i)) := by
  change OMA.H3Proof.toComplex (D.arc (OMAProof.dartLR i p) 0) = _
  rw [(D.arc (OMAProof.dartLR i p)).source]
  rfl

lemma OMAProof.gam_one {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i : Fin m) (p : Fin n) :
    OMAProof.gam D i p 1 = OMA.H3Proof.toComplex (D.pos (Sum.inr p)) := by
  change OMA.H3Proof.toComplex (D.arc (OMAProof.dartLR i p) 1) = _
  rw [(D.arc (OMAProof.dartLR i p)).target]
  rfl

lemma OMAProof.gamRel_ne_zero {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i : Fin m) (p : Fin n) (v : Fin m ⊕ Fin n) (hv1 : v ≠ Sum.inl i) (hv2 : v ≠ Sum.inr p) :
    ∀ s, OMAProof.gamRel D i p v s ≠ 0 := by
  intro s hsub
  have heq : D.arc (OMAProof.dartLR i p) s = D.pos v :=
    OMA.H3Proof.toComplex_injective (sub_eq_zero.mp hsub)
  rcases OMA.H3Proof.unitInterval_cases s with rfl | rfl | hs
  · rw [(D.arc (OMAProof.dartLR i p)).source] at heq
    exact hv1 (D.pos_inj heq.symm)
  · rw [(D.arc (OMAProof.dartLR i p)).target] at heq
    exact hv2 (D.pos_inj heq.symm)
  · exact D.arc_avoids (OMAProof.dartLR i p) s hs ⟨v, heq.symm⟩

lemma OMAProof.ang_eq {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i : Fin m) (p : Fin n) (v : Fin m ⊕ Fin n) (hv : ∀ s, OMAProof.gamRel D i p v s ≠ 0) :
    OMAProof.ang D i p v =
      (OMA.H3Proof.logDelta (OMAProof.gamRel D i p v) hv).im / (2 * Real.pi) := by
  unfold OMAProof.ang
  rw [dif_pos hv]

/-- DEGREE LEMMA. For two independent edges `(i,p)`, `(k,q)` the alternating sum of the four
winding angles is the degree of `(s,t) ↦ arc (i,p) s - arc (k,q) t` on the boundary of the unit
square; it vanishes when the two arcs have no common interior point. -/
theorem OMAProof.cross_of_ang_ne_zero {m n : ℕ}
    (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i k : Fin m) (p q : Fin n) (hik : i ≠ k) (hpq : p ≠ q)
    (h : OMAProof.ang D i p (Sum.inl k) + OMAProof.ang D k q (Sum.inr p)
        - OMAProof.ang D i p (Sum.inr q) - OMAProof.ang D k q (Sum.inl i) ≠ 0) :
    (D.inner s(Sum.inl i, Sum.inr p) ∩ D.inner s(Sum.inl k, Sum.inr q)).Nonempty := by
  classical
  have hik' : (Sum.inl k : Fin m ⊕ Fin n) ≠ Sum.inl i := fun h => hik (Sum.inl_injective h).symm
  have hqp' : (Sum.inr q : Fin m ⊕ Fin n) ≠ Sum.inr p := fun h => hpq (Sum.inr_injective h).symm
  have n1 := OMAProof.gamRel_ne_zero D i p (Sum.inl k) hik' Sum.inl_ne_inr
  have n2 := OMAProof.gamRel_ne_zero D k q (Sum.inr p) Sum.inr_ne_inl
    (fun h => hpq (Sum.inr_injective h))
  have n3 := OMAProof.gamRel_ne_zero D i p (Sum.inr q) Sum.inr_ne_inl hqp'
  have n4 := OMAProof.gamRel_ne_zero D k q (Sum.inl i) (fun h => hik (Sum.inl_injective h))
    Sum.inl_ne_inr
  rw [OMAProof.ang_eq D i p _ n1, OMAProof.ang_eq D k q _ n2, OMAProof.ang_eq D i p _ n3,
    OMAProof.ang_eq D k q _ n4] at h
  by_contra hnot
  have hsep : ∀ x : unitInterval × unitInterval, OMAProof.gam D i p x.1 - OMAProof.gam D k q x.2 ≠ 0 := by
    rintro ⟨s, t⟩ hsub
    have harc : D.arc (OMAProof.dartLR i p) s = D.arc (OMAProof.dartLR k q) t :=
      OMA.H3Proof.toComplex_injective (sub_eq_zero.mp hsub)
    rcases OMA.H3Proof.unitInterval_cases s with rfl | rfl | hs
    · rw [(D.arc (OMAProof.dartLR i p)).source] at harc
      exact n4 t (sub_eq_zero.mpr (congrArg OMA.H3Proof.toComplex harc.symm))
    · rw [(D.arc (OMAProof.dartLR i p)).target] at harc
      exact n2 t (sub_eq_zero.mpr (congrArg OMA.H3Proof.toComplex harc.symm))
    · rcases OMA.H3Proof.unitInterval_cases t with rfl | rfl | ht
      · rw [(D.arc (OMAProof.dartLR k q)).source] at harc
        exact D.arc_avoids (OMAProof.dartLR i p) s hs ⟨Sum.inl k, harc.symm⟩
      · rw [(D.arc (OMAProof.dartLR k q)).target] at harc
        exact D.arc_avoids (OMAProof.dartLR i p) s hs ⟨Sum.inr q, harc.symm⟩
      · apply hnot
        refine ⟨D.arc (OMAProof.dartLR i p) s, ?_, ?_⟩
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_setOf_eq]
          exact ⟨OMAProof.dartLR i p, rfl, s, hs, rfl⟩
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_setOf_eq]
          exact ⟨OMAProof.dartLR k q, rfl, t, ht, harc.symm⟩
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun x => OMAProof.gam D i p x.1 - OMAProof.gam D k q x.2,
      ((OMAProof.gam D i p).continuous.comp continuous_fst).sub
        ((OMAProof.gam D k q).continuous.comp continuous_snd)⟩
  have hsq := OMA.H3Proof.logDelta_square F hsep
  have hside1 : OMA.H3Proof.logDelta
      ⟨fun s => F (s, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (fun s => hsep (s, 0)) = OMA.H3Proof.logDelta (OMAProof.gamRel D i p (Sum.inl k)) n1 := by
    apply OMA.H3Proof.logDelta_congr
    intro s
    change OMAProof.gam D i p s - OMAProof.gam D k q 0 = OMAProof.gam D i p s - _
    rw [OMAProof.gam_zero]
  have hside2 : OMA.H3Proof.logDelta
      ⟨fun t => F (1, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (fun t => hsep (1, t)) = OMA.H3Proof.logDelta (OMAProof.gamRel D k q (Sum.inr p)) n2 := by
    refine (OMA.H3Proof.logDelta_congr _ _ ?_).trans (OMA.H3Proof.logDelta_neg _ n2)
    intro t
    change OMAProof.gam D i p 1 - OMAProof.gam D k q t = -(OMAProof.gam D k q t - _)
    rw [OMAProof.gam_one]; ring
  have hside3 : OMA.H3Proof.logDelta
      ⟨fun s => F (s, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (fun s => hsep (s, 1)) = OMA.H3Proof.logDelta (OMAProof.gamRel D i p (Sum.inr q)) n3 := by
    apply OMA.H3Proof.logDelta_congr
    intro s
    change OMAProof.gam D i p s - OMAProof.gam D k q 1 = OMAProof.gam D i p s - _
    rw [OMAProof.gam_one]
  have hside4 : OMA.H3Proof.logDelta
      ⟨fun t => F (0, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (fun t => hsep (0, t)) = OMA.H3Proof.logDelta (OMAProof.gamRel D k q (Sum.inl i)) n4 := by
    refine (OMA.H3Proof.logDelta_congr _ _ ?_).trans (OMA.H3Proof.logDelta_neg _ n4)
    intro t
    change OMAProof.gam D i p 0 - OMAProof.gam D k q t = -(OMAProof.gam D k q t - _)
    rw [OMAProof.gam_zero]; ring
  rw [hside1, hside2, hside3, hside4] at hsq
  have him := congrArg Complex.im hsq
  simp only [Complex.add_im, Complex.sub_im, Complex.zero_im] at him
  apply h
  rw [← add_div, ← sub_div, ← sub_div, him, zero_div]

/-- Angle difference of two arcs leaving the left vertex `i`: winding angle of the arc `(i,q)`
around the right vertex `p` minus the winding angle of the arc `(i,p)` around the right vertex `q`. -/
noncomputable def OMAProof.psi {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i : Fin m) (p q : Fin n) : ℝ :=
  OMAProof.ang D i q (Sum.inr p) - OMAProof.ang D i p (Sum.inr q)

-- ---- generic winding-angle lemmas for paths in the plane ----

open Classical in
/-- Winding angle, in turns, of a nonvanishing path around the origin (`0` if the path vanishes). -/
noncomputable def OMAProof.wind (γ : C(unitInterval, ℂ)) : ℝ :=
  if h : ∀ s, γ s ≠ 0 then (OMA.H3Proof.logDelta γ h).im / (2 * Real.pi) else 0

/-- The path `γ - c`. -/
noncomputable def OMAProof.shift (γ : C(unitInterval, ℂ)) (c : ℂ) : C(unitInterval, ℂ) :=
  ⟨fun s => γ s - c, γ.continuous.sub continuous_const⟩

/-- The path `γ` truncated at the parameter `τ` (and reparametrized by the unit interval). -/
noncomputable def OMAProof.trunc (γ : C(unitInterval, ℂ)) (τ : unitInterval) : C(unitInterval, ℂ) :=
  ⟨fun s => γ ⟨(τ : ℝ) * (s : ℝ), unitInterval.mul_mem τ.2 s.2⟩,
    γ.continuous.comp (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)⟩

/-- The parameter `1 - σ (1 - a)`, moving from `1` to `a`. -/
def OMAProof.lerpI (a σ : unitInterval) : unitInterval :=
  ⟨1 - (σ : ℝ) * (1 - (a : ℝ)), by
    have h1 := σ.2.1; have h2 := σ.2.2; have h3 := a.2.1; have h4 := a.2.2
    constructor <;> nlinarith⟩

/-- The tail of `X` between the parameters `a` and `1`, seen from the starting point `X 0`. -/
noncomputable def OMAProof.tailPath (X : C(unitInterval, ℂ)) (a : unitInterval) : C(unitInterval, ℂ) :=
  ⟨fun σ => X 0 - X (OMAProof.lerpI a σ),
    continuous_const.sub (X.continuous.comp (Continuous.subtype_mk
      (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _))⟩

/-- Winding angle of the tail of `X` around its starting point. -/
noncomputable def OMAProof.tailW (X : C(unitInterval, ℂ)) (a : unitInterval) : ℝ :=
  OMAProof.wind (OMAProof.tailPath X a)

/-- Angle difference of two paths: winding of `Y` around the endpoint of `X` minus winding of `X`
around the endpoint of `Y`. -/
noncomputable def OMAProof.psiP (X Y : C(unitInterval, ℂ)) : ℝ :=
  OMAProof.wind (OMAProof.shift Y (X 1)) - OMAProof.wind (OMAProof.shift X (Y 1))

lemma OMAProof.wind_eq (γ : C(unitInterval, ℂ)) (h : ∀ s, γ s ≠ 0) :
    OMAProof.wind γ = (OMA.H3Proof.logDelta γ h).im / (2 * Real.pi) := by
  unfold OMAProof.wind
  rw [dif_pos h]

/-- G2 -/
lemma OMAProof.exp_logDelta (γ : C(unitInterval, ℂ)) (h : ∀ s, γ s ≠ 0) :
    Complex.exp (OMA.H3Proof.logDelta γ h) = γ 1 / γ 0 := by
  obtain ⟨Γ, hΓ⟩ := OMA.H3Proof.exists_exp_lift_path γ h
  rw [OMA.H3Proof.logDelta_eq_of_lift γ h Γ hΓ, Complex.exp_sub, hΓ 1, hΓ 0]

/-- G3: a path that starts at `c` and stays in the open half-plane around the direction `c`
winds by less than a quarter turn. -/
lemma OMAProof.wind_lt_quarter (γ : C(unitInterval, ℂ)) (c : ℂ) (h0 : γ 0 = c)
    (hpos : ∀ s, 0 < (γ s * (starRingEnd ℂ) c).re) : |OMAProof.wind γ| < 1 / 4 := by
  have hc : c ≠ 0 := by rintro rfl; have := hpos 0; simp at this
  have hγ : ∀ s, γ s ≠ 0 := fun s h => by have := hpos s; rw [h, zero_mul] at this; simp at this
  have hcc : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).mpr hc
  have hprod : ∀ s, γ s * (starRingEnd ℂ) c ≠ 0 := fun s => mul_ne_zero (hγ s) hcc
  let Γ : C(unitInterval, ℂ) := ⟨fun s => Complex.log (γ s * (starRingEnd ℂ) c) - Complex.log ((starRingEnd ℂ) c),
    (Continuous.clog (γ.continuous.mul continuous_const) (fun s => Or.inl (hpos s))).sub continuous_const⟩
  have hΓ : ∀ s, Complex.exp (Γ s) = γ s := fun s => by
    change Complex.exp (Complex.log (γ s * (starRingEnd ℂ) c) - Complex.log ((starRingEnd ℂ) c)) = γ s
    rw [Complex.exp_sub, Complex.exp_log (hprod s), Complex.exp_log hcc, mul_div_cancel_right₀ _ hcc]
  rw [OMAProof.wind_eq γ hγ, OMA.H3Proof.logDelta_eq_of_lift γ hγ Γ hΓ]
  change |(Complex.log (γ 1 * (starRingEnd ℂ) c) - Complex.log ((starRingEnd ℂ) c)
    - (Complex.log (γ 0 * (starRingEnd ℂ) c) - Complex.log ((starRingEnd ℂ) c))).im / (2 * Real.pi)| < 1/4
  have h00 : γ 0 * (starRingEnd ℂ) c = ((Complex.normSq c : ℝ) : ℂ) := by rw [h0, Complex.mul_conj]
  have harg0 : Complex.arg (γ 0 * (starRingEnd ℂ) c) = 0 := by
    rw [h00]; exact Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg c)
  have harg1 : |Complex.arg (γ 1 * (starRingEnd ℂ) c)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hpos 1))
  simp only [Complex.sub_im, Complex.log_im, harg0]
  rw [show ∀ a b : ℝ, a - b - (0 - b) = a from fun a b => by ring]
  have hpi := Real.pi_pos
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi), div_lt_iff₀ (by positivity)]
  linarith

/-- G4: first exit from a disc around the starting point. -/
lemma OMAProof.exists_exit (α : C(unitInterval, ℂ)) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ ‖α 1 - α 0‖) :
    ∃ τ : unitInterval, τ ≠ 0 ∧ ‖α τ - α 0‖ = ρ ∧ ∀ s : unitInterval, s ≤ τ → ‖α s - α 0‖ ≤ ρ := by
  set f : ℝ → ℝ := fun x => ‖α (Set.projIcc 0 1 zero_le_one x) - α 0‖ with hfdef
  have hf : Continuous f := continuous_norm.comp ((α.continuous.comp continuous_projIcc).sub continuous_const)
  set S : Set ℝ := Set.Icc (0:ℝ) 1 ∩ {x | ρ ≤ f x} with hSdef
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hf)
  have hfv : ∀ s : unitInterval, f (s:ℝ) = ‖α s - α 0‖ := by
    intro s; simp only [hfdef, Set.projIcc_val]
  have h1S : (1:ℝ) ∈ S := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    show ρ ≤ f 1
    have := hfv 1; simp only [Set.Icc.coe_one] at this; rw [this]; exact h1
  obtain ⟨x₀, hx₀S, hx₀l⟩ := hSc.exists_isLeast ⟨1, h1S⟩
  have hf0 : f 0 = 0 := by
    have := hfv 0; simp only [Set.Icc.coe_zero] at this; rw [this, sub_self, norm_zero]
  have hx₀pos : 0 < x₀ := by
    rcases lt_or_eq_of_le hx₀S.1.1 with h | h
    · exact h
    · exfalso; have := hx₀S.2; simp only [Set.mem_setOf_eq] at this; rw [← h, hf0] at this; linarith
  have hclaim : f x₀ ≤ ρ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.mp (hf.continuousAt.eventually (lt_mem_nhds hcon))
    have hmem : max 0 (x₀ - δ/2) ∈ S := by
      refine ⟨⟨le_max_left _ _, max_le zero_le_one (by linarith [hx₀S.1.2])⟩, ?_⟩
      show ρ ≤ f (max 0 (x₀ - δ/2))
      apply le_of_lt; apply hδf
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := le_max_right 0 (x₀ - δ/2); linarith
      · have := max_le (le_of_lt hx₀pos) (show x₀ - δ/2 ≤ x₀ by linarith); linarith
    have := hx₀l hmem
    have hlt : max 0 (x₀ - δ/2) < x₀ := max_lt hx₀pos (by linarith)
    linarith
  refine ⟨⟨x₀, hx₀S.1⟩, ?_, ?_, ?_⟩
  · intro h; have := congrArg Subtype.val h; simp at this; linarith
  · rw [← hfv ⟨x₀, hx₀S.1⟩]; exact le_antisymm hclaim hx₀S.2
  · intro s hs
    rw [← hfv s]
    have hs' : (s:ℝ) ≤ x₀ := hs
    rcases lt_or_eq_of_le hs' with h | h
    · by_contra hcon
      push_neg at hcon
      have := hx₀l ⟨s.2, le_of_lt hcon⟩
      linarith
    · rw [h]; exact hclaim

lemma OMAProof.trunc_side (X Y : C(unitInterval, ℂ)) (h0 : X 0 = Y 0)
    (hXY : ∀ s t, X s = Y t → s = 0 ∧ t = 0) (a b : unitInterval) (ha : a ≠ 0) :
    OMAProof.wind (OMAProof.shift Y (X 1))
      + OMAProof.wind ⟨fun σ => Y (OMAProof.lerpI b σ) - X (OMAProof.lerpI a σ),
          (Y.continuous.comp (Continuous.subtype_mk
            (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _)).sub
          (X.continuous.comp (Continuous.subtype_mk
            (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _))⟩
      - OMAProof.wind (OMAProof.shift (OMAProof.trunc Y b) (OMAProof.trunc X a 1))
      - OMAProof.tailW X a = 0 := by
  have h10 : (1:unitInterval) ≠ 0 := fun h => by have := congrArg Subtype.val h; simp at this
  have hla : ∀ σ, OMAProof.lerpI a σ ≠ 0 := fun σ h => by
    have h1 := congrArg Subtype.val h
    change 1 - (σ : ℝ) * (1 - (a : ℝ)) = 0 at h1
    have : (a:ℝ) ≤ 0 := by nlinarith [σ.2.1, σ.2.2, a.2.1, a.2.2]
    exact ha (Subtype.ext (le_antisymm this a.2.1))
  have n1 : ∀ s, OMAProof.shift Y (X 1) s ≠ 0 := fun s h =>
    h10 (hXY 1 s (sub_eq_zero.mp h).symm).1
  have nE : ∀ σ, (⟨fun σ => Y (OMAProof.lerpI b σ) - X (OMAProof.lerpI a σ),
          (Y.continuous.comp (Continuous.subtype_mk
            (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _)).sub
          (X.continuous.comp (Continuous.subtype_mk
            (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _))⟩ :
            C(unitInterval, ℂ)) σ ≠ 0 := fun σ h =>
    hla σ (hXY _ _ (sub_eq_zero.mp h).symm).1
  have n3 : ∀ s, OMAProof.shift (OMAProof.trunc Y b) (OMAProof.trunc X a 1) s ≠ 0 := fun s h =>
    ha (Subtype.ext (by
      have := congrArg Subtype.val (hXY _ _ (sub_eq_zero.mp h).symm).1
      simpa using this))
  have n4 : ∀ σ, OMAProof.tailPath X a σ ≠ 0 := fun σ h =>
    hla σ (hXY _ 0 ((sub_eq_zero.mp h).symm.trans h0)).1
  have hl : ∀ c, Continuous fun σ => OMAProof.lerpI c σ := fun c =>
    Continuous.subtype_mk (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _
  let G : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => Y ⟨(OMAProof.lerpI b p.2 : ℝ) * (p.1 : ℝ), unitInterval.mul_mem (OMAProof.lerpI b p.2).2 p.1.2⟩
      - X (OMAProof.lerpI a p.2),
      (Y.continuous.comp (Continuous.subtype_mk ((continuous_subtype_val.comp ((hl b).comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst)) _)).sub (X.continuous.comp ((hl a).comp continuous_snd))⟩
  have hG : ∀ p, G p ≠ 0 := fun p h => hla p.2 (hXY _ _ (sub_eq_zero.mp h).symm).1
  have hsq := OMA.H3Proof.logDelta_square G hG
  have s1 : OMA.H3Proof.logDelta ⟨fun s => G (s, 0), G.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (fun s => hG (s, 0)) = OMA.H3Proof.logDelta _ n1 := by
    apply OMA.H3Proof.logDelta_congr; intro s
    show Y _ - X _ = Y s - X 1
    congr 2 <;> apply Subtype.ext <;> simp [OMAProof.lerpI]
  have s2 : OMA.H3Proof.logDelta ⟨fun t => G (1, t), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (fun t => hG (1, t)) = OMA.H3Proof.logDelta _ nE := by
    apply OMA.H3Proof.logDelta_congr; intro s
    show Y _ - X _ = Y _ - X _
    congr 2 <;> apply Subtype.ext <;> simp [OMAProof.lerpI]
  have s3 : OMA.H3Proof.logDelta ⟨fun s => G (s, 1), G.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (fun s => hG (s, 1)) = OMA.H3Proof.logDelta _ n3 := by
    apply OMA.H3Proof.logDelta_congr; intro s
    show Y _ - X _ = Y _ - X _
    congr 2 <;> apply Subtype.ext <;> simp [OMAProof.lerpI]
  have s4 : OMA.H3Proof.logDelta ⟨fun t => G (0, t), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (fun t => hG (0, t)) = OMA.H3Proof.logDelta _ n4 := by
    apply OMA.H3Proof.logDelta_congr; intro s
    show Y _ - X _ = X 0 - X _
    rw [h0]
    congr 2; apply Subtype.ext; simp
  rw [s1, s2, s3, s4] at hsq
  have him := congrArg Complex.im hsq
  simp only [Complex.add_im, Complex.sub_im, Complex.zero_im] at him
  unfold OMAProof.tailW
  rw [OMAProof.wind_eq _ n1, OMAProof.wind_eq _ nE, OMAProof.wind_eq _ n3, OMAProof.wind_eq _ n4]
  rw [← add_div, ← sub_div, ← sub_div, him, zero_div]

/-- G5: truncating two paths with a common starting point, disjoint otherwise, changes their angle
difference by a coboundary. -/
lemma OMAProof.psiP_trunc (X Y : C(unitInterval, ℂ)) (h0 : X 0 = Y 0)
    (hXY : ∀ s t, X s = Y t → s = 0 ∧ t = 0) (a b : unitInterval) (ha : a ≠ 0) (hb : b ≠ 0) :
    OMAProof.psiP X Y = OMAProof.psiP (OMAProof.trunc X a) (OMAProof.trunc Y b)
      + OMAProof.tailW X a - OMAProof.tailW Y b := by
  have negw : ∀ (γ δ : C(unitInterval, ℂ)), (∀ s, δ s = -γ s) → OMAProof.wind δ = OMAProof.wind γ := by
    intro γ δ hs
    by_cases h : ∀ s, γ s ≠ 0
    · have hδ : ∀ s, δ s ≠ 0 := fun s => by rw [hs]; exact neg_ne_zero.mpr (h s)
      rw [OMAProof.wind_eq _ h, OMAProof.wind_eq _ hδ]
      congr 2
      exact (OMA.H3Proof.logDelta_congr hδ _ hs).trans (OMA.H3Proof.logDelta_neg γ h)
    · have hδ : ¬ ∀ s, δ s ≠ 0 := fun h' => h (fun s hz => h' s (by rw [hs, hz, neg_zero]))
      unfold OMAProof.wind
      rw [dif_neg h, dif_neg hδ]
  have hw : OMAProof.wind ⟨fun σ => X (OMAProof.lerpI a σ) - Y (OMAProof.lerpI b σ), (X.continuous.comp (Continuous.subtype_mk
            (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _)).sub
          (Y.continuous.comp (Continuous.subtype_mk
            (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _))⟩
      = OMAProof.wind ⟨fun σ => Y (OMAProof.lerpI b σ) - X (OMAProof.lerpI a σ), (Y.continuous.comp (Continuous.subtype_mk
            (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _)).sub
          (X.continuous.comp (Continuous.subtype_mk
            (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _))⟩ :=
    negw _ _ (fun σ => (neg_sub _ _).symm)
  have e1 := OMAProof.trunc_side X Y h0 hXY a b ha
  have e2 := OMAProof.trunc_side Y X h0.symm (fun s t h => (hXY t s h.symm).symm) b a hb
  unfold OMAProof.psiP
  linarith

/-- G6: the cyclic sum of the angle differences of a tripod is a half-integer. -/
lemma OMAProof.psiP_sum_half_int (A B C : C(unitInterval, ℂ)) (h0 : A 0 = B 0) (h0' : B 0 = C 0)
    (hAB : ∀ s t, A s = B t → s = 0 ∧ t = 0) (hBC : ∀ s t, B s = C t → s = 0 ∧ t = 0)
    (hCA : ∀ s t, C s = A t → s = 0 ∧ t = 0) :
    ∃ k : ℤ, OMAProof.psiP A B + OMAProof.psiP B C + OMAProof.psiP C A = (k : ℝ) + 1 / 2 := by
  have h10 : (1:unitInterval) ≠ 0 := fun h => by have := congrArg Subtype.val h; simp at this
  have n1 : ∀ s, OMAProof.shift B (A 1) s ≠ 0 := fun s h =>
    h10 (hAB 1 s (sub_eq_zero.mp (show B s - A 1 = 0 from h)).symm).1
  have n2 : ∀ s, OMAProof.shift A (B 1) s ≠ 0 := fun s h =>
    h10 (hAB s 1 (sub_eq_zero.mp (show A s - B 1 = 0 from h))).2
  have n3 : ∀ s, OMAProof.shift C (B 1) s ≠ 0 := fun s h =>
    h10 (hBC 1 s (sub_eq_zero.mp (show C s - B 1 = 0 from h)).symm).1
  have n4 : ∀ s, OMAProof.shift B (C 1) s ≠ 0 := fun s h =>
    h10 (hBC s 1 (sub_eq_zero.mp (show B s - C 1 = 0 from h))).2
  have n5 : ∀ s, OMAProof.shift A (C 1) s ≠ 0 := fun s h =>
    h10 (hCA 1 s (sub_eq_zero.mp (show A s - C 1 = 0 from h)).symm).1
  have n6 : ∀ s, OMAProof.shift C (A 1) s ≠ 0 := fun s h =>
    h10 (hCA s 1 (sub_eq_zero.mp (show C s - A 1 = 0 from h))).2
  have e1 := OMAProof.exp_logDelta _ n1
  have e2 := OMAProof.exp_logDelta _ n2
  have e3 := OMAProof.exp_logDelta _ n3
  have e4 := OMAProof.exp_logDelta _ n4
  have e5 := OMAProof.exp_logDelta _ n5
  have e6 := OMAProof.exp_logDelta _ n6
  change _ = (B 1 - A 1) / (B 0 - A 1) at e1
  change _ = (A 1 - B 1) / (A 0 - B 1) at e2
  change _ = (C 1 - B 1) / (C 0 - B 1) at e3
  change _ = (B 1 - C 1) / (B 0 - C 1) at e4
  change _ = (A 1 - C 1) / (A 0 - C 1) at e5
  change _ = (C 1 - A 1) / (C 0 - A 1) at e6
  have hab : A 1 - B 1 ≠ 0 := fun h => h10 (hAB 1 1 (sub_eq_zero.mp h)).1
  have hbc : B 1 - C 1 ≠ 0 := fun h => h10 (hBC 1 1 (sub_eq_zero.mp h)).1
  have hca : C 1 - A 1 ≠ 0 := fun h => h10 (hCA 1 1 (sub_eq_zero.mp h)).1
  have hxa : A 0 - A 1 ≠ 0 := fun h => h10 (hAB 1 0 ((sub_eq_zero.mp h).symm.trans h0)).1
  have hxb : A 0 - B 1 ≠ 0 := fun h => h10 (hAB 0 1 (sub_eq_zero.mp h)).2
  have hxc : A 0 - C 1 ≠ 0 := fun h => h10 (hCA 1 0 (sub_eq_zero.mp h).symm).1
  have hba : B 1 - A 1 ≠ 0 := fun h => hab (by rw [← neg_sub, h, neg_zero])
  have hcb : C 1 - B 1 ≠ 0 := fun h => hbc (by rw [← neg_sub, h, neg_zero])
  have hac : A 1 - C 1 ≠ 0 := fun h => hca (by rw [← neg_sub, h, neg_zero])
  rw [← h0] at e1 e4
  rw [← h0', ← h0] at e3 e6
  unfold OMAProof.psiP
  rw [OMAProof.wind_eq _ n1, OMAProof.wind_eq _ n2, OMAProof.wind_eq _ n3,
    OMAProof.wind_eq _ n4, OMAProof.wind_eq _ n5, OMAProof.wind_eq _ n6]
  generalize OMA.H3Proof.logDelta _ n1 = L1 at e1 ⊢
  generalize OMA.H3Proof.logDelta _ n2 = L2 at e2 ⊢
  generalize OMA.H3Proof.logDelta _ n3 = L3 at e3 ⊢
  generalize OMA.H3Proof.logDelta _ n4 = L4 at e4 ⊢
  generalize OMA.H3Proof.logDelta _ n5 = L5 at e5 ⊢
  generalize OMA.H3Proof.logDelta _ n6 = L6 at e6 ⊢
  have hS : Complex.exp (L1 - L2 + L3 - L4 + L5 - L6) = Complex.exp (Real.pi * Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    simp only [Complex.exp_sub, Complex.exp_add, e1, e2, e3, e4, e5, e6]
    field_simp
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hS
  have him := congrArg Complex.im hk
  simp at him
  refine ⟨k, ?_⟩
  have hpi := Real.pi_pos
  rw [show L1.im / (2 * Real.pi) - L2.im / (2 * Real.pi) + (L3.im / (2 * Real.pi) - L4.im / (2 * Real.pi))
      + (L5.im / (2 * Real.pi) - L6.im / (2 * Real.pi))
      = (L1.im - L2.im + L3.im - L4.im + L5.im - L6.im) / (2 * Real.pi) by ring]
  rw [div_eq_iff (by positivity)]
  linarith

/-- G7: for a tripod inside a closed disc around its centre with the three endpoints on the
boundary circle, the cyclic sum of the angle differences is less than `3/2` in absolute value. -/
lemma OMAProof.psiP_sum_lt (A B C : C(unitInterval, ℂ)) (h0 : A 0 = B 0) (h0' : B 0 = C 0)
    (hAB : ∀ s t, A s = B t → s = 0 ∧ t = 0) (hBC : ∀ s t, B s = C t → s = 0 ∧ t = 0)
    (hCA : ∀ s t, C s = A t → s = 0 ∧ t = 0) (ρ : ℝ) (hρ : 0 < ρ)
    (hA1 : ‖A 1 - A 0‖ = ρ) (hB1 : ‖B 1 - B 0‖ = ρ) (hC1 : ‖C 1 - C 0‖ = ρ)
    (hA : ∀ s, ‖A s - A 0‖ ≤ ρ) (hB : ∀ s, ‖B s - B 0‖ ≤ ρ) (hC : ∀ s, ‖C s - C 0‖ ≤ ρ) :
    |OMAProof.psiP A B + OMAProof.psiP B C + OMAProof.psiP C A| < 3 / 2 := by
  have key : ∀ X Y : C(unitInterval, ℂ), X 0 = Y 0 → (∀ s, Y s ≠ X 1) → ‖X 1 - X 0‖ = ρ →
      (∀ s, ‖Y s - Y 0‖ ≤ ρ) → |OMAProof.wind (OMAProof.shift Y (X 1))| < 1 / 4 := by
    intro X Y hX0 hne hX1 hY
    apply OMAProof.wind_lt_quarter (OMAProof.shift Y (X 1)) (Y 0 - X 1) rfl
    intro s
    show 0 < ((Y s - X 1) * (starRingEnd ℂ) (Y 0 - X 1)).re
    have hw : ‖Y s - Y 0‖ ≤ ρ := hY s
    have hz : ‖X 1 - Y 0‖ = ρ := by rw [← hX0]; exact hX1
    have hne' : Y s - Y 0 - (X 1 - Y 0) ≠ 0 := by
      intro h; apply hne s; linear_combination h
    have hpos := Complex.normSq_pos.mpr hne'
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz] at hpos
    have e : ((Y s - X 1) * (starRingEnd ℂ) (Y 0 - X 1)).re
        = Complex.normSq (X 1 - Y 0) - ((Y s - Y 0) * (starRingEnd ℂ) (X 1 - Y 0)).re := by
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [e, Complex.normSq_eq_norm_sq, hz]
    have h0w := norm_nonneg (Y s - Y 0)
    nlinarith
  have h10 : (1:unitInterval) ≠ 0 := fun h => by have := congrArg Subtype.val h; simp at this
  have hA0 : A 0 = C 0 := h0.trans h0'
  have w1 := key A B h0 (fun s h => h10 (hAB 1 s h.symm).1) hA1 hB
  have w2 := key B A h0.symm (fun s h => h10 (hAB s 1 h).2) hB1 hA
  have w3 := key B C h0' (fun s h => h10 (hBC 1 s h.symm).1) hB1 hC
  have w4 := key C B h0'.symm (fun s h => h10 (hBC s 1 h).2) hC1 hB
  have w5 := key C A hA0.symm (fun s h => h10 (hCA 1 s h.symm).1) hC1 hA
  have w6 := key A C hA0 (fun s h => h10 (hCA s 1 h).2) hA1 hC
  unfold OMAProof.psiP
  rw [abs_lt] at w1 w2 w3 w4 w5 w6 ⊢
  constructor <;> linarith [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2, w4.1, w4.2, w5.1, w5.2, w6.1, w6.2]

/-- G8: TRIPOD LEMMA for paths. Three paths with a common starting point, pairwise disjoint apart
from it, have total angle defect plus or minus one half. -/
theorem OMAProof.tripod_paths (A B C : C(unitInterval, ℂ)) (h0 : A 0 = B 0) (h0' : B 0 = C 0)
    (hAB : ∀ s t, A s = B t → s = 0 ∧ t = 0) (hBC : ∀ s t, B s = C t → s = 0 ∧ t = 0)
    (hCA : ∀ s t, C s = A t → s = 0 ∧ t = 0) :
    OMAProof.psiP A B + OMAProof.psiP B C + OMAProof.psiP C A = 1 / 2 ∨
    OMAProof.psiP A B + OMAProof.psiP B C + OMAProof.psiP C A = -1 / 2 := by
  have h10 : (1:unitInterval) ≠ 0 := fun h => by have := congrArg Subtype.val h; simp at this
  have hA : A 1 - A 0 ≠ 0 := fun h => h10 (hAB 1 0 ((sub_eq_zero.mp h).trans h0)).1
  have hB : B 1 - B 0 ≠ 0 := fun h => h10 (hAB 0 1 (h0.trans (sub_eq_zero.mp h).symm)).2
  have hC : C 1 - C 0 ≠ 0 := fun h => h10 (hCA 1 0 ((sub_eq_zero.mp h).trans (h0.trans h0').symm)).1
  set ρ := min ‖A 1 - A 0‖ (min ‖B 1 - B 0‖ ‖C 1 - C 0‖) with hρdef
  have hρ : 0 < ρ := lt_min (norm_pos_iff.mpr hA) (lt_min (norm_pos_iff.mpr hB) (norm_pos_iff.mpr hC))
  obtain ⟨a, ha0, haρ, hale⟩ := OMAProof.exists_exit A ρ hρ (min_le_left _ _)
  obtain ⟨b, hb0, hbρ, hble⟩ := OMAProof.exists_exit B ρ hρ (min_le_of_right_le (min_le_left _ _))
  obtain ⟨c, hc0, hcρ, hcle⟩ := OMAProof.exists_exit C ρ hρ (min_le_of_right_le (min_le_right _ _))
  have t0 : ∀ (X : C(unitInterval, ℂ)) (τ : unitInterval), OMAProof.trunc X τ 0 = X 0 := by
    intro X τ; show X ⟨_, _⟩ = X _; exact congrArg X (Subtype.ext (by simp))
  have t1 : ∀ (X : C(unitInterval, ℂ)) (τ : unitInterval), OMAProof.trunc X τ 1 = X τ := by
    intro X τ; show X ⟨_, _⟩ = X _; exact congrArg X (Subtype.ext (by simp))
  have tle : ∀ (X : C(unitInterval, ℂ)) (τ : unitInterval),
      (∀ s : unitInterval, s ≤ τ → ‖X s - X 0‖ ≤ ρ) → ∀ s, ‖OMAProof.trunc X τ s - OMAProof.trunc X τ 0‖ ≤ ρ := by
    intro X τ h s
    rw [t0]
    exact h _ (Subtype.mk_le_mk.mpr (mul_le_of_le_one_right τ.2.1 s.2.2))
  have zer : ∀ (τ s : unitInterval), τ ≠ 0 → (⟨(τ:ℝ) * (s:ℝ), unitInterval.mul_mem τ.2 s.2⟩ : unitInterval) = 0 → s = 0 := by
    intro τ s hτ h
    have h1 := congrArg Subtype.val h
    simp only [Set.Icc.coe_zero] at h1
    have hτ' : (τ:ℝ) ≠ 0 := fun h => hτ (Subtype.ext h)
    exact Subtype.ext (by simpa using (mul_eq_zero.mp h1).resolve_left hτ')
  have dis : ∀ (X Y : C(unitInterval, ℂ)) (τ τ' : unitInterval), τ ≠ 0 → τ' ≠ 0 →
      (∀ s t, X s = Y t → s = 0 ∧ t = 0) →
      ∀ s t, OMAProof.trunc X τ s = OMAProof.trunc Y τ' t → s = 0 ∧ t = 0 := by
    intro X Y τ τ' hτ hτ' hXY s t h
    have := hXY _ _ h
    exact ⟨zer τ s hτ this.1, zer τ' t hτ' this.2⟩
  have e1 := OMAProof.psiP_trunc A B h0 hAB a b ha0 hb0
  have e2 := OMAProof.psiP_trunc B C h0' hBC b c hb0 hc0
  have e3 := OMAProof.psiP_trunc C A (h0.trans h0').symm hCA c a hc0 ha0
  have hsum : OMAProof.psiP A B + OMAProof.psiP B C + OMAProof.psiP C A =
      OMAProof.psiP (OMAProof.trunc A a) (OMAProof.trunc B b)
      + OMAProof.psiP (OMAProof.trunc B b) (OMAProof.trunc C c)
      + OMAProof.psiP (OMAProof.trunc C c) (OMAProof.trunc A a) := by linarith
  have g0 : OMAProof.trunc A a 0 = OMAProof.trunc B b 0 := by rw [t0, t0, h0]
  have g0' : OMAProof.trunc B b 0 = OMAProof.trunc C c 0 := by rw [t0, t0, h0']
  have dAB := dis A B a b ha0 hb0 hAB
  have dBC := dis B C b c hb0 hc0 hBC
  have dCA := dis C A c a hc0 ha0 hCA
  obtain ⟨k, hk⟩ := OMAProof.psiP_sum_half_int _ _ _ g0 g0' dAB dBC dCA
  have hlt := OMAProof.psiP_sum_lt _ _ _ g0 g0' dAB dBC dCA ρ hρ
    (by rw [t1, t0]; exact haρ) (by rw [t1, t0]; exact hbρ) (by rw [t1, t0]; exact hcρ)
    (tle A a hale) (tle B b hble) (tle C c hcle)
  rw [hk, abs_lt] at hlt
  have k1 : (-2:ℝ) < k := by linarith [hlt.1]
  have k2 : (k:ℝ) < 1 := by linarith [hlt.2]
  have k1' : (-2:ℤ) < k := by exact_mod_cast k1
  have k2' : k < (1:ℤ) := by exact_mod_cast k2
  rw [hsum, hk]
  rcases (show k = -1 ∨ k = 0 by omega) with h | h
  · right; rw [h]; norm_num
  · left; rw [h]; norm_num

/-- L1: in a drawing without crossings between adjacent edges, two arcs leaving the same left
vertex meet only at that vertex. -/
lemma OMAProof.adj_arcs_disjoint {m n : ℕ}
    (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (hno : ∀ c ∈ D.crossings, ∀ v : Fin m ⊕ Fin n, ¬ (v ∈ c.1 ∧ v ∈ c.2.1)) (i : Fin m)
    (p q : Fin n) (hpq : p ≠ q) (s t : unitInterval)
    (h : OMAProof.gam D i p s = OMAProof.gam D i q t) : s = 0 ∧ t = 0 := by
  have harc : D.arc (OMAProof.dartLR i p) s = D.arc (OMAProof.dartLR i q) t :=
    OMA.H3Proof.toComplex_injective h
  rcases OMA.H3Proof.unitInterval_cases s with rfl | rfl | hs
  · rw [(D.arc (OMAProof.dartLR i p)).source] at harc
    rcases OMA.H3Proof.unitInterval_cases t with rfl | rfl | ht
    · exact ⟨rfl, rfl⟩
    · rw [(D.arc (OMAProof.dartLR i q)).target] at harc
      exact absurd (D.pos_inj harc) Sum.inl_ne_inr
    · exact absurd ⟨_, harc⟩ (D.arc_avoids (OMAProof.dartLR i q) t ht)
  · rw [(D.arc (OMAProof.dartLR i p)).target] at harc
    rcases OMA.H3Proof.unitInterval_cases t with rfl | rfl | ht
    · rw [(D.arc (OMAProof.dartLR i q)).source] at harc
      exact absurd (D.pos_inj harc) Sum.inr_ne_inl
    · rw [(D.arc (OMAProof.dartLR i q)).target] at harc
      exact absurd (Sum.inr_injective (D.pos_inj harc)) hpq
    · exact absurd ⟨_, harc⟩ (D.arc_avoids (OMAProof.dartLR i q) t ht)
  · rcases OMA.H3Proof.unitInterval_cases t with rfl | rfl | ht
    · rw [(D.arc (OMAProof.dartLR i q)).source] at harc
      exact absurd ⟨_, harc.symm⟩ (D.arc_avoids (OMAProof.dartLR i p) s hs)
    · rw [(D.arc (OMAProof.dartLR i q)).target] at harc
      exact absurd ⟨_, harc.symm⟩ (D.arc_avoids (OMAProof.dartLR i p) s hs)
    · exfalso
      have hc : (s(Sum.inl i, Sum.inr p), s(Sum.inl i, Sum.inr q), D.arc (OMAProof.dartLR i p) s)
          ∈ D.crossings := by
        refine ⟨by simp [completeBipartiteGraph], by simp [completeBipartiteGraph], ?_, ?_, ?_⟩
        · intro he
          rw [Sym2.eq_iff] at he
          rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hpq (Sum.inr_injective h2)
          · exact Sum.inl_ne_inr h1
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_setOf_eq]
          exact ⟨OMAProof.dartLR i p, rfl, s, hs, rfl⟩
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_setOf_eq]
          exact ⟨OMAProof.dartLR i q, rfl, t, ht, harc.symm⟩
      exact hno _ hc (Sum.inl i) ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

/-- G9 -/
lemma OMAProof.psi_eq_psiP {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n)))
    (i : Fin m) (p q : Fin n) :
    OMAProof.psi D i p q = OMAProof.psiP (OMAProof.gam D i p) (OMAProof.gam D i q) := by
  unfold OMAProof.psi OMAProof.psiP
  rw [OMAProof.gam_one, OMAProof.gam_one]
  rfl

/-- TRIPOD LEMMA. Three arcs leaving a left vertex `i`, pairwise disjoint apart from the vertex,
have total angle defect plus or minus one half (the sign is the cyclic order of the three arcs
around the vertex). -/
theorem OMAProof.tripod {m n : ℕ}
    (D : Drawing (completeBipartiteGraph (Fin m) (Fin n))) (hD : D.Good)
    (hno : ∀ c ∈ D.crossings, ∀ v : Fin m ⊕ Fin n, ¬ (v ∈ c.1 ∧ v ∈ c.2.1)) (i : Fin m)
    (p q r : Fin n) (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    OMAProof.psi D i p q + OMAProof.psi D i q r + OMAProof.psi D i r p = 1 / 2 ∨
    OMAProof.psi D i p q + OMAProof.psi D i q r + OMAProof.psi D i r p = -1 / 2 := by
  rw [OMAProof.psi_eq_psiP, OMAProof.psi_eq_psiP, OMAProof.psi_eq_psiP]
  exact OMAProof.tripod_paths _ _ _
    ((OMAProof.gam_zero D i p).trans (OMAProof.gam_zero D i q).symm)
    ((OMAProof.gam_zero D i q).trans (OMAProof.gam_zero D i r).symm)
    (fun s t h => OMAProof.adj_arcs_disjoint D hno i p q hpq s t h)
    (fun s t h => OMAProof.adj_arcs_disjoint D hno i q r hqr s t h)
    (fun s t h => OMAProof.adj_arcs_disjoint D hno i r p hrp s t h)

/-- COMBINATORIAL LEMMA. An antisymmetric real function on pairs all of whose triple sums are
plus or minus one half is the half-order matrix of a linear order up to a coboundary. -/
theorem OMAProof.order_of_tripod {n : ℕ} (ψ : Fin n → Fin n → ℝ)
    (hanti : ∀ p q, ψ q p = - ψ p q)
    (htri : ∀ p q r, p ≠ q → q ≠ r → r ≠ p →
      ψ p q + ψ q r + ψ r p = 1 / 2 ∨ ψ p q + ψ q r + ψ r p = -1 / 2) :
    ∃ f : Fin n → ℝ, Function.Injective f ∧ ∃ u : Fin n → ℝ, ∀ p q, p ≠ q →
      (if f p < f q then (1 / 2 : ℝ) else -1 / 2) = ψ p q + u p - u q := by
  classical
  rcases n with _ | n'
  · exact ⟨fun _ => 0, fun a => a.elim0, fun _ => 0, fun p => p.elim0⟩
  obtain ⟨p₀⟩ : Nonempty (Fin (n' + 1)) := ⟨0⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin (n' + 1) → Fin (n' + 1) → ℝ,
      ∀ q r, T q r = ψ p₀ q + ψ q r + ψ r p₀ := ⟨_, fun _ _ => rfl⟩
  have T1 : ∀ q r, T r q = - T q r := by
    intro q r; rw [hT, hT]
    have := hanti q r; have := hanti p₀ q; have := hanti p₀ r; linarith
  have T2 : ∀ q r, q ≠ p₀ → r ≠ p₀ → q ≠ r → T q r = 1 / 2 ∨ T q r = -1 / 2 := by
    intro q r hq hr hqr; rw [hT]; exact htri p₀ q r (Ne.symm hq) hqr hr
  have T3 : ∀ s q r, T s q + T q r + T r s = ψ s q + ψ q r + ψ r s := by
    intro s q r; rw [hT, hT, hT]
    have := hanti p₀ s; have := hanti p₀ q; have := hanti p₀ r; linarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (n' + 1) → Fin (n' + 1) → ℝ,
      ∀ s q, g s q = if s = p₀ ∨ s = q then 0 else T s q := ⟨_, fun _ _ => rfl⟩
  have hg0 : ∀ q, g p₀ q = 0 := fun q => by rw [hg, if_pos (Or.inl rfl)]
  have hgq : ∀ q, g q q = 0 := fun q => by rw [hg, if_pos (Or.inr rfl)]
  have hgT : ∀ s q, s ≠ p₀ → s ≠ q → g s q = T s q := fun s q h1 h2 => by
    rw [hg, if_neg (by tauto)]
  have clA : ∀ q r, q ≠ p₀ → r ≠ p₀ → q ≠ r → T q r = 1 / 2 →
      (∑ s, g s q) < ∑ s, g s r := by
    intro q r hq hr hqr h
    apply Finset.sum_lt_sum
    · intro s _
      by_cases hs0 : s = p₀
      · rw [hs0, hg0, hg0]
      by_cases hsq : s = q
      · rw [hsq, hgq, hgT q r hq hqr, h]; norm_num
      by_cases hsr : s = r
      · rw [hsr, hgq, hgT r q hr (Ne.symm hqr), T1, h]; norm_num
      rw [hgT s q hs0 hsq, hgT s r hs0 hsr]
      have h3 := T3 s q r
      have h4 := T1 r s
      rcases htri s q r hsq hqr (Ne.symm hsr) with h5 | h5 <;> linarith
    · exact ⟨q, Finset.mem_univ _, by rw [hgq, hgT q r hq hqr, h]; norm_num⟩
  have clB : ∀ q, q ≠ p₀ → -((n' : ℝ) + 2) < ∑ s, g s q := by
    intro q hq
    have hb : ∀ s, (-1 / 2 : ℝ) ≤ g s q := by
      intro s
      by_cases hs0 : s = p₀
      · rw [hs0, hg0]; norm_num
      by_cases hsq : s = q
      · rw [hsq, hgq]; norm_num
      rw [hgT s q hs0 hsq]
      rcases T2 s q hs0 hq hsq with h | h <;> rw [h] <;> norm_num
    have := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hb s)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    have : (0 : ℝ) ≤ n' := Nat.cast_nonneg n'
    linarith
  obtain ⟨f, hf0, hfq⟩ : ∃ f : Fin (n' + 1) → ℝ, f p₀ = -((n' : ℝ) + 2) ∧
      ∀ q, q ≠ p₀ → f q = ∑ s, g s q :=
    ⟨fun q => if q = p₀ then -((n' : ℝ) + 2) else ∑ s, g s q, by simp,
      fun q hq => by simp [hq]⟩
  obtain ⟨u, hu0, huq⟩ : ∃ u : Fin (n' + 1) → ℝ, u p₀ = 0 ∧
      ∀ q, q ≠ p₀ → u q = ψ p₀ q - 1 / 2 :=
    ⟨fun q => if q = p₀ then 0 else ψ p₀ q - 1 / 2, by simp, fun q hq => by simp [hq]⟩
  have L0 : ∀ q, q ≠ p₀ → f p₀ < f q := fun q hq => by
    rw [hf0, hfq q hq]; exact clB q hq
  have L1 : ∀ p q, p ≠ p₀ → q ≠ p₀ → p ≠ q → T p q = 1 / 2 → f p < f q :=
    fun p q hp hq hpq h => by rw [hfq p hp, hfq q hq]; exact clA p q hp hq hpq h
  have L2 : ∀ p q, p ≠ p₀ → q ≠ p₀ → p ≠ q → T p q = -1 / 2 → f q < f p :=
    fun p q hp hq hpq h => L1 q p hq hp (Ne.symm hpq) (by rw [T1, h]; norm_num)
  refine ⟨f, ?_, u, ?_⟩
  · intro p q hpq
    by_contra hne
    rcases eq_or_ne p p₀ with hp | hp
    · have := L0 q (by rw [← hp]; exact Ne.symm hne)
      rw [← hp] at this; linarith
    rcases eq_or_ne q p₀ with hq | hq
    · have := L0 p hp
      rw [← hq] at this; linarith
    rcases T2 p q hp hq hne with h | h
    · have := L1 p q hp hq hne h; linarith
    · have := L2 p q hp hq hne h; linarith
  · intro p q hpq
    rcases eq_or_ne p p₀ with hp | hp
    · have hq : q ≠ p₀ := by rw [← hp]; exact Ne.symm hpq
      rw [hp, if_pos (L0 q hq), hu0, huq q hq]; ring
    rcases eq_or_ne q p₀ with hq | hq
    · rw [hq, if_neg (not_lt.mpr (L0 p hp).le), hu0, huq p hp, hanti p₀ p]; ring
    have key : ψ p q + u p - u q = T p q := by
      rw [huq p hp, huq q hq, hT]; have := hanti p₀ q; linarith
    rw [key]
    rcases T2 p q hp hq hpq with h | h
    · rw [if_pos (L1 p q hp hq hpq h), h]
    · rw [if_neg (not_lt.mpr (L2 p q hp hq hpq h).le), h]

/-- ROTATION LEMMA. In a drawing without crossings between adjacent edges, the arcs leaving a left
vertex `i` have a rotation: there is a linear order (given by an injective key `f`) whose
half-order matrix agrees, up to a term `u p - u q`, with the difference of winding angles
`ang (i,q) around p - ang (i,p) around q`. -/
theorem OMAProof.rotation_at_left_vertex {m n : ℕ}
    (D : Drawing (completeBipartiteGraph (Fin m) (Fin n))) (hD : D.Good)
    (hno : ∀ c ∈ D.crossings, ∀ v : Fin m ⊕ Fin n, ¬ (v ∈ c.1 ∧ v ∈ c.2.1)) (i : Fin m) :
    ∃ f : Fin n → ℝ, Function.Injective f ∧ ∃ u : Fin n → ℝ, ∀ p q, p ≠ q →
      (if f p < f q then (1 / 2 : ℝ) else -1 / 2) =
        OMAProof.ang D i q (Sum.inr p) - OMAProof.ang D i p (Sum.inr q) + u p - u q := by
  obtain ⟨f, hf, u, hu⟩ := OMAProof.order_of_tripod (OMAProof.psi D i)
    (fun p q => by unfold OMAProof.psi; ring)
    (fun p q r hpq hqr hrp => OMAProof.tripod D hD hno i p q r hpq hqr hrp)
  exact ⟨f, hf, u, fun p q hpq => by have := hu p q hpq; unfold OMAProof.psi at this; exact this⟩

/-- TOPOLOGICAL INPUT. For an admissible drawing of `K_{m,n}` without crossings between adjacent
edges there is a real matrix of signed intersection numbers: `M i k p q` for the edges `(i,p)` and
`(k,q)`, with half-order diagonal blocks (rotation at the left vertex `i`), additive block
rectangles (vanishing of the intersection number of cycles in the plane), and such that a nonzero
entry for two independent edges forces a common interior point. -/
theorem OMAProof.exists_signed_crossing_matrix {m n : ℕ}
    (D : Drawing (completeBipartiteGraph (Fin m) (Fin n))) (hD : D.Good)
    (hno : ∀ c ∈ D.crossings, ∀ v : Fin m ⊕ Fin n, ¬ (v ∈ c.1 ∧ v ∈ c.2.1)) :
    ∃ M : Fin m → Fin m → Matrix (Fin n) (Fin n) ℝ,
      (∀ i, ∃ f : Fin n → ℝ, Function.Injective f ∧
        ∀ p q, p ≠ q → M i i p q = if f p < f q then (1 / 2 : ℝ) else -1 / 2) ∧
      (∀ i k i₀, ∃ r c : Fin n → ℝ, ∀ p q, p ≠ q →
        M i k p q - M i i₀ p q - M i₀ k p q + M i₀ i₀ p q = r p + c q) ∧
      (∀ i k p q, i ≠ k → p ≠ q → M i k p q ≠ 0 →
        (D.inner s(Sum.inl i, Sum.inr p) ∩ D.inner s(Sum.inl k, Sum.inr q)).Nonempty) := by
  classical
  choose f hf u hu using (fun i => OMAProof.rotation_at_left_vertex D hD hno i)
  set θ := OMAProof.ang D with hθ
  let N : Fin m → Fin m → Fin n → Fin n → ℝ := fun i k p q =>
    θ i p (Sum.inl k) + θ k q (Sum.inr p) - θ i p (Sum.inr q) - θ k q (Sum.inl i)
  let M : Fin m → Fin m → Matrix (Fin n) (Fin n) ℝ := fun i k p q =>
    if i = k then (if f i p < f i q then (1 / 2 : ℝ) else -1 / 2) else N i k p q
  have hM : ∀ a p q, p ≠ q → M a a p q =
      θ a q (Sum.inr p) - θ a p (Sum.inr q) + u a p - u a q := by
    intro a p q h
    show (if a = a then (if f a p < f a q then (1 / 2 : ℝ) else -1 / 2) else N a a p q) = _
    rw [if_pos rfl]
    exact hu a p q h
  have hN : ∀ a b p q, a ≠ b → M a b p q = N a b p q := by
    intro a b p q h
    show (if a = b then (if f a p < f a q then (1 / 2 : ℝ) else -1 / 2) else N a b p q) = _
    rw [if_neg h]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i
    refine ⟨f i, hf i, fun p q _ => ?_⟩
    show (if i = i then (if f i p < f i q then (1 / 2 : ℝ) else -1 / 2) else N i i p q) = _
    rw [if_pos rfl]
  · intro i k i₀
    by_cases h1 : i = i₀
    · subst h1
      exact ⟨fun _ => 0, fun _ => 0, fun p q _ => by ring⟩
    by_cases h2 : k = i₀
    · subst h2
      exact ⟨fun _ => 0, fun _ => 0, fun p q _ => by ring⟩
    by_cases h3 : i = k
    · subst h3
      refine ⟨fun p => u i p + u i₀ p - θ i p (Sum.inl i₀) - θ i₀ p (Sum.inl i),
        fun q => - u i q - u i₀ q + θ i₀ q (Sum.inl i) + θ i q (Sum.inl i₀), fun p q hpq => ?_⟩
      rw [hM i p q hpq, hM i₀ p q hpq, hN i i₀ p q h1, hN i₀ i p q (Ne.symm h1)]
      simp only [N]
      ring
    · refine ⟨fun p => θ i p (Sum.inl k) - θ i p (Sum.inl i₀) - θ i₀ p (Sum.inl k) + u i₀ p,
        fun q => - θ k q (Sum.inl i) + θ i₀ q (Sum.inl i) + θ k q (Sum.inl i₀) - u i₀ q,
        fun p q hpq => ?_⟩
      rw [hM i₀ p q hpq, hN i k p q h3, hN i i₀ p q h1, hN i₀ k p q (Ne.symm h2)]
      simp only [N]
      ring
  · intro i k p q hik hpq hne
    rw [hN i k p q hik] at hne
    exact OMAProof.cross_of_ang_ne_zero D i k p q hik hpq hne

end AnglePart

-- ===== Core part: algebraic core + topological input ==> lower bound without adjacent crossings =====

section CorePart

open OMA.S_wp_turan_s_brick_factory_problem Set

/-- ALGEBRAIC CORE (OpenAI Lemma 4.2 and the matrix rank-sum bound, ported above).
Let `n = 2s+1` and let `M i k` be real `n × n` blocks such that every diagonal block `M i i` is,
off its diagonal, the half-order matrix of a linear order (given by an injective key `f`), and every
block rectangle `M i k - M i i₀ - M i₀ k + M i₀ i₀` is additive (`r p + c q`) off its diagonal.
Then at least `2 * Z(m) * s^2` off-diagonal entries of off-diagonal blocks are nonzero. -/
theorem OMAProof.algebraic_core (m s : ℕ) (hs : 0 < s)
    (M : Fin m → Fin m → Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ)
    (hdiag : ∀ i, ∃ f : Fin (2 * s + 1) → ℝ, Function.Injective f ∧
      ∀ p q, p ≠ q → M i i p q = if f p < f q then (1 / 2 : ℝ) else -1 / 2)
    (hrect : ∀ i k i₀, ∃ r c : Fin (2 * s + 1) → ℝ, ∀ p q, p ≠ q →
      M i k p q - M i i₀ p q - M i₀ k p q + M i₀ i₀ p q = r p + c q) :
    2 * ((m / 2) * ((m - 1) / 2)) * (s * s) ≤
      ((Finset.univ : Finset ((Fin m × Fin m) × (Fin (2 * s + 1) × Fin (2 * s + 1)))).filter
        fun x => x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ M x.1.1 x.1.2 x.2.1 x.2.2 ≠ 0).card := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let node : Fin (2 * s + 1) → ℝ := fun p => (p.val : ℝ)
  have hnode : Function.Injective node := by
    intro a b h
    exact Fin.ext (by simpa [node] using h)
  obtain ⟨hadd, hdiagz, -, hunit⟩ :=
    OAI.Zarankiewicz.lemma4_2 s hs node hnode (Fintype.card_fin _)
  let H : Fin m → Fin m → Matrix (Fin s × Fin s) (Fin s × Fin s) ℝ :=
    fun i k => OAI.Zarankiewicz.rankDetector s node (M i k)
  have hkill : ∀ (R : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ) (r c : Fin (2 * s + 1) → ℝ),
      (∀ p q, p ≠ q → R p q = r p + c q) → OAI.Zarankiewicz.rankDetector s node R = 0 := by
    intro R r c hR
    let A : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ := fun p q => r p + c q
    have hA : OAI.Zarankiewicz.rankDetector s node A = 0 := hadd r c
    have hRe : R = A + Matrix.diagonal (fun p => R p p - (r p + c p)) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        rw [Matrix.add_apply, Matrix.diagonal_apply_eq]
        show R p p = (r p + c p) + (R p p - (r p + c p))
        ring
      · rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq, add_zero, hR p q hpq]
    rw [hRe, map_add, hA, hdiagz, add_zero]
  have hrel : ∀ i k i₀, H i k - H i i₀ - H i₀ k + H i₀ i₀ = 0 := by
    intro i k i₀
    obtain ⟨r, c, hrc⟩ := hrect i k i₀
    have := hkill (M i k - M i i₀ - M i₀ k + M i₀ i₀) r c (by
      intro p q hpq
      simpa [Matrix.sub_apply, Matrix.add_apply] using hrc p q hpq)
    simpa [H, map_sub, map_add] using this
  have hHunit : ∀ i, IsUnit (H i i) := by
    intro i
    obtain ⟨f, hf, hfi⟩ := hdiag i
    let order : LinearOrder (Fin (2 * s + 1)) := LinearOrder.lift' f hf
    have hlt : ∀ p q : Fin (2 * s + 1), @LT.lt _ order.toLT p q ↔ f p < f q := fun p q => Iff.rfl
    have hMe : M i i = @OAI.Zarankiewicz.halfOrderMatrix _ order +
        Matrix.diagonal (fun p => M i i p p) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp [Matrix.diagonal, OAI.Zarankiewicz.halfOrderMatrix, hlt]
      · have hfne : f p ≠ f q := fun h => hpq (hf h)
        rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq, add_zero, hfi p q hpq]
        simp only [OAI.Zarankiewicz.halfOrderMatrix, hlt]
        by_cases h1 : f p < f q
        · simp [h1]
        · have h2 : f q < f p := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hfne)
          simp [h1, h2]
    show IsUnit (OAI.Zarankiewicz.rankDetector s node (M i i))
    rw [hMe, map_add, hdiagz, add_zero]
    exact hunit order
  let i₀ : Fin m := ⟨0, hm⟩
  let X : Fin m → Matrix (Fin s × Fin s) (Fin s × Fin s) ℝ := fun i => H i i₀
  let Y : Fin m → Matrix (Fin s × Fin s) (Fin s × Fin s) ℝ := fun k => H i₀ i₀ - H i₀ k
  have hH : ∀ i k, H i k = X i - Y k := by
    intro i k
    have := hrel i k i₀
    have e : H i k = (H i k - H i i₀ - H i₀ k + H i₀ i₀) + (H i i₀ - (H i₀ i₀ - H i₀ k)) := by abel
    rw [e, this, zero_add]
  have hlower := OAI.Zarankiewicz.matrix_rank_sum_bound_product m s X Y
    (fun i => by rw [← hH]; exact hHunit i)
  have hle : ∀ i k, (X i - Y k).rank ≤
      (Finset.univ.filter (fun pq : Fin (2 * s + 1) × Fin (2 * s + 1) =>
        pq.1 ≠ pq.2 ∧ M i k pq.1 pq.2 ≠ 0)).card := by
    intro i k
    rw [← hH]
    exact OAI.Zarankiewicz.rankDetector_support_bound s node (M i k)
  have hsum : ∑ i, ∑ k ∈ Finset.univ.erase i,
      (Finset.univ.filter (fun pq : Fin (2 * s + 1) × Fin (2 * s + 1) =>
        pq.1 ≠ pq.2 ∧ M i k pq.1 pq.2 ≠ 0)).card =
      ((Finset.univ : Finset ((Fin m × Fin m) × (Fin (2 * s + 1) × Fin (2 * s + 1)))).filter
        fun x => x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ M x.1.1 x.1.2 x.2.1 x.2.2 ≠ 0).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have h0 : ∑ x : Fin (2 * s + 1) × Fin (2 * s + 1),
        (if i ≠ i ∧ x.1 ≠ x.2 ∧ M i i x.1 x.2 ≠ 0 then 1 else 0) = 0 := by simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hki : i ≠ k := fun h => (Finset.ne_of_mem_erase hk) h.symm
    simp [hki]
  unfold OAI.Zarankiewicz.axisPairs at hlower
  calc 2 * ((m / 2) * ((m - 1) / 2)) * (s * s) ≤ _ := hlower
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hle i k))
    _ = _ := hsum

/-- Every admissible drawing of `K_{m,n}` (`m, n` odd, `7 ≤ m ≤ n`) in which no two adjacent edges
meet in an interior point has at least `2 * Z(m,n)` crossing incidences. -/
theorem OMAProof.core_no_adj :
    ∀ m n : ℕ, Odd m → Odd n → 7 ≤ m → m ≤ n →
      ∀ D : Drawing (completeBipartiteGraph (Fin m) (Fin n)), D.Good →
        (∀ c ∈ D.crossings, ∀ v : Fin m ⊕ Fin n, ¬ (v ∈ c.1 ∧ v ∈ c.2.1)) →
        2 * ((m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)) ≤ D.crossings.ncard := by
  classical
  intro m n hm hn h7 hmn D hD hno
  obtain ⟨s, rfl⟩ := hn
  obtain ⟨M, hdiag, hrect, hcross⟩ := OMAProof.exists_signed_crossing_matrix D hD hno
  have hA := OMAProof.algebraic_core m s (by omega) M hdiag hrect
  let S := ((Finset.univ : Finset ((Fin m × Fin m) × (Fin (2 * s + 1) × Fin (2 * s + 1)))).filter
        fun x => x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ M x.1.1 x.1.2 x.2.1 x.2.2 ≠ 0)
  have hpt : ∀ q ∈ S, ∃ p : P,
      p ∈ D.inner s(Sum.inl q.1.1, Sum.inr q.2.1) ∩ D.inner s(Sum.inl q.1.2, Sum.inr q.2.2) := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hcross q.1.1 q.1.2 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2
  let f : ((Fin m × Fin m) × (Fin (2 * s + 1) × Fin (2 * s + 1))) →
      Sym2 (Fin m ⊕ Fin (2 * s + 1)) × Sym2 (Fin m ⊕ Fin (2 * s + 1)) × P := fun q =>
    if hq : q ∈ S then
      (s(Sum.inl q.1.1, Sum.inr q.2.1), s(Sum.inl q.1.2, Sum.inr q.2.2), (hpt q hq).choose)
    else (s(Sum.inl q.1.1, Sum.inr q.2.1), s(Sum.inl q.1.2, Sum.inr q.2.2), 0)
  have hmaps : MapsTo f (S : Set _) D.crossings := by
    intro q hq
    have hq' : q ∈ S := hq
    have hq_spec := hq'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq_spec
    have hp := (hpt q hq').choose_spec
    have he1 : s(Sum.inl q.1.1, Sum.inr q.2.1) ∈
        (completeBipartiteGraph (Fin m) (Fin (2 * s + 1))).edgeSet := by
      simp [completeBipartiteGraph]
    have he2 : s(Sum.inl q.1.2, Sum.inr q.2.2) ∈
        (completeBipartiteGraph (Fin m) (Fin (2 * s + 1))).edgeSet := by
      simp [completeBipartiteGraph]
    have hne : s(Sum.inl q.1.1, Sum.inr q.2.1) ≠ s(Sum.inl q.1.2, Sum.inr q.2.2) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hq_spec.1 (Sum.inl.inj h1)
      · exact Sum.inl_ne_inr h1
    dsimp only [f]
    rw [dif_pos hq']
    exact ⟨he1, he2, hne, hp.1, hp.2⟩
  have extract : ∀ (i1 i2 : Fin m) (j1 j2 : Fin (2 * s + 1)),
      s(Sum.inl i1, Sum.inr j1) = (s(Sum.inl i2, Sum.inr j2) : Sym2 (Fin m ⊕ Fin (2 * s + 1))) →
        i1 = i2 ∧ j1 = j2 := by
    intro i1 i2 j1 j2 h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, _⟩
    · exact ⟨Sum.inl.inj ha, Sum.inr.inj hb⟩
    · exact absurd ha Sum.inl_ne_inr
  have hinj : Set.InjOn f (S : Set _) := by
    intro q1 h1 q2 h2 heq
    have h1' : q1 ∈ S := h1
    have h2' : q2 ∈ S := h2
    dsimp only [f] at heq
    rw [dif_pos h1', dif_pos h2'] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hi1, hj1⟩ := extract _ _ _ _ heq.1
    obtain ⟨hi2, hj2⟩ := extract _ _ _ _ heq.2.1
    exact Prod.ext (Prod.ext hi1 hi2) (Prod.ext hj1 hj2)
  have hcard : S.card ≤ D.crossings.ncard := by
    calc S.card = (f '' (S : Set _)).ncard := by rw [hinj.ncard_image, Set.ncard_coe_finset]
      _ ≤ D.crossings.ncard := Set.ncard_le_ncard hmaps.image_subset hD
  have e1 : (2 * s + 1) / 2 = s := by omega
  have e2 : (2 * s + 1 - 1) / 2 = s := by omega
  rw [e1, e2]
  calc 2 * ((m / 2) * ((m - 1) / 2) * s * s) = 2 * ((m / 2) * ((m - 1) / 2)) * (s * s) := by ring
    _ ≤ S.card := hA
    _ ≤ D.crossings.ncard := hcard

end CorePart

-- ===== Step H4: the odd-odd core, 7 ≤ m ≤ n =====

section H4Part

open OMA.S_wp_turan_s_brick_factory_problem Set

/-- A crossing-minimal admissible drawing has no crossing between adjacent edges, so the
hypothesis H4 follows from the core statement about drawings without adjacent crossings. -/
theorem OMAProof.step_H4 : OMA.R_wp_turan_s_brick_factory_problem_R1.H4 := by
  classical
  intro m n hm hn h7 hmn
  let G := completeBipartiteGraph (Fin m) (Fin n)
  obtain ⟨D0, hD0⟩ := OMA.H1Proof.exists_good_drawing_completeBipartiteGraph m n
  have hne : {c | ∃ D : Drawing G, D.Good ∧ c = D.crossings.ncard / 2}.Nonempty :=
    ⟨_, D0, hD0, rfl⟩
  obtain ⟨D, hD, hcr⟩ := Nat.sInf_mem hne
  change cr G = D.crossings.ncard / 2 at hcr
  have hno_adj_D : ∀ c ∈ D.crossings, ∀ v : Fin m ⊕ Fin n, ¬ (v ∈ c.1 ∧ v ∈ c.2.1) := by
    rintro ⟨e1, e2, p⟩ hc v ⟨hv1, hv2⟩
    obtain ⟨v1, rfl⟩ := Sym2.mem_iff_exists.mp hv1
    obtain ⟨v2, rfl⟩ := Sym2.mem_iff_exists.mp hv2
    have hv12 : v1 ≠ v2 := by
      intro h; subst h; exact hc.2.2.1 rfl
    obtain ⟨D', hD', hlt⟩ := OMA.H1Proof.exists_fewer_crossings_of_adj_crossing D hD
      hc.1 hc.2.1 hv12 hc.2.2.2.1 hc.2.2.2.2
    have hle : cr G ≤ D'.crossings.ncard / 2 := Nat.sInf_le ⟨D', hD', rfl⟩
    omega
  have h := OMAProof.core_no_adj m n hm hn h7 hmn D hD hno_adj_D
  change _ ≤ cr G
  rw [hcr]
  omega

end H4Part

theorem OMA.solution : type_of% @OMA.S_wp_turan_s_brick_factory_problem.main := by
  exact OMA.R_wp_turan_s_brick_factory_problem_R1.r1_main OMAProof.step_H1 OMAProof.step_H2
    OMAProof.step_H3 OMAProof.step_H4
