import OMAReductions.R_Erdos101_erdos_101_R12

/-!
# Reduction of `Erdos101.erdos_101.R12.H2`: pair-packing threshold, strict cross-ratio > 1,
and bipartite endpoint-interior separation

Target `OMA.R_Erdos101_erdos_101_R12.H2` asks for subquadratic sparsity `(Q.card : ℝ) < η * S.card^2`
of minimum-degree, five-free, `C_4`-free, canonically convex-ordered four-tuple linear spaces
`(S, Q)` in `ℝ²` satisfying the five-point Grassmann-Plücker syzygy.

We prove unconditionally:
1. Point-degree pair-packing bound (`three_mul_deg_le_pred`):
   for every `p ∈ S`, the `C_4`-free property implies that the `3`-element complements
   `{q.1, q.2.1, q.2.2.1, q.2.2.2}.erase p` across quadruples `q ∈ Q` containing `p` are pairwise
   disjoint subsets of `S.erase p`, giving `3 * deg_Q(p) ≤ S.card - 1`.
2. Global pair-packing threshold (`twelve_mul_Q_le`):
   double counting incidences yields `12 * Q.card ≤ S.card * (S.card - 1)`. Consequently,
   `R12.H2` holds unconditionally whenever `1 / 12 ≤ η`.
3. Strict ordered cross-ratio bound (`cross_ratio_gt_one`):
   every convex-ordered quadruple `(p0, p1, p2, p3)` with `0 < t1 < t2 < 1` satisfies
   `1 < (t2 * (1 - t1)) / (t2 - t1)`.

This splits `R12.H2` into:
- `H1`: bipartite endpoint-interior separation (averaging over `2`-colorings `S → Bool`, yielding
  probability `1 / 16` for each distinct `4`-tuple): partitioning `S = A ⊔ B` with `Q' ⊆ Q`,
  `Q.card ≤ 16 * Q'.card`, such that every `q ∈ Q'` has both endpoints `q.1, q.2.2.2 ∈ A` and
  both interior points `q.2.1, q.2.2.1 ∈ B`.
- `H2`: subquadratic sparsity `(Q.card : ℝ) < (1 / 16) * η * (|A| + |B|)^2` for `0 < η < 1 / 12`
  on five-free, `C_4`-free bipartite chord-interior configurations `(A, B, Q)` where every chord
  between `A`-endpoints carries two interior `B`-points with strict cross-ratio `> 1`.
-/

namespace OMA.R_Erdos101_erdos_101_R12_H2_R2

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R12
open scoped Classical Finset

/-- Bipartite endpoint-interior separation: any family `Q` of pairwise-distinct 4-tuples in `S`
admits a bipartition `S = A ⊔ B` and a subfamily `Q' ⊆ Q` of size `≥ |Q| / 16` whose quadruples
all have both endpoints in `A` and both interior points in `B`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
    (∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) →
    ∃ (A B : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      A ⊆ S ∧ B ⊆ S ∧ Q' ⊆ Q ∧ Disjoint A B ∧ A ∪ B = S ∧
      Q.card ≤ 16 * Q'.card ∧
      ∀ q ∈ Q', q.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B

/-- Core: subquadratic sparsity of five-free, `C_4`-free bipartite chord-interior quadruple
configurations `(A, B, Q)` for `0 < η < 1 / 12`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (A B : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      N ≤ A.card + B.card →
      Disjoint A B →
      (∀ G : Finset ℝ², G ⊆ A ∪ B → G.card = 5 →
        ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)) →
      (∀ q ∈ Q,
        q.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧
        q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          1 < (t2 * (1 - t1)) / (t2 - t1) ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
          q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      (Q.card : ℝ) < (1 / 16 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ^ 2

/-- Strict cross-ratio lower bound for convex-ordered parameters `0 < t1 < t2 < 1`. -/
theorem cross_ratio_gt_one {t1 t2 : ℝ} (ht1 : 0 < t1) (ht12 : t1 < t2) (ht2 : t2 < 1) :
    1 < (t2 * (1 - t1)) / (t2 - t1) := by
  have hden : 0 < t2 - t1 := by linarith
  rw [one_lt_div hden]
  nlinarith

/-- The support of a pairwise-distinct 4-tuple has cardinality 4. -/
lemma quad_support_card {q : ℝ² × ℝ² × ℝ² × ℝ²}
    (h01 : q.1 ≠ q.2.1) (h02 : q.1 ≠ q.2.2.1) (h03 : q.1 ≠ q.2.2.2)
    (h12 : q.2.1 ≠ q.2.2.1) (h13 : q.2.1 ≠ q.2.2.2) (h23 : q.2.2.1 ≠ q.2.2.2) :
    ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]
  · simp [h01, h02, h03]

/-- Point-degree pair-packing bound: `3 * deg_Q(p) ≤ |S| - 1` for every `p ∈ S`. -/
theorem three_mul_deg_le_pred {S : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hQ : ∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2)
    (hC4 : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r)
    {p : ℝ²} (hp : p ∈ S) :
    3 * (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ≤
      S.card - 1 := by
  let Qp := Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)
  let supp (q : ℝ² × ℝ² × ℝ² × ℝ²) : Finset ℝ² := {q.1, q.2.1, q.2.2.1, q.2.2.2}
  let fib (q : ℝ² × ℝ² × ℝ² × ℝ²) : Finset ℝ² := (supp q).erase p
  have hmem_supp : ∀ q ∈ Qp, p ∈ supp q := by
    intro q hq
    have hdisj := (Finset.mem_filter.mp hq).2
    simp only [supp, Finset.mem_insert, Finset.mem_singleton]
    exact hdisj
  have hsub : Qp.biUnion fib ⊆ S.erase p := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxne, hxsupp⟩ := Finset.mem_erase.mp hxq
    have hqQ := hQ q (Finset.mem_filter.mp hq).1
    refine Finset.mem_erase.mpr ⟨hxne, ?_⟩
    simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hxsupp
    rcases hxsupp with rfl | rfl | rfl | rfl
    · exact hqQ.1
    · exact hqQ.2.1
    · exact hqQ.2.2.1
    · exact hqQ.2.2.2.1
  have hdisj : Set.PairwiseDisjoint (Qp : Set (ℝ² × ℝ² × ℝ² × ℝ²)) fib := by
    intro q hq r hr hne
    refine Finset.disjoint_left.mpr fun x hxq hxr => ?_
    obtain ⟨hxne, hxqs⟩ := Finset.mem_erase.mp hxq
    obtain ⟨_, hxrs⟩ := Finset.mem_erase.mp hxr
    have hpq : p ∈ supp q := hmem_supp q hq
    have hpr : p ∈ supp r := hmem_supp r hr
    have hpair : ({p, x} : Finset ℝ²) ⊆ supp q ∩ supp r := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hpq, hpr⟩
      · exact Finset.mem_inter.mpr ⟨hxqs, hxrs⟩
    have hcard2 : 2 ≤ (supp q ∩ supp r).card := by
      calc 2 = ({p, x} : Finset ℝ²).card := (Finset.card_pair hxne.symm).symm
        _ ≤ (supp q ∩ supp r).card := Finset.card_le_card hpair
    exact hne (hC4 q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1 hcard2)
  have hfib_card : ∀ q ∈ Qp, (fib q).card = 3 := by
    intro q hq
    have hqQ := hQ q (Finset.mem_filter.mp hq).1
    rw [Finset.card_erase_of_mem (hmem_supp q hq),
      quad_support_card hqQ.2.2.2.2.1 hqQ.2.2.2.2.2.1 hqQ.2.2.2.2.2.2.1
        hqQ.2.2.2.2.2.2.2.1 hqQ.2.2.2.2.2.2.2.2.1 hqQ.2.2.2.2.2.2.2.2.2]
  have hbi : (Qp.biUnion fib).card = 3 * Qp.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hle : (Qp.biUnion fib).card ≤ (S.erase p).card := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem hp] at hle
  exact hle

/-- Global pair-packing bound: `12 * |Q| ≤ |S| * (|S| - 1)`. -/
theorem twelve_mul_Q_le {S : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hQ : ∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2)
    (hC4 : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) :
    12 * Q.card ≤ S.card * (S.card - 1) := by
  have hdouble :
      ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card =
      4 * Q.card := by
    have h1 : ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card =
        ∑ q ∈ Q, (S.filter (fun p => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h4 : ∀ q ∈ Q,
        (S.filter (fun p => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card = 4 := by
      intro q hq
      have hqQ := hQ q hq
      have heq : S.filter (fun p => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) =
          ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hqQ.1, Or.inl rfl⟩
          · exact ⟨hqQ.2.1, Or.inr (Or.inl rfl)⟩
          · exact ⟨hqQ.2.2.1, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨hqQ.2.2.2.1, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [heq]
      exact quad_support_card hqQ.2.2.2.2.1 hqQ.2.2.2.2.2.1 hqQ.2.2.2.2.2.2.1
        hqQ.2.2.2.2.2.2.2.1 hqQ.2.2.2.2.2.2.2.2.1 hqQ.2.2.2.2.2.2.2.2.2
    rw [h1, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  calc 12 * Q.card
      = 3 * (4 * Q.card) := by ring
    _ = 3 * ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card := by
        rw [hdouble]
    _ = ∑ p ∈ S, 3 * (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _p ∈ S, (S.card - 1) :=
        Finset.sum_le_sum fun p hp => three_mul_deg_le_pred hQ hC4 hp
    _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12.H2 := by
  intro h1 h2 η hη
  by_cases hbig : 1 / 12 ≤ η
  · refine ⟨1, fun S Q hS _ _ hQ hC4 _ => ?_⟩
    have hQbasic : ∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
      intro q hq
      have h := hQ q hq
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
    have hpack : (12 : ℝ) * (Q.card : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      have hnat := twelve_mul_Q_le hQbasic hC4
      have hcast : ((12 * Q.card : ℕ) : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hS] at hcast
      exact hcast
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
    have hlt : (Q.card : ℝ) < (1 / 12 : ℝ) * (S.card : ℝ) ^ 2 := by nlinarith
    have hle : (1 / 12 : ℝ) * (S.card : ℝ) ^ 2 ≤ η * (S.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbig (sq_nonneg _)
    linarith
  · have hηlt : η < 1 / 12 := not_le.mp hbig
    obtain ⟨N, hN⟩ := h2 η hη hηlt
    refine ⟨N, fun S Q hS h5 _ hQ hC4 _ => ?_⟩
    have hQbasic : ∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
      intro q hq
      have h := hQ q hq
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
    obtain ⟨A, B, Q', _, _, hQ'Q, hdisj, hAB, hQ'card, hQ'bip⟩ := h1 S Q hQbasic
    have hcard : A.card + B.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hAB]
    have hNAB : N ≤ A.card + B.card := hcard.symm ▸ hS
    have h5AB : ∀ G : Finset ℝ², G ⊆ A ∪ B → G.card = 5 →
        ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) := by
      rw [hAB]; exact h5
    have hQ'spec : ∀ q ∈ Q',
        q.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧
        q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          1 < (t2 * (1 - t1)) / (t2 - t1) ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
          q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2 := by
      intro q hq
      have hb := hQ'bip q hq
      have h := hQ q (hQ'Q hq)
      obtain ⟨t1, t2, ht1, ht12, ht2, hp1, hp2⟩ := h.2.2.2.2.2.2.2.2.2.2
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
        t1, t2, ht1, ht12, ht2, cross_ratio_gt_one ht1 ht12 ht2, hp1, hp2⟩
    have hC4' : ∀ q ∈ Q', ∀ r ∈ Q',
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r :=
      fun q hq r hr => hC4 q (hQ'Q hq) r (hQ'Q hr)
    have hlt := hN A B Q' hNAB hdisj h5AB hQ'spec hC4'
    rw [hcard] at hlt
    have hQ'ge : (Q.card : ℝ) ≤ (16 : ℝ) * (Q'.card : ℝ) := by exact_mod_cast hQ'card
    linarith

end OMA.R_Erdos101_erdos_101_R12_H2_R2
