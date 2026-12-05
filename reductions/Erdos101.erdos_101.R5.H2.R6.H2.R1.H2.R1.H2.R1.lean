import OMAReductions.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1

-- Reduction Erdos101.erdos_101.R5.H2.R6.H2.R1.H2.R1.H2.R1 of step Erdos101.erdos_101.R5.H2.R6.H2.R1.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Affine Core Size Bound, Exact Nondegenerate V-Triple Double-Counting, and Rich-Pair Extraction (`R23.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1.H2` by proving unconditionally from first principles:

1. **Core size lower bound (`six_eta_mul_P_sq_le_U_sq`)**:
   Combining `(η / 2) * |P|² ≤ |A|` with `12 * |A| ≤ |U| * (|U| - 1)` yields `6 * η * |P|² ≤ |U|²`.
2. **Exact affine incidence double-count (`sum_deg_eq_four_mul_A`)**:
   `∑ p ∈ U, #{l ∈ A | p.2 = l.1 * p.1 + l.2} = 4 * |A|`.
3. **Exact nondegenerate affine V-triple double-count (`vtriple_sum_ge`)**:
   For each ordered pair `qq = (q1, q2) ∈ U.offDiag`, let `w(qq)` count the nondegenerate affine
   V-hinges `p ∈ U` lying on two distinct lines `l1 ≠ l2 ∈ A` through `q1` and `q2`. Each `p ∈ U`
   contributes `9 * deg_A(p) * (deg_A(p) - 1)` such triples, yielding
   `∑ qq ∈ U.offDiag, w(qq) ≥ 9 * ∑ p ∈ U, deg_A(p) * (deg_A(p) - 1) ≥ (9 / 2) * η² * |P|³`
   once `4 / η ≤ |P|`.

This splits `OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1.H2` cleanly into:
- `H1`: Quantitative Markov rich-pair averaging lemma (`|I| ≤ M²`, `w ≤ M`, `∑ w ≥ α * M³`
  forces `≥ (α / 2) * M²` indices with `w ≥ (α / 2) * M`);
- `H2`: Core affine 3-row/3-column grid-core sparsity upgraded with `6 * η * |P|² ≤ |U|²` and
  `(9 / 4) * η² * |P|²` rich pairs `(q1, q2) ∈ U.offDiag` each having `(9 / 4) * η² * |P|`
  nondegenerate affine V-hinges in `U`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1_H2_R1

open scoped Classical BigOperators Finset

/-- Quantitative Markov rich-pair averaging: on an index set `I` of size `≤ M²` with weights
`w : α → ℕ` bounded by `M` and total sum `≥ c * M³`, at least `(c / 2) * M²` elements satisfy
`w i ≥ (c / 2) * M`. -/
def H1 : Prop :=
  ∀ (c : ℝ) (M : ℕ) (I : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w : (ℝ × ℝ) × (ℝ × ℝ) → ℕ),
    0 < c → 0 < M →
    (I.card : ℝ) ≤ (M : ℝ) ^ 2 →
    (∀ i ∈ I, w i ≤ M) →
    c * (M : ℝ) ^ 3 ≤ ∑ i ∈ I, (w i : ℝ) →
    (c / 2) * (M : ℝ) ^ 2 ≤ ((I.filter (fun i => (c / 2) * (M : ℝ) ≤ (w i : ℝ))).card : ℝ)

/-- Core: in `0 < η < 1 / 12`, no sufficiently large affine 3-row/3-column grid-core configuration
`(P, U, T', A)` with `6 * η * |P|² ≤ |U|²`, nonzero-slope minimum-degree core `(U, A)`, and
`(9 / 4) * η² * |P|²` rich affine pairs `(q1, q2) ∈ U.offDiag` each having `(9 / 4) * η² * |P|`
nondegenerate V-hinges supports `(η / 2) * |P|² ≤ |A|`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ P U T' A : Finset (ℝ × ℝ),
      N ≤ P.card → U ⊆ P → T' ⊆ P →
      η * (P.card : ℝ) ≤ (T'.card : ℝ) →
      6 * η * (P.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 →
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) →
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) →
      (∀ l ∈ A, l.1 ≠ 0 ∧ (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (∀ m : ℝ, 4 * (A.filter (fun l => l.1 = m)).card ≤ P.card) →
      12 * A.card ≤ U.card * (U.card - 1) →
      (∀ p ∈ U, (η / 2) * (P.card : ℝ) ≤ ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ) ∧
        3 * (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card ≤ U.card - 1) →
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3) →
      (9 / 4 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 2 ≤
        ((U.offDiag.filter (fun qq =>
          (9 / 4 : ℝ) * η ^ 2 * (P.card : ℝ) ≤
            ((U.filter (fun p =>
              ∃ l1 ∈ A, ∃ l2 ∈ A, l1 ≠ l2 ∧
                p.2 = l1.1 * p.1 + l1.2 ∧ qq.1.2 = l1.1 * qq.1.1 + l1.2 ∧
                p.2 = l2.1 * p.1 + l2.2 ∧ qq.2.2 = l2.1 * qq.2.1 + l2.2)).card : ℝ))).card : ℝ) →
      (A.card : ℝ) < (η / 2) * (P.card : ℝ) ^ 2

lemma sum_deg_eq_four_mul_A {U A : Finset (ℝ × ℝ)}
    (hA4 : ∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) :
    ∑ p ∈ U, (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 4 * A.card := by
  let I := (U ×ˢ A).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)
  have hleft : I.card = ∑ p ∈ U, (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card := by
    have heq : I = U.biUnion (fun p => (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).map
        ⟨fun l => (p, l), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨p, l⟩
      simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hp, hl⟩, h⟩; exact ⟨p, hp, l, ⟨hl, h⟩, rfl⟩
      · rintro ⟨_, hp, _, ⟨hl, h⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨⟨hp, hl⟩, h⟩
    rw [heq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => Finset.card_map _
    · intro p1 _ p2 _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  have hright : I.card = 4 * A.card := by
    have heq : I = A.biUnion (fun l => (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).map
        ⟨fun p => (p, l), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      ext ⟨p, l⟩
      simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hp, hl⟩, h⟩; exact ⟨l, hl, p, ⟨hp, h⟩, rfl⟩
      · rintro ⟨_, hl, _, ⟨hp, h⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨⟨hp, hl⟩, h⟩
    rw [heq, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun l hl => by rw [Finset.card_map, hA4 l hl],
        Finset.sum_const, smul_eq_mul, mul_comm]
    · intro l1 _ l2 _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact hne (Prod.mk.inj heq).2.symm
  rw [← hleft, hright]

lemma vtriple_sum_ge {U A : Finset (ℝ × ℝ)}
    (hA4 : ∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) :
    9 * ∑ p ∈ U, (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card *
        ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card - 1) ≤
      ∑ qq ∈ U.offDiag, (U.filter (fun p =>
        ∃ l1 ∈ A, ∃ l2 ∈ A, l1 ≠ l2 ∧
          p.2 = l1.1 * p.1 + l1.2 ∧ qq.1.2 = l1.1 * qq.1.1 + l1.2 ∧
          p.2 = l2.1 * p.1 + l2.2 ∧ qq.2.2 = l2.1 * qq.2.1 + l2.2)).card := by
  let V := (U ×ˢ U.offDiag).filter (fun pqq =>
    ∃ l1 ∈ A, ∃ l2 ∈ A, l1 ≠ l2 ∧
      pqq.1.2 = l1.1 * pqq.1.1 + l1.2 ∧ pqq.2.1.2 = l1.1 * pqq.2.1.1 + l1.2 ∧
      pqq.1.2 = l2.1 * pqq.1.1 + l2.2 ∧ pqq.2.2.2 = l2.1 * pqq.2.2.1 + l2.2)
  have hV_eq_rhs : V.card = ∑ qq ∈ U.offDiag, (U.filter (fun p =>
      ∃ l1 ∈ A, ∃ l2 ∈ A, l1 ≠ l2 ∧
        p.2 = l1.1 * p.1 + l1.2 ∧ qq.1.2 = l1.1 * qq.1.1 + l1.2 ∧
        p.2 = l2.1 * p.1 + l2.2 ∧ qq.2.2 = l2.1 * qq.2.1 + l2.2)).card := by
    have heq : V = U.offDiag.biUnion (fun qq =>
        (U.filter (fun p =>
          ∃ l1 ∈ A, ∃ l2 ∈ A, l1 ≠ l2 ∧
            p.2 = l1.1 * p.1 + l1.2 ∧ qq.1.2 = l1.1 * qq.1.1 + l1.2 ∧
            p.2 = l2.1 * p.1 + l2.2 ∧ qq.2.2 = l2.1 * qq.2.1 + l2.2)).map
          ⟨fun p => (p, qq), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      ext ⟨p, qq⟩
      simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hp, hqq⟩, h⟩; exact ⟨qq, hqq, p, ⟨hp, h⟩, rfl⟩
      · rintro ⟨_, hqq, _, ⟨hp, h⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨⟨hp, hqq⟩, h⟩
    rw [heq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => Finset.card_map _
    · intro q1 _ q2 _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact hne (Prod.mk.inj heq).2.symm
  rw [← hV_eq_rhs]
  have hV_eq_lhs : ∑ p ∈ U, (U.offDiag.filter (fun qq =>
      ∃ l1 ∈ A, ∃ l2 ∈ A, l1 ≠ l2 ∧
        p.2 = l1.1 * p.1 + l1.2 ∧ qq.1.2 = l1.1 * qq.1.1 + l1.2 ∧
        p.2 = l2.1 * p.1 + l2.2 ∧ qq.2.2 = l2.1 * qq.2.1 + l2.2)).card = V.card := by
    have heq : V = U.biUnion (fun p =>
        (U.offDiag.filter (fun qq =>
          ∃ l1 ∈ A, ∃ l2 ∈ A, l1 ≠ l2 ∧
            p.2 = l1.1 * p.1 + l1.2 ∧ qq.1.2 = l1.1 * qq.1.1 + l1.2 ∧
            p.2 = l2.1 * p.1 + l2.2 ∧ qq.2.2 = l2.1 * qq.2.1 + l2.2)).map
          ⟨fun qq => (p, qq), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨p, qq⟩
      simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hp, hqq⟩, h⟩; exact ⟨p, hp, qq, ⟨hqq, h⟩, rfl⟩
      · rintro ⟨_, hp, _, ⟨hqq, h⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨⟨hp, hqq⟩, h⟩
    rw [heq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => (Finset.card_map _).symm
    · intro p1 _ p2 _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  rw [← hV_eq_lhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hpU => ?_
  let Ap := A.filter (fun l => p.2 = l.1 * p.1 + l.2)
  let block : (ℝ × ℝ) × (ℝ × ℝ) → Finset ((ℝ × ℝ) × (ℝ × ℝ)) := fun ll =>
    ((U.filter (fun q => q.2 = ll.1.1 * q.1 + ll.1.2)).erase p) ×ˢ
    ((U.filter (fun q => q.2 = ll.2.1 * q.1 + ll.2.2)).erase p)
  have hdisj : (Ap.offDiag : Set ((ℝ × ℝ) × (ℝ × ℝ))).PairwiseDisjoint block := by
    rintro ⟨l1, l2⟩ h1 ⟨m1, m2⟩ h2 hne
    obtain ⟨hl1, hl2, _⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hm1, hm2, _⟩ := Finset.mem_offDiag.mp h2
    have hp_l1 : p.2 = l1.1 * p.1 + l1.2 := (Finset.mem_filter.mp hl1).2
    have hp_l2 : p.2 = l2.1 * p.1 + l2.2 := (Finset.mem_filter.mp hl2).2
    have hp_m1 : p.2 = m1.1 * p.1 + m1.2 := (Finset.mem_filter.mp hm1).2
    have hp_m2 : p.2 = m2.1 * p.1 + m2.2 := (Finset.mem_filter.mp hm2).2
    refine Finset.disjoint_left.mpr fun ⟨q1, q2⟩ hq_l hq_m => ?_
    obtain ⟨hq1_l, hq2_l⟩ := Finset.mem_product.mp hq_l
    obtain ⟨hq1_m, hq2_m⟩ := Finset.mem_product.mp hq_m
    obtain ⟨hq1p, hq1l'⟩ := Finset.mem_erase.mp hq1_l
    obtain ⟨hq2p, hq2l'⟩ := Finset.mem_erase.mp hq2_l
    obtain ⟨_, hq1m'⟩ := Finset.mem_erase.mp hq1_m
    obtain ⟨_, hq2m'⟩ := Finset.mem_erase.mp hq2_m
    have heq1 : l1 = m1 := OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1.affine_line_unique_pair
      hq1p.symm hp_l1 (Finset.mem_filter.mp hq1l').2 hp_m1 (Finset.mem_filter.mp hq1m').2
    have heq2 : l2 = m2 := OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1.affine_line_unique_pair
      hq2p.symm hp_l2 (Finset.mem_filter.mp hq2l').2 hp_m2 (Finset.mem_filter.mp hq2m').2
    exact hne (Prod.ext heq1 heq2)
  have hsub : Ap.offDiag.biUnion block ⊆ U.offDiag.filter (fun qq =>
      ∃ l1 ∈ A, ∃ l2 ∈ A, l1 ≠ l2 ∧
        p.2 = l1.1 * p.1 + l1.2 ∧ qq.1.2 = l1.1 * qq.1.1 + l1.2 ∧
        p.2 = l2.1 * p.1 + l2.2 ∧ qq.2.2 = l2.1 * qq.2.1 + l2.2) := by
    rintro ⟨q1, q2⟩ hmem
    obtain ⟨⟨l1, l2⟩, hll, hblk⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨hl1, hl2, hne12⟩ := Finset.mem_offDiag.mp hll
    obtain ⟨hl1A, hp1⟩ := Finset.mem_filter.mp hl1
    obtain ⟨hl2A, hp2⟩ := Finset.mem_filter.mp hl2
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hblk
    obtain ⟨hq1p, hq1f⟩ := Finset.mem_erase.mp hq1
    obtain ⟨hq2p, hq2f⟩ := Finset.mem_erase.mp hq2
    obtain ⟨hq1U, hq1_l1⟩ := Finset.mem_filter.mp hq1f
    obtain ⟨hq2U, hq2_l2⟩ := Finset.mem_filter.mp hq2f
    have hq12 : q1 ≠ q2 := by
      intro heq
      subst heq
      exact hne12 (OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1.affine_line_unique_pair
        hq1p.symm hp1 hq1_l1 hp2 hq2_l2)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨hq1U, hq2U, hq12⟩, l1, hl1A, l2, hl2A, hne12, hp1, hq1_l1, hp2, hq2_l2⟩
  have hblk_card : ∀ ll ∈ Ap.offDiag, (block ll).card = 9 := by
    rintro ⟨l1, l2⟩ hll
    obtain ⟨hl1, hl2, _⟩ := Finset.mem_offDiag.mp hll
    obtain ⟨hl1A, hp1⟩ := Finset.mem_filter.mp hl1
    obtain ⟨hl2A, hp2⟩ := Finset.mem_filter.mp hl2
    have hm1 : p ∈ U.filter (fun q => q.2 = l1.1 * q.1 + l1.2) := Finset.mem_filter.mpr ⟨hpU, hp1⟩
    have hm2 : p ∈ U.filter (fun q => q.2 = l2.1 * q.1 + l2.2) := Finset.mem_filter.mpr ⟨hpU, hp2⟩
    dsimp [block]
    rw [Finset.card_product, Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem hm2,
      hA4 l1 hl1A, hA4 l2 hl2A]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hblk_card, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at hle
  have hmul : Ap.card * Ap.card - Ap.card = Ap.card * (Ap.card - 1) := by
    cases Ap.card with
    | zero => simp
    | succ m => simp [Nat.mul_succ]
  rw [hmul, mul_comm] at hle
  exact hle

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1.H2 := by
  intro havg hcore η hη hlt12
  obtain ⟨N0, hN0⟩ := hcore η hη hlt12
  refine ⟨max N0 (Nat.ceil (4 / η) + 1), ?_⟩
  intro P U T' A hPN hUP hT'P hT'card hcol3 hrow3 haff4 hAprop hpar h12 hdeg hT'grid
  by_contra hge
  push Not at hge
  have hPpos : 0 < P.card := by omega
  have hPr : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPpos
  have hU2 : 6 * η * (P.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 := by
    have h12' : 12 * A.card ≤ U.card * U.card := h12.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h12r : (12 : ℝ) * (A.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
      have hc : (12 : ℝ) * (A.card : ℝ) ≤ ((U.card * U.card : ℕ) : ℝ) := by exact_mod_cast h12'
      simpa [sq] using hc
    nlinarith
  have h4_le : 4 / η ≤ (P.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / η) ≤ P.card))
  have hηP4 : 4 ≤ η * (P.card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h4_le hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at hm
  let w : (ℝ × ℝ) × (ℝ × ℝ) → ℕ := fun qq =>
    (U.filter (fun p =>
      ∃ l1 ∈ A, ∃ l2 ∈ A, l1 ≠ l2 ∧
        p.2 = l1.1 * p.1 + l1.2 ∧ qq.1.2 = l1.1 * qq.1.1 + l1.2 ∧
        p.2 = l2.1 * p.1 + l2.2 ∧ qq.2.2 = l2.1 * qq.2.1 + l2.2)).card
  have hsum_w : (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 3 ≤ ∑ qq ∈ U.offDiag, (w qq : ℝ) := by
    have hvnat := vtriple_sum_ge (fun l hl => (hAprop l hl).2)
    have hvr : (9 : ℝ) * ∑ p ∈ U,
        (((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card *
          ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card - 1) : ℕ) : ℝ) ≤
        ∑ qq ∈ U.offDiag, (w qq : ℝ) := by
      have hc : ((9 * ∑ p ∈ U, (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card *
          ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card - 1) : ℕ) : ℝ) ≤
          ((∑ qq ∈ U.offDiag, w qq : ℕ) : ℝ) := Nat.cast_le.mpr hvnat
      simpa [Nat.cast_mul, Nat.cast_sum] using hc
    have hterm : ∀ p ∈ U,
        ((η / 4) * (P.card : ℝ)) * ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ) ≤
        (((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card *
          ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card - 1) : ℕ) : ℝ) := by
      intro p hp
      have hlo := (hdeg p hp).1
      have hd1 : 1 ≤ (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card := by
        by_contra h0
        have hdz : (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 0 := by omega
        rw [hdz] at hlo; norm_num at hlo; linarith
      rw [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one]
      nlinarith
    have hsum_d := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, ← Nat.cast_sum, sum_deg_eq_four_mul_A (fun l hl => (hAprop l hl).2),
      Nat.cast_mul, Nat.cast_ofNat] at hsum_d
    have h9 : (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 3 ≤
        9 * (((η / 4) * (P.card : ℝ)) * (4 * (A.card : ℝ))) := by nlinarith
    linarith
  have hUod_le : (U.offDiag.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    have h1 : U.offDiag.card ≤ U.card * U.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : U.card ≤ P.card := Finset.card_le_card hUP
    have h3 : (U.offDiag.card : ℝ) ≤ ((P.card * P.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul h2 h2))
    simpa [sq] using h3
  have hw_le : ∀ qq ∈ U.offDiag, w qq ≤ P.card := fun qq _ =>
    (Finset.card_filter_le _ _).trans (Finset.card_le_card hUP)
  have hrich := havg ((9 / 2 : ℝ) * η ^ 2) P.card U.offDiag w (by positivity) hPpos hUod_le hw_le hsum_w
  have hhalf : ((9 / 2 : ℝ) * η ^ 2) / 2 = (9 / 4 : ℝ) * η ^ 2 := by ring
  rw [hhalf] at hrich
  have hlt := hN0 P U T' A ((le_max_left _ _).trans hPN) hUP hT'P hT'card hU2
    hcol3 hrow3 haff4 hAprop hpar h12 hdeg hT'grid hrich
  linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1_H2_R1
