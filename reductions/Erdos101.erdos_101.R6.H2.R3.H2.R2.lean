import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3

-- Reduction Erdos101.erdos_101.R6.H2.R3.H2.R2 of step Erdos101.erdos_101.R6.H2.R3.H2
-- Credit: @MattPrig

/-!
# Pair-Packing, Off-Anchor Degree Stripping, and Injective-Anchor Matching Reduction for `Erdos101.R6.H2.R3.H2`

We reduce `OMA.R_Erdos101_erdos_101_R6_H2_R3.H2` (sparsity of dense dual focal-line transverse
systems `(A, Q, a1, a2, B, Q1, Q2)`) by proving unconditionally:

1. `twelve_mul_Q_le`: every four-fold concurrency vertex `q ∈ Q` contributes `12` ordered distinct
   pairs of lines in `A.offDiag`, and distinct lines determine their intersection uniquely, giving
   the global dual pair-packing bound `12 * Q.card ≤ A.card * (A.card - 1)`.
2. `off_anchor_degree_ge`: any transverse line `b ∈ B` (`b ≠ a1`, `b ≠ a2`) meets each anchor line
   `a1` and `a2` in at most one point of `Q`, so removing all vertices of `Q` lying on `a1` or `a2`
   reduces the degree of `b` by at most `2`.
3. `anchor_map_fiber_le`: extracting the unique anchor vertices `f1 b ∈ Q1` and `f2 b ∈ Q2` on
   each `b ∈ B` preserves the `3`-to-`1` fiber caps on both `Q1` and `Q2`.

This splits `R6.H2.R3.H2` into:
- `H1`: greedy `1 / 5`-matching extraction in max-degree-3 bipartite graphs (`B` into `Q1 × Q2`),
  producing a subfamily `M ⊆ B` with `B.card ≤ 5 * M.card` on which both `f1` and `f2` are injective.
- `H2`: the sharpened dual sparsity core for matched transverse families `M` with injective anchor
  maps, global pair-packing `12 * |Q| ≤ |A|(|A| - 1)`, and linear off-anchor degree on every `b ∈ M`.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R6_H2_R3
open scoped Classical

/-- Greedy matching extraction for max-degree-3 bipartite incidence maps: any finite family `B`
equipped with maps `f1, f2` whose fibers all have size at most `3` contains a subfamily `M ⊆ B`
with `B.card ≤ 5 * M.card` on which both `f1` and `f2` are injective. -/
def H1 : Prop :=
  ∀ (B : Finset ℝ²) (f1 f2 : ℝ² → ℝ²),
    (∀ q : ℝ², (B.filter (fun b => f1 b = q)).card ≤ 3) →
    (∀ q : ℝ², (B.filter (fun b => f2 b = q)).card ≤ 3) →
    ∃ M : Finset ℝ², M ⊆ B ∧ B.card ≤ 5 * M.card ∧
      Set.InjOn f1 (M : Set ℝ²) ∧ Set.InjOn f2 (M : Set ℝ²)

/-- Sharpened dual sparsity core with injective anchor maps, global pair-packing, and linear
off-anchor degree: no sufficiently large arrangement `(A, Q)` admits distinct anchor lines
`a1 ≠ a2 ∈ A` and a matched transverse family `M ⊆ A \ {a1, a2}` of size `≥ (c / 5) * |A|` whose
members map injectively to pairs `(f1 b, f2 b)` on `Q ∩ a1` and `Q ∩ a2` while each maintaining
at least `(c / 2) * |A|` incidences in `Q` outside `a1 ∪ a2`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ (A Q : Finset ℝ²), N ≤ A.card →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      12 * Q.card ≤ A.card * (A.card - 1) →
      ∀ (a1 a2 : ℝ²) (M : Finset ℝ²) (f1 f2 : ℝ² → ℝ²),
        a1 ∈ A → a2 ∈ A → a1 ≠ a2 →
        M ⊆ A → a1 ∉ M → a2 ∉ M →
        Set.InjOn f1 (M : Set ℝ²) → Set.InjOn f2 (M : Set ℝ²) →
        (∀ b ∈ M, f1 b ∈ Q ∧ f2 b ∈ Q ∧
          (f1 b) 1 = a1 0 * (f1 b) 0 - a1 1 ∧ (f2 b) 1 = a2 0 * (f2 b) 0 - a2 1 ∧
          (f1 b) 0 ≠ (f2 b) 0 ∧
          (f1 b) 1 = b 0 * (f1 b) 0 - b 1 ∧ (f2 b) 1 = b 0 * (f2 b) 0 - b 1 ∧
          b 0 = ((f1 b) 1 - (f2 b) 1) / ((f1 b) 0 - (f2 b) 0) ∧
          b 1 = b 0 * (f1 b) 0 - (f1 b) 1) →
        (∀ b ∈ M, (c / 2) * (A.card : ℝ) ≤
          (Q.filter (fun q => q 1 = b 0 * q 0 - b 1 ∧
            q 1 ≠ a1 0 * q 0 - a1 1 ∧ q 1 ≠ a2 0 * q 0 - a2 1)).card) →
        (M.card : ℝ) < (c / 5) * (A.card : ℝ)

lemma twelve_mul_Q_le {A Q : Finset ℝ²}
    (hQ : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    12 * Q.card ≤ A.card * (A.card - 1) := by
  let fib (q : ℝ²) : Finset (ℝ² × ℝ²) :=
    (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).offDiag
  have hsub : Q.biUnion fib ⊆ A.offDiag := by
    intro p hp
    obtain ⟨q, _, hpq⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hpq
    exact Finset.mem_offDiag.mpr
      ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
  have hdisj : Set.PairwiseDisjoint (Q : Set ℝ²) fib := by
    intro q1 _ q2 _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨hp1a, hp1b, hpne⟩ := Finset.mem_offDiag.mp hp1
    obtain ⟨hp2a, hp2b, _⟩ := Finset.mem_offDiag.mp hp2
    exact hne (dual_two_lines_inter_unique hpne
      (Finset.mem_filter.mp hp1a).2 (Finset.mem_filter.mp hp1b).2
      (Finset.mem_filter.mp hp2a).2 (Finset.mem_filter.mp hp2b).2)
  have hfib : ∀ q ∈ Q, (fib q).card = 12 := by
    intro q hq
    rw [Finset.offDiag_card, hQ q hq]
  have hcard : (Q.biUnion fib).card = 12 * Q.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.offDiag_card] at hle
  have hmul : A.card * A.card - A.card = A.card * (A.card - 1) := by
    cases hA : A.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  omega

lemma filter_two_lines_card_le_one {Q : Finset ℝ²} {a b : ℝ²} (hab : a ≠ b) :
    (Q.filter (fun q => q 1 = b 0 * q 0 - b 1 ∧ q 1 = a 0 * q 0 - a 1)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro q1 hq1 q2 hq2
  have h1 := (Finset.mem_filter.mp hq1).2
  have h2 := (Finset.mem_filter.mp hq2).2
  exact dual_two_lines_inter_unique hab h1.2 h1.1 h2.2 h2.1

lemma off_anchor_degree_ge {Q : Finset ℝ²} {a1 a2 b : ℝ²} (hb1 : a1 ≠ b) (hb2 : a2 ≠ b) :
    (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card ≤
      (Q.filter (fun q => q 1 = b 0 * q 0 - b 1 ∧
        q 1 ≠ a1 0 * q 0 - a1 1 ∧ q 1 ≠ a2 0 * q 0 - a2 1)).card + 2 := by
  let S := Q.filter (fun q => q 1 = b 0 * q 0 - b 1)
  let Soff := Q.filter (fun q => q 1 = b 0 * q 0 - b 1 ∧
    q 1 ≠ a1 0 * q 0 - a1 1 ∧ q 1 ≠ a2 0 * q 0 - a2 1)
  let S1 := Q.filter (fun q => q 1 = b 0 * q 0 - b 1 ∧ q 1 = a1 0 * q 0 - a1 1)
  let S2 := Q.filter (fun q => q 1 = b 0 * q 0 - b 1 ∧ q 1 = a2 0 * q 0 - a2 1)
  have hsub : S ⊆ Soff ∪ (S1 ∪ S2) := by
    intro q hq
    obtain ⟨hqQ, hqb⟩ := Finset.mem_filter.mp hq
    by_cases h1 : q 1 = a1 0 * q 0 - a1 1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqQ, hqb, h1⟩))
    · by_cases h2 : q 1 = a2 0 * q 0 - a2 1
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqQ, hqb, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqQ, hqb, h1, h2⟩)
  have h1 : S1.card ≤ 1 := filter_two_lines_card_le_one hb1
  have h2 : S2.card ≤ 1 := filter_two_lines_card_le_one hb2
  have hle : S.card ≤ Soff.card + (S1.card + S2.card) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  change S.card ≤ Soff.card + 2
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R3.H2 := by
  intro h1 h2 c hc
  obtain ⟨N0, hN0⟩ := h2 c hc
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 / c)
  refine ⟨max N0 N1, ?_⟩
  intro A Q hAN hA4 hQ4 a1 a2 B Q1 Q2 ha1A ha2A ha12 hBA ha1B ha2B hQ1sub hQ2sub
    _hBQ1 _hBQ2 hQ1cap hQ2cap htrans hdegB
  let f1 : ℝ² → ℝ² := fun b =>
    if hb : b ∈ B then Classical.choose (htrans b hb) else 0
  let f2 : ℝ² → ℝ² := fun b =>
    if hb : b ∈ B then Classical.choose (Classical.choose_spec (htrans b hb)).2 else 0
  have hf_spec : ∀ b ∈ B, f1 b ∈ Q1 ∧ f2 b ∈ Q2 ∧ (f1 b) 0 ≠ (f2 b) 0 ∧
      (f1 b) 1 = b 0 * (f1 b) 0 - b 1 ∧ (f2 b) 1 = b 0 * (f2 b) 0 - b 1 ∧
      b 0 = ((f1 b) 1 - (f2 b) 1) / ((f1 b) 0 - (f2 b) 0) ∧
      b 1 = b 0 * (f1 b) 0 - (f1 b) 1 := by
    intro b hb
    have hsp1 := Classical.choose_spec (htrans b hb)
    have hsp2 := Classical.choose_spec hsp1.2
    have hf1 : f1 b = Classical.choose (htrans b hb) := dif_pos hb
    have hf2 : f2 b = Classical.choose hsp1.2 := dif_pos hb
    rw [hf1, hf2]
    exact ⟨hsp1.1, hsp2.1, hsp2.2⟩
  have hcap1 : ∀ q : ℝ², (B.filter (fun b => f1 b = q)).card ≤ 3 := by
    intro q
    by_cases hq : q ∈ Q1
    · refine (Finset.card_le_card ?_).trans (hQ1cap q hq)
      intro b hb
      obtain ⟨hbB, hfb⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hbB, ?_⟩
      rw [← hfb]
      exact (hf_spec b hbB).2.2.2.1
    · have hemp : B.filter (fun b => f1 b = q) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun b hbB heq => hq ?_
        rw [← heq]
        exact (hf_spec b hbB).1
      simp [hemp]
  have hcap2 : ∀ q : ℝ², (B.filter (fun b => f2 b = q)).card ≤ 3 := by
    intro q
    by_cases hq : q ∈ Q2
    · refine (Finset.card_le_card ?_).trans (hQ2cap q hq)
      intro b hb
      obtain ⟨hbB, hfb⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hbB, ?_⟩
      rw [← hfb]
      exact (hf_spec b hbB).2.2.2.2.1
    · have hemp : B.filter (fun b => f2 b = q) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun b hbB heq => hq ?_
        rw [← heq]
        exact (hf_spec b hbB).2.1
      simp [hemp]
  obtain ⟨M, hMB, hBM, hinj1, hinj2⟩ := h1 B f1 f2 hcap1 hcap2
  have hM_spec : ∀ b ∈ M, f1 b ∈ Q ∧ f2 b ∈ Q ∧
      (f1 b) 1 = a1 0 * (f1 b) 0 - a1 1 ∧ (f2 b) 1 = a2 0 * (f2 b) 0 - a2 1 ∧
      (f1 b) 0 ≠ (f2 b) 0 ∧
      (f1 b) 1 = b 0 * (f1 b) 0 - b 1 ∧ (f2 b) 1 = b 0 * (f2 b) 0 - b 1 ∧
      b 0 = ((f1 b) 1 - (f2 b) 1) / ((f1 b) 0 - (f2 b) 0) ∧
      b 1 = b 0 * (f1 b) 0 - (f1 b) 1 := by
    intro b hbM
    have hbB := hMB hbM
    have hsp := hf_spec b hbB
    have h1 := Finset.mem_filter.mp (hQ1sub hsp.1)
    have h2 := Finset.mem_filter.mp (hQ2sub hsp.2.1)
    exact ⟨h1.1, h2.1, h1.2, h2.2, hsp.2.2⟩
  have hMdeg : ∀ b ∈ M, (c / 2) * (A.card : ℝ) ≤
      (Q.filter (fun q => q 1 = b 0 * q 0 - b 1 ∧
        q 1 ≠ a1 0 * q 0 - a1 1 ∧ q 1 ≠ a2 0 * q 0 - a2 1)).card := by
    intro b hbM
    have hbB := hMB hbM
    have hne1 : a1 ≠ b := fun heq => ha1B (heq ▸ hbB)
    have hne2 : a2 ≠ b := fun heq => ha2B (heq ▸ hbB)
    have hoff : ((Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card : ℝ) ≤
        ((Q.filter (fun q => q 1 = b 0 * q 0 - b 1 ∧
          q 1 ≠ a1 0 * q 0 - a1 1 ∧ q 1 ≠ a2 0 * q 0 - a2 1)).card : ℝ) + 2 := by
      exact_mod_cast off_anchor_degree_ge hne1 hne2
    have hdeg := hdegB b hbB
    have hA_big : (4 / c : ℝ) < (A.card : ℝ) := by
      have h1 : (N1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (le_max_right N0 N1).trans hAN
      linarith
    have hcA : (4 : ℝ) < c * (A.card : ℝ) := by
      have := mul_lt_mul_of_pos_left hA_big hc
      field_simp [hc.ne'] at this
      linarith
    linarith
  have hMlt := hN0 A Q ((le_max_left N0 N1).trans hAN) hA4 hQ4 (twelve_mul_Q_le hQ4)
    a1 a2 M f1 f2 ha1A ha2A ha12 (hMB.trans hBA) (fun h => ha1B (hMB h))
    (fun h => ha2B (hMB h)) hinj1 hinj2 hM_spec hMdeg
  have hBM_real : (B.card : ℝ) ≤ 5 * (M.card : ℝ) := by exact_mod_cast hBM
  linarith

end OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2
