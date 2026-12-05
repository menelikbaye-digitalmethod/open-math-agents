import OMAReductions.R_Erdos101_erdos_101_R18_H2_R1_H2_R1

-- Reduction Erdos101.erdos_101.R18.H2.R1.H2.R1.H2.R1 of step Erdos101.erdos_101.R18.H2.R1.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Affine Steiner Cutoff (`η < 1/12`), Zero-Slope Elimination, Parallel-Class Cap, and Minimum-Degree Core Peeling (`Erdos101.erdos_101.R18.H2.R1.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1.H2` (subquadratic sparsity of four-point non-vertical affine lines on
a five-free affine set `P ⊆ ℝ × ℝ` with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column
grid core `T' ⊆ P`) by proving unconditionally from first principles:

1. **Affine line uniqueness and Steiner packing (`affine_line_unique_pair`, `twelve_mul_L_le_offDiag`)**:
   Any two distinct non-vertical affine lines `l1, l2 : ℝ × ℝ` intersect in at most one point, so
   `12 * |L| ≤ |P| * (|P| - 1)` holds unconditionally. This settles the entire regime `1 / 12 ≤ η`.
2. **Unconditional zero-slope elimination (`nonzero_slope_of_mem_L`)**:
   Every four-point line `l ∈ L` has `l.1 ≠ 0` (since horizontal lines contain at most `3` points of `P`).
3. **Parallel-class cap and star-packing degree cap (`four_mul_parallel_le`, `three_mul_deg_le`)**:
   Lines of the same slope `m` are pairwise disjoint in `ℝ × ℝ`, forcing `4 * |A_m| ≤ |P|`; lines
   through any `p ∈ U` carve disjoint triples out of `U.erase p`, forcing `3 * deg_A(p) ≤ |U| - 1`.

This splits `OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1.H2` cleanly into:
- `H1`: Exact 4-uniform affine-line minimum-degree core peeling (`|A| ≥ (η / 2) |P|²`,
  `deg_A(p) ≥ (η / 2) |P|` for all `p ∈ U`, and all four points of every `l ∈ A` lie in `U`);
- `H2`: Core minimum-degree nonzero-slope affine 3-row/3-column grid-core sparsity in `0 < η < 1 / 12`.
-/

namespace OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1

open scoped Classical BigOperators Finset

/-- Exact 4-uniform affine-line hypergraph minimum-degree core peeling: every family `L` of
four-point affine lines on `P` with `η * |P|² ≤ |L|` contains a subconfiguration `(U, A)`
(`U ⊆ P`, `A ⊆ L`) with `(η / 2) * |P|² ≤ |A|`, all `4` points of every `l ∈ A` inside `U`, and
minimum degree `deg_A(p) ≥ (η / 2) * |P|` at every `p ∈ U`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ P L : Finset (ℝ × ℝ),
    (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
    η * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) →
    ∃ U A : Finset (ℝ × ℝ),
      U ⊆ P ∧ A ⊆ L ∧
      (η / 2) * (P.card : ℝ) ^ 2 ≤ (A.card : ℝ) ∧
      (∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      (∀ p ∈ U, (η / 2) * (P.card : ℝ) ≤ ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ))

/-- Core: in the strictly open Steiner regime `0 < η < 1 / 12`, no sufficiently large affine set
`P ⊆ ℝ × ℝ` with vertical/horizontal cap `≤ 3`, affine cap `≤ 4`, and linear 3-row/3-column grid
core `T' ⊆ P` admits a minimum-degree nonzero-slope four-point line core `(U, A)` with
`(η / 2) * |P|² ≤ |A|`, `4 * |A_m| ≤ |P|`, `12 * |A| ≤ |U| * (|U| - 1)`, and
`(η / 2) * |P| ≤ deg_A(p) ≤ (|U| - 1) / 3`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ P U T' A : Finset (ℝ × ℝ),
      N ≤ P.card → U ⊆ P → T' ⊆ P →
      η * (P.card : ℝ) ≤ (T'.card : ℝ) →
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
      (A.card : ℝ) < (η / 2) * (P.card : ℝ) ^ 2

lemma affine_line_unique_pair {l1 l2 p q : ℝ × ℝ}
    (hpq : p ≠ q)
    (hp1 : p.2 = l1.1 * p.1 + l1.2) (hq1 : q.2 = l1.1 * q.1 + l1.2)
    (hp2 : p.2 = l2.1 * p.1 + l2.2) (hq2 : q.2 = l2.1 * q.1 + l2.2) :
    l1 = l2 := by
  have hx : p.1 ≠ q.1 := by
    intro h
    apply hpq
    exact Prod.ext h (by rw [hp1, hq1, h])
  have hm : l1.1 = l2.1 := by
    have hdiff : (l1.1 - l2.1) * (p.1 - q.1) = 0 := by linarith
    have hsub : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
    linarith [(mul_eq_zero.mp hdiff).resolve_right hsub]
  exact Prod.ext hm (by rw [hm] at hp1; linarith)

lemma twelve_mul_L_le_offDiag {U A : Finset (ℝ × ℝ)}
    (hA4 : ∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) :
    12 * A.card ≤ U.card * (U.card - 1) := by
  let f : (ℝ × ℝ) → Finset ((ℝ × ℝ) × (ℝ × ℝ)) := fun l =>
    (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).offDiag
  have hdisj : (A : Set (ℝ × ℝ)).PairwiseDisjoint f := by
    intro l1 _ l2 _ hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    exact hne (affine_line_unique_pair hpq
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A.biUnion f ⊆ U.offDiag := by
    intro pq hpq
    obtain ⟨l, _, hmem⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hmem
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hcard_f : ∀ l ∈ A, (f l).card = 12 := by
    intro l hl
    dsimp [f]; rw [Finset.offDiag_card, hA4 l hl]
  have hle : (A.biUnion f).card ≤ U.offDiag.card := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_f, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at hle
  have hmul : U.card * U.card - U.card = U.card * (U.card - 1) := by
    cases U.card with
    | zero => simp
    | succ m => simp [Nat.mul_succ]
  omega

lemma nonzero_slope_of_mem_L {P : Finset (ℝ × ℝ)}
    (hrow3 : ∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3)
    {l : ℝ × ℝ} (hl4 : (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) :
    l.1 ≠ 0 := by
  intro h0
  have heq : P.filter (fun p => p.2 = l.1 * p.1 + l.2) = P.filter (fun p => p.2 = l.2) := by
    ext p; simp [h0]
  rw [heq] at hl4
  have := hrow3 l.2
  omega

lemma four_mul_parallel_le {P U A : Finset (ℝ × ℝ)} (hUP : U ⊆ P)
    (hA4 : ∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) (m : ℝ) :
    4 * (A.filter (fun l => l.1 = m)).card ≤ P.card := by
  let S := A.filter (fun l => l.1 = m)
  let g : (ℝ × ℝ) → Finset (ℝ × ℝ) := fun l => U.filter (fun p => p.2 = l.1 * p.1 + l.2)
  have hdisj : (S : Set (ℝ × ℝ)).PairwiseDisjoint g := by
    intro l1 hl1 l2 hl2 hne
    have hm1 : l1.1 = m := (Finset.mem_filter.mp hl1).2
    have hm2 : l2.1 = m := (Finset.mem_filter.mp hl2).2
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have hp1 : p.2 = l1.1 * p.1 + l1.2 := (Finset.mem_filter.mp h1).2
    have hp2 : p.2 = l2.1 * p.1 + l2.2 := (Finset.mem_filter.mp h2).2
    exact hne (Prod.ext (hm1.trans hm2.symm) (by rw [hm1] at hp1; rw [hm2] at hp2; linarith))
  have hsub : S.biUnion g ⊆ P := by
    intro p hp
    obtain ⟨l, _, hmem⟩ := Finset.mem_biUnion.mp hp
    exact hUP (Finset.mem_filter.mp hmem).1
  have hcard_g : ∀ l ∈ S, (g l).card = 4 := fun l hl => hA4 l (Finset.mem_filter.mp hl).1
  have hle : (S.biUnion g).card ≤ P.card := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_g, Finset.sum_const, smul_eq_mul] at hle
  dsimp only [S] at hle
  omega

lemma three_mul_deg_le {U A : Finset (ℝ × ℝ)}
    (hA4 : ∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4)
    {p : ℝ × ℝ} (hpU : p ∈ U) :
    3 * (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card ≤ U.card - 1 := by
  let Ap := A.filter (fun l => p.2 = l.1 * p.1 + l.2)
  let g : (ℝ × ℝ) → Finset (ℝ × ℝ) := fun l => (U.filter (fun q => q.2 = l.1 * q.1 + l.2)).erase p
  have hdisj : (Ap : Set (ℝ × ℝ)).PairwiseDisjoint g := by
    intro l1 hl1 l2 hl2 hne
    have hp1 : p.2 = l1.1 * p.1 + l1.2 := (Finset.mem_filter.mp hl1).2
    have hp2 : p.2 = l2.1 * p.1 + l2.2 := (Finset.mem_filter.mp hl2).2
    refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
    obtain ⟨hqp, hq1⟩ := Finset.mem_erase.mp h1
    obtain ⟨_, hq2⟩ := Finset.mem_erase.mp h2
    exact hne (affine_line_unique_pair hqp.symm hp1 (Finset.mem_filter.mp hq1).2
      hp2 (Finset.mem_filter.mp hq2).2)
  have hsub : Ap.biUnion g ⊆ U.erase p := by
    intro q hq
    obtain ⟨l, _, hmem⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqf⟩ := Finset.mem_erase.mp hmem
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqf).1⟩
  have hcard_g : ∀ l ∈ Ap, (g l).card = 3 := by
    intro l hl
    obtain ⟨hlA, hpl⟩ := Finset.mem_filter.mp hl
    have hpmem : p ∈ U.filter (fun q => q.2 = l.1 * q.1 + l.2) := Finset.mem_filter.mpr ⟨hpU, hpl⟩
    dsimp [g]; rw [Finset.card_erase_of_mem hpmem, hA4 l hlA]
  have hle : (Ap.biUnion g).card ≤ (U.erase p).card := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_g, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hpU] at hle
  dsimp only [Ap] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1.H2 := by
  intro hpeel hcore η hη
  by_cases hbig : 1 / 12 ≤ η
  · refine ⟨1, fun P T' L hP _ _ _ _ _ hL4 _ => ?_⟩
    have h12 := twelve_mul_L_le_offDiag hL4
    have hPpos : 0 < P.card := by omega
    have h12r : (12 : ℝ) * (L.card : ℝ) ≤ (P.card : ℝ) * ((P.card : ℝ) - 1) := by
      have hc : (12 : ℝ) * (L.card : ℝ) ≤ (P.card : ℝ) * ((P.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast h12
      rwa [Nat.cast_sub hPpos, Nat.cast_one] at hc
    have hPr : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPpos
    nlinarith
  · have hlt12 : η < 1 / 12 := not_le.mp hbig
    obtain ⟨N0, hN0⟩ := hcore η hη hlt12
    refine ⟨N0, fun P T' L hPN hT'P hT'card hcol3 hrow3 haff4 hL4 hT'grid => ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨U, A, hUP, hAL, hAcard, hA4, hAdeg⟩ := hpeel η hη P L hL4 hge
    have hAprop : ∀ l ∈ A, l.1 ≠ 0 ∧ (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4 :=
      fun l hl => ⟨nonzero_slope_of_mem_L hrow3 (hL4 l (hAL hl)), hA4 l hl⟩
    have hpar := fun m => four_mul_parallel_le hUP hA4 m
    have h12 := twelve_mul_L_le_offDiag hA4
    have hlt := hN0 P U T' A hPN hUP hT'P hT'card hcol3 hrow3 haff4 hAprop hpar h12
      (fun p hp => ⟨hAdeg p hp, three_mul_deg_le hA4 hp⟩) hT'grid
    linarith

end OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1
