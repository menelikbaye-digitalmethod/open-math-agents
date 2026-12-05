import OMAReductions.R_Erdos101_erdos_101_R22
import Mathlib

-- Reduction Erdos101.erdos_101.R22.H2.R1 of step Erdos101.erdos_101.R22.H2

/-!
# Melchior Deficit Sandwich, `(2, 2)` Core Bipartition, and Bézout Cubic Exclusion (`R22.H2.R1`)

Target `OMA.R_Erdos101_erdos_101_R22.H2` asks to prove `t₄(S) < ε * |S|²` (`0 < ε < 1 / 14`) for all
sufficiently large five-free finite planar point sets `S ⊆ ℝ²` equipped with the exact
`(t₂, t₃, t₄)` pair-partition identity and Melchior's inequality `3 + t₄(S) ≤ t₂(S)`.

We prove unconditionally:
1. **Explicit `(B₂, B₃, B₄)` Line Families & Melchior Deficit Bounds**:
   constructing finite families `B₂, B₃, B₄` representing `linesWithPointsFor k S` (`k = 2, 3, 4`),
   any configuration with `ε * |S|² ≤ |B₄|` satisfies the exact Melchior slack bound
   `14 * |B₄| + 6 * |B₃| + 6 ≤ |S| * (|S| - 1)`, forcing both
   `6 * |B₃| < (1 - 14 * ε) * |S|²` and `2 * |B₂| < (1 - 12 * ε) * |S|²`, while `3 + ε * |S|² ≤ |B₂|`.
2. **Star Three-Packing (`3 * d₄(p) ≤ |S| - 1`) & Pairwise Four-Line Packing**.
3. **Quantitative `(2, 2)` Core Bipartition (`H1`) + Chord Packing + Bézout Cubic Exclusion (`H2`)**:
   extracts disjoint parts `SL, SR ⊆ S` and a `(2, 2)` sub-family `B' ⊆ B₄` with
   `(3 * ε / 16) * |S|² ≤ |B'|`, minimum degree `≥ (3 * ε / 16) * |S|` on `SL ∪ SR`, left/right
   chord packing `2 |B'| ≤ |SL|(|SL| - 1)`, `2 |B'| ≤ |SR|(|SR| - 1)`, cross-pair packing
   `4 |B'| ≤ |SL| * |SR|`, and real algebraic cubic curve exclusion (`deg P ≤ 3 → ≤ 3` lines of `B₄`).
-/

namespace OMA.R_Erdos101_erdos_101_R22_H2_R1

open EuclideanGeometry
open scoped Classical Finset BigOperators

/-- Quantitative `(2, 2)` bipartition and minimum-degree pruning (`3 * η / 16`) on any dense
four-uniform line hypergraph `(S, B)`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ),
    0 < η →
    (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
    η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
    ∃ (SL SR : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
      SL ⊆ S ∧ SR ⊆ S ∧ Disjoint SL SR ∧ B' ⊆ B ∧
      (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) ∧
      (∀ p ∈ SL ∪ SR,
        (3 * η / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ))

/-- Core: in the sub-Melchior regime `0 < ε < 1 / 14`, there are no arbitrarily large five-free
planar point sets simultaneously satisfying the Melchior `(B₂, B₃, B₄)` deficit sandwich, a
minimum-degree `(2, 2)` chord-matched sub-hypergraph `(SL, SR, B')` at density `3 * ε / 16`, and
Bézout cubic curve exclusion. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 14 → ∃ N : ℕ,
    ∀ (S SL SR : Finset ℝ²) (B₂ B₃ B₄ B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B₂ ↔ L ∈ linesWithPointsFor 2 (S : Set ℝ²)) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B₃ ↔ L ∈ linesWithPointsFor 3 (S : Set ℝ²)) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B₄ ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      2 * B₂.card + 6 * B₃.card + 12 * B₄.card = S.card * (S.card - 1) →
      3 + B₄.card ≤ B₂.card →
      14 * B₄.card + 6 * B₃.card + 6 ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 ≤ (B₄.card : ℝ) →
      3 + ε * (S.card : ℝ) ^ 2 ≤ (B₂.card : ℝ) →
      6 * (B₃.card : ℝ) < (1 - 14 * ε) * (S.card : ℝ) ^ 2 →
      2 * (B₂.card : ℝ) < (1 - 12 * ε) * (S.card : ℝ) ^ 2 →
      (∀ p ∈ S, 3 * (B₄.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
      SL ⊆ S → SR ⊆ S → Disjoint SL SR → B' ⊆ B₄ →
      (3 * ε / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      2 * B'.card ≤ SL.card * (SL.card - 1) →
      2 * B'.card ≤ SR.card * (SR.card - 1) →
      4 * B'.card ≤ SL.card * SR.card →
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ SL ∪ SR,
        (3 * ε / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B₄.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      False

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma k_lines_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithPointsFor k (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma star_three_packing {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)} {p : ℝ²}
    (hpT : p ∈ T)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    3 * (B.filter (fun L => p ∈ L)).card ≤ T.card - 1 := by
  let A := B.filter (fun L => p ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (T.filter (fun q => q ∈ L)).erase p
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqp, hqL1_f⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hqL2_f⟩ := Finset.mem_erase.mp hq2
    have hL1B := (Finset.mem_filter.mp hL1).1
    have hpL1 := (Finset.mem_filter.mp hL1).2
    have hL2B := (Finset.mem_filter.mp hL2).1
    have hpL2 := (Finset.mem_filter.mp hL2).2
    have e1 := line_through (hB L1 hL1B) hpL1 (Finset.mem_filter.mp hqL1_f).2 hqp.symm
    have e2 := line_through (hB L2 hL2B) hpL2 (Finset.mem_filter.mp hqL2_f).2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ A, (fib L).card = 3 := by
    intro L hL
    have hLB := (Finset.mem_filter.mp hL).1
    have hpL := (Finset.mem_filter.mp hL).2
    have hp_mem : p ∈ T.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpT, hpL⟩
    have hc4 := four_points (hB L hLB)
    have h1 := Finset.card_erase_add_one hp_mem
    dsimp [fib]; omega
  have hsub : A.biUnion fib ⊆ T.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqf⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqf).1⟩
  calc
    3 * A.card = ∑ L ∈ A, (fib L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (T.erase p).card := Finset.card_le_card hsub
    _ = T.card - 1 := Finset.card_erase_of_mem hpT

lemma part_chord_packing {S X : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hX2 : ∀ L ∈ B', (X.filter (fun p => p ∈ L)).card = 2) :
    2 * B'.card ≤ X.card * (X.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (X.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard2 : ∀ L ∈ B', (pairsOf L).card = 2 := by
    intro L hL
    dsimp [pairsOf]
    rw [Finset.offDiag_card, hX2 L hL]
  have hsub : B'.biUnion pairsOf ⊆ X.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    2 * B'.card = ∑ L ∈ B', (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card hsub
    _ = X.card * X.card - X.card := X.offDiag_card
    _ = X.card * (X.card - 1) := (Nat.mul_sub_one X.card X.card).symm

lemma cross_pair_packing {S SL SR : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hLR : Disjoint SL SR)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h22 : ∀ L ∈ B',
      (SL.filter (fun p => p ∈ L)).card = 2 ∧
      (SR.filter (fun p => p ∈ L)).card = 2) :
    4 * B'.card ≤ SL.card * SR.card := by
  let crossOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (SL.filter (fun p => p ∈ L)) ×ˢ (SR.filter (fun q => q ∈ L))
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint crossOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2
    have hpq_ne : pq.1 ≠ pq.2 := fun heq =>
      Finset.disjoint_left.mp hLR (Finset.mem_filter.mp hp1).1 (heq ▸ (Finset.mem_filter.mp hq1).1)
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard4 : ∀ L ∈ B', (crossOf L).card = 4 := by
    intro L hL
    dsimp [crossOf]
    rw [Finset.card_product, (h22 L hL).1, (h22 L hL).2]
  have hsub : B'.biUnion crossOf ⊆ SL ×ˢ SR := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqL
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
  calc
    4 * B'.card = ∑ L ∈ B', (crossOf L).card := by
      rw [Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion crossOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (SL ×ˢ SR).card := Finset.card_le_card hsub
    _ = SL.card * SR.card := Finset.card_product SL SR

lemma eval_line_poly (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_le (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u P).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (P.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree := (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ P.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma sq_norm_pos_r2 {u v : ℝ²} (huv : u ≠ v) :
    0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
  by_contra! hle
  have h0 : v 0 = u 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have h1 : v 1 = u 1 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  exact huv (r2_ext h0.symm h1.symm)

lemma vanish_on_affine_line {F : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hF4 : F.card = 4) (hFL : ∀ p ∈ F, p ∈ L)
    {u v : ℝ²} (_hu : u ∈ F) (_hv : v ∈ F) (huv : u ≠ v)
    (hL_eq : line[ℝ, u, v] = L)
    {P : MvPolynomial (Fin 2) ℝ} (hd : P.totalDegree ≤ 3)
    (hvan : ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0) :
    ∀ x : ℝ², (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      MvPolynomial.eval (fun i => x i) P = 0 := by
  let dir : ℝ² := v - u
  let d : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2
  have hd_pos : 0 < d := sq_norm_pos_r2 huv
  have hd_nz : d ≠ 0 := hd_pos.ne'
  let tOf : ℝ² → ℝ := fun x => ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1)) / d
  have hparam : ∀ x : ℝ²,
      (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      x = u + tOf x • dir := by
    intro x hx
    apply r2_ext
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination -(v 1 - u 1) * hx
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination (v 0 - u 0) * hx
  have hon_F : ∀ p ∈ F, (-(v 1 - u 1)) * (p 0 - u 0) + (v 0 - u 0) * (p 1 - u 1) = 0 := by
    intro p hp
    have hp_line : p ∈ line[ℝ, u, v] := hL_eq.symm ▸ hFL p hp
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_line
    rw [lineMap_coord u v t 0, lineMap_coord u v t 1]
    ring
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (u i) + Polynomial.C (dir i) * Polynomial.X) P
  have hg_zero : g = 0 := by
    by_contra hg0
    have hfinj : Set.InjOn tOf (F : Set ℝ²) := by
      intro p1 hp1 p2 hp2 heq
      have e1 := hparam p1 (hon_F p1 hp1)
      have e2 := hparam p2 (hon_F p2 hp2)
      rw [e1, e2, heq]
    let R : Finset ℝ := F.image tOf
    have hR_card : R.card = 4 := (Finset.card_image_of_injOn hfinj).trans hF4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp ht
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly, ← hparam p (hon_F p hpF)]
      exact hvan p hpF
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le P u dir).trans hd
    omega
  intro x hx
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hx, ← eval_line_poly P u dir (tOf x)]
  exact hev

lemma four_lines_le_deg_of_deg_le_three {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hP : P ≠ 0) (hk3 : k ≤ 3) (hd : P.totalDegree ≤ k) :
    (B.filter (fun L => ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ k := by
  suffices hmain : ∀ BF : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ BF, L ∈ B ∧ ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0) →
      BF.card ≤ k by
    have hgen : ∀ (inst : DecidablePred (fun L : AffineSubspace ℝ ℝ² =>
        ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)),
        (@Finset.filter (AffineSubspace ℝ ℝ²) _ inst B).card ≤ k :=
      fun inst => hmain _ (fun L hL => (@Finset.mem_filter _ _ inst B L).mp hL)
    exact hgen _
  intro BF hBF
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    let px : ℝ² := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
    have hpx : (fun i : Fin 2 => px i) = x := by
      ext i; fin_cases i <;> simp [px]
    rw [← hpx]
    exact hall px
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hpairs : ∀ L ∈ BF, ∃ uv : ℝ² × ℝ²,
      uv.1 ∈ T.filter (fun p => p ∈ L) ∧ uv.2 ∈ T.filter (fun p => p ∈ L) ∧ uv.1 ≠ uv.2 := by
    intro L hL
    have hL4 := four_points (hB L (hBF L hL).1)
    have h1lt : 1 < (T.filter (fun p => p ∈ L)).card := by rw [hL4]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    exact ⟨(u, v), hu, hv, huv⟩
  choose uv huv1 huv2 huv_ne using hpairs
  let uOf : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ BF then (uv L h).1 else 0
  let vOf : AffineSubspace ℝ ℝ² → ℝ² :=
    fun L => if h : L ∈ BF then (uv L h).2 else EuclideanSpace.single 0 1
  let n0 : AffineSubspace ℝ ℝ² → ℝ := fun L => -((vOf L) 1 - (uOf L) 1)
  let n1 : AffineSubspace ℝ ℝ² → ℝ := fun L => (vOf L) 0 - (uOf L) 0
  let c0 : AffineSubspace ℝ ℝ² → ℝ := fun L => n0 L * (uOf L) 0 + n1 L * (uOf L) 1
  let r : AffineSubspace ℝ ℝ² → ℝ := fun L => c0 L - (n0 L * p0 0 + n1 L * p0 1)
  have huv_mem : ∀ L (hL : L ∈ BF),
      uOf L ∈ T.filter (fun p => p ∈ L) ∧
      vOf L ∈ T.filter (fun p => p ∈ L) ∧ uOf L ≠ vOf L := by
    intro L hL
    dsimp [uOf, vOf]; rw [dif_pos hL, dif_pos hL]
    exact ⟨huv1 L hL, huv2 L hL, huv_ne L hL⟩
  have hline_van : ∀ L ∈ BF, ∀ x : ℝ², n0 L * x 0 + n1 L * x 1 = c0 L →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro L hL x hx
    obtain ⟨hLB, hLvan⟩ := hBF L hL
    have hL4 := hB L hLB
    obtain ⟨hu, hv, huv⟩ := huv_mem L hL
    have hLeq : line[ℝ, uOf L, vOf L] = L :=
      line_through hL4 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
    have hdet : (-((vOf L) 1 - (uOf L) 1)) * (x 0 - (uOf L) 0) +
        ((vOf L) 0 - (uOf L) 0) * (x 1 - (uOf L) 1) = 0 := by
      dsimp [n0, n1, c0] at hx; linarith
    exact vanish_on_affine_line (four_points hL4)
      (fun p hp => (Finset.mem_filter.mp hp).2) hu hv huv hLeq (hd.trans hk3)
      (fun p hp => hLvan p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) x hdet
  have hr_nz : ∀ L ∈ BF, r L ≠ 0 := by
    intro L hL hr0
    have hon : n0 L * p0 0 + n1 L * p0 1 = c0 L := by dsimp [r] at hr0; linarith
    exact hp0P (hline_van L hL p0 hon)
  have hnorm_pos : ∀ L ∈ BF, 0 < (n0 L) ^ 2 + (n1 L) ^ 2 := by
    intro L hL
    obtain ⟨_, _, huv⟩ := huv_mem L hL
    have hd_pos := sq_norm_pos_r2 huv
    dsimp [n0, n1]; linarith
  let bad1 : Finset ℝ := BF.image (fun L => -n0 L / n1 L)
  let bad2 : Finset ℝ := (BF ×ˢ BF).image (fun LL =>
    (r LL.2 * n0 LL.1 - r LL.1 * n0 LL.2) / (r LL.1 * n1 LL.2 - r LL.2 * n1 LL.1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ L ∈ BF, n0 L + s * n1 L ≠ 0 := by
    intro L hL h0
    by_cases hn1_0 : n1 L = 0
    · rw [hn1_0, mul_zero, add_zero] at h0
      have hpos := hnorm_pos L hL
      rw [h0, hn1_0] at hpos; norm_num at hpos
    · apply hs1
      refine Finset.mem_image.mpr ⟨L, hL, ?_⟩
      field_simp [hn1_0]; linarith
  let dir : ℝ² := EuclideanSpace.single 0 (1 : ℝ) + s • EuclideanSpace.single 1 (1 : ℝ)
  have hdir0 : dir 0 = 1 := by simp [dir]
  have hdir1 : dir 1 = s := by simp [dir]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly, zero_smul, add_zero] at hev
    exact hp0P hev
  let tval : AffineSubspace ℝ ℝ² → ℝ := fun L => r L / (n0 L + s * n1 L)
  have ht_inj : Set.InjOn tval (BF : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 hxy
    have hL1m : L1 ∈ BF := hL1
    have hL2m : L2 ∈ BF := hL2
    have hd1 := hden_nz L1 hL1m
    have hd2 := hden_nz L2 hL2m
    have hcross : r L1 * (n0 L2 + s * n1 L2) = r L2 * (n0 L1 + s * n1 L1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r L1 * n1 L2 - r L2 * n1 L1 = 0
    · have hnum : r L2 * n0 L1 - r L1 * n0 L2 = 0 := by
        linear_combination -hcross + s * hcoef
      have hr1_nz : r L1 ≠ 0 := hr_nz L1 hL1m
      have hL14 := hB L1 (hBF L1 hL1m).1
      have hL24 := hB L2 (hBF L2 hL2m).1
      obtain ⟨hu1, hv1, huv1_ne⟩ := huv_mem L1 hL1m
      obtain ⟨hu2, hv2, huv2_ne⟩ := huv_mem L2 hL2m
      have hon_L2 : ∀ q : ℝ², n0 L1 * q 0 + n1 L1 * q 1 = c0 L1 → q ∈ L2 := by
        intro q hq
        have hid : r L1 * (n0 L2 * (q 0 - (uOf L2) 0) + n1 L2 * (q 1 - (uOf L2) 1)) = 0 := by
          have hq' : n0 L1 * q 0 + n1 L1 * q 1 - c0 L1 = 0 := by linarith
          dsimp only [r, c0] at hcoef hnum hq' ⊢
          linear_combination -(q 0 - p0 0) * hnum + (q 1 - p0 1) * hcoef +
            (n0 L2 * (uOf L2) 0 + n1 L2 * (uOf L2) 1 -
             (n0 L2 * p0 0 + n1 L2 * p0 1)) * hq'
        have hdet := (mul_eq_zero.mp hid).resolve_left hr1_nz
        have hd2_nz := (sq_norm_pos_r2 huv2_ne).ne'
        let tq : ℝ := ((q 0 - (uOf L2) 0) * ((vOf L2) 0 - (uOf L2) 0) +
            (q 1 - (uOf L2) 1) * ((vOf L2) 1 - (uOf L2) 1)) /
            (((vOf L2) 0 - (uOf L2) 0) ^ 2 + ((vOf L2) 1 - (uOf L2) 1) ^ 2)
        have hq_lm : AffineMap.lineMap (uOf L2) (vOf L2) tq = q := by
          apply r2_ext
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination ((vOf L2) 1 - (uOf L2) 1) * hdet
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination -((vOf L2) 0 - (uOf L2) 0) * hdet
        have hmem_span : q ∈ line[ℝ, uOf L2, vOf L2] :=
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tq, hq_lm⟩
        have hLeq2 : line[ℝ, uOf L2, vOf L2] = L2 :=
          line_through hL24 (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 huv2_ne
        exact hLeq2 ▸ hmem_span
      have hu1_L2 : uOf L1 ∈ L2 := hon_L2 (uOf L1) (by dsimp [c0])
      have hv1_L2 : vOf L1 ∈ L2 := hon_L2 (vOf L1) (by dsimp [n0, n1, c0]; ring)
      have e1 := line_through hL14 (Finset.mem_filter.mp hu1).2
        (Finset.mem_filter.mp hv1).2 huv1_ne
      have e2 := line_through hL24 hu1_L2 hv1_L2 huv1_ne
      exact e1.symm.trans e2
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(L1, L2), Finset.mem_product.mpr ⟨hL1m, hL2m⟩, ?_⟩
      dsimp
      field_simp [hcoef]
      linarith
  let rootsF : Finset ℝ := BF.image tval
  have hroots_card : rootsF.card = BF.card := Finset.card_image_of_injOn ht_inj
  have hroots_sub : rootsF.val ⊆ h.roots := by
    intro t ht
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    apply hline_van L hL (p0 + tval L • dir)
    have hd_L := hden_nz L hL
    have ht_mul : tval L * (n0 L + s * n1 L) = r L := div_mul_cancel₀ _ hd_L
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0, hdir1]
    have hexp : n0 L * (p0 0 + tval L * 1) + n1 L * (p0 1 + tval L * s) =
        n0 L * p0 0 + n1 L * p0 1 + tval L * (n0 L + s * n1 L) := by ring
    rw [hexp, ht_mul]
    dsimp [r]
    ring
  have hle : rootsF.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots_sub
  have hdeg : h.natDegree ≤ k := (natDegree_line_poly_le P p0 dir).trans hd
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R22.H2 := by
  intro h1 h2 ε hε_pos hε_lt
  obtain ⟨N₀, hN₀⟩ := h2 ε hε_pos hε_lt
  refine ⟨max 1 N₀, fun S hS hnc hpart hmelch => ?_⟩
  by_contra! hge
  have hS1 : 1 ≤ S.card := (le_max_left 1 N₀).trans hS
  have hSN₀ : N₀ ≤ S.card := (le_max_right 1 N₀).trans hS
  let B₂ : Finset (AffineSubspace ℝ ℝ²) := (k_lines_finite 2 S).toFinset
  let B₃ : Finset (AffineSubspace ℝ ℝ²) := (k_lines_finite 3 S).toFinset
  let B₄ : Finset (AffineSubspace ℝ ℝ²) := (k_lines_finite 4 S).toFinset
  have hB₂_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B₂ ↔ L ∈ linesWithPointsFor 2 (S : Set ℝ²) :=
    fun L => Set.Finite.mem_toFinset _
  have hB₃_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B₃ ↔ L ∈ linesWithPointsFor 3 (S : Set ℝ²) :=
    fun L => Set.Finite.mem_toFinset _
  have hB₄_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B₄ ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L => Set.Finite.mem_toFinset _
  have hB₂_ncard : (linesWithPointsFor 2 (S : Set ℝ²)).ncard = B₂.card := by
    have he : (B₂ : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 2 (S : Set ℝ²) :=
      Set.Finite.coe_toFinset _
    rw [← he, Set.ncard_coe_finset]
  have hB₃_ncard : (linesWithPointsFor 3 (S : Set ℝ²)).ncard = B₃.card := by
    have he : (B₃ : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 3 (S : Set ℝ²) :=
      Set.Finite.coe_toFinset _
    rw [← he, Set.ncard_coe_finset]
  have hB₄_ncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = B₄.card := by
    have he : (B₄ : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (S : Set ℝ²) :=
      Set.Finite.coe_toFinset _
    rw [← he, Set.ncard_coe_finset]
  rw [hB₂_ncard, hB₃_ncard, hB₄_ncard] at hpart
  rw [hB₂_ncard, hB₄_ncard] at hmelch
  rw [hB₄_ncard] at hge
  have h14_slack : 14 * B₄.card + 6 * B₃.card + 6 ≤ S.card * (S.card - 1) := by omega
  have hss1_lt_sq : S.card * (S.card - 1) < S.card ^ 2 := by
    calc
      S.card * (S.card - 1) < S.card * S.card :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hS1 (by decide)) hS1
      _ = S.card ^ 2 := (sq _).symm
  have hss1_lt_r : ((S.card * (S.card - 1) : ℕ) : ℝ) < (S.card : ℝ) ^ 2 := by
    exact_mod_cast hss1_lt_sq
  have hpart_r : 2 * (B₂.card : ℝ) + 6 * (B₃.card : ℝ) + 12 * (B₄.card : ℝ) =
      ((S.card * (S.card - 1) : ℕ) : ℝ) := by exact_mod_cast hpart
  have hmelch_r : 3 + (B₄.card : ℝ) ≤ (B₂.card : ℝ) := by exact_mod_cast hmelch
  have h14_r : 14 * (B₄.card : ℝ) + 6 * (B₃.card : ℝ) + 6 ≤
      ((S.card * (S.card - 1) : ℕ) : ℝ) := by exact_mod_cast h14_slack
  have hB₂_low : 3 + ε * (S.card : ℝ) ^ 2 ≤ (B₂.card : ℝ) := by linarith
  have hB₃_up : 6 * (B₃.card : ℝ) < (1 - 14 * ε) * (S.card : ℝ) ^ 2 := by linarith
  have hB₂_up : 2 * (B₂.card : ℝ) < (1 - 12 * ε) * (S.card : ℝ) ^ 2 := by
    have hB₃_nn : (0 : ℝ) ≤ B₃.card := Nat.cast_nonneg _
    linarith
  have hB₄_mem : ∀ L ∈ B₄, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => (hB₄_iff L).mp hL
  have hB₄_four : ∀ L ∈ B₄, (S.filter (fun p => p ∈ L)).card = 4 :=
    fun L hL => four_points (hB₄_mem L hL)
  have hstar_deg : ∀ p ∈ S, 3 * (B₄.filter (fun L => p ∈ L)).card ≤ S.card - 1 :=
    fun p hp => star_three_packing hp hB₄_mem
  obtain ⟨SL, SR, B', hSLS, hSRS, hLR, hB'B, hB'card, hB'22, hB'deg⟩ :=
    h1 S B₄ ε hε_pos hB₄_four hge
  have hB'_mem : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => hB₄_mem L (hB'B hL)
  have hL_chord : 2 * B'.card ≤ SL.card * (SL.card - 1) :=
    part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).1)
  have hR_chord : 2 * B'.card ≤ SR.card * (SR.card - 1) :=
    part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).2)
  have hcross : 4 * B'.card ≤ SL.card * SR.card :=
    cross_pair_packing hLR hB'_mem hB'22
  have hbezout : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
      (B₄.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
    fun P hP hd => four_lines_le_deg_of_deg_le_three hB₄_mem hP le_rfl hd
  exact hN₀ S SL SR B₂ B₃ B₄ B' hSN₀ hnc hB₂_iff hB₃_iff hB₄_iff hpart hmelch h14_slack
    hge hB₂_low hB₃_up hB₂_up hstar_deg hSLS hSRS hLR hB'B hB'card hL_chord hR_chord hcross
    hB'22 hB'deg hbezout

end OMA.R_Erdos101_erdos_101_R22_H2_R1
