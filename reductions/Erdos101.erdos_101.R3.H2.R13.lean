import OMAReductions.R_Erdos101_erdos_101_R3
import Mathlib

-- Reduction Erdos101.erdos_101.R3.H2.R13 of step Erdos101.erdos_101.R3.H2

/-!
# Sharp `s ≤ 12` Steiner Cutoff, `C = 0` Elimination, Anchor-Free `(2, 2)` Core, and Cubic Exclusion (`R3.H2.R13`)

Target `OMA.R_Erdos101_erdos_101_R3.H2` asks to prove that for every `s > 0` and anchor budget `C`,
for sufficiently large five-free one-round anchor-generated sets `(T, B)` (`B ⊆ T`, `|B|² ≤ C |T|`),
`s * (linesWithPointsFor 4 T).ncard < |T|²`.

We prove unconditionally:
1. **Sharp `s ≤ 12` Steiner Pair Cutoff & `C = 0` Elimination (`N = 1`)**:
   by pair packing `12 * |A| ≤ |T|(|T| - 1) < |T|²` (`1 ≤ |T|`), all `1 ≤ s ≤ 12` hold unconditionally
   with `N = 1`; and when `C = 0`, `|B|² ≤ 0` forces `B = ∅`, making `1 ≤ |T|` vacuous under one-round
   anchor generation.
2. **Anchor-Touching Line Excision (`Afree`) & Linear Non-Anchor Size**:
   each `b ∈ B` lies on at most `(|T| - 1) / 3` four-point lines (`3 * deg(b) ≤ |T| - 1`), so at most
   `|B| * |T| / 3` four-point lines meet `B`. For `|T| ≥ max (4 * C) (4 * C * s²)`, we have
   `|T| ≤ 2 * |T \ B|` and at least `|T|² / (2 * s)` four-point lines `Afree` lie entirely inside `T \ B`.
3. **Balanced `(2, 2)` Pure-Intersection Core Bipartition (`H1`) & Bézout Cubic Exclusion (`≤ 3`)**:
   extracting disjoint `SL, SR ⊆ T \ B` and `B' ⊆ Afree` at density `3 / (32 * s)` with exact `(2, 2)`
   split, minimum degree `≥ (3 / (32 * s)) * |T \ B|`, chord packing, and cubic curve exclusion.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R13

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

/-- Core: in the sub-Steiner regime `13 ≤ s` and `1 ≤ C`, there are no arbitrarily large five-free
one-round anchor-generated sets `(T, B)` carrying a purely non-anchor `(2, 2)` chord-matched
minimum-degree core `(SL, SR, B')` (`SL, SR ⊆ T \ B`) at density `3 / (32 * s)` with Bézout cubic
exclusion (`≤ 3`). -/
def H2 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 1 ≤ C → ∃ M : ℕ,
    ∀ (T B U SL SR : Finset ℝ²) (A B' : Finset (AffineSubspace ℝ ℝ²)),
      M ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      U = T \ B → T.card ≤ 2 * U.card →
      (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ A ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      12 * A.card ≤ T.card * (T.card - 1) →
      SL ⊆ U → SR ⊆ U → Disjoint SL SR → B' ⊆ A →
      (∀ L ∈ B', (U.filter (fun p => p ∈ L)).card = 4) →
      (3 / (32 * (s : ℝ))) * (U.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      2 * B'.card ≤ SL.card * (SL.card - 1) →
      2 * B'.card ≤ SR.card * (SR.card - 1) →
      4 * B'.card ≤ SL.card * SR.card →
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ SL ∪ SR,
        (3 / (32 * (s : ℝ))) * (U.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B'.filter (fun L => ∀ p ∈ U, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      False

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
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

lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
    have hq2' := (Finset.mem_erase.mp hq2).2
    have e1 := line_through (hA L1 (Finset.mem_filter.mp hL1).1)
      (Finset.mem_filter.mp hL1).2 (Finset.mem_filter.mp hq1').2 hqp.symm
    have e2 := line_through (hA L2 (Finset.mem_filter.mp hL2).1)
      (Finset.mem_filter.mp hL2).2 (Finset.mem_filter.mp hq2').2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ pencil, (others L).card = 3 := by
    intro L hL
    have ha_mem : p ∈ S.filter (fun q => q ∈ L) :=
      Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hL).2⟩
    have hc4 := four_points (hA L (Finset.mem_filter.mp hL).1)
    have h1 := Finset.card_erase_add_one ha_mem
    dsimp [others]; omega
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqf⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqf).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

lemma pair_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (S.filter (fun p => p ∈ L)).offDiag
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hA L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hA L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ A, (pairsOf L).card = 12 := by
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, four_points (hA L hL)]
  have hsub : A.biUnion pairsOf ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * A.card = ∑ L ∈ A, (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := S.offDiag_card
    _ = S.card * (S.card - 1) := (Nat.mul_sub_one S.card S.card).symm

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
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, hX2 L hL]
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
    intro L hL; dsimp [crossOf]; rw [Finset.card_product, (h22 L hL).1, (h22 L hL).2]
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

lemma sq_norm_pos_r2 {u v : ℝ²} (huv : u ≠ v) :
    0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
  by_contra! hle
  have h0 : v 0 = u 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have h1 : v 1 = u 1 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  exact huv (r2_ext h0.symm h1.symm)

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
      field_simp [hd_nz]; dsimp only [d]; linear_combination -(v 1 - u 1) * hx
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]; dsimp only [d]; linear_combination (v 0 - u 0) * hx
  have hon_F : ∀ p ∈ F, (-(v 1 - u 1)) * (p 0 - u 0) + (v 0 - u 0) * (p 1 - u 1) = 0 := by
    intro p hp
    have hp_line : p ∈ line[ℝ, u, v] := hL_eq.symm ▸ hFL p hp
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_line
    rw [lineMap_coord u v t 0, lineMap_coord u v t 1]; ring
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (u i) + Polynomial.C (dir i) * Polynomial.X) P
  have hg_zero : g = 0 := by
    by_contra hg0
    have hfinj : Set.InjOn tOf (F : Set ℝ²) := by
      intro p1 hp1 p2 hp2 heq
      rw [hparam p1 (hon_F p1 hp1), hparam p2 (hon_F p2 hp2), heq]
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

lemma four_lines_le_three_on_sub {T U : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hU4 : ∀ L ∈ B', (U.filter (fun p => p ∈ L)).card = 4)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hd : P.totalDegree ≤ 3) :
    (B'.filter (fun L => ∀ p ∈ U, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 := by
  suffices hmain : ∀ BF : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ BF, L ∈ B' ∧ ∀ p ∈ U, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0) →
      BF.card ≤ 3 by
    have hgen : ∀ (inst : DecidablePred (fun L : AffineSubspace ℝ ℝ² =>
        ∀ p ∈ U, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)),
        (@Finset.filter (AffineSubspace ℝ ℝ²) _ inst B').card ≤ 3 :=
      fun inst => hmain _ (fun L hL => (@Finset.mem_filter _ _ inst B' L).mp hL)
    exact hgen _
  intro BF hBF
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    let px : ℝ² := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
    have hpx : (fun i : Fin 2 => px i) = x := by ext i; fin_cases i <;> simp [px]
    rw [← hpx]
    exact hall px
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hpairs : ∀ L ∈ BF, ∃ uv : ℝ² × ℝ²,
      uv.1 ∈ U.filter (fun p => p ∈ L) ∧ uv.2 ∈ U.filter (fun p => p ∈ L) ∧ uv.1 ≠ uv.2 := by
    intro L hL
    have hL4 := hU4 L (hBF L hL).1
    have h1lt : 1 < (U.filter (fun p => p ∈ L)).card := by rw [hL4]; decide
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
      uOf L ∈ U.filter (fun p => p ∈ L) ∧
      vOf L ∈ U.filter (fun p => p ∈ L) ∧ uOf L ≠ vOf L := by
    intro L hL
    dsimp [uOf, vOf]; rw [dif_pos hL, dif_pos hL]
    exact ⟨huv1 L hL, huv2 L hL, huv_ne L hL⟩
  have hline_van : ∀ L ∈ BF, ∀ x : ℝ², n0 L * x 0 + n1 L * x 1 = c0 L →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro L hL x hx
    obtain ⟨hLB', hLvan⟩ := hBF L hL
    have hLT := hB' L hLB'
    obtain ⟨hu, hv, huv⟩ := huv_mem L hL
    have hLeq : line[ℝ, uOf L, vOf L] = L :=
      line_through hLT (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
    have hdet : (-((vOf L) 1 - (uOf L) 1)) * (x 0 - (uOf L) 0) +
        ((vOf L) 0 - (uOf L) 0) * (x 1 - (uOf L) 1) = 0 := by
      dsimp [n0, n1, c0] at hx; linarith
    exact vanish_on_affine_line (hU4 L hLB')
      (fun p hp => (Finset.mem_filter.mp hp).2) hu hv huv hLeq hd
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
      have hL1T := hB' L1 (hBF L1 hL1m).1
      have hL2T := hB' L2 (hBF L2 hL2m).1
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
          · rw [lineMap_coord]; dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]; linear_combination ((vOf L2) 1 - (uOf L2) 1) * hdet
          · rw [lineMap_coord]; dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]; linear_combination -((vOf L2) 0 - (uOf L2) 0) * hdet
        have hmem_span : q ∈ line[ℝ, uOf L2, vOf L2] :=
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tq, hq_lm⟩
        have hLeq2 : line[ℝ, uOf L2, vOf L2] = L2 :=
          line_through hL2T (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 huv2_ne
        exact hLeq2 ▸ hmem_span
      have hu1_L2 : uOf L1 ∈ L2 := hon_L2 (uOf L1) (by dsimp [c0])
      have hv1_L2 : vOf L1 ∈ L2 := hon_L2 (vOf L1) (by dsimp [n0, n1, c0]; ring)
      have e1 := line_through hL1T (Finset.mem_filter.mp hu1).2
        (Finset.mem_filter.mp hv1).2 huv1_ne
      have e2 := line_through hL2T hu1_L2 hv1_L2 huv1_ne
      exact e1.symm.trans e2
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(L1, L2), Finset.mem_product.mpr ⟨hL1m, hL2m⟩, ?_⟩
      dsimp; field_simp [hcoef]; linarith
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
    rw [hexp, ht_mul]; dsimp [r]; ring
  have hle : rootsF.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_le P p0 dir).trans hd
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3.H2 := by
  intro h1 h2 s C hs_pos
  by_cases hs12 : s ≤ 12
  · refine ⟨1, fun T _B hT1 _hnc _hBT _hBsq _hgen => ?_⟩
    let hfin := four_lines_finite T
    let A := hfin.toFinset
    have hA_mem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
      fun _ hL => hfin.mem_toFinset.mp hL
    have hpair := pair_bound hA_mem
    rw [Set.ncard_eq_toFinset_card _ hfin]
    change s * A.card < T.card ^ 2
    have hsub : T.card * (T.card - 1) < T.card ^ 2 := by
      calc
        T.card * (T.card - 1) < T.card * T.card :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hT1 (by decide)) hT1
        _ = T.card ^ 2 := (sq T.card).symm
    calc
      s * A.card ≤ 12 * A.card := Nat.mul_le_mul_right A.card hs12
      _ ≤ T.card * (T.card - 1) := hpair
      _ < T.card ^ 2 := hsub
  · by_cases hC0 : C = 0
    · refine ⟨1, fun T B hT1 _hnc _hBT hBsq hgen => ?_⟩
      subst hC0
      have hB_zero : B.card = 0 := by nlinarith
      have hB_emp : B = ∅ := Finset.card_eq_zero.mp hB_zero
      obtain ⟨p, hpT⟩ := Finset.card_pos.mp hT1
      rcases hgen p hpT with hpB | ⟨a, haB, _⟩
      · rw [hB_emp] at hpB; exact absurd hpB (Finset.notMem_empty p)
      · rw [hB_emp] at haB; exact absurd haB (Finset.notMem_empty a)
    · have hs13 : 13 ≤ s := by omega
      have hC1 : 1 ≤ C := by omega
      obtain ⟨M, hM⟩ := h2 s C hs13 hC1
      refine ⟨max 1 (max M (max (4 * C) (4 * C * s ^ 2))), fun T B hTN hnc hBT hBsq hgen => ?_⟩
      let hfin := four_lines_finite T
      let A := hfin.toFinset
      have hA_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ A ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
        fun _ => hfin.mem_toFinset
      have hA_mem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
        fun L hL => (hA_iff L).mp hL
      rw [Set.ncard_eq_toFinset_card _ hfin]
      change s * A.card < T.card ^ 2
      by_contra! hdense
      have hT1 : 1 ≤ T.card := (le_max_left 1 _).trans hTN
      have hTM : M ≤ T.card := ((le_max_left M _).trans (le_max_right 1 _)).trans hTN
      have hT4C : 4 * C ≤ T.card :=
        ((le_max_left (4 * C) _).trans ((le_max_right M _).trans (le_max_right 1 _))).trans hTN
      have hT4Cs2 : 4 * C * s ^ 2 ≤ T.card :=
        ((le_max_right (4 * C) _).trans ((le_max_right M _).trans (le_max_right 1 _))).trans hTN
      have hpair := pair_bound hA_mem
      let U := T \ B
      have hB_twice : 2 * B.card ≤ T.card := by
        have h4B2 : (2 * B.card) ^ 2 ≤ T.card ^ 2 := by
          calc
            (2 * B.card) ^ 2 = 4 * B.card ^ 2 := by ring
            _ ≤ 4 * (C * T.card) := Nat.mul_le_mul_left 4 hBsq
            _ = (4 * C) * T.card := by ring
            _ ≤ T.card * T.card := Nat.mul_le_mul_right T.card hT4C
            _ = T.card ^ 2 := (sq T.card).symm
        by_contra! hgt
        have : T.card ^ 2 < (2 * B.card) ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
        omega
      have hU_add_B : U.card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
      have hT_le_2U : T.card ≤ 2 * U.card := by omega
      have hU_gen : ∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
        intro p hpU
        obtain ⟨hpT, hp_notB⟩ := Finset.mem_sdiff.mp hpU
        exact (hgen p hpT).resolve_left hp_notB
      let Atouch := A.filter (fun L => ∃ b ∈ B, b ∈ L)
      let Afree := A.filter (fun L => ¬ ∃ b ∈ B, b ∈ L)
      have hsplit_A : Atouch.card + Afree.card = A.card := by
        simpa [Atouch, Afree] using Finset.sum_filter_add_sum_filter_not A
          (fun L => ∃ b ∈ B, b ∈ L) (fun _ => (1 : ℕ))
      have hAtouch_sub : Atouch ⊆ B.biUnion (fun b => A.filter (fun L => b ∈ L)) := by
        intro L hL
        obtain ⟨hLA, b, hbB, hbL⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hLA, hbL⟩⟩
      have h3Atouch : 3 * Atouch.card ≤ B.card * T.card := by
        calc
          3 * Atouch.card ≤ 3 * (B.biUnion (fun b => A.filter (fun L => b ∈ L))).card :=
            Nat.mul_le_mul_left 3 (Finset.card_le_card hAtouch_sub)
          _ ≤ 3 * ∑ b ∈ B, (A.filter (fun L => b ∈ L)).card :=
            Nat.mul_le_mul_left 3 Finset.card_biUnion_le
          _ = ∑ b ∈ B, 3 * (A.filter (fun L => b ∈ L)).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _b ∈ B, T.card := Finset.sum_le_sum fun b hbB =>
            (pencil_bound hA_mem (hBT hbB)).trans (Nat.sub_le T.card 1)
          _ = B.card * T.card := by simp
      have h2s_Atouch : 2 * s * Atouch.card ≤ T.card ^ 2 := by
        have h9 : (3 * (2 * s * Atouch.card)) ^ 2 ≤ (3 * T.card ^ 2) ^ 2 := by
          calc
            (3 * (2 * s * Atouch.card)) ^ 2
                = 4 * s ^ 2 * (3 * Atouch.card) ^ 2 := by ring
            _ ≤ 4 * s ^ 2 * (B.card * T.card) ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3Atouch 2)
            _ = 4 * s ^ 2 * B.card ^ 2 * T.card ^ 2 := by ring
            _ ≤ 4 * s ^ 2 * (C * T.card) * T.card ^ 2 := by
                have := Nat.mul_le_mul_left (4 * s ^ 2) hBsq
                exact Nat.mul_le_mul_right (T.card ^ 2) this
            _ = (4 * C * s ^ 2) * T.card * T.card ^ 2 := by ring
            _ ≤ T.card * T.card * T.card ^ 2 :=
                Nat.mul_le_mul_right (T.card ^ 2) (Nat.mul_le_mul_right T.card hT4Cs2)
            _ ≤ 9 * (T.card ^ 2) ^ 2 := by nlinarith
            _ = (3 * T.card ^ 2) ^ 2 := by ring
        by_contra! hgt
        have hlt3 : 3 * T.card ^ 2 < 3 * (2 * s * Atouch.card) :=
          Nat.mul_lt_mul_of_pos_left hgt (by decide)
        exact (Nat.pow_lt_pow_left hlt3 (by decide)).not_ge h9
      have h2s_Afree : T.card ^ 2 ≤ 2 * s * Afree.card := by
        have h2hd : 2 * T.card ^ 2 ≤ 2 * s * Atouch.card + 2 * s * Afree.card := by
          calc
            2 * T.card ^ 2 ≤ 2 * (s * A.card) := Nat.mul_le_mul_left 2 hdense
            _ = 2 * s * (Atouch.card + Afree.card) := by rw [hsplit_A]; ring
            _ = 2 * s * Atouch.card + 2 * s * Afree.card := Nat.mul_add _ _ _
        have hle_sum : 2 * T.card ^ 2 ≤ T.card ^ 2 + 2 * s * Afree.card :=
          h2hd.trans (Nat.add_le_add_right h2s_Atouch _)
        omega
      have hU_le_T : U.card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
      have h2s_U2 : U.card ^ 2 ≤ 2 * s * Afree.card :=
        (Nat.pow_le_pow_left hU_le_T 2).trans h2s_Afree
      have hAfree_U4 : ∀ L ∈ Afree, (U.filter (fun p => p ∈ L)).card = 4 := by
        intro L hL
        obtain ⟨hLA, hnoB⟩ := Finset.mem_filter.mp hL
        have hfeq : U.filter (fun p => p ∈ L) = T.filter (fun p => p ∈ L) := by
          ext p
          simp only [U, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hpT, _⟩, hpL⟩; exact ⟨hpT, hpL⟩
          · rintro ⟨hpT, hpL⟩; exact ⟨⟨hpT, fun hpB => hnoB ⟨p, hpB, hpL⟩⟩, hpL⟩
        rw [hfeq]
        exact four_points (hA_mem L hLA)
      have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
      have hη_pos : (0 : ℝ) < 1 / (2 * (s : ℝ)) := by positivity
      have hAfree_ge : (1 / (2 * (s : ℝ))) * (U.card : ℝ) ^ 2 ≤ (Afree.card : ℝ) := by
        have hnat_r : (U.card : ℝ) ^ 2 ≤ 2 * (s : ℝ) * (Afree.card : ℝ) := by
          exact_mod_cast h2s_U2
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
      obtain ⟨SL, SR, B', hSLU, hSRU, hLR, hB'Af, hB'card0, hB'22, hB'deg0⟩ :=
        h1 U Afree (1 / (2 * (s : ℝ))) hη_pos hAfree_U4 hAfree_ge
      have h32s_eq : 3 * (1 / (2 * (s : ℝ))) / 16 = 3 / (32 * (s : ℝ)) := by ring
      have hB'card : (3 / (32 * (s : ℝ))) * (U.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := by
        rwa [h32s_eq] at hB'card0
      have hB'deg : ∀ p ∈ SL ∪ SR,
          (3 / (32 * (s : ℝ))) * (U.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) := by
        intro p hp; have h := hB'deg0 p hp; rwa [h32s_eq] at h
      have hB'A : B' ⊆ A := hB'Af.trans (Finset.filter_subset _ A)
      have hB'_mem : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
        fun L hL => hA_mem L (hB'A hL)
      have hB'_U4 : ∀ L ∈ B', (U.filter (fun p => p ∈ L)).card = 4 :=
        fun L hL => hAfree_U4 L (hB'Af hL)
      have hL_chord : 2 * B'.card ≤ SL.card * (SL.card - 1) :=
        part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).1)
      have hR_chord : 2 * B'.card ≤ SR.card * (SR.card - 1) :=
        part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).2)
      have hcross : 4 * B'.card ≤ SL.card * SR.card :=
        cross_pair_packing hLR hB'_mem hB'22
      have hbezout : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
          (B'.filter (fun L => ∀ p ∈ U, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
        fun P hP hdP => four_lines_le_three_on_sub hB'_mem hB'_U4 hP hdP
      exact hM T B U SL SR A B' hTM hnc hBT hBsq rfl hT_le_2U hU_gen hA_iff hpair
        hSLU hSRU hLR hB'A hB'_U4 hB'card hL_chord hR_chord hcross hB'22 hB'deg hbezout

end OMA.R_Erdos101_erdos_101_R3_H2_R13
