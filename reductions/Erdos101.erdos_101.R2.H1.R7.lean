import OMAReductions.R_Erdos101_erdos_101_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R2.H1.R7 of step Erdos101.erdos_101.R2.H1

/-!
# Sharp `1/12 ≤ δ` Steiner Cutoff, `(2, 2)` Core Bipartition, and `(SL, SL, SR)` Menelaus System (`R2.H1.R7`)

Target `OMA.R_Erdos101_erdos_101_R2.H1` asks, for every `δ > 0`, for `k, η > 0, N` such that every
five-free `S ⊆ ℝ²` (`N ≤ |S|`) with `δ |S|² ≤ (linesWithPointsFor 4 S).ncard` carries an
`ExplicitDisjoint`, line-injective collinear triple system `T ⊆ S × S × S` (`η |S|² ≤ |T|`) and
unit weights `a, b, d : S → S → ℝˣ` whose triangle ratios `a x z * d x y / b y z` take `≤ k` values.

We prove unconditionally:
1. **Sharp `1 / 12 ≤ δ` Steiner Pair Cutoff (`k = 0, η = 1, N = 1`)**:
   since `12 * |B| ≤ |S|(|S| - 1) < |S|²` (`1 ≤ |S|`), all `1 / 12 ≤ δ` hold vacuously with `N = 1`.
2. **Balanced `(2, 2)` Core Bipartition (`H1`) at Density `3 * δ / 16` + Explicit `(SL, SL, SR)`
   Barycentric Triple System Construction (`main`)**:
   on the `(2, 2)` chord-matched minimum-degree core `(SL, SR, B')`, choosing the two points of
   `SL ∩ L` and one point of `SR ∩ L` on each `L ∈ B'` canonically builds `T₀ ⊆ S × S × S` of size
   `|B'| ≥ (3 * δ / 16) |S|²` with `(e.1 ∈ SL, e.2.1 ∈ SL, e.2.2 ∈ SR)`, `ExplicitDisjoint T₀`,
   line injectivity, and explicit Gram-projection unit weights `a, b, d : S → S → ℝˣ`, plus Bézout
   cubic line exclusion (`≤ 3`).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R7

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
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

/-- Core: in the sub-Steiner regime `0 < δ < 1 / 12`, any `(SL, SL, SR)`-typed `ExplicitDisjoint`
barycentric triple system `T₀` over a minimum-degree `(2, 2)` chord-matched core `(SL, SR, B')` at
density `3 * δ / 16` (with Bézout cubic bound `≤ 3`) contains a dense subfamily `T ⊆ T₀` whose
triangle ratios take at most `k` values. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 12 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (S SL SR : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²))
      (T₀ : Finset (S × S × S)) (a b d : S → S → ℝˣ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      SL ⊆ S → SR ⊆ S → Disjoint SL SR → B' ⊆ B →
      (3 * δ / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      2 * B'.card ≤ SL.card * (SL.card - 1) →
      2 * B'.card ≤ SR.card * (SR.card - 1) →
      4 * B'.card ≤ SL.card * SR.card →
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ SL ∪ SR,
        (3 * δ / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B'.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      T₀.card = B'.card →
      ExplicitDisjoint T₀ →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀,
        (e.1 : ℝ²) ∈ SL ∧ (e.2.1 : ℝ²) ∈ SL ∧ (e.2.2 : ℝ²) ∈ SR ∧
        e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ B') →
      (∀ e ∈ T₀,
        (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z : S, (∃ w, (x, y, w) ∈ T) →
          (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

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
    intro i; dsimp [u]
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
  have hd_nz : d ≠ 0 := (sq_norm_pos_r2 huv).ne'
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

lemma four_lines_le_three {T : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hd : P.totalDegree ≤ 3) :
    (B'.filter (fun L => ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 := by
  suffices hmain : ∀ BF : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ BF, L ∈ B' ∧ ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0) →
      BF.card ≤ 3 by
    have hgen : ∀ (inst : DecidablePred (fun L : AffineSubspace ℝ ℝ² =>
        ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)),
        (@Finset.filter (AffineSubspace ℝ ℝ²) _ inst B').card ≤ 3 :=
      fun inst => hmain _ (fun L hL => (@Finset.mem_filter _ _ inst B' L).mp hL)
    exact hgen _
  intro BF hBF
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) P ≠ 0 := by
    by_contra! hall
    apply hP; apply MvPolynomial.funext; intro x; rw [map_zero]
    let px : ℝ² := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
    have hpx : (fun i : Fin 2 => px i) = x := by ext i; fin_cases i <;> simp [px]
    rw [← hpx]; exact hall px
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hpairs : ∀ L ∈ BF, ∃ uv : ℝ² × ℝ²,
      uv.1 ∈ T.filter (fun p => p ∈ L) ∧ uv.2 ∈ T.filter (fun p => p ∈ L) ∧ uv.1 ≠ uv.2 := by
    intro L hL
    have hL4 := four_points (hB' L (hBF L hL).1)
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
    intro L hL; dsimp [uOf, vOf]; rw [dif_pos hL, dif_pos hL]
    exact ⟨huv1 L hL, huv2 L hL, huv_ne L hL⟩
  have hline_van : ∀ L ∈ BF, ∀ x : ℝ², n0 L * x 0 + n1 L * x 1 = c0 L →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro L hL x hx
    obtain ⟨hLB', hLvan⟩ := hBF L hL
    have hL4 := hB' L hLB'
    obtain ⟨hu, hv, huv⟩ := huv_mem L hL
    have hLeq : line[ℝ, uOf L, vOf L] = L :=
      line_through hL4 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
    have hdet : (-((vOf L) 1 - (uOf L) 1)) * (x 0 - (uOf L) 0) +
        ((vOf L) 0 - (uOf L) 0) * (x 1 - (uOf L) 1) = 0 := by
      dsimp [n0, n1, c0] at hx; linarith
    exact vanish_on_affine_line (four_points hL4)
      (fun p hp => (Finset.mem_filter.mp hp).2) hu hv huv hLeq hd
      (fun p hp => hLvan p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) x hdet
  have hr_nz : ∀ L ∈ BF, r L ≠ 0 := by
    intro L hL hr0
    exact hp0P (hline_van L hL p0 (by dsimp [r] at hr0; linarith))
  have hnorm_pos : ∀ L ∈ BF, 0 < (n0 L) ^ 2 + (n1 L) ^ 2 := by
    intro L hL; obtain ⟨_, _, huv⟩ := huv_mem L hL
    have hd_pos := sq_norm_pos_r2 huv; dsimp [n0, n1]; linarith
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
      have hpos := hnorm_pos L hL; rw [h0, hn1_0] at hpos; norm_num at hpos
    · apply hs1; refine Finset.mem_image.mpr ⟨L, hL, ?_⟩; field_simp [hn1_0]; linarith
  let dir : ℝ² := EuclideanSpace.single 0 (1 : ℝ) + s • EuclideanSpace.single 1 (1 : ℝ)
  have hdir0 : dir 0 = 1 := by simp [dir]
  have hdir1 : dir 1 = s := by simp [dir]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly, zero_smul, add_zero] at hev; exact hp0P hev
  let tval : AffineSubspace ℝ ℝ² → ℝ := fun L => r L / (n0 L + s * n1 L)
  have ht_inj : Set.InjOn tval (BF : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 hxy
    have hL1m : L1 ∈ BF := hL1; have hL2m : L2 ∈ BF := hL2
    have hcross : r L1 * (n0 L2 + s * n1 L2) = r L2 * (n0 L1 + s * n1 L1) :=
      (div_eq_div_iff (hden_nz L1 hL1m) (hden_nz L2 hL2m)).mp hxy
    by_cases hcoef : r L1 * n1 L2 - r L2 * n1 L1 = 0
    · have hnum : r L2 * n0 L1 - r L1 * n0 L2 = 0 := by linear_combination -hcross + s * hcoef
      have hr1_nz : r L1 ≠ 0 := hr_nz L1 hL1m
      have hL14 := hB' L1 (hBF L1 hL1m).1; have hL24 := hB' L2 (hBF L2 hL2m).1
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
          line_through hL24 (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 huv2_ne
        exact hLeq2 ▸ hmem_span
      have hu1_L2 : uOf L1 ∈ L2 := hon_L2 (uOf L1) (by dsimp [c0])
      have hv1_L2 : vOf L1 ∈ L2 := hon_L2 (vOf L1) (by dsimp [n0, n1, c0]; ring)
      exact (line_through hL14 (Finset.mem_filter.mp hu1).2
        (Finset.mem_filter.mp hv1).2 huv1_ne).symm.trans (line_through hL24 hu1_L2 hv1_L2 huv1_ne)
    · exfalso; apply hs2
      refine Finset.mem_image.mpr ⟨(L1, L2), Finset.mem_product.mpr ⟨hL1m, hL2m⟩, ?_⟩
      dsimp; field_simp [hcoef]; linarith
  let rootsF : Finset ℝ := BF.image tval
  have hroots_card : rootsF.card = BF.card := Finset.card_image_of_injOn ht_inj
  have hroots_sub : rootsF.val ⊆ h.roots := by
    intro t ht; obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    apply hline_van L hL (p0 + tval L • dir)
    have ht_mul : tval L * (n0 L + s * n1 L) = r L := div_mul_cancel₀ _ (hden_nz L hL)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0, hdir1]
    have hexp : n0 L * (p0 0 + tval L * 1) + n1 L * (p0 1 + tval L * s) =
        n0 L * p0 0 + n1 L * p0 1 + tval L * (n0 L + s * n1 L) := by ring
    rw [hexp, ht_mul]; dsimp [r]; ring
  have hle : rootsF.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_le P p0 dir).trans hd
  omega

lemma collinear_gram_weights {x y z : ℝ²}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hzL : z ∈ line[ℝ, x, y]) :
    let b0 : ℝ := ((z 0 - x 0) * (y 0 - x 0) + (z 1 - x 1) * (y 1 - x 1)) /
        ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)
    let a0 : ℝ := 1 - b0
    a0 ≠ 0 ∧ b0 ≠ 0 ∧ a0 + b0 = 1 ∧ a0 • x + b0 • y = z := by
  intro b0 a0
  have hd_nz : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 ≠ 0 := (sq_norm_pos_r2 hxy).ne'
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hzL
  have hb0_eq : b0 = t := by
    dsimp [b0]
    rw [← ht, lineMap_coord x y t 0, lineMap_coord x y t 1]
    field_simp [hd_nz]
    ring
  have hcomb : a0 • x + b0 • y = z := by
    apply r2_ext <;>
    · simp only [a0, hb0_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← ht, lineMap_coord]
      ring
  have hsum : a0 + b0 = 1 := by dsimp [a0]; ring
  have ha0 : a0 ≠ 0 := by
    intro h0
    have hb1 : b0 = 1 := by linarith
    rw [h0, hb1, zero_smul, one_smul, zero_add] at hcomb
    exact hyz hcomb
  have hb0 : b0 ≠ 0 := by
    intro h0
    have ha1 : a0 = 1 := by linarith
    rw [ha1, h0, one_smul, zero_smul, add_zero] at hcomb
    exact hxz hcomb
  exact ⟨ha0, hb0, hsum, hcomb⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2.H1 := by
  intro h1 h2 δ hδ_pos
  by_cases hδ_ge : (1 / 12 : ℝ) ≤ δ
  · refine ⟨0, 1, zero_lt_one, 1, fun S hS1 _hnc hdense => ?_⟩
    exfalso
    let hfin := four_lines_finite S
    let B := hfin.toFinset
    have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun _ hL => hfin.mem_toFinset.mp hL
    have hpair := pair_bound hB_mem
    rw [Set.ncard_eq_toFinset_card _ hfin] at hdense
    change δ * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) at hdense
    have h12lt : 12 * B.card < S.card ^ 2 := by
      calc
        12 * B.card ≤ S.card * (S.card - 1) := hpair
        _ < S.card * S.card := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hS1 (by decide)) hS1
        _ = S.card ^ 2 := (sq S.card).symm
    have h12lt_r : 12 * (B.card : ℝ) < (S.card : ℝ) ^ 2 := by exact_mod_cast h12lt
    have hS2_nn : 0 ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · push Not at hδ_ge
    obtain ⟨k, η, hη_pos, N₀, hN₀⟩ := h2 δ hδ_pos hδ_ge
    refine ⟨k, η, hη_pos, max 1 N₀, fun S hSN hnc hdense => ?_⟩
    have hSN₀ : N₀ ≤ S.card := (le_max_right 1 N₀).trans hSN
    let hfin := four_lines_finite S
    let B := hfin.toFinset
    have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun _ => hfin.mem_toFinset
    have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => (hB_iff L).mp hL
    have hB_4 : ∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4 :=
      fun L hL => four_points (hB_mem L hL)
    have hpair := pair_bound hB_mem
    rw [Set.ncard_eq_toFinset_card _ hfin] at hdense
    change δ * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) at hdense
    obtain ⟨SL, SR, B', hSLS, hSRS, hLR, hB'B, hB'card, hB'22, hB'deg⟩ :=
      h1 S B δ hδ_pos hB_4 hdense
    have hB'_mem : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => hB_mem L (hB'B hL)
    have hL_chord : 2 * B'.card ≤ SL.card * (SL.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).1)
    have hR_chord : 2 * B'.card ≤ SR.card * (SR.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).2)
    have hcross : 4 * B'.card ≤ SL.card * SR.card :=
      cross_pair_packing hLR hB'_mem hB'22
    have hbezout : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B'.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
      fun P hP hdP => four_lines_le_three hB'_mem hP hdP
    have hex_triple : ∀ L ∈ B', ∃ e : S × S × S,
        (e.1 : ℝ²) ∈ SL ∧ (e.2.1 : ℝ²) ∈ SL ∧ (e.2.2 : ℝ²) ∈ SR ∧
        e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.1 : ℝ²) ∈ L ∧ (e.2.1 : ℝ²) ∈ L ∧ (e.2.2 : ℝ²) ∈ L := by
      intro L hL
      have h1ltL : 1 < (SL.filter (fun p => p ∈ L)).card := by rw [(hB'22 L hL).1]; decide
      have h0ltR : 0 < (SR.filter (fun p => p ∈ L)).card := by rw [(hB'22 L hL).2]; decide
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1ltL
      obtain ⟨z, hz⟩ := Finset.card_pos.mp h0ltR
      obtain ⟨hxSL, hxL⟩ := Finset.mem_filter.mp hx
      obtain ⟨hySL, hyL⟩ := Finset.mem_filter.mp hy
      obtain ⟨hzSR, hzL⟩ := Finset.mem_filter.mp hz
      have hxz_val : x ≠ z := fun heq => Finset.disjoint_left.mp hLR hxSL (heq ▸ hzSR)
      have hyz_val : y ≠ z := fun heq => Finset.disjoint_left.mp hLR hySL (heq ▸ hzSR)
      refine ⟨(⟨x, hSLS hxSL⟩, ⟨y, hSLS hySL⟩, ⟨z, hSRS hzSR⟩),
        hxSL, hySL, hzSR, ?_, ?_, ?_, hxL, hyL, hzL⟩
      · intro h; exact hxy (congrArg Subtype.val h)
      · intro h; exact hxz_val (congrArg Subtype.val h)
      · intro h; exact hyz_val (congrArg Subtype.val h)
    let T₀ : Finset (S × S × S) :=
      B'.attach.image (fun Lh => (hex_triple Lh.1 Lh.2).choose)
    have hT₀_iff : ∀ e : S × S × S, e ∈ T₀ ↔ ∃ L, ∃ hL : L ∈ B', (hex_triple L hL).choose = e := by
      intro e
      simp only [T₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    have hT₀_card : T₀.card = B'.card := by
      have hinj_att : Function.Injective (fun Lh : {L // L ∈ B'} => (hex_triple Lh.1 Lh.2).choose) := by
        rintro ⟨L1, hL1⟩ ⟨L2, hL2⟩ heq
        dsimp at heq
        have sp1 := (hex_triple L1 hL1).choose_spec
        have sp2 := (hex_triple L2 hL2).choose_spec
        rw [heq] at sp1
        have hne_val : ((hex_triple L2 hL2).choose.1 : ℝ²) ≠
            ((hex_triple L2 hL2).choose.2.1 : ℝ²) :=
          fun hv => sp2.2.2.2.1 (Subtype.ext hv)
        exact Subtype.ext ((line_through (hB'_mem L1 hL1)
          sp1.2.2.2.2.2.2.1 sp1.2.2.2.2.2.2.2.1 hne_val).symm.trans
          (line_through (hB'_mem L2 hL2)
            sp2.2.2.2.2.2.2.1 sp2.2.2.2.2.2.2.2.1 hne_val))
      rw [Finset.card_image_of_injective _ hinj_att, Finset.card_attach]
    have hT₀_props : ∀ e ∈ T₀,
        (e.1 : ℝ²) ∈ SL ∧ (e.2.1 : ℝ²) ∈ SL ∧ (e.2.2 : ℝ²) ∈ SR ∧
        e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ B' := by
      intro e he
      obtain ⟨L, hL, rfl⟩ := (hT₀_iff e).mp he
      have sp := (hex_triple L hL).choose_spec
      have hne_val : ((hex_triple L hL).choose.1 : ℝ²) ≠ ((hex_triple L hL).choose.2.1 : ℝ²) :=
        fun hv => sp.2.2.2.1 (Subtype.ext hv)
      have hLeq : line[ℝ, ((hex_triple L hL).choose.1 : ℝ²),
          ((hex_triple L hL).choose.2.1 : ℝ²)] = L :=
        line_through (hB'_mem L hL) sp.2.2.2.2.2.2.1 sp.2.2.2.2.2.2.2.1 hne_val
      refine ⟨sp.1, sp.2.1, sp.2.2.1, sp.2.2.2.1, sp.2.2.2.2.1, sp.2.2.2.2.2.1, ?_, ?_⟩
      · rw [hLeq]; exact sp.2.2.2.2.2.2.2.2
      · rw [hLeq]; exact hL
    have hT₀_inj : (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
      intro e1 he1 e2 he2 hLeq
      obtain ⟨L1, hL1, rfl⟩ := (hT₀_iff e1).mp he1
      obtain ⟨L2, hL2, rfl⟩ := (hT₀_iff e2).mp he2
      have sp1 := (hex_triple L1 hL1).choose_spec
      have sp2 := (hex_triple L2 hL2).choose_spec
      have hne1 : ((hex_triple L1 hL1).choose.1 : ℝ²) ≠ ((hex_triple L1 hL1).choose.2.1 : ℝ²) :=
        fun hv => sp1.2.2.2.1 (Subtype.ext hv)
      have hne2 : ((hex_triple L2 hL2).choose.1 : ℝ²) ≠ ((hex_triple L2 hL2).choose.2.1 : ℝ²) :=
        fun hv => sp2.2.2.2.1 (Subtype.ext hv)
      have eL1 := line_through (hB'_mem L1 hL1) sp1.2.2.2.2.2.2.1 sp1.2.2.2.2.2.2.2.1 hne1
      have eL2 := line_through (hB'_mem L2 hL2) sp2.2.2.2.2.2.2.1 sp2.2.2.2.2.2.2.2.1 hne2
      have hL12 : L1 = L2 := eL1.symm.trans (hLeq.trans eL2)
      subst hL12; rfl
    have hED : ExplicitDisjoint T₀ := by
      refine ⟨?_, ?_, ?_⟩
      · intro x1 y z x2 h1 h2
        have p1 := hT₀_props (x1, y, z) h1
        have p2 := hT₀_props (x2, y, z) h2
        have hyz_v : (y : ℝ²) ≠ (z : ℝ²) := fun hv => p1.2.2.2.2.2.1 (Subtype.ext hv)
        have e1 : line[ℝ, (y : ℝ²), (z : ℝ²)] = line[ℝ, (x1 : ℝ²), (y : ℝ²)] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) p1.2.2.2.2.2.2.1 hyz_v
        have e2 : line[ℝ, (y : ℝ²), (z : ℝ²)] = line[ℝ, (x2 : ℝ²), (y : ℝ²)] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) p2.2.2.2.2.2.2.1 hyz_v
        exact congrArg Prod.fst (hT₀_inj h1 h2 (e1.symm.trans e2))
      · intro x y1 z y2 h1 h2
        have p1 := hT₀_props (x, y1, z) h1
        have p2 := hT₀_props (x, y2, z) h2
        have hxz_v : (x : ℝ²) ≠ (z : ℝ²) := fun hv => p1.2.2.2.2.1 (Subtype.ext hv)
        have e1 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y1 : ℝ²)] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) p1.2.2.2.2.2.2.1 hxz_v
        have e2 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y2 : ℝ²)] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) p2.2.2.2.2.2.2.1 hxz_v
        exact congrArg (fun e : S × S × S => e.2.1) (hT₀_inj h1 h2 (e1.symm.trans e2))
      · intro x y z1 z2 h1 h2
        exact congrArg (fun e : S × S × S => e.2.2) (hT₀_inj h1 h2 rfl)
    let bRaw : ℝ² → ℝ² → ℝ² → ℝ := fun x y z =>
      ((z 0 - x 0) * (y 0 - x 0) + (z 1 - x 1) * (y 1 - x 1)) /
        ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)
    let aRaw : ℝ² → ℝ² → ℝ² → ℝ := fun x y z => 1 - bRaw x y z
    have hgw : ∀ e ∈ T₀,
        aRaw (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²) ≠ 0 ∧
        bRaw (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²) ≠ 0 ∧
        aRaw (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²) +
          bRaw (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²) = 1 ∧
        aRaw (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²) • (e.1 : ℝ²) +
          bRaw (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) := by
      intro e he
      have p := hT₀_props e he
      exact collinear_gram_weights
        (fun hv => p.2.2.2.1 (Subtype.ext hv))
        (fun hv => p.2.2.2.2.1 (Subtype.ext hv))
        (fun hv => p.2.2.2.2.2.1 (Subtype.ext hv))
        p.2.2.2.2.2.2.1
    let a : S → S → ℝˣ := fun u w =>
      if h : ∃ y : S, (u, y, w) ∈ T₀ then
        Units.mk0 (aRaw (u : ℝ²) (h.choose : ℝ²) (w : ℝ²)) (hgw _ h.choose_spec).1
      else 1
    let b : S → S → ℝˣ := fun v w =>
      if h : ∃ x : S, (x, v, w) ∈ T₀ then
        Units.mk0 (bRaw (h.choose : ℝ²) (v : ℝ²) (w : ℝ²)) (hgw _ h.choose_spec).2.1
      else 1
    let d : S → S → ℝˣ := fun u v =>
      if h : ∃ z : S, (u, v, z) ∈ T₀ then
        b v h.choose / a u h.choose
      else 1
    have habd : ∀ e ∈ T₀,
        (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2 := by
      rintro ⟨x, y, z⟩ he
      have hex_y : ∃ y' : S, (x, y', z) ∈ T₀ := ⟨y, he⟩
      have hy_eq : hex_y.choose = y := hED.inj₁ hex_y.choose_spec he
      have hax : (a x z : ℝ) = aRaw (x : ℝ²) (y : ℝ²) (z : ℝ²) := by
        dsimp only [a]; rw [dif_pos hex_y]; simp [hy_eq]
      have hex_x : ∃ x' : S, (x', y, z) ∈ T₀ := ⟨x, he⟩
      have hx_eq : hex_x.choose = x := hED.inj₀ hex_x.choose_spec he
      have hby : (b y z : ℝ) = bRaw (x : ℝ²) (y : ℝ²) (z : ℝ²) := by
        dsimp only [b]; rw [dif_pos hex_x]; simp [hx_eq]
      have hex_z : ∃ z' : S, (x, y, z') ∈ T₀ := ⟨z, he⟩
      have hz_eq : hex_z.choose = z := hED.inj₂ hex_z.choose_spec he
      have hdxy : d x y = b y z / a x z := by
        dsimp only [d]; rw [dif_pos hex_z, hz_eq]
      have gw := hgw (x, y, z) he
      rw [hax, hby]
      exact ⟨gw.2.2.1, gw.2.2.2, hdxy⟩
    have hT₀_core : ∀ e ∈ T₀,
        (e.1 : ℝ²) ∈ SL ∧ (e.2.1 : ℝ²) ∈ SL ∧ (e.2.2 : ℝ²) ∈ SR ∧
        e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ B' := by
      intro e he
      have p := hT₀_props e he
      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩
    obtain ⟨T, hsub, hTcard, K, hK, hKr⟩ := hN₀ S SL SR B B' T₀ a b d hSN₀ hnc hB_iff hpair
      hSLS hSRS hLR hB'B hB'card hL_chord hR_chord hcross hB'22 hB'deg hbezout
      hT₀_card hED hT₀_inj hT₀_core habd
    have hED' : ExplicitDisjoint T :=
      ⟨fun _ _ _ _ h h' => hED.inj₀ (hsub h) (hsub h'),
       fun _ _ _ _ h h' => hED.inj₁ (hsub h) (hsub h'),
       fun _ _ _ _ h h' => hED.inj₂ (hsub h) (hsub h')⟩
    refine ⟨T, hED', hTcard, hT₀_inj.mono (fun e he => hsub he), ?_, a, b, d,
      fun e he => habd e (hsub he), K, hK, hKr⟩
    intro e he
    have p := hT₀_core e (hsub he)
    exact ⟨p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, hB'_mem _ p.2.2.2.2.2.2⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R7
