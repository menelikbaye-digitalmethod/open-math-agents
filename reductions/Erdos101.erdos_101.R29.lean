import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R29 of Erdős Problem 101

/-!
# Guth–Katz Parameter-Count Polynomial Vanishing and Arbitrary-Degree Bézout Line-Zero Dichotomy (`R29`)

We reduce `Erdos101.erdos_101` by proving the arbitrary-degree bivariate algebraic partitioning
dichotomy on `(S, B)`:

1. **Sharp `1 / 12 ≤ ε` Steiner Cutoff (`n ≥ 0`)**:
   disjoint ordered-pair packing settles all `1 / 12 ≤ ε` unconditionally.
2. **Bivariate Parameter-Count Vanishing Lemma (`H1`)**:
   for every degree `d : ℕ` and every finite subset `A ⊆ ℝ²` with `2 * |A| < (d + 1) * (d + 2)`,
   there exists a nonzero polynomial `P : MvPolynomial (Fin 2) ℝ` with `P.totalDegree ≤ d`
   vanishing at every point `a ∈ A`.
3. **Unconditional Arbitrary-Degree Bézout Line-Component & Transverse-Zero Dichotomy**:
   for every `d : ℕ` and every nonzero `P : MvPolynomial (Fin 2) ℝ` with `P.totalDegree ≤ d`:
   - at most `d` four-point lines `L ∈ B` lie in the zero locus `Z(P)` (`line_components_le_degree`),
   - every line `L ∈ B` not contained in `Z(P)` meets `S ∩ Z(P)` in at most `d` points
     (`transverse_line_zeros_le_degree`), and in particular for `d ≤ 3`, at most `d` lines `L ∈ B`
     can have `S ∩ L ⊆ Z(P)`.
-/

namespace OMA.R_Erdos101_erdos_101_R29

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Parameter-count polynomial interpolation: whenever `2 * |A| < (d + 1) * (d + 2)`, there exists
a nonzero bivariate polynomial `P` of total degree `≤ d` vanishing on `A`. -/
def H1 : Prop :=
  ∀ (d : ℕ) (A : Finset ℝ²),
    2 * A.card < (d + 1) * (d + 2) →
    ∃ P : MvPolynomial (Fin 2) ℝ,
      P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ a ∈ A, MvPolynomial.eval (fun i => a i) P = 0

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, there are no arbitrarily large five-free
planar point sets carrying `ε * |S|² < |B|` equipped with the full arbitrary-degree polynomial
vanishing and Bézout line-component / transverse-zero dichotomy for every `d : ℕ` and `A ⊆ S`
with `2 * |A| < (d + 1)(d + 2)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ (d : ℕ) (A : Finset ℝ²), A ⊆ S → 2 * A.card < (d + 1) * (d + 2) →
        ∃ P : MvPolynomial (Fin 2) ℝ,
          P ≠ 0 ∧ P.totalDegree ≤ d ∧
          (∀ a ∈ A, MvPolynomial.eval (fun i => a i) P = 0) ∧
          (B.filter (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0)).card ≤ d ∧
          (∀ L ∈ B, ¬ (∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0) →
            (S.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) P = 0)).card ≤ d)) →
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

lemma pair_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * B.card ≤ S.card * (S.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (S.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairsOf L).card = 12 := by
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, four_points (hB L hL)]
  have hsub : B.biUnion pairsOf ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * B.card = ∑ L ∈ B, (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := S.offDiag_card
    _ = S.card * (S.card - 1) := (Nat.mul_sub_one S.card S.card).symm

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

lemma transverse_line_zeros_le_degree {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : P.totalDegree ≤ d)
    (hnot_all : ¬ (∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0)) :
    (S.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) P = 0)).card ≤ d := by
  push Not at hnot_all
  obtain ⟨x0, hx0L, hx0_nz⟩ := hnot_all
  have hL4 := four_points hL
  have h1lt : 1 < (S.filter (fun p => p ∈ L)).card := by rw [hL4]; decide
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
  have hL_eq : line[ℝ, u, v] = L :=
    line_through hL (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
  let dir : ℝ² := v - u
  have hparam_ex : ∀ x ∈ L, ∃ t : ℝ, x = u + t • dir := by
    intro x hx
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hL_eq.symm ▸ hx)
    refine ⟨t, r2_ext ?_ ?_⟩
    · rw [lineMap_coord]; simp [dir, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    · rw [lineMap_coord]; simp [dir, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (u i) + Polynomial.C (dir i) * Polynomial.X) P
  have hg_nz : g ≠ 0 := by
    intro hg0
    obtain ⟨t0, ht0⟩ := hparam_ex x0 hx0L
    have hev : g.eval t0 = 0 := by rw [hg0, Polynomial.eval_zero]
    rw [eval_line_poly, ← ht0] at hev
    exact hx0_nz hev
  let norm2 : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2
  have hn_nz : norm2 ≠ 0 := (sq_norm_pos_r2 huv).ne'
  let tOf : ℝ² → ℝ := fun x => ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1)) / norm2
  have htOf_eq : ∀ x ∈ L, u + tOf x • dir = x := by
    intro x hx
    obtain ⟨t, rfl⟩ := hparam_ex x hx
    have ht_eq : tOf (u + t • dir) = t := by
      dsimp only [tOf]
      rw [div_eq_iff hn_nz]
      simp only [dir, norm2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [ht_eq]
  let Z := S.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) P = 0)
  change Z.card ≤ d
  have hinj : Set.InjOn tOf (Z : Set ℝ²) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp hp1).2.1
    have h2 := (Finset.mem_filter.mp hp2).2.1
    rw [← htOf_eq p1 h1, ← htOf_eq p2 h2, heq]
  let R : Finset ℝ := Z.image tOf
  have hR_card : R.card = Z.card := Finset.card_image_of_injOn hinj
  have hR_sub : R.val ⊆ g.roots := by
    intro t ht
    obtain ⟨p, hpZ, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨_, hpL, hp0⟩ := Finset.mem_filter.mp hpZ
    rw [Polynomial.mem_roots hg_nz, Polynomial.IsRoot, eval_line_poly, htOf_eq p hpL]
    exact hp0
  have hle : R.card ≤ g.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  have hdeg : g.natDegree ≤ d := (natDegree_line_poly_le P u dir).trans hd
  omega

lemma line_components_le_degree {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P ≠ 0) (hd : P.totalDegree ≤ d) :
    (B.filter (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0)).card ≤ d := by
  let BF := B.filter (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0)
  change BF.card ≤ d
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
    have hL4 := four_points (hB L (Finset.mem_filter.mp hL).1)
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
  have hon_line : ∀ L ∈ BF, ∀ x : ℝ², n0 L * x 0 + n1 L * x 1 = c0 L → x ∈ L := by
    intro L hL x hx
    have hL4 := hB L (Finset.mem_filter.mp hL).1
    obtain ⟨hu, hv, huv⟩ := huv_mem L hL
    have hdet : (-((vOf L) 1 - (uOf L) 1)) * (x 0 - (uOf L) 0) +
        ((vOf L) 0 - (uOf L) 0) * (x 1 - (uOf L) 1) = 0 := by
      dsimp [n0, n1, c0] at hx; linarith
    have hd_nz := (sq_norm_pos_r2 huv).ne'
    let tx : ℝ := ((x 0 - (uOf L) 0) * ((vOf L) 0 - (uOf L) 0) +
        (x 1 - (uOf L) 1) * ((vOf L) 1 - (uOf L) 1)) /
        (((vOf L) 0 - (uOf L) 0) ^ 2 + ((vOf L) 1 - (uOf L) 1) ^ 2)
    have hx_lm : AffineMap.lineMap (uOf L) (vOf L) tx = x := by
      apply r2_ext
      · rw [lineMap_coord]; dsimp [tx]; field_simp [hd_nz]
        linear_combination ((vOf L) 1 - (uOf L) 1) * hdet
      · rw [lineMap_coord]; dsimp [tx]; field_simp [hd_nz]
        linear_combination -((vOf L) 0 - (uOf L) 0) * hdet
    have hLeq : line[ℝ, uOf L, vOf L] = L :=
      line_through hL4 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
    exact hLeq ▸ mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, hx_lm⟩
  have hline_van : ∀ L ∈ BF, ∀ x : ℝ², n0 L * x 0 + n1 L * x 1 = c0 L →
      MvPolynomial.eval (fun i => x i) P = 0 :=
    fun L hL x hx => (Finset.mem_filter.mp hL).2 x (hon_line L hL x hx)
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
      have hL14 := hB L1 (Finset.mem_filter.mp hL1m).1
      have hL24 := hB L2 (Finset.mem_filter.mp hL2m).1
      obtain ⟨hu1, hv1, huv1_ne⟩ := huv_mem L1 hL1m
      have hon_L2 : ∀ q : ℝ², n0 L1 * q 0 + n1 L1 * q 1 = c0 L1 → q ∈ L2 := by
        intro q hq
        have hid : r L1 * (n0 L2 * q 0 + n1 L2 * q 1 - c0 L2) = 0 := by
          have hq' : n0 L1 * q 0 + n1 L1 * q 1 - c0 L1 = 0 := by linarith
          dsimp only [r, c0] at hcoef hnum hq' ⊢
          linear_combination -(q 0 - p0 0) * hnum + (q 1 - p0 1) * hcoef +
            (n0 L2 * (uOf L2) 0 + n1 L2 * (uOf L2) 1 -
             (n0 L2 * p0 0 + n1 L2 * p0 1)) * hq'
        have hdet := (mul_eq_zero.mp hid).resolve_left hr1_nz
        exact hon_line L2 hL2m q (by linarith)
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
  have hdeg : h.natDegree ≤ d := (natDegree_line_poly_le P p0 dir).trans hd
  omega

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε ep
  by_cases hε_ge : (1 / 12 : ℝ) ≤ ε
  · filter_upwards [eventually_ge_atTop 0] with n _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, _cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun _ hL => hfin.mem_toFinset.mp hL
      have hpair := pair_bound hB_mem
      have hle_n2 : 12 * B.card ≤ n ^ 2 := by
        calc
          12 * B.card ≤ S.card * (S.card - 1) := hpair
          _ ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
          _ = n ^ 2 := by rw [sc, sq]
      have hle_r : 12 * (B.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle_n2
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      change (B.card : ℝ) ≤ ε * (n : ℝ) ^ 2
      have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))
  · push Not at hε_ge
    obtain ⟨N₀, hN₀⟩ := h2 ε ep hε_ge
    filter_upwards [eventually_ge_atTop N₀] with n large
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun _ => hfin.mem_toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => (hB_iff L).mp hL
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      by_contra! hgt
      change ε * (n : ℝ) ^ 2 < (B.card : ℝ) at hgt
      rw [← sc] at hgt
      have hSN₀ : N₀ ≤ S.card := sc ▸ large
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      have hbezout_part : ∀ (d : ℕ) (A : Finset ℝ²), A ⊆ S → 2 * A.card < (d + 1) * (d + 2) →
          ∃ P : MvPolynomial (Fin 2) ℝ,
            P ≠ 0 ∧ P.totalDegree ≤ d ∧
            (∀ a ∈ A, MvPolynomial.eval (fun i => a i) P = 0) ∧
            (B.filter (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0)).card ≤ d ∧
            (∀ L ∈ B, ¬ (∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0) →
              (S.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) P = 0)).card ≤ d) := by
        intro d A _hAS hcardA
        obtain ⟨P, hP_nz, hP_deg, hP_van⟩ := h1 d A hcardA
        exact ⟨P, hP_nz, hP_deg, hP_van,
          line_components_le_degree hB_mem hP_nz hP_deg,
          fun L hLB hnot => transverse_line_zeros_le_degree (hB_mem L hLB) hP_deg hnot⟩
      exact hN₀ S B hSN₀ hnc hB_iff hpair hgt hbezout_part
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R29
