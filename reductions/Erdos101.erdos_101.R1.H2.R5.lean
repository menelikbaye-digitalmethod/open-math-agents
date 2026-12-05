import OMAReductions.R_Erdos101_erdos_101_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R1.H2.R5 of step Erdos101.erdos_101.R1.H2

/-!
# Sharp `1/12` Steiner Cutoff, Bézout Line-Component Excision, and Transverse `(2, 2)` Core (`R1.H2.R5`)

Target `OMA.R_Erdos101_erdos_101_R1.H2` asks to prove that for every degree bound `d` and `ε > 0`,
for all sufficiently large `n ≥ N`, every five-free `S ⊆ ℝ²` with `|S| ≤ n` lying on an algebraic
curve `F = 0` (`F ≠ 0`, `4 ≤ deg F ≤ d`) satisfies `(linesWithPointsFor 4 S).ncard ≤ ε * n²`.

We prove unconditionally:
1. **Sharp `1 / 12 ≤ ε` Steiner Cutoff (`N = 0`) & Linear Point-Set Pinching**:
   since `12 * |B| ≤ |S|(|S| - 1) ≤ n²`, the bound holds for all `n ≥ 0` whenever `1 / 12 ≤ ε`.
   When `0 < ε < 1 / 12` and `ε * n² < |B|`, we obtain `√(12 * ε) * n < |S| ≤ n`, upgrading
   large `n` to arbitrarily large `|S| ≥ M`.
2. **Arbitrary-Degree Bézout Line-Component Bound (`lines_in_curve_le_deg`)**:
   via a generic affine transversal `p₀ + t • dir` avoiding `F(p₀) = 0`, at most `F.totalDegree ≤ d`
   four-point lines of `S` are contained in `{F = 0}`. Excising them leaves at least `(ε / 2) * n²`
   genuinely transverse four-point lines `B_tr` (`∀ L ∈ B_tr, ∃ x ∈ L, F(x) ≠ 0`).
3. **Transverse `(2, 2)` Minimum-Degree Core Bipartition (`H1`) at Density `3 * ε / 32`**:
   extracting disjoint `SL, SR ⊆ S ⊆ {F = 0}` and `B' ⊆ B_tr` with exact `(2, 2)` incidence split,
   minimum degree `≥ (3 * ε / 32) * |S|`, chord packing, and cubic curve exclusion (`≤ 3`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R5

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

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, there are no arbitrarily large five-free
point sets `S` on `F = 0` (`4 ≤ deg F ≤ d`) carrying a purely transverse `(2, 2)` chord-matched
minimum-degree core `(SL, SR, B')` of density `3 * ε / 32` where `F` does not vanish identically
on any line of `B'`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 12 → ∃ M : ℕ,
    ∀ (S SL SR : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²))
      (F : MvPolynomial (Fin 2) ℝ),
      M ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, MvPolynomial.eval (fun i => p i) F = 0) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      SL ⊆ S → SR ⊆ S → Disjoint SL SR → B' ⊆ B →
      (∀ L ∈ B', ∃ x : ℝ², x ∈ L ∧ MvPolynomial.eval (fun i => x i) F ≠ 0) →
      (3 * ε / 32) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      2 * B'.card ≤ SL.card * (SL.card - 1) →
      2 * B'.card ≤ SR.card * (SR.card - 1) →
      4 * B'.card ≤ SL.card * SR.card →
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ SL ∪ SR,
        (3 * ε / 32) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B'.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      False

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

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

lemma lines_in_curve_le_deg {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    (B.filter (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) F = 0)).card ≤
      F.totalDegree := by
  suffices hmain : ∀ BF : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ BF, L ∈ B ∧ ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) F = 0) →
      BF.card ≤ F.totalDegree by
    have hgen : ∀ (inst : DecidablePred (fun L : AffineSubspace ℝ ℝ² =>
        ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) F = 0)),
        (@Finset.filter (AffineSubspace ℝ ℝ²) _ inst B).card ≤ F.totalDegree :=
      fun inst => hmain _ (fun L hL => (@Finset.mem_filter _ _ inst B L).mp hL)
    exact hgen _
  intro BF hBF
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) F ≠ 0 := by
    by_contra! hall
    apply hF
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    let px : ℝ² := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
    have hpx : (fun i : Fin 2 => px i) = x := by
      ext i; fin_cases i <;> simp [px]
    rw [← hpx]
    exact hall px
  obtain ⟨p0, hp0F⟩ := hp0_ex
  have hpairs : ∀ L ∈ BF, ∃ uv : ℝ² × ℝ²,
      uv.1 ∈ T.filter (fun p => p ∈ L) ∧ uv.2 ∈ T.filter (fun p => p ∈ L) ∧ uv.1 ≠ uv.2 := by
    intro L hL
    have hL4 := OMA.R_Erdos101_erdos_101_R1.four_points (hB L (hBF L hL).1)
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
  have hon_line_of_eq : ∀ L ∈ BF, ∀ q : ℝ², n0 L * q 0 + n1 L * q 1 = c0 L → q ∈ L := by
    intro L hL q hq
    have hL4 := hB L (hBF L hL).1
    obtain ⟨hu, hv, huv⟩ := huv_mem L hL
    have hdet : n0 L * (q 0 - (uOf L) 0) + n1 L * (q 1 - (uOf L) 1) = 0 := by
      dsimp [c0] at hq; linarith
    have hd_nz := (sq_norm_pos_r2 huv).ne'
    let tq : ℝ := ((q 0 - (uOf L) 0) * ((vOf L) 0 - (uOf L) 0) +
        (q 1 - (uOf L) 1) * ((vOf L) 1 - (uOf L) 1)) /
        (((vOf L) 0 - (uOf L) 0) ^ 2 + ((vOf L) 1 - (uOf L) 1) ^ 2)
    have hq_lm : AffineMap.lineMap (uOf L) (vOf L) tq = q := by
      apply r2_ext
      · rw [lineMap_coord]
        dsimp [tq]; dsimp [n0, n1] at hdet
        field_simp [hd_nz]
        linear_combination ((vOf L) 1 - (uOf L) 1) * hdet
      · rw [lineMap_coord]
        dsimp [tq]; dsimp [n0, n1] at hdet
        field_simp [hd_nz]
        linear_combination -((vOf L) 0 - (uOf L) 0) * hdet
    have hmem_span : q ∈ line[ℝ, uOf L, vOf L] :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tq, hq_lm⟩
    have hLeq : line[ℝ, uOf L, vOf L] = L :=
      OMA.R_Erdos101_erdos_101_R1.line_through hL4
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
    exact hLeq ▸ hmem_span
  have hline_van : ∀ L ∈ BF, ∀ x : ℝ², n0 L * x 0 + n1 L * x 1 = c0 L →
      MvPolynomial.eval (fun i => x i) F = 0 :=
    fun L hL x hx => (hBF L hL).2 x (hon_line_of_eq L hL x hx)
  have hr_nz : ∀ L ∈ BF, r L ≠ 0 := by
    intro L hL hr0
    have hon : n0 L * p0 0 + n1 L * p0 1 = c0 L := by dsimp [r] at hr0; linarith
    exact hp0F (hline_van L hL p0 hon)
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
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) F
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly, zero_smul, add_zero] at hev
    exact hp0F hev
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
      have hon_L2 : ∀ q : ℝ², n0 L1 * q 0 + n1 L1 * q 1 = c0 L1 → q ∈ L2 := by
        intro q hq
        have hid : r L1 * (n0 L2 * q 0 + n1 L2 * q 1 - c0 L2) = 0 := by
          have hq' : n0 L1 * q 0 + n1 L1 * q 1 - c0 L1 = 0 := by linarith
          dsimp only [r, c0] at hcoef hnum hq' ⊢
          linear_combination -(q 0 - p0 0) * hnum + (q 1 - p0 1) * hcoef +
            (n0 L2 * (uOf L2) 0 + n1 L2 * (uOf L2) 1 -
             (n0 L2 * p0 0 + n1 L2 * p0 1)) * hq'
        have heq2 : n0 L2 * q 0 + n1 L2 * q 1 = c0 L2 := by
          have := (mul_eq_zero.mp hid).resolve_left hr1_nz
          linarith
        exact hon_line_of_eq L2 hL2m q heq2
      have hu1_L2 : uOf L1 ∈ L2 := hon_L2 (uOf L1) (by dsimp [c0])
      have hv1_L2 : vOf L1 ∈ L2 := hon_L2 (vOf L1) (by dsimp [n0, n1, c0]; ring)
      have e1 := OMA.R_Erdos101_erdos_101_R1.line_through hL14
        (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2 huv1_ne
      have e2 := OMA.R_Erdos101_erdos_101_R1.line_through hL24 hu1_L2 hv1_L2 huv1_ne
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
  have hdeg : h.natDegree ≤ F.totalDegree := natDegree_line_poly_le F p0 dir
  omega

lemma vanish_on_affine_line_deg3 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} (hd : P.totalDegree ≤ 3)
    (hvan : ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0) :
    ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0 := by
  let Fset := S.filter (fun p => p ∈ L)
  have hF4 : Fset.card = 4 := OMA.R_Erdos101_erdos_101_R1.four_points hL
  have h1lt : 1 < Fset.card := by rw [hF4]; decide
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
  have hL_eq : line[ℝ, u, v] = L :=
    OMA.R_Erdos101_erdos_101_R1.line_through hL
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
  let dir : ℝ² := v - u
  let d : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2
  have hd_pos : 0 < d := sq_norm_pos_r2 huv
  have hd_nz : d ≠ 0 := hd_pos.ne'
  let tOf : ℝ² → ℝ := fun x => ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1)) / d
  have hparam : ∀ x : ℝ², x ∈ L → x = u + tOf x • dir := by
    intro x hxL
    have hx_line : x ∈ line[ℝ, u, v] := hL_eq.symm ▸ hxL
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx_line
    have hdet : (-(v 1 - u 1)) * ((AffineMap.lineMap u v t) 0 - u 0) +
        (v 0 - u 0) * ((AffineMap.lineMap u v t) 1 - u 1) = 0 := by
      rw [lineMap_coord u v t 0, lineMap_coord u v t 1]; ring
    apply r2_ext
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]; dsimp only [d]
      linear_combination -(v 1 - u 1) * hdet
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]; dsimp only [d]
      linear_combination (v 0 - u 0) * hdet
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (u i) + Polynomial.C (dir i) * Polynomial.X) P
  have hg_zero : g = 0 := by
    by_contra hg0
    have hfinj : Set.InjOn tOf (Fset : Set ℝ²) := by
      intro p1 hp1 p2 hp2 heq
      have e1 := hparam p1 (Finset.mem_filter.mp hp1).2
      have e2 := hparam p2 (Finset.mem_filter.mp hp2).2
      rw [e1, e2, heq]
    let R : Finset ℝ := Fset.image tOf
    have hR_card : R.card = 4 := (Finset.card_image_of_injOn hfinj).trans hF4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hpF
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly, ← hparam p hpL]
      exact hvan p hpS hpL
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le P u dir).trans hd
    omega
  intro x hxL
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hxL, ← eval_line_poly P u dir (tOf x)]
  exact hev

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
    have e1 := OMA.R_Erdos101_erdos_101_R1.line_through (hB' L1 hL1)
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := OMA.R_Erdos101_erdos_101_R1.line_through (hB' L2 hL2)
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq_ne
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
    have e1 := OMA.R_Erdos101_erdos_101_R1.line_through (hB' L1 hL1)
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := OMA.R_Erdos101_erdos_101_R1.line_through (hB' L2 hL2)
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq_ne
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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H2 := by
  intro h1 h2 d ε hε_pos
  by_cases hε_ge : (1 / 12 : ℝ) ≤ ε
  · refine ⟨0, fun n _hn S hSn _hnc _F _hF _hd4 _hdd _hvan => ?_⟩
    let hfin := OMA.R_Erdos101_erdos_101_R1.four_lines_finite S
    let B := hfin.toFinset
    have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun _ hL => hfin.mem_toFinset.mp hL
    have hpair : 12 * B.card ≤ S.card * (S.card - 1) :=
      OMA.R_Erdos101_erdos_101_R1.pair_bound hB_mem
    have hle_n2 : 12 * B.card ≤ n ^ 2 := by
      calc
        12 * B.card ≤ S.card * (S.card - 1) := hpair
        _ ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
        _ ≤ n * n := Nat.mul_le_mul hSn hSn
        _ = n ^ 2 := (sq n).symm
    have hle_r : 12 * (B.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle_n2
    rw [Set.ncard_eq_toFinset_card _ hfin]
    change (B.card : ℝ) ≤ ε * (n : ℝ) ^ 2
    have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · push Not at hε_ge
    obtain ⟨M, hM⟩ := h2 d ε hε_pos hε_ge
    have h12ε_pos : 0 < 12 * ε := by positivity
    have hsq_pos : 0 < Real.sqrt (12 * ε) := Real.sqrt_pos.mpr h12ε_pos
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M : ℝ) / Real.sqrt (12 * ε))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (d : ℝ) / ε)
    refine ⟨max 1 (max N₁ N₂), fun n hn S hSn hnc F hF hd4 hdd hvan => ?_⟩
    let hfin := OMA.R_Erdos101_erdos_101_R1.four_lines_finite S
    let B := hfin.toFinset
    have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun _ => hfin.mem_toFinset
    have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => (hB_iff L).mp hL
    rw [Set.ncard_eq_toFinset_card _ hfin]
    change (B.card : ℝ) ≤ ε * (n : ℝ) ^ 2
    by_contra! hgt
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hnN₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans hn
    have hnN₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hn
    have hpair : 12 * B.card ≤ S.card * (S.card - 1) :=
      OMA.R_Erdos101_erdos_101_R1.pair_bound hB_mem
    have h12B_le_S2 : 12 * (B.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have hnat : 12 * B.card ≤ S.card ^ 2 :=
        hpair.trans ((Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)).trans (le_of_eq (sq _).symm))
      exact_mod_cast hnat
    have hS_gt : Real.sqrt (12 * ε) * (n : ℝ) < (S.card : ℝ) := by
      have hsq_lt : (Real.sqrt (12 * ε) * (n : ℝ)) ^ 2 < (S.card : ℝ) ^ 2 := by
        have hcsq : (Real.sqrt (12 * ε)) ^ 2 = 12 * ε := Real.sq_sqrt h12ε_pos.le
        calc
          (Real.sqrt (12 * ε) * (n : ℝ)) ^ 2
              = (Real.sqrt (12 * ε)) ^ 2 * (n : ℝ) ^ 2 := by ring
          _ = 12 * (ε * (n : ℝ) ^ 2) := by rw [hcsq]; ring
          _ < 12 * (B.card : ℝ) := by linarith
          _ ≤ (S.card : ℝ) ^ 2 := h12B_le_S2
      by_contra! hle
      have hpow : (S.card : ℝ) ^ 2 ≤ (Real.sqrt (12 * ε) * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
      linarith
    have hMS : M ≤ S.card := by
      have hMn : (M : ℝ) < Real.sqrt (12 * ε) * (n : ℝ) := by
        have h1' := (div_lt_iff₀ hsq_pos).mp hN₁
        have hnN₁_r : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₁
        calc
          (M : ℝ) < (N₁ : ℝ) * Real.sqrt (12 * ε) := h1'
          _ ≤ (n : ℝ) * Real.sqrt (12 * ε) := mul_le_mul_of_nonneg_right hnN₁_r hsq_pos.le
          _ = Real.sqrt (12 * ε) * (n : ℝ) := mul_comm _ _
      exact_mod_cast (hMn.trans hS_gt).le
    let Bin := B.filter (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) F = 0)
    let Btr := B.filter (fun L => ¬ ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) F = 0)
    have hBin_le : Bin.card ≤ d := (lines_in_curve_le_deg hB_mem hF).trans hdd
    have hsplit_B : Bin.card + Btr.card = B.card := by
      simpa [Bin, Btr] using Finset.sum_filter_add_sum_filter_not B
        (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) F = 0) (fun _ => (1 : ℕ))
    have hd_le_half : (d : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
      have h2d : 2 * (d : ℝ) < (N₂ : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN₂
      have hnN₂_r : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₂
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hBin_r : (Bin.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hBin_le
    have hsplit_r : (Bin.card : ℝ) + (Btr.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hsplit_B
    have hSn_r : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    have hS2_le_n2 : (S.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hSn_r 2
    have hBtr_ge : (ε / 2) * (S.card : ℝ) ^ 2 ≤ (Btr.card : ℝ) := by nlinarith
    have hBtr_4 : ∀ L ∈ Btr, (S.filter (fun p => p ∈ L)).card = 4 :=
      fun L hL => OMA.R_Erdos101_erdos_101_R1.four_points (hB_mem L (Finset.mem_filter.mp hL).1)
    obtain ⟨SL, SR, B', hSLS, hSRS, hLR, hB'Btr, hB'card0, hB'22, hB'deg0⟩ :=
      h1 S Btr (ε / 2) (half_pos hε_pos) hBtr_4 hBtr_ge
    have h32_eq : 3 * (ε / 2) / 16 = 3 * ε / 32 := by ring
    have hB'card : (3 * ε / 32) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := by
      rwa [h32_eq] at hB'card0
    have hB'deg : ∀ p ∈ SL ∪ SR,
        (3 * ε / 32) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp; have h := hB'deg0 p hp; rwa [h32_eq] at h
    have hB'B : B' ⊆ B := hB'Btr.trans (Finset.filter_subset _ B)
    have hB'_mem : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => hB_mem L (hB'B hL)
    have hB'_trans : ∀ L ∈ B', ∃ x : ℝ², x ∈ L ∧ MvPolynomial.eval (fun i => x i) F ≠ 0 := by
      intro L hL
      have hnot := (Finset.mem_filter.mp (hB'Btr hL)).2
      push Not at hnot
      exact hnot
    have hL_chord : 2 * B'.card ≤ SL.card * (SL.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).1)
    have hR_chord : 2 * B'.card ≤ SR.card * (SR.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).2)
    have hcross : 4 * B'.card ≤ SL.card * SR.card :=
      cross_pair_packing hLR hB'_mem hB'22
    have hbezout3 : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B'.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 := by
      intro P hP hdP
      have hsub3 :
          B'.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0) ⊆
          B'.filter (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0) := by
        intro L hL
        obtain ⟨hLB', hvanS⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr
          ⟨hLB', vanish_on_affine_line_deg3 (hB'_mem L hLB') hdP hvanS⟩
      exact (Finset.card_le_card hsub3).trans ((lines_in_curve_le_deg hB'_mem hP).trans hdP)
    exact hM S SL SR B B' F hMS hnc hF hd4 hdd hvan hB_iff hpair hSLS hSRS hLR hB'B
      hB'_trans hB'card hL_chord hR_chord hcross hB'22 hB'deg hbezout3

end OMA.R_Erdos101_erdos_101_R1_H2_R5
