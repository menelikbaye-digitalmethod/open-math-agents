import OMAReductions.R_Erdos101_erdos_101_R17
import Mathlib

/-!
# Erdős 101: 5-Point Conic Interpolation and Exact-Degree-2 Certification for Rich 4-Stars

Every rich 4-star `(b, a₁, a₂, a₃, a₄)` in `OMA.R_Erdos101_erdos_101_R17.H2` consists of five
points in `ℝ²` such that `a₁, a₂, a₃, a₄` lie on four pairwise distinct lines through `b`.

We isolate the classical **5-Point Conic Interpolation Theorem** (`H1`, proved via rank-nullity on
the 6-dimensional quadratic polynomial space `ℝ[X,Y]_{≤ 2}` evaluated at 5 points) and prove
unconditionally in `main` that no nonzero polynomial of `totalDegree ≤ 1` can vanish on three
non-collinear points `b, a₁, a₂` (`line[ℝ, a₁, b] ≠ line[ℝ, a₂, b]`). Consequently, every rich
4-star is certified by a nonzero plane conic `Q : MvPolynomial (Fin 2) ℝ` of **exact** total
degree `Q.totalDegree = 2` passing through all five points `{b, a₁, a₂, a₃, a₄}`.
-/

namespace OMA.R_Erdos101_erdos_101_R17_H2_R4

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Five-point conic interpolation: through any five points in `ℝ²` there passes a nonzero real
plane algebraic curve of total degree at most `2`. -/
def H1 : Prop :=
  ∀ p : Fin 5 → ℝ², ∃ Q : MvPolynomial (Fin 2) ℝ,
    Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
    ∀ i : Fin 5, MvPolynomial.eval ![p i 0, p i 1] Q = 0

/-- Open core: with no five collinear points, rich 4-stars certified by an exact-degree-2 real
plane conic passing through `{b, a₁, a₂, a₃, a₄}` have vanishing density `o(|S|⁵)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3, a4) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b] ∧
      ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree = 2 ∧
        MvPolynomial.eval ![b 0, b 1] Q = 0 ∧
        MvPolynomial.eval ![a1 0, a1 1] Q = 0 ∧
        MvPolynomial.eval ![a2 0, a2 1] Q = 0 ∧
        MvPolynomial.eval ![a3 0, a3 1] Q = 0 ∧
        MvPolynomial.eval ![a4 0, a4 1] Q = 0)).card : ℝ) < c * (S.card : ℝ) ^ 5

lemma det_ne_zero_of_distinct_lines {b a1 a2 : ℝ²}
    (h1 : a1 ≠ b) (h2 : a2 ≠ b) (hline : line[ℝ, a1, b] ≠ line[ℝ, a2, b]) :
    (a1 0 - b 0) * (a2 1 - b 1) - (a1 1 - b 1) * (a2 0 - b 0) ≠ 0 := by
  intro hdet
  have hex : ∃ t : ℝ, a2 = AffineMap.lineMap b a1 t := by
    by_cases hx : a1 0 - b 0 ≠ 0
    · refine ⟨(a2 0 - b 0) / (a1 0 - b 0), ?_⟩
      ext i
      fin_cases i
      · change a2 0 = AffineMap.lineMap b a1 ((a2 0 - b 0) / (a1 0 - b 0)) 0
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hx]
        ring
      · change a2 1 = AffineMap.lineMap b a1 ((a2 0 - b 0) / (a1 0 - b 0)) 1
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hx]
        linarith
    · push Not at hx
      have hy : a1 1 - b 1 ≠ 0 := by
        intro hy0
        apply h1
        ext i
        fin_cases i
        · change a1 0 = b 0; linarith
        · change a1 1 = b 1; linarith
      refine ⟨(a2 1 - b 1) / (a1 1 - b 1), ?_⟩
      ext i
      fin_cases i
      · change a2 0 = AffineMap.lineMap b a1 ((a2 1 - b 1) / (a1 1 - b 1)) 0
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hx2 : a2 0 - b 0 = 0 := by
          have hm : (a1 1 - b 1) * (a2 0 - b 0) = 0 := by
            rw [hx, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact hdet
          exact (mul_eq_zero.mp hm).resolve_left hy
        field_simp [hy]
        linear_combination (a1 1 - b 1) * hx2 - (a2 1 - b 1) * hx
      · change a2 1 = AffineMap.lineMap b a1 ((a2 1 - b 1) / (a1 1 - b 1)) 1
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hy]
        ring
  rcases hex with ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
    exact h2 ht
  have ha1_eq : a1 = AffineMap.lineMap b a2 t⁻¹ := by
    ext i
    have hti := congrArg (fun v : ℝ² => v i) ht
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hti ⊢
    field_simp [ht0]
    linarith
  have ha2_mem : a2 ∈ line[ℝ, a1, b] := by
    rw [ht, Set.pair_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair t b a1
  have ha1_mem : a1 ∈ line[ℝ, a2, b] := by
    rw [ha1_eq, Set.pair_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair t⁻¹ b a2
  have hb_mem1 : b ∈ line[ℝ, a1, b] := right_mem_affineSpan_pair ℝ a1 b
  have hb_mem2 : b ∈ line[ℝ, a2, b] := right_mem_affineSpan_pair ℝ a2 b
  apply hline
  refine le_antisymm ?_ ?_
  · rw [affineSpan_le]
    rintro x (rfl | rfl)
    · exact ha1_mem
    · exact hb_mem2
  · rw [affineSpan_le]
    rintro x (rfl | rfl)
    · exact ha2_mem
    · exact hb_mem1

lemma eval_of_totalDegree_le_one {Q : MvPolynomial (Fin 2) ℝ} (hdeg : Q.totalDegree ≤ 1)
    (x : Fin 2 → ℝ) :
    MvPolynomial.eval x Q =
      Q.coeff 0 + Q.coeff (Finsupp.single 0 1) * x 0 + Q.coeff (Finsupp.single 1 1) * x 1 := by
  set T : Finset (Fin 2 →₀ ℕ) := {0, Finsupp.single 0 1, Finsupp.single 1 1}
  have hsub : Q.support ⊆ T := by
    intro m hm
    have hsum : m.sum (fun _ k => k) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hm) hdeg
    have hsum2 : m 0 + m 1 ≤ 1 := by
      have hfin : m.sum (fun _ k => k) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have h01 : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      ext i; fin_cases i <;> simp [h0, h1]
    · right; left
      ext i; fin_cases i <;> simp [h0, h1]
    · right; right
      ext i; fin_cases i <;> simp [h0, h1]
  have hm01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hm02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  have hm12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  rw [MvPolynomial.eval_eq']
  have hsum_eq : ∑ d ∈ Q.support, Q.coeff d * ∏ i : Fin 2, x i ^ d i =
      ∑ d ∈ T, Q.coeff d * ∏ i : Fin 2, x i ^ d i := by
    refine Finset.sum_subset hsub fun d _ hd => ?_
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [hsum_eq]
  simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
    hm01, hm02, hm12, not_false_eq_true, and_self, Finset.sum_singleton]
  simp [Fin.prod_univ_two, add_assoc]

lemma totalDegree_eq_two_of_noncollinear {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : Q ≠ 0) (hdeg : Q.totalDegree ≤ 2)
    {b a1 a2 : ℝ²} (h1 : a1 ≠ b) (h2 : a2 ≠ b) (hline : line[ℝ, a1, b] ≠ line[ℝ, a2, b])
    (hb : MvPolynomial.eval ![b 0, b 1] Q = 0)
    (ha1 : MvPolynomial.eval ![a1 0, a1 1] Q = 0)
    (ha2 : MvPolynomial.eval ![a2 0, a2 1] Q = 0) :
    Q.totalDegree = 2 := by
  by_contra hne2
  have hle1 : Q.totalDegree ≤ 1 := by omega
  have eb := eval_of_totalDegree_le_one hle1 ![b 0, b 1]
  have e1 := eval_of_totalDegree_le_one hle1 ![a1 0, a1 1]
  have e2 := eval_of_totalDegree_le_one hle1 ![a2 0, a2 1]
  rw [hb] at eb
  rw [ha1] at e1
  rw [ha2] at e2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at eb e1 e2
  set c0 := Q.coeff 0
  set cx := Q.coeff (Finsupp.single 0 1)
  set cy := Q.coeff (Finsupp.single 1 1)
  have hlin1 : cx * (a1 0 - b 0) + cy * (a1 1 - b 1) = 0 := by linarith
  have hlin2 : cx * (a2 0 - b 0) + cy * (a2 1 - b 1) = 0 := by linarith
  have hdet := det_ne_zero_of_distinct_lines h1 h2 hline
  have hcx_mul : cx * ((a1 0 - b 0) * (a2 1 - b 1) - (a1 1 - b 1) * (a2 0 - b 0)) = 0 := by
    linear_combination (a2 1 - b 1) * hlin1 - (a1 1 - b 1) * hlin2
  have hcy_mul : cy * ((a1 0 - b 0) * (a2 1 - b 1) - (a1 1 - b 1) * (a2 0 - b 0)) = 0 := by
    linear_combination -(a2 0 - b 0) * hlin1 + (a1 0 - b 0) * hlin2
  have hcx : cx = 0 := (mul_eq_zero.mp hcx_mul).resolve_right hdet
  have hcy : cy = 0 := (mul_eq_zero.mp hcy_mul).resolve_right hdet
  have hc0 : c0 = 0 := by rw [hcx, hcy] at eb; linarith
  apply hQ
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : m ∈ Q.support
  · have hsum : m.sum (fun _ k => k) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hm) hle1
    have hsum2 : m 0 + m 1 ≤ 1 := by
      have hfin : m.sum (fun _ k => k) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have h01 : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    rcases h01 with ⟨h0, h1m⟩ | ⟨h0, h1m⟩ | ⟨h0, h1m⟩
    · have hm_eq : m = 0 := by ext i; fin_cases i <;> simp [h0, h1m]
      rw [hm_eq]; exact hc0
    · have hm_eq : m = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1m]
      rw [hm_eq]; exact hcx
    · have hm_eq : m = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1m]
      rw [hm_eq]; exact hcy
  · exact MvPolynomial.notMem_support_iff.mp hm

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R17.H2 := by
  intro hConic hCore c hc
  obtain ⟨N, hN⟩ := hCore c hc
  refine ⟨N, fun S hS hnc => ?_⟩
  have hcard_eq :
      ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3, a4) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card =
      ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3, a4) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a3, b] ≠ line[ℝ, a4, b] ∧
        ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree = 2 ∧
          MvPolynomial.eval ![b 0, b 1] Q = 0 ∧
          MvPolynomial.eval ![a1 0, a1 1] Q = 0 ∧
          MvPolynomial.eval ![a2 0, a2 1] Q = 0 ∧
          MvPolynomial.eval ![a3 0, a3 1] Q = 0 ∧
          MvPolynomial.eval ![a4 0, a4 1] Q = 0)).card := by
    congr 1
    ext ⟨b, a1, a2, a3, a4⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmem, h1, h2, h3, h4, l1, l2, l3, l4, d12, d13, d14, d23, d24, d34⟩
      obtain ⟨Q, hQne, hQdeg, hQeval⟩ := hConic ![b, a1, a2, a3, a4]
      have eb : MvPolynomial.eval ![b 0, b 1] Q = 0 := by simpa using hQeval 0
      have e1 : MvPolynomial.eval ![a1 0, a1 1] Q = 0 := by simpa using hQeval 1
      have e2 : MvPolynomial.eval ![a2 0, a2 1] Q = 0 := by simpa using hQeval 2
      have e3 : MvPolynomial.eval ![a3 0, a3 1] Q = 0 := by simpa using hQeval 3
      have e4 : MvPolynomial.eval ![a4 0, a4 1] Q = 0 := by simpa using hQeval 4
      have hdeg2 : Q.totalDegree = 2 :=
        totalDegree_eq_two_of_noncollinear hQne hQdeg h1 h2 d12 eb e1 e2
      exact ⟨hmem, h1, h2, h3, h4, l1, l2, l3, l4, d12, d13, d14, d23, d24, d34,
        Q, hQne, hdeg2, eb, e1, e2, e3, e4⟩
    · rintro ⟨hmem, h1, h2, h3, h4, l1, l2, l3, l4, d12, d13, d14, d23, d24, d34, _⟩
      exact ⟨hmem, h1, h2, h3, h4, l1, l2, l3, l4, d12, d13, d14, d23, d24, d34⟩
  rw [hcard_eq]
  exact hN S hS hnc

end OMA.R_Erdos101_erdos_101_R17_H2_R4
