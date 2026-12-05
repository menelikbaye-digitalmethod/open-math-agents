import OMAReductions.R_Erdos101_erdos_101_R13
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Tactic

/-!
# Four-Web Regularization, Polar Pair-Packing, and Cubic Curve Exclusion for `Erdos101.R13.H2`

We reduce `OMA.R_Erdos101_erdos_101_R13.H2` (subquadratic sparsity of five-free, minimum-degree
unit dot-product `⟨p, q⟩ = 1` four-regular configurations `(P, Q)` in `ℝ²`) by proving three
unconditional geometric and algebraic results inside this reduction:

1. **Polar pair-packing conservation and bipartite part bounds (`polar_pair_packing`,
   `polar_card_le_prod_parts`)**: Using `polar_unique_of_two_pts`, distinct polar points in `Q`
   induce pairwise-disjoint ordered pairs in `P.offDiag`, giving `12 * Q.card ≤ P.card * (P.card - 1)`
   and `Q'.card ≤ X.card * Y.card` for any disjoint incident parts `X, Y ⊆ P` (which automatically
   forces linear part sizes `ρ * |U| ≤ |P_i|` on any dense rainbow 4-web).
2. **Global orthogonal-line vanishing (`polar_vanish_on_line`)**: Using the uniform orthogonal
   parametrization `a₀ + t • (-q₁, q₀)` with `a₀ = (q₀, q₁) / (q₀² + q₁²)` (requiring no
   axis-parallel case splits), any polynomial `F ∈ ℝ[X, Y]` of total degree `≤ 3` vanishing on
   four unit-dot-product neighbors of `q` vanishes identically along `{x ∈ ℝ² : ⟨x, q⟩ = 1}`.
3. **Unconditional low-degree curve exclusion (`polar_four_regular_le_three_of_deg_le_three`)**:
   Intersecting `{x : ⟨x, q⟩ = 1}` with a generic transversal line through a non-zero point `p₀` of
   `F` proves unconditionally that any nonzero polynomial `F ∈ ℝ[X, Y]` of total degree `≤ 3`
   captures all four `P`-neighbors for at most `3` polar points `q ∈ Q`.

This splits `OMA.R_Erdos101_erdos_101_R13.H2` cleanly into:
- `H1`: four-partite rainbow minimum-degree unit dot-product 4-web extraction; and
- `H2`: subquadratic sparsity on regularized 4-partite rainbow unit dot-product 4-webs equipped
  with linear part sizes, pair-packing conservation, and unconditional `deg F ≤ 3` exclusion.
-/

namespace OMA.R_Erdos101_erdos_101_R13_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R13 (polar_unique_of_two_pts)

/-- Four-partite rainbow minimum-degree unit dot-product 4-web extraction: from any dense
four-regular unit dot-product configuration `(P, Q)` (`η * |P|² ≤ |Q|`), extract four pairwise
disjoint subsets `P0, P1, P2, P3 ⊆ P` and a rainbow 4-web `Q' ⊆ Q` with `ρ * |P|² ≤ |Q'|` in
which every `p ∈ P0 ∪ P1 ∪ P2 ∪ P3` has degree at least `ρ * |P|` in `Q'`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ P Q : Finset ℝ²,
      (∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) →
      η * (P.card : ℝ) ^ 2 ≤ Q.card →
      ∃ P0 P1 P2 P3 Q' : Finset ℝ²,
        P0 ⊆ P ∧ P1 ⊆ P ∧ P2 ⊆ P ∧ P3 ⊆ P ∧ Q' ⊆ Q ∧
        Disjoint P0 P1 ∧ Disjoint P0 P2 ∧ Disjoint P0 P3 ∧
        Disjoint P1 P2 ∧ Disjoint P1 P3 ∧ Disjoint P2 P3 ∧
        ρ * (P.card : ℝ) ^ 2 ≤ Q'.card ∧
        (∀ q ∈ Q',
          (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
          (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
          (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
          (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) ∧
        ∀ p ∈ P0 ∪ P1 ∪ P2 ∪ P3,
          ρ * (P.card : ℝ) ≤ (Q'.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card

/-- Subquadratic sparsity for regularized 4-partite rainbow unit dot-product 4-webs equipped
with linear part sizes, pair-packing conservation, and unconditional `deg F ≤ 3` exclusion. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ P0 P1 P2 P3 Q : Finset ℝ²,
      let U := P0 ∪ P1 ∪ P2 ∪ P3
      N ≤ U.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ q : ℝ², (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4) →
      12 * Q.card ≤ U.card * (U.card - 1) →
      ρ * (U.card : ℝ) ≤ P0.card → ρ * (U.card : ℝ) ≤ P1.card →
      ρ * (U.card : ℝ) ≤ P2.card → ρ * (U.card : ℝ) ≤ P3.card →
      (∀ q ∈ Q,
        (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) →
      (∀ p ∈ U, ρ * (U.card : ℝ) ≤ (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card) →
      (∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
        (Q.filter (fun q => ∀ p ∈ U, p 0 * q 0 + p 1 * q 1 = 1 →
          MvPolynomial.eval (fun i => p i) F = 0)).card ≤ 3) →
      (Q.card : ℝ) < ρ * (U.card : ℝ) ^ 2

lemma r2_coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma norm_sq_pos_of_unit_dot {p q : ℝ²} (h : p 0 * q 0 + p 1 * q 1 = 1) :
    0 < q 0 ^ 2 + q 1 ^ 2 := by
  by_contra! hle
  have hq0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  rw [hq0, hq1] at h
  norm_num at h

/-- Disjoint parts `X, Y` bound the number of polar points meeting both by `|X| * |Y|`. -/
lemma polar_card_le_prod_parts {X Y Q : Finset ℝ²} (hdisj : Disjoint X Y)
    (hQ : ∀ q ∈ Q,
      (∃ a ∈ X, a 0 * q 0 + a 1 * q 1 = 1) ∧
      (∃ b ∈ Y, b 0 * q 0 + b 1 * q 1 = 1)) :
    Q.card ≤ X.card * Y.card := by
  have hex : ∀ q ∈ Q, ∃ ab : ℝ² × ℝ², ab.1 ∈ X ∧ ab.2 ∈ Y ∧
      ab.1 0 * q 0 + ab.1 1 * q 1 = 1 ∧ ab.2 0 * q 0 + ab.2 1 * q 1 = 1 := by
    intro q hq
    obtain ⟨⟨a, ha, hqa⟩, ⟨b, hb, hqb⟩⟩ := hQ q hq
    exact ⟨(a, b), ha, hb, hqa, hqb⟩
  choose f hfX hfY hfa hfb using hex
  let g : ℝ² → ℝ² × ℝ² := fun q => if h : q ∈ Q then f q h else (0, 0)
  have hle : Q.card ≤ (X ×ˢ Y).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro q hq
      have hqm : q ∈ Q := hq
      change g q ∈ X ×ˢ Y
      dsimp only [g]
      rw [dif_pos hqm]
      exact Finset.mem_product.mpr ⟨hfX q hqm, hfY q hqm⟩
    · intro q1 hq1 q2 hq2 heq
      have h1 : q1 ∈ Q := hq1
      have h2 : q2 ∈ Q := hq2
      have hfeq : f q1 h1 = f q2 h2 := by
        change g q1 = g q2 at heq
        dsimp only [g] at heq
        rwa [dif_pos h1, dif_pos h2] at heq
      have hne : (f q1 h1).1 ≠ (f q1 h1).2 := fun h =>
        Finset.disjoint_left.mp hdisj (hfX q1 h1) (h ▸ hfY q1 h1)
      have h2a : (f q1 h1).1 0 * q2 0 + (f q1 h1).1 1 * q2 1 = 1 := by
        rw [hfeq]; exact hfa q2 h2
      have h2b : (f q1 h1).2 0 * q2 0 + (f q1 h1).2 1 * q2 1 = 1 := by
        rw [hfeq]; exact hfb q2 h2
      exact polar_unique_of_two_pts hne (hfa q1 h1) (hfb q1 h1) h2a h2b
  simpa [Finset.card_product] using hle

/-- Exact pair-packing bound `12 * |Q| ≤ |P| * (|P| - 1)` for four-regular unit dot-product systems. -/
lemma polar_pair_packing {P Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) :
    12 * Q.card ≤ P.card * (P.card - 1) := by
  let pairsOf : ℝ² → Finset (ℝ² × ℝ²) :=
    fun q => (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).offDiag
  have hdisj : (Q : Set ℝ²).PairwiseDisjoint pairsOf := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun ab hab1 hab2 => ?_
    obtain ⟨h1a, h1b, hab_ne⟩ := Finset.mem_offDiag.mp hab1
    obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp hab2
    exact hne (polar_unique_of_two_pts hab_ne
      (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2
      (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2)
  have hcard12 : ∀ q ∈ Q, (pairsOf q).card = 12 := by
    intro q hq
    dsimp [pairsOf]
    rw [Finset.offDiag_card, hQ4 q hq]
  have hsub : Q.biUnion pairsOf ⊆ P.offDiag := by
    intro ab hab
    obtain ⟨q, _, habq⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp habq
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hne⟩
  calc
    12 * Q.card = ∑ q ∈ Q, (pairsOf q).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Q.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ P.offDiag.card := Finset.card_le_card hsub
    _ = P.card * P.card - P.card := P.offDiag_card
    _ = P.card * (P.card - 1) := (Nat.mul_sub_one P.card P.card).symm

private lemma eval_line_poly (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma natDegree_line_poly_le (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).natDegree ≤
      F.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u F).natDegree ≤ F.totalDegree
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (F.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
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
  have h4 : (∑ i ∈ d.support, d i) ≤ F.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

/-- A polynomial of total degree `≤ 3` vanishing on four `⟨p, q⟩ = 1` neighbors vanishes on the
entire polar line `{x ∈ ℝ² : x 0 * q 0 + x 1 * q 1 = 1}`. -/
lemma polar_vanish_on_line {U : Finset ℝ²} {q : ℝ²}
    (hq4 : (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4)
    {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 3)
    (hvan : ∀ p ∈ U, p 0 * q 0 + p 1 * q 1 = 1 → MvPolynomial.eval (fun i => p i) F = 0) :
    ∀ x : ℝ², x 0 * q 0 + x 1 * q 1 = 1 → MvPolynomial.eval (fun i => x i) F = 0 := by
  have hne : (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨p_ex, hp_ex⟩ := hne
  have hd_pos : 0 < q 0 ^ 2 + q 1 ^ 2 :=
    norm_sq_pos_of_unit_dot (Finset.mem_filter.mp hp_ex).2
  have hd_nz : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := hd_pos.ne'
  let d : ℝ := q 0 ^ 2 + q 1 ^ 2
  let a0 : ℝ² := WithLp.toLp 2 ![q 0 / d, q 1 / d]
  let v : ℝ² := WithLp.toLp 2 ![-q 1, q 0]
  let tOf : ℝ² → ℝ := fun x => (x 1 * q 0 - x 0 * q 1) / d
  have hparam : ∀ x : ℝ², x 0 * q 0 + x 1 * q 1 = 1 → x = a0 + (tOf x) • v := by
    intro x hx
    apply r2_coords_eq
    · simp only [a0, v, tOf, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      field_simp [hd_nz]
      linear_combination q 0 * hx
    · simp only [a0, v, tOf, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hd_nz]
      linear_combination q 1 * hx
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (a0 i) + Polynomial.C (v i) * Polynomial.X) F
  have hg_zero : g = 0 := by
    by_contra hg0
    let S4 : Finset ℝ² := U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)
    let R : Finset ℝ := S4.image tOf
    have hinj : Set.InjOn tOf (S4 : Set ℝ²) := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      rw [hparam x hx', hparam y hy', hxy]
    have hR_card : R.card = 4 := by
      rw [Finset.card_image_of_injOn hinj]
      exact hq4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨p, hpS4, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hpU, hpq⟩ := Finset.mem_filter.mp hpS4
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly, ← hparam p hpq]
      exact hvan p hpU hpq
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le F a0 v).trans hd
    omega
  intro x hx
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hx, ← eval_line_poly F a0 v (tOf x)]
  exact hev

/-- Any nonzero polynomial `F ∈ ℝ[X, Y]` of total degree `≤ 3` vanishes on all four unit-dot
neighbors in `U` for at most `3` polar points `q ∈ Q`. -/
lemma polar_four_regular_le_three_of_deg_le_three {U Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4)
    {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) (hd : F.totalDegree ≤ 3) :
    (Q.filter (fun q => ∀ p ∈ U, p 0 * q 0 + p 1 * q 1 = 1 →
      MvPolynomial.eval (fun i => p i) F = 0)).card ≤ 3 := by
  let QF := Q.filter (fun q => ∀ p ∈ U, p 0 * q 0 + p 1 * q 1 = 1 →
    MvPolynomial.eval (fun i => p i) F = 0)
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) F ≠ 0 := by
    by_contra! hall
    apply hF
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall (WithLp.toLp 2 x)
  obtain ⟨p0, hp0F⟩ := hp0_ex
  let r : ℝ² → ℝ := fun q => 1 - (p0 0 * q 0 + p0 1 * q 1)
  have hr_nz : ∀ q ∈ QF, r q ≠ 0 := by
    intro q hq hr0
    obtain ⟨hqQ, hqvan⟩ := Finset.mem_filter.mp hq
    have hinc : p0 0 * q 0 + p0 1 * q 1 = 1 := by dsimp [r] at hr0; linarith
    exact hp0F (polar_vanish_on_line (hQ4 q hqQ) hd hqvan p0 hinc)
  let bad1 : Finset ℝ := QF.image (fun q => -q 0 / q 1)
  let bad2 : Finset ℝ := (QF ×ˢ QF).image (fun qq =>
    (r qq.2 * qq.1 0 - r qq.1 * qq.2 0) / (r qq.1 * qq.2 1 - r qq.2 * qq.1 1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ q ∈ QF, q 0 + s * q 1 ≠ 0 := by
    intro q hq h0
    obtain ⟨hqQ, _⟩ := Finset.mem_filter.mp hq
    by_cases hq1 : q 1 = 0
    · rw [hq1, mul_zero, add_zero] at h0
      have hne4 : (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).Nonempty :=
        Finset.card_pos.mp (by rw [hQ4 q hqQ]; decide)
      obtain ⟨p_ex, hp_ex⟩ := hne4
      have hpos := norm_sq_pos_of_unit_dot (Finset.mem_filter.mp hp_ex).2
      rw [h0, hq1] at hpos
      norm_num at hpos
    · apply hs1
      refine Finset.mem_image.mpr ⟨q, hq, ?_⟩
      field_simp [hq1]
      linarith
  let v : ℝ² := WithLp.toLp 2 ![1, s]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) F
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly] at hev
    simp only [zero_smul, add_zero] at hev
    exact hp0F hev
  let tval : ℝ² → ℝ := fun q => r q / (q 0 + s * q 1)
  have ht_inj : Set.InjOn tval (QF : Set ℝ²) := by
    intro q1 hq1 q2 hq2 hxy
    have hd1 : q1 0 + s * q1 1 ≠ 0 := hden_nz q1 hq1
    have hd2 : q2 0 + s * q2 1 ≠ 0 := hden_nz q2 hq2
    have hcross : r q1 * (q2 0 + s * q2 1) = r q2 * (q1 0 + s * q1 1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r q1 * q2 1 - r q2 * q1 1 = 0
    · have hnum : r q2 * q1 0 - r q1 * q2 0 = 0 := by
        linear_combination -hcross + s * hcoef
      have hreq : r q2 - r q1 = 0 := by
        dsimp [r] at hcoef hnum ⊢
        linear_combination p0 0 * hnum - p0 1 * hcoef
      have hr1_nz : r q1 ≠ 0 := hr_nz q1 hq1
      have hq0_eq : q1 0 = q2 0 := by
        have : r q1 * (q1 0 - q2 0) = 0 := by linear_combination hnum - q1 0 * hreq
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr1_nz)
      have hq1_eq : q1 1 = q2 1 := by
        have : r q1 * (q2 1 - q1 1) = 0 := by linear_combination hcoef + q1 1 * hreq
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr1_nz)).symm
      exact r2_coords_eq hq0_eq hq1_eq
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(q1, q2), Finset.mem_product.mpr ⟨hq1, hq2⟩, ?_⟩
      field_simp [hcoef]
      linear_combination -hcross
  let R : Finset ℝ := QF.image tval
  have hR_card : R.card = QF.card := Finset.card_image_of_injOn ht_inj
  have hR_sub : R.val ⊆ h.roots := by
    intro t ht
    obtain ⟨q, hqQF, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hqQ, hqvan⟩ := Finset.mem_filter.mp hqQF
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    have hinc : (p0 + tval q • v) 0 * q 0 + (p0 + tval q • v) 1 * q 1 = 1 := by
      have hden := hden_nz q hqQF
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, tval, r]
      have hmul : (1 - (p0 0 * q 0 + p0 1 * q 1)) / (q 0 + s * q 1) * (q 0 + s * q 1) =
          1 - (p0 0 * q 0 + p0 1 * q 1) := div_mul_cancel₀ _ hden
      linear_combination hmul
    exact polar_vanish_on_line (hQ4 q hqQ) hd hqvan _ hinc
  have hle : R.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_le F p0 v).trans hd
  change QF.card ≤ 3
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R13.H2 := by
  intro h1 h2 η hη
  obtain ⟨ρ, hρ, hreg⟩ := h1 η hη
  obtain ⟨N1, hsparse⟩ := h2 ρ hρ
  obtain ⟨K, hK⟩ := exists_nat_gt ((N1 : ℝ) / ρ)
  refine ⟨max K 1, ?_⟩
  intro P Q hPcard hno5 hQ4 _hdeg
  by_contra! hQdense
  have hK_le : K ≤ P.card := (le_max_left K 1).trans hPcard
  have h1_le : 1 ≤ P.card := (le_max_right K 1).trans hPcard
  obtain ⟨P0, P1, P2, P3, Q', h0P, h1P, h2P, h3P, hQ'Q,
    hd01, hd02, hd03, hd12, hd13, hd23, hQ'dense, hQ'rb, hQ'deg⟩ := hreg P Q hQ4 hQdense
  let U : Finset ℝ² := P0 ∪ P1 ∪ P2 ∪ P3
  have hU_sub : U ⊆ P := by
    intro p hp
    simp only [U, Finset.mem_union] at hp
    rcases hp with ((h | h) | h) | h
    · exact h0P h
    · exact h1P h
    · exact h2P h
    · exact h3P h
  have hU_le_P : (U.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_le_card hU_sub
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  have hpart_ex : ∀ (X : Finset ℝ²) (q : ℝ²),
      (X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 →
      ∃ p ∈ X, p 0 * q 0 + p 1 * q 1 = 1 := by
    intro X q hc1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hpm : p ∈ X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) := by
      rw [hp]; exact Finset.mem_singleton_self p
    exact ⟨p, (Finset.mem_filter.mp hpm).1, (Finset.mem_filter.mp hpm).2⟩
  have hpart_lb : ∀ {X Y : Finset ℝ²}, Disjoint X Y → Y ⊆ P →
      (∀ q ∈ Q', (X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (Y.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) →
      ρ * (P.card : ℝ) ≤ X.card := by
    intro X Y hXY hYP hXYq
    have hprod : Q'.card ≤ X.card * Y.card :=
      polar_card_le_prod_parts hXY fun q hq =>
        ⟨hpart_ex X q (hXYq q hq).1, hpart_ex Y q (hXYq q hq).2⟩
    have hprod2 : Q'.card ≤ X.card * P.card :=
      hprod.trans (Nat.mul_le_mul_left X.card (Finset.card_le_card hYP))
    have hreal : (Q'.card : ℝ) ≤ (X.card : ℝ) * (P.card : ℝ) := by exact_mod_cast hprod2
    have hmul : (ρ * (P.card : ℝ)) * (P.card : ℝ) ≤ (X.card : ℝ) * (P.card : ℝ) := by
      have hsq : (ρ * (P.card : ℝ)) * (P.card : ℝ) = ρ * (P.card : ℝ) ^ 2 := by ring
      rw [hsq]
      exact hQ'dense.trans hreal
    exact le_of_mul_le_mul_right hmul hPpos
  have hP0_lb : ρ * (P.card : ℝ) ≤ P0.card :=
    hpart_lb hd01 h1P fun q hq => ⟨(hQ'rb q hq).1, (hQ'rb q hq).2.1⟩
  have hP1_lb : ρ * (P.card : ℝ) ≤ P1.card :=
    hpart_lb hd01.symm h0P fun q hq => ⟨(hQ'rb q hq).2.1, (hQ'rb q hq).1⟩
  have hP2_lb : ρ * (P.card : ℝ) ≤ P2.card :=
    hpart_lb hd02.symm h0P fun q hq => ⟨(hQ'rb q hq).2.2.1, (hQ'rb q hq).1⟩
  have hP3_lb : ρ * (P.card : ℝ) ≤ P3.card :=
    hpart_lb hd03.symm h0P fun q hq => ⟨(hQ'rb q hq).2.2.2, (hQ'rb q hq).1⟩
  have hU_lb : ρ * (P.card : ℝ) ≤ U.card := by
    have h0U : P0 ⊆ U := by intro p hp; simp [U, hp]
    exact hP0_lb.trans (by exact_mod_cast Finset.card_le_card h0U)
  have hN1_le_U : N1 ≤ U.card := by
    have hlt : (N1 : ℝ) < (K : ℝ) * ρ := (div_lt_iff₀ hρ).mp hK
    have hKP : (K : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hK_le
    have hNU : (N1 : ℝ) ≤ (U.card : ℝ) :=
      le_trans hlt.le (le_trans (mul_le_mul_of_nonneg_right hKP hρ.le) (by rw [mul_comm]; exact hU_lb))
    exact_mod_cast hNU
  have hU_no5 : ∀ q : ℝ², (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4 := fun q =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hU_sub)).trans (hno5 q)
  have hQ'_four_U : ∀ q ∈ Q', (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 := by
    intro q hq
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hQ'rb q hq
    have hpart_flt : U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) =
        P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ∪
        P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ∪
        P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ∪
        P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) := by
      ext p
      simp only [U, Finset.mem_filter, Finset.mem_union]
      tauto
    rw [hpart_flt]
    have hd_flt : ∀ {X Y : Finset ℝ²}, Disjoint X Y →
        Disjoint (X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1))
          (Y.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)) := fun hXY =>
      hXY.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hu1 : Disjoint (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ∪
        P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1))
        (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)) :=
      Finset.disjoint_union_left.mpr ⟨hd_flt hd02, hd_flt hd12⟩
    have hu2 : Disjoint (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ∪
        P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ∪
        P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1))
        (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_flt hd03, hd_flt hd13⟩, hd_flt hd23⟩
    rw [Finset.card_union_of_disjoint hu2, Finset.card_union_of_disjoint hu1,
      Finset.card_union_of_disjoint (hd_flt hd01), hc0, hc1, hc2, hc3]
  have hpack_U : 12 * Q'.card ≤ U.card * (U.card - 1) := polar_pair_packing hQ'_four_U
  have hP0_U : ρ * (U.card : ℝ) ≤ P0.card := (mul_le_mul_of_nonneg_left hU_le_P hρ.le).trans hP0_lb
  have hP1_U : ρ * (U.card : ℝ) ≤ P1.card := (mul_le_mul_of_nonneg_left hU_le_P hρ.le).trans hP1_lb
  have hP2_U : ρ * (U.card : ℝ) ≤ P2.card := (mul_le_mul_of_nonneg_left hU_le_P hρ.le).trans hP2_lb
  have hP3_U : ρ * (U.card : ℝ) ≤ P3.card := (mul_le_mul_of_nonneg_left hU_le_P hρ.le).trans hP3_lb
  have hdeg_U : ∀ p ∈ U, ρ * (U.card : ℝ) ≤
      (Q'.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card :=
    fun p hp => (mul_le_mul_of_nonneg_left hU_le_P hρ.le).trans (hQ'deg p hp)
  have hcubic_U : ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
      (Q'.filter (fun q => ∀ p ∈ U, p 0 * q 0 + p 1 * q 1 = 1 →
        MvPolynomial.eval (fun i => p i) F = 0)).card ≤ 3 :=
    fun F hF0 hFdeg => polar_four_regular_le_three_of_deg_le_three hQ'_four_U hF0 hFdeg
  have hlt := hsparse P0 P1 P2 P3 Q' hN1_le_U
    hd01 hd02 hd03 hd12 hd13 hd23 hU_no5 hpack_U
    hP0_U hP1_U hP2_U hP3_U hQ'rb hdeg_U hcubic_U
  have hUsq_le : ρ * (U.card : ℝ) ^ 2 ≤ ρ * (P.card : ℝ) ^ 2 := by gcongr
  linarith

end OMA.R_Erdos101_erdos_101_R13_H2_R2
