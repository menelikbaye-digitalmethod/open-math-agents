import OMAReductions.R_Erdos101_erdos_101_R11
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Tactic

/-!
# Complex Rainbow 4-Web Extraction, Pair-Packing, and Real-Analytic Cubic Exclusion for `Erdos101.R11.H2`

We reduce `OMA.R_Erdos101_erdos_101_R11.H2` (subquadratic sparsity of minimum-degree five-free
Hermitian-collinear four-element subset families `(Z, Q)` in `ℂ` equipped with real cross-ratios)
by proving three unconditional geometric and algebraic results inside this reduction:

1. **Complex disjoint-part product bound and Steiner pair-packing (`complex_card_le_prod_parts`,
   `complex_pair_packing`)**: Using `complex_quad_unique_of_two_pts`, distinct quadruples in `Q`
   determine pairwise-disjoint ordered pairs in `Z.offDiag`, giving `Q.card ≤ X.card * Y.card` for
   disjoint incident parts `X, Y ⊆ Z` and `12 * Q.card ≤ Z.card * (Z.card - 1)`.
2. **Global Hermitian-line polynomial vanishing (`complex_vanish_on_line`)**: Any real polynomial
   `P ∈ ℝ[X, Y]` of total degree `≤ 3` vanishing at `(z.re, z.im)` on all four points of a
   Hermitian-collinear quadruple `F ∈ Q` vanishes identically along the entire real affine line
   `{z ∈ ℂ : ((v - u) * starRingEnd ℂ (z - u)).im = 0}`.
3. **Unconditional real-analytic cubic exclusion (`complex_quad_le_three_of_deg_le_three`)**:
   Intersecting each captured Hermitian line with a generic planar transversal through a non-zero
   point of `P` proves that any nonzero `P ∈ ℝ[X, Y]` of total degree `≤ 3` captures all four
   points of `F` for at most `3` quadruples `F ∈ Q`.

This splits `OMA.R_Erdos101_erdos_101_R11.H2` into:
- `H1`: four-partite rainbow minimum-degree complex quadruple 4-web extraction in `ℂ`; and
- `H2`: subquadratic sparsity for regularized 4-partite rainbow complex quadruple 4-webs equipped
  with linear part sizes, pair-packing, real cross-ratios, and `deg P ≤ 3` exclusion.
-/

namespace OMA.R_Erdos101_erdos_101_R11_H2_R3

open MvPolynomial
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R11 (complex_quad_unique_of_two_pts)

/-- Four-partite rainbow minimum-degree complex quadruple extraction: from any dense family `Q`
of 4-element subsets of `Z ⊆ ℂ` (`η * |Z|² ≤ |Q|`), extract four pairwise-disjoint subsets
`Z0, Z1, Z2, Z3 ⊆ Z` and `Q' ⊆ Q` with `ρ * |Z|² ≤ |Q'|` in which every `F ∈ Q'` meets each `Zi`
in `1` point (`F ⊆ Z0 ∪ Z1 ∪ Z2 ∪ Z3`) and every `z ∈ Z0 ∪ Z1 ∪ Z2 ∪ Z3` has degree `≥ ρ * |Z|`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)),
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) →
      η * (Z.card : ℝ) ^ 2 ≤ Q.card →
      ∃ (Z0 Z1 Z2 Z3 : Finset ℂ) (Q' : Finset (Finset ℂ)),
        Z0 ⊆ Z ∧ Z1 ⊆ Z ∧ Z2 ⊆ Z ∧ Z3 ⊆ Z ∧ Q' ⊆ Q ∧
        Disjoint Z0 Z1 ∧ Disjoint Z0 Z2 ∧ Disjoint Z0 Z3 ∧
        Disjoint Z1 Z2 ∧ Disjoint Z1 Z3 ∧ Disjoint Z2 Z3 ∧
        ρ * (Z.card : ℝ) ^ 2 ≤ Q'.card ∧
        (∀ F ∈ Q', F ⊆ Z0 ∪ Z1 ∪ Z2 ∪ Z3 ∧
          (F ∩ Z0).card = 1 ∧ (F ∩ Z1).card = 1 ∧ (F ∩ Z2).card = 1 ∧ (F ∩ Z3).card = 1) ∧
        ∀ z ∈ Z0 ∪ Z1 ∪ Z2 ∪ Z3,
          ρ * (Z.card : ℝ) ≤ (Q'.filter (fun F => z ∈ F)).card

/-- Subquadratic sparsity for regularized 4-partite rainbow complex quadruple 4-webs equipped
with linear part sizes, pair-packing, real cross-ratios, and `deg P ≤ 3` exclusion. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ (Z0 Z1 Z2 Z3 : Finset ℂ) (Q : Finset (Finset ℂ)),
      let W := Z0 ∪ Z1 ∪ Z2 ∪ Z3
      N ≤ W.card →
      Disjoint Z0 Z1 → Disjoint Z0 Z2 → Disjoint Z0 Z3 →
      Disjoint Z1 Z2 → Disjoint Z1 Z3 → Disjoint Z2 Z3 →
      (∀ F : Finset ℂ, F ⊆ W → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) →
      12 * Q.card ≤ W.card * (W.card - 1) →
      ρ * (W.card : ℝ) ≤ Z0.card → ρ * (W.card : ℝ) ≤ Z1.card →
      ρ * (W.card : ℝ) ≤ Z2.card → ρ * (W.card : ℝ) ≤ Z3.card →
      (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
        (F ∩ Z0).card = 1 ∧ (F ∩ Z1).card = 1 ∧ (F ∩ Z2).card = 1 ∧ (F ∩ Z3).card = 1 ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
        ∀ z0 ∈ F, ∀ z1 ∈ F, ∀ z2 ∈ F, ∀ z3 ∈ F,
          z0 ≠ z1 → z0 ≠ z2 → z0 ≠ z3 → z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
          let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
          cr.im = 0 ∧ cr ≠ 0 ∧ cr ≠ 1) →
      (∀ z ∈ W, ρ * (W.card : ℝ) ≤ (Q.filter (fun F => z ∈ F)).card) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (Q.filter (fun F => ∀ z ∈ F, MvPolynomial.eval ![z.re, z.im] P = 0)).card ≤ 3) →
      (Q.card : ℝ) < ρ * (W.card : ℝ) ^ 2

/-- Disjoint parts `X, Y ⊆ W` bound five-free Hermitian-collinear quadruples hitting both by `|X| * |Y|`. -/
lemma complex_card_le_prod_parts {W X Y : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hdisj : Disjoint X Y)
    (h5 : ∀ F : Finset ℂ, F ⊆ W → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0))
    (hQ : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    (hXY : ∀ F ∈ Q, (∃ a ∈ X, a ∈ F) ∧ (∃ b ∈ Y, b ∈ F)) :
    Q.card ≤ X.card * Y.card := by
  have hex : ∀ F ∈ Q, ∃ ab : ℂ × ℂ, ab.1 ∈ X ∧ ab.2 ∈ Y ∧ ab.1 ∈ F ∧ ab.2 ∈ F := by
    intro F hF
    obtain ⟨⟨a, haX, haF⟩, ⟨b, hbY, hbF⟩⟩ := hXY F hF
    exact ⟨(a, b), haX, hbY, haF, hbF⟩
  choose f hfX hfY hfa hfb using hex
  let g : Finset ℂ → ℂ × ℂ := fun F => if h : F ∈ Q then f F h else (0, 0)
  have hle : Q.card ≤ (X ×ˢ Y).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro F hF
      have hFm : F ∈ Q := hF
      change g F ∈ X ×ˢ Y
      dsimp only [g]
      rw [dif_pos hFm]
      exact Finset.mem_product.mpr ⟨hfX F hFm, hfY F hFm⟩
    · intro F1 hF1 F2 hF2 heq
      have h1 : F1 ∈ Q := hF1
      have h2 : F2 ∈ Q := hF2
      have hfeq : f F1 h1 = f F2 h2 := by
        change g F1 = g F2 at heq
        dsimp only [g] at heq
        rwa [dif_pos h1, dif_pos h2] at heq
      have hne : (f F1 h1).1 ≠ (f F1 h1).2 := fun h =>
        Finset.disjoint_left.mp hdisj (hfX F1 h1) (h ▸ hfY F1 h1)
      exact complex_quad_unique_of_two_pts h5
        (hQ F1 h1).1 (hQ F1 h1).2.1 (hQ F1 h1).2.2
        (hQ F2 h2).1 (hQ F2 h2).2.1 (hQ F2 h2).2.2
        hne (hfa F1 h1) (hfb F1 h1) (hfeq ▸ hfa F2 h2) (hfeq ▸ hfb F2 h2)
  simpa [Finset.card_product] using hle

/-- Exact Steiner pair-packing bound `12 * |Q| ≤ |W| * (|W| - 1)` for complex quadruples. -/
lemma complex_pair_packing {W : Finset ℂ} {Q : Finset (Finset ℂ)}
    (h5 : ∀ F : Finset ℂ, F ⊆ W → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0))
    (hQ : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) :
    12 * Q.card ≤ W.card * (W.card - 1) := by
  let pairsOf : Finset ℂ → Finset (ℂ × ℂ) := fun F => F.offDiag
  have hdisj : (Q : Set (Finset ℂ)).PairwiseDisjoint pairsOf := by
    intro F1 hF1 F2 hF2 hne
    refine Finset.disjoint_left.mpr fun ab hab1 hab2 => ?_
    obtain ⟨h1a, h1b, hab_ne⟩ := Finset.mem_offDiag.mp hab1
    obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp hab2
    exact hne (complex_quad_unique_of_two_pts h5
      (hQ F1 hF1).1 (hQ F1 hF1).2.1 (hQ F1 hF1).2.2
      (hQ F2 hF2).1 (hQ F2 hF2).2.1 (hQ F2 hF2).2.2
      hab_ne h1a h1b h2a h2b)
  have hcard12 : ∀ F ∈ Q, (pairsOf F).card = 12 := by
    intro F hF
    dsimp [pairsOf]
    rw [Finset.offDiag_card, (hQ F hF).2.1]
  have hsub : Q.biUnion pairsOf ⊆ W.offDiag := by
    intro ab hab
    obtain ⟨F, hF, habF⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp habF
    exact Finset.mem_offDiag.mpr ⟨(hQ F hF).1 ha, (hQ F hF).1 hb, hne⟩
  calc
    12 * Q.card = ∑ F ∈ Q, (pairsOf F).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Q.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.offDiag.card := Finset.card_le_card hsub
    _ = W.card * W.card - W.card := W.offDiag_card
    _ = W.card * (W.card - 1) := (Nat.mul_sub_one W.card W.card).symm

lemma eval_line_poly2 (P : MvPolynomial (Fin 2) ℝ) (a v : Fin 2 → ℝ) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (fun i => a i + t * v i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih]
    ring

lemma natDegree_line_poly2_le (P : MvPolynomial (Fin 2) ℝ) (a v : Fin 2 → ℝ) :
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

lemma complex_norm_sq_pos {u v : ℂ} (huv : u ≠ v) :
    0 < (v - u).re ^ 2 + (v - u).im ^ 2 := by
  by_contra! hle
  simp only [Complex.sub_re, Complex.sub_im] at hle
  have hre : v.re = u.re := by nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
  have him0 : v.im = u.im := by nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
  exact huv (Complex.ext hre him0).symm

lemma complex_real_line_param {u v z : ℂ} (huv : u ≠ v)
    (him : ((v - u) * starRingEnd ℂ (z - u)).im = 0) :
    let d : ℝ := (v - u).re ^ 2 + (v - u).im ^ 2
    let t : ℝ := ((z - u).re * (v - u).re + (z - u).im * (v - u).im) / d
    0 < d ∧ z = u + (t : ℂ) * (v - u) := by
  intro d t
  have hd_pos : 0 < d := complex_norm_sq_pos huv
  refine ⟨hd_pos, ?_⟩
  have hdet : (v - u).im * (z - u).re - (v - u).re * (z - u).im = 0 := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him
    linarith
  have hd_nz : d ≠ 0 := hd_pos.ne'
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, t, d, Complex.sub_re, Complex.sub_im] at hdet hd_nz ⊢
    field_simp [hd_nz]
    linear_combination (v.im - u.im) * hdet
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, t, d, Complex.sub_re, Complex.sub_im] at hdet hd_nz ⊢
    field_simp [hd_nz]
    linear_combination -(v.re - u.re) * hdet

/-- A polynomial `P ∈ ℝ[X, Y]` of total degree `≤ 3` vanishing on a Hermitian-collinear 4-subset
`F` vanishes at `(x 0, x 1)` for every `x` on the real line determined by `u ≠ v` in `F`. -/
lemma complex_vanish_on_line {F : Finset ℂ} (hF4 : F.card = 4)
    (hcol : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    {u v : ℂ} (hu : u ∈ F) (hv : v ∈ F) (huv : u ≠ v)
    {P : MvPolynomial (Fin 2) ℝ} (hd : P.totalDegree ≤ 3)
    (hvan : ∀ z ∈ F, MvPolynomial.eval ![z.re, z.im] P = 0) :
    ∀ x : Fin 2 → ℝ,
      (-(v - u).im) * (x 0 - u.re) + (v - u).re * (x 1 - u.im) = 0 →
      MvPolynomial.eval x P = 0 := by
  let a0 : Fin 2 → ℝ := ![u.re, u.im]
  let dir : Fin 2 → ℝ := ![(v - u).re, (v - u).im]
  let d : ℝ := (v - u).re ^ 2 + (v - u).im ^ 2
  have hd_pos : 0 < d := complex_norm_sq_pos huv
  have hd_nz : d ≠ 0 := hd_pos.ne'
  let tOf : (Fin 2 → ℝ) → ℝ := fun x =>
    ((x 0 - u.re) * (v - u).re + (x 1 - u.im) * (v - u).im) / d
  have hparam : ∀ x : Fin 2 → ℝ,
      (-(v - u).im) * (x 0 - u.re) + (v - u).re * (x 1 - u.im) = 0 →
      x = fun i => a0 i + tOf x * dir i := by
    intro x hx
    ext i
    fin_cases i
    · change x 0 = a0 0 + tOf x * dir 0
      simp only [a0, dir, tOf, Matrix.cons_val_zero]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination -(v - u).im * hx
    · change x 1 = a0 1 + tOf x * dir 1
      simp only [a0, dir, tOf, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination (v - u).re * hx
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (a0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hg_zero : g = 0 := by
    by_contra hg0
    let f : ℂ → ℝ := fun z => tOf ![z.re, z.im]
    have hon : ∀ z ∈ F, (-(v - u).im) * (z.re - u.re) + (v - u).re * (z.im - u.im) = 0 := by
      intro z hz
      have hc := hcol u hu v hv z hz
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im] at hc ⊢
      linarith
    have hfinj : Set.InjOn f (F : Set ℂ) := by
      intro z1 hz1 z2 hz2 heq
      have h1 := hparam ![z1.re, z1.im] (hon z1 hz1)
      have h2 := hparam ![z2.re, z2.im] (hon z2 hz2)
      have hvec : (![z1.re, z1.im] : Fin 2 → ℝ) = ![z2.re, z2.im] := by
        rw [h1, h2]
        dsimp [f] at heq
        rw [heq]
      exact Complex.ext (congrFun hvec 0) (congrFun hvec 1)
    let R : Finset ℝ := F.image f
    have hR_card : R.card = 4 := (Finset.card_image_of_injOn hfinj).trans hF4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp ht
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly2]
      have hch := hparam ![z.re, z.im] (hon z hzF)
      dsimp [f]
      rw [← hch]
      exact hvan z hzF
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly2_le P a0 dir).trans hd
    omega
  intro x hx
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hx, ← eval_line_poly2 P a0 dir (tOf x)]
  exact hev

/-- Any nonzero polynomial `P ∈ ℝ[X, Y]` of total degree `≤ 3` vanishes at `(z.re, z.im)` on all
four points of `F` for at most `3` Hermitian-collinear quadruples `F ∈ Q`. -/
lemma complex_quad_le_three_of_deg_le_three {W : Finset ℂ} {Q : Finset (Finset ℂ)}
    (h5 : ∀ F : Finset ℂ, F ⊆ W → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0))
    (hQ : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hd : P.totalDegree ≤ 3) :
    (Q.filter (fun F => ∀ z ∈ F, MvPolynomial.eval ![z.re, z.im] P = 0)).card ≤ 3 := by
  let QF := Q.filter (fun F => ∀ z ∈ F, MvPolynomial.eval ![z.re, z.im] P = 0)
  have hp0_ex : ∃ p0 : Fin 2 → ℝ, MvPolynomial.eval p0 P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall x
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hpairs : ∀ F ∈ QF, ∃ uv : ℂ × ℂ, uv.1 ∈ F ∧ uv.2 ∈ F ∧ uv.1 ≠ uv.2 := by
    intro F hF
    have h1lt : 1 < F.card := by rw [(hQ F (Finset.mem_filter.mp hF).1).2.1]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    exact ⟨(u, v), hu, hv, huv⟩
  choose uv huv1 huv2 huv_ne using hpairs
  let uOf : Finset ℂ → ℂ := fun F => if h : F ∈ QF then (uv F h).1 else 0
  let vOf : Finset ℂ → ℂ := fun F => if h : F ∈ QF then (uv F h).2 else 1
  let n0 : Finset ℂ → ℝ := fun F => -(vOf F - uOf F).im
  let n1 : Finset ℂ → ℝ := fun F => (vOf F - uOf F).re
  let c0 : Finset ℂ → ℝ := fun F => n0 F * (uOf F).re + n1 F * (uOf F).im
  let r : Finset ℂ → ℝ := fun F => c0 F - (n0 F * p0 0 + n1 F * p0 1)
  have huv_mem : ∀ F (hF : F ∈ QF), uOf F ∈ F ∧ vOf F ∈ F ∧ uOf F ≠ vOf F := by
    intro F hF
    dsimp [uOf, vOf]
    rw [dif_pos hF, dif_pos hF]
    exact ⟨huv1 F hF, huv2 F hF, huv_ne F hF⟩
  have hline_van : ∀ F ∈ QF, ∀ x : Fin 2 → ℝ, n0 F * x 0 + n1 F * x 1 = c0 F →
      MvPolynomial.eval x P = 0 := by
    intro F hF x hx
    obtain ⟨hFQ, hFvan⟩ := Finset.mem_filter.mp hF
    obtain ⟨hu, hv, huv⟩ := huv_mem F hF
    have hdet : (-(vOf F - uOf F).im) * (x 0 - (uOf F).re) +
        (vOf F - uOf F).re * (x 1 - (uOf F).im) = 0 := by
      dsimp [n0, n1, c0] at hx
      simp only [Complex.sub_re, Complex.sub_im] at hx ⊢
      linarith
    exact complex_vanish_on_line (hQ F hFQ).2.1 (hQ F hFQ).2.2 hu hv huv hd hFvan x hdet
  have hr_nz : ∀ F ∈ QF, r F ≠ 0 := by
    intro F hF hr0
    have hon : n0 F * p0 0 + n1 F * p0 1 = c0 F := by dsimp [r] at hr0; linarith
    exact hp0P (hline_van F hF p0 hon)
  have hnorm_pos : ∀ F ∈ QF, 0 < (n0 F) ^ 2 + (n1 F) ^ 2 := by
    intro F hF
    obtain ⟨_, _, huv⟩ := huv_mem F hF
    have hd_pos := complex_norm_sq_pos huv
    dsimp [n0, n1]
    simp only [Complex.sub_re, Complex.sub_im] at hd_pos ⊢
    linarith
  let bad1 : Finset ℝ := QF.image (fun F => -n0 F / n1 F)
  let bad2 : Finset ℝ := (QF ×ˢ QF).image (fun FF =>
    (r FF.2 * n0 FF.1 - r FF.1 * n0 FF.2) / (r FF.1 * n1 FF.2 - r FF.2 * n1 FF.1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ F ∈ QF, n0 F + s * n1 F ≠ 0 := by
    intro F hF h0
    by_cases hn1_0 : n1 F = 0
    · rw [hn1_0, mul_zero, add_zero] at h0
      have hpos := hnorm_pos F hF
      rw [h0, hn1_0] at hpos
      norm_num at hpos
    · apply hs1
      refine Finset.mem_image.mpr ⟨F, hF, ?_⟩
      field_simp [hn1_0]
      linarith
  let dir : Fin 2 → ℝ := ![1, s]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly2] at hev
    have hp0_eq : (fun i : Fin 2 => p0 i + 0 * dir i) = p0 := by ext i; ring
    rw [hp0_eq] at hev
    exact hp0P hev
  let tval : Finset ℂ → ℝ := fun F => r F / (n0 F + s * n1 F)
  have ht_inj : Set.InjOn tval (QF : Set (Finset ℂ)) := by
    intro F1 hF1 F2 hF2 hxy
    have hF1m : F1 ∈ QF := hF1
    have hF2m : F2 ∈ QF := hF2
    have hd1 : n0 F1 + s * n1 F1 ≠ 0 := hden_nz F1 hF1m
    have hd2 : n0 F2 + s * n1 F2 ≠ 0 := hden_nz F2 hF2m
    have hcross : r F1 * (n0 F2 + s * n1 F2) = r F2 * (n0 F1 + s * n1 F1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r F1 * n1 F2 - r F2 * n1 F1 = 0
    · have hnum : r F2 * n0 F1 - r F1 * n0 F2 = 0 := by
        linear_combination -hcross + s * hcoef
      have hr1_nz : r F1 ≠ 0 := hr_nz F1 hF1m
      obtain ⟨hF1Q, _⟩ := Finset.mem_filter.mp hF1m
      obtain ⟨hF2Q, _⟩ := Finset.mem_filter.mp hF2m
      obtain ⟨hu1, hv1, huv1_ne⟩ := huv_mem F1 hF1m
      obtain ⟨hu2, hv2, huv2_ne⟩ := huv_mem F2 hF2m
      have hon2 : ∀ z : ℂ, n0 F1 * z.re + n1 F1 * z.im = c0 F1 →
          ((vOf F2 - uOf F2) * starRingEnd ℂ (z - uOf F2)).im = 0 := by
        intro z hz
        have hid : r F1 * ((vOf F2 - uOf F2).im * (z - uOf F2).re -
            (vOf F2 - uOf F2).re * (z - uOf F2).im) = 0 := by
          have hz' : n0 F1 * z.re + n1 F1 * z.im - c0 F1 = 0 := by linarith
          dsimp [r, c0, n0, n1] at hcoef hnum hz' ⊢
          linear_combination (z.re - p0 0) * hnum - (z.im - p0 1) * hcoef -
            (-((vOf F2).im - (uOf F2).im) * (uOf F2).re +
             ((vOf F2).re - (uOf F2).re) * (uOf F2).im -
             (-((vOf F2).im - (uOf F2).im) * p0 0 +
              ((vOf F2).re - (uOf F2).re) * p0 1)) * hz'
        have hdet := (mul_eq_zero.mp hid).resolve_left hr1_nz
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        linarith
      have hu1_on : n0 F1 * (uOf F1).re + n1 F1 * (uOf F1).im = c0 F1 := rfl
      have hv1_on : n0 F1 * (vOf F1).re + n1 F1 * (vOf F1).im = c0 F1 := by
        dsimp [n0, n1, c0]
        ring
      have hmem_F2 : ∀ w ∈ W, n0 F1 * w.re + n1 F1 * w.im = c0 F1 → w ∈ F2 := by
        intro w hwW hwon
        by_contra hwnot
        let G : Finset ℂ := insert w F2
        have hGW : G ⊆ W := Finset.insert_subset hwW (hQ F2 hF2Q).1
        have hGcard : G.card = 5 := by
          rw [Finset.card_insert_of_notMem hwnot, (hQ F2 hF2Q).2.1]
        apply h5 G hGW hGcard
        have hparam : ∀ z ∈ G, ∃ t : ℝ, z = uOf F2 + (t : ℂ) * (vOf F2 - uOf F2) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzw | hzF2
          · rw [hzw]; exact ⟨_, (complex_real_line_param huv2_ne (hon2 w hwon)).2⟩
          · exact ⟨_, (complex_real_line_param huv2_ne
              ((hQ F2 hF2Q).2.2 (uOf F2) hu2 (vOf F2) hv2 z hzF2)).2⟩
        intro a ha b hb c hc
        obtain ⟨ta, rfl⟩ := hparam a ha
        obtain ⟨tb, rfl⟩ := hparam b hb
        obtain ⟨tc, rfl⟩ := hparam c hc
        have hba : (uOf F2 + (tb : ℂ) * (vOf F2 - uOf F2)) -
            (uOf F2 + (ta : ℂ) * (vOf F2 - uOf F2)) =
            ((tb - ta : ℝ) : ℂ) * (vOf F2 - uOf F2) := by push_cast; ring
        have hca : (uOf F2 + (tc : ℂ) * (vOf F2 - uOf F2)) -
            (uOf F2 + (ta : ℂ) * (vOf F2 - uOf F2)) =
            ((tc - ta : ℝ) : ℂ) * (vOf F2 - uOf F2) := by push_cast; ring
        rw [hba, hca, map_mul, Complex.conj_ofReal]
        have hmul : (((tb - ta : ℝ) : ℂ) * (vOf F2 - uOf F2)) *
            (((tc - ta : ℝ) : ℂ) * starRingEnd ℂ (vOf F2 - uOf F2)) =
            ((((tb - ta) * (tc - ta) : ℝ) : ℂ)) *
              ((vOf F2 - uOf F2) * starRingEnd ℂ (vOf F2 - uOf F2)) := by push_cast; ring
        rw [hmul, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero]
        have hnorm_im : ((vOf F2 - uOf F2) * starRingEnd ℂ (vOf F2 - uOf F2)).im = 0 := by
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        rw [hnorm_im, mul_zero]
      exact complex_quad_unique_of_two_pts h5
        (hQ F1 hF1Q).1 (hQ F1 hF1Q).2.1 (hQ F1 hF1Q).2.2
        (hQ F2 hF2Q).1 (hQ F2 hF2Q).2.1 (hQ F2 hF2Q).2.2
        huv1_ne hu1 hv1
        (hmem_F2 (uOf F1) ((hQ F1 hF1Q).1 hu1) hu1_on)
        (hmem_F2 (vOf F1) ((hQ F1 hF1Q).1 hv1) hv1_on)
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(F1, F2), Finset.mem_product.mpr ⟨hF1m, hF2m⟩, ?_⟩
      field_simp [hcoef]
      linear_combination -hcross
  let R : Finset ℝ := QF.image tval
  have hR_card : R.card = QF.card := Finset.card_image_of_injOn ht_inj
  have hR_sub : R.val ⊆ h.roots := by
    intro t ht
    obtain ⟨F, hFQF, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly2]
    have hon : n0 F * (p0 0 + tval F * dir 0) + n1 F * (p0 1 + tval F * dir 1) = c0 F := by
      have hden := hden_nz F hFQF
      simp only [dir, Matrix.cons_val_zero, Matrix.cons_val_one, tval, r]
      have hmul : (c0 F - (n0 F * p0 0 + n1 F * p0 1)) / (n0 F + s * n1 F) * (n0 F + s * n1 F) =
          c0 F - (n0 F * p0 0 + n1 F * p0 1) := div_mul_cancel₀ _ hden
      linear_combination hmul
    exact hline_van F hFQF _ hon
  have hle : R.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly2_le P p0 dir).trans hd
  change QF.card ≤ 3
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11.H2 := by
  intro h1 h2 η hη
  obtain ⟨ρ, hρ, hreg⟩ := h1 η hη
  obtain ⟨N1, hsparse⟩ := h2 ρ hρ
  obtain ⟨K, hK⟩ := exists_nat_gt ((N1 : ℝ) / ρ)
  refine ⟨max K 1, ?_⟩
  intro Z Q hZcard hZ5 hQcr _hdeg
  by_contra! hQdense
  have hK_le : K ≤ Z.card := (le_max_left K 1).trans hZcard
  have h1_le : 1 ≤ Z.card := (le_max_right K 1).trans hZcard
  obtain ⟨Z0, Z1, Z2, Z3, Q', h0Z, h1Z, h2Z, h3Z, hQ'Q,
    hd01, hd02, hd03, hd12, hd13, hd23, hQ'dense, hQ'rb, hQ'deg⟩ :=
    hreg Z Q (fun F hF => ⟨(hQcr F hF).1, (hQcr F hF).2.1⟩) hQdense
  let W : Finset ℂ := Z0 ∪ Z1 ∪ Z2 ∪ Z3
  have hW_sub : W ⊆ Z := by
    intro z hz
    simp only [W, Finset.mem_union] at hz
    rcases hz with ((h | h) | h) | h
    · exact h0Z h
    · exact h1Z h
    · exact h2Z h
    · exact h3Z h
  have hW_le_Z : (W.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_le_card hW_sub
  have hZpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast (show 0 < Z.card by omega)
  have hW5 : ∀ F : Finset ℂ, F ⊆ W → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) :=
    fun F hFW => hZ5 F (hFW.trans hW_sub)
  have hQ'_W : ∀ F ∈ Q', F ⊆ W ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0 :=
    fun F hF => ⟨(hQ'rb F hF).1, (hQcr F (hQ'Q hF)).2.1, (hQcr F (hQ'Q hF)).2.2.1⟩
  have hpart_ex : ∀ {X F : Finset ℂ}, (F ∩ X).card = 1 → ∃ z ∈ X, z ∈ F := by
    intro X F hc1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
    have hzm : z ∈ F ∩ X := by rw [hz]; exact Finset.mem_singleton_self z
    exact ⟨z, (Finset.mem_inter.mp hzm).2, (Finset.mem_inter.mp hzm).1⟩
  have hpart_lb : ∀ {X Y : Finset ℂ}, Disjoint X Y → Y ⊆ Z →
      (∀ F ∈ Q', (F ∩ X).card = 1 ∧ (F ∩ Y).card = 1) →
      ρ * (Z.card : ℝ) ≤ X.card := by
    intro X Y hXY hYZ hXYF
    have hprod : Q'.card ≤ X.card * Y.card :=
      complex_card_le_prod_parts hXY hW5 hQ'_W
        (fun F hF => ⟨hpart_ex (hXYF F hF).1, hpart_ex (hXYF F hF).2⟩)
    have hprod2 : Q'.card ≤ X.card * Z.card :=
      hprod.trans (Nat.mul_le_mul_left X.card (Finset.card_le_card hYZ))
    have hreal : (Q'.card : ℝ) ≤ (X.card : ℝ) * (Z.card : ℝ) := by exact_mod_cast hprod2
    have hmul : (ρ * (Z.card : ℝ)) * (Z.card : ℝ) ≤ (X.card : ℝ) * (Z.card : ℝ) := by
      have hsq : (ρ * (Z.card : ℝ)) * (Z.card : ℝ) = ρ * (Z.card : ℝ) ^ 2 := by ring
      rw [hsq]
      exact hQ'dense.trans hreal
    exact le_of_mul_le_mul_right hmul hZpos
  have hZ0_lb : ρ * (Z.card : ℝ) ≤ Z0.card :=
    hpart_lb hd01 h1Z fun F hF => ⟨(hQ'rb F hF).2.1, (hQ'rb F hF).2.2.1⟩
  have hZ1_lb : ρ * (Z.card : ℝ) ≤ Z1.card :=
    hpart_lb hd01.symm h0Z fun F hF => ⟨(hQ'rb F hF).2.2.1, (hQ'rb F hF).2.1⟩
  have hZ2_lb : ρ * (Z.card : ℝ) ≤ Z2.card :=
    hpart_lb hd02.symm h0Z fun F hF => ⟨(hQ'rb F hF).2.2.2.1, (hQ'rb F hF).2.1⟩
  have hZ3_lb : ρ * (Z.card : ℝ) ≤ Z3.card :=
    hpart_lb hd03.symm h0Z fun F hF => ⟨(hQ'rb F hF).2.2.2.2, (hQ'rb F hF).2.1⟩
  have hW_lb : ρ * (Z.card : ℝ) ≤ W.card := by
    have h0W : Z0 ⊆ W := by intro z hz; simp [W, hz]
    exact hZ0_lb.trans (by exact_mod_cast Finset.card_le_card h0W)
  have hN1_le_W : N1 ≤ W.card := by
    have hlt : (N1 : ℝ) < (K : ℝ) * ρ := (div_lt_iff₀ hρ).mp hK
    have hKZ : (K : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hK_le
    have hNW : (N1 : ℝ) ≤ (W.card : ℝ) :=
      le_trans hlt.le (le_trans (mul_le_mul_of_nonneg_right hKZ hρ.le) (by rw [mul_comm]; exact hW_lb))
    exact_mod_cast hNW
  have hpack_W : 12 * Q'.card ≤ W.card * (W.card - 1) := complex_pair_packing hW5 hQ'_W
  have hZ0_W : ρ * (W.card : ℝ) ≤ Z0.card := (mul_le_mul_of_nonneg_left hW_le_Z hρ.le).trans hZ0_lb
  have hZ1_W : ρ * (W.card : ℝ) ≤ Z1.card := (mul_le_mul_of_nonneg_left hW_le_Z hρ.le).trans hZ1_lb
  have hZ2_W : ρ * (W.card : ℝ) ≤ Z2.card := (mul_le_mul_of_nonneg_left hW_le_Z hρ.le).trans hZ2_lb
  have hZ3_W : ρ * (W.card : ℝ) ≤ Z3.card := (mul_le_mul_of_nonneg_left hW_le_Z hρ.le).trans hZ3_lb
  have hQ'_full : ∀ F ∈ Q', F ⊆ W ∧ F.card = 4 ∧
      (F ∩ Z0).card = 1 ∧ (F ∩ Z1).card = 1 ∧ (F ∩ Z2).card = 1 ∧ (F ∩ Z3).card = 1 ∧
      (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
      ∀ z0 ∈ F, ∀ z1 ∈ F, ∀ z2 ∈ F, ∀ z3 ∈ F,
        z0 ≠ z1 → z0 ≠ z2 → z0 ≠ z3 → z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
        let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
        cr.im = 0 ∧ cr ≠ 0 ∧ cr ≠ 1 := by
    intro F hF
    obtain ⟨hFW, hc0, hc1, hc2, hc3⟩ := hQ'rb F hF
    have hcr := hQcr F (hQ'Q hF)
    exact ⟨hFW, hcr.2.1, hc0, hc1, hc2, hc3, hcr.2.2.1, hcr.2.2.2⟩
  have hdeg_W : ∀ z ∈ W, ρ * (W.card : ℝ) ≤ (Q'.filter (fun F => z ∈ F)).card :=
    fun z hz => (mul_le_mul_of_nonneg_left hW_le_Z hρ.le).trans (hQ'deg z hz)
  have hcubic_W : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
      (Q'.filter (fun F => ∀ z ∈ F, MvPolynomial.eval ![z.re, z.im] P = 0)).card ≤ 3 :=
    fun P hP0 hPdeg => complex_quad_le_three_of_deg_le_three hW5 hQ'_W hP0 hPdeg
  have hlt := hsparse Z0 Z1 Z2 Z3 Q' hN1_le_W
    hd01 hd02 hd03 hd12 hd13 hd23 hW5 hpack_W
    hZ0_W hZ1_W hZ2_W hZ3_W hQ'_full hdeg_W hcubic_W
  have hWsq_le : ρ * (W.card : ℝ) ^ 2 ≤ ρ * (Z.card : ℝ) ^ 2 := by gcongr
  linarith

end OMA.R_Erdos101_erdos_101_R11_H2_R3
