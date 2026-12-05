import OMAReductions.R_Erdos101_erdos_101_R12
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Tactic

/-!
# Convex-Order-Respecting 4-Web Extraction and Cubic Curve Exclusion for `Erdos101.R12.H2`

We reduce `OMA.R_Erdos101_erdos_101_R12.H2` (subquadratic sparsity of minimum-degree five-free,
`C_4`-free, canonically convex-ordered four-tuple linear spaces `(S, Q)` in `ℝ²`) by proving
three unconditional geometric and algebraic results inside this reduction:

1. **Disjoint-part product bound and Steiner pair-packing (`ordered_quad_card_le_prod_parts`,
   `ordered_quad_pair_packing`)**: Using `C_4`-freeness (`2 ≤ |B(q) ∩ B(r)| → q = r`), any two
   disjoint parts `X, Y ⊆ S` bound the number of quadruples hitting `X` and `Y` by `|X| * |Y|`,
   and the `12` ordered pairs inside each `q ∈ Q` pack disjointly into `S.offDiag`, yielding
   `12 * Q.card ≤ S.card * (S.card - 1)`.
2. **Global affine-line vanishing from convex barycentric coordinates (`ordered_quad_vanish_line`)**:
   Every `q = (p0, p1, p2, p3) ∈ Q` places `p0, p1, p2, p3` at the four strictly ordered
   barycentric parameters `0 < t1 < t2 < 1` along `p0 + t • (p3 - p0)`. Hence any polynomial
   `F ∈ ℝ[X, Y]` of total degree `≤ 3` vanishing at `p0, p1, p2, p3` vanishes identically on
   the entire zero-chirotope line through `p0` and `p3`.
3. **Unconditional cubic curve exclusion (`ordered_quad_le_three_of_deg_le_three`)**:
   Combining `four_block_unique_of_two_common` with a generic transversal line through a non-zero
   point of `F` proves that any nonzero polynomial `F ∈ ℝ[X, Y]` of total degree `≤ 3` vanishes
   on all four points of `q` for at most `3` convex-ordered quadruples `q ∈ Q`.

This splits `OMA.R_Erdos101_erdos_101_R12.H2` into:
- `H1`: convex-order-respecting four-partite minimum-degree 4-web extraction (`q.1 ∈ P0`,
  `q.2.1 ∈ P1`, `q.2.2.1 ∈ P2`, `q.2.2.2 ∈ P3`); and
- `H2`: subquadratic sparsity for convex-order-respecting 4-partite linear spaces equipped with
  linear part sizes, pair-packing, Grassmann-Plücker syzygy, and `deg F ≤ 3` exclusion.
-/

namespace OMA.R_Erdos101_erdos_101_R12_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R12
  (eq_add_proj_smul_of_chirotope_zero four_block_unique_of_two_common)

/-- Convex-order-respecting 4-partite minimum-degree extraction: from any dense family `Q` of
four-tuples in `S` (`η * |S|² ≤ |Q|`), extract four pairwise-disjoint parts `P0, P1, P2, P3 ⊆ S`
and `Q' ⊆ Q` with `ρ * |S|² ≤ |Q'|` such that every `q ∈ Q'` satisfies `q.1 ∈ P0`, `q.2.1 ∈ P1`,
`q.2.2.1 ∈ P2`, `q.2.2.2 ∈ P3`, and every point in `P0 ∪ P1 ∪ P2 ∪ P3` has degree `≥ ρ * |S|`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      (∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) →
      η * (S.card : ℝ) ^ 2 ≤ Q.card →
      ∃ (P0 P1 P2 P3 : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        P0 ⊆ S ∧ P1 ⊆ S ∧ P2 ⊆ S ∧ P3 ⊆ S ∧ Q' ⊆ Q ∧
        Disjoint P0 P1 ∧ Disjoint P0 P2 ∧ Disjoint P0 P3 ∧
        Disjoint P1 P2 ∧ Disjoint P1 P3 ∧ Disjoint P2 P3 ∧
        ρ * (S.card : ℝ) ^ 2 ≤ Q'.card ∧
        (∀ q ∈ Q', q.1 ∈ P0 ∧ q.2.1 ∈ P1 ∧ q.2.2.1 ∈ P2 ∧ q.2.2.2 ∈ P3) ∧
        ∀ p ∈ P0 ∪ P1 ∪ P2 ∪ P3,
          ρ * (S.card : ℝ) ≤
            (Q'.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card

/-- Subquadratic sparsity for convex-order-respecting 4-partite linear spaces equipped with
linear part sizes, pair-packing, Grassmann-Plücker syzygy, and `deg F ≤ 3` exclusion. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ (P0 P1 P2 P3 : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      let U := P0 ∪ P1 ∪ P2 ∪ P3
      N ≤ U.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ G : Finset ℝ², G ⊆ U → G.card = 5 →
        ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)) →
      (∀ o ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
        ((a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0)) *
          ((c 0 - o 0) * (d 1 - o 1) - (c 1 - o 1) * (d 0 - o 0)) -
        ((a 0 - o 0) * (c 1 - o 1) - (a 1 - o 1) * (c 0 - o 0)) *
          ((b 0 - o 0) * (d 1 - o 1) - (b 1 - o 1) * (d 0 - o 0)) +
        ((a 0 - o 0) * (d 1 - o 1) - (a 1 - o 1) * (d 0 - o 0)) *
          ((b 0 - o 0) * (c 1 - o 1) - (b 1 - o 1) * (c 0 - o 0)) = 0) →
      12 * Q.card ≤ U.card * (U.card - 1) →
      ρ * (U.card : ℝ) ≤ P0.card → ρ * (U.card : ℝ) ≤ P1.card →
      ρ * (U.card : ℝ) ≤ P2.card → ρ * (U.card : ℝ) ≤ P3.card →
      (∀ q ∈ Q,
        q.1 ∈ P0 ∧ q.2.1 ∈ P1 ∧ q.2.2.1 ∈ P2 ∧ q.2.2.2 ∈ P3 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
          q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      (∀ p ∈ U, ρ * (U.card : ℝ) ≤
        (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card) →
      (∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
        (Q.filter (fun q =>
          MvPolynomial.eval (fun i => q.1 i) F = 0 ∧
          MvPolynomial.eval (fun i => q.2.1 i) F = 0 ∧
          MvPolynomial.eval (fun i => q.2.2.1 i) F = 0 ∧
          MvPolynomial.eval (fun i => q.2.2.2 i) F = 0)).card ≤ 3) →
      (Q.card : ℝ) < ρ * (U.card : ℝ) ^ 2

lemma quad_block_card {q : ℝ² × ℝ² × ℝ² × ℝ²}
    (hd : q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
          q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) :
    ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).card = 4 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hd
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]
  · simp [h01, h02, h03]

/-- Disjoint parts `X, Y` bound the number of `C_4`-free four-tuples hitting both by `|X| * |Y|`. -/
lemma ordered_quad_card_le_prod_parts {X Y : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hdisj : Disjoint X Y)
    (huniq : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r)
    (hXY : ∀ q ∈ Q,
      (∃ a ∈ X, a ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²)) ∧
      (∃ b ∈ Y, b ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))) :
    Q.card ≤ X.card * Y.card := by
  have hex : ∀ q ∈ Q, ∃ ab : ℝ² × ℝ², ab.1 ∈ X ∧ ab.2 ∈ Y ∧
      ab.1 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∧
      ab.2 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) := by
    intro q hq
    obtain ⟨⟨a, haX, haq⟩, ⟨b, hbY, hbq⟩⟩ := hXY q hq
    exact ⟨(a, b), haX, hbY, haq, hbq⟩
  choose f hfX hfY hfa hfb using hex
  let g : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ² × ℝ² := fun q => if h : q ∈ Q then f q h else (0, 0)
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
      have hsub : ({(f q1 h1).1, (f q1 h1).2} : Finset ℝ²) ⊆
          ({q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} : Finset ℝ²) ∩
          ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset ℝ²) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hfa q1 h1, hfeq ▸ hfa q2 h2⟩
        · exact Finset.mem_inter.mpr ⟨hfb q1 h1, hfeq ▸ hfb q2 h2⟩
      have hpair : ({(f q1 h1).1, (f q1 h1).2} : Finset ℝ²).card = 2 := Finset.card_pair hne
      have hle_c := Finset.card_le_card hsub
      exact huniq q1 h1 q2 h2 (by omega)
  simpa [Finset.card_product] using hle

/-- Exact Steiner pair-packing bound `12 * |Q| ≤ |U| * (|U| - 1)`. -/
lemma ordered_quad_pair_packing {U : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hqU : ∀ q ∈ Q,
      q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2 ∈ U ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2)
    (huniq : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) :
    12 * Q.card ≤ U.card * (U.card - 1) := by
  let pairsOf : (ℝ² × ℝ² × ℝ² × ℝ²) → Finset (ℝ² × ℝ²) :=
    fun q => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).offDiag
  have hdisj : (Q : Set (ℝ² × ℝ² × ℝ² × ℝ²)).PairwiseDisjoint pairsOf := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun ab hab1 hab2 => ?_
    obtain ⟨h1a, h1b, hab_ne⟩ := Finset.mem_offDiag.mp hab1
    obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp hab2
    have hsub : ({ab.1, ab.2} : Finset ℝ²) ⊆
        ({q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} : Finset ℝ²) ∩
        ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset ℝ²) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1a, h2a⟩
      · exact Finset.mem_inter.mpr ⟨h1b, h2b⟩
    have hp : ({ab.1, ab.2} : Finset ℝ²).card = 2 := Finset.card_pair hab_ne
    have hle_c := Finset.card_le_card hsub
    exact hne (huniq q1 hq1 q2 hq2 (by omega))
  have hcard12 : ∀ q ∈ Q, (pairsOf q).card = 12 := by
    intro q hq
    dsimp [pairsOf]
    have hc4 := quad_block_card (hqU q hq).2.2.2.2
    rw [Finset.offDiag_card, hc4]
  have hsub : Q.biUnion pairsOf ⊆ U.offDiag := by
    intro ab hab
    obtain ⟨q, hq, habq⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp habq
    obtain ⟨h0, h1, h2, h3, _⟩ := hqU q hq
    have haU : ab.1 ∈ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h | h | h <;> (rw [h]; assumption)
    have hbU : ab.2 ∈ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h | h <;> (rw [h]; assumption)
    exact Finset.mem_offDiag.mpr ⟨haU, hbU, hne⟩
  calc
    12 * Q.card = ∑ q ∈ Q, (pairsOf q).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Q.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.offDiag.card := Finset.card_le_card hsub
    _ = U.card * U.card - U.card := U.offDiag_card
    _ = U.card * (U.card - 1) := (Nat.mul_sub_one U.card U.card).symm

lemma eval_line_poly (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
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

lemma natDegree_line_poly_le (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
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

/-- Any polynomial of total degree `≤ 3` vanishing at a canonically convex-ordered quadruple
`q = (p0, p1, p2, p3)` vanishes identically on the zero-chirotope line through `q.1` and `q.2.2.2`. -/
lemma ordered_quad_vanish_line {q : ℝ² × ℝ² × ℝ² × ℝ²}
    (h03 : q.1 ≠ q.2.2.2)
    {t1 t2 : ℝ} (ht1 : 0 < t1) (ht12 : t1 < t2) (ht2 : t2 < 1)
    (hp1 : q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2)
    (hp2 : q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2)
    {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 3)
    (hvan : MvPolynomial.eval (fun i => q.1 i) F = 0 ∧
            MvPolynomial.eval (fun i => q.2.1 i) F = 0 ∧
            MvPolynomial.eval (fun i => q.2.2.1 i) F = 0 ∧
            MvPolynomial.eval (fun i => q.2.2.2 i) F = 0) :
    ∀ x : ℝ², (q.2.2.2 0 - q.1 0) * (x 1 - q.1 1) - (q.2.2.2 1 - q.1 1) * (x 0 - q.1 0) = 0 →
      MvPolynomial.eval (fun i => x i) F = 0 := by
  let v : ℝ² := q.2.2.2 - q.1
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (q.1 i) + Polynomial.C (v i) * Polynomial.X) F
  have hpt : ∀ t : ℝ, q.1 + t • v = (1 - t) • q.1 + t • q.2.2.2 := by
    intro t
    ext i
    simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hg_zero : g = 0 := by
    by_contra hg0
    let R : Finset ℝ := {0, t1, t2, 1}
    have hR_card : R.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ne_of_lt ht2]
      · simp [ne_of_lt ht12, ne_of_lt (ht12.trans ht2)]
      · simp [ne_of_lt ht1, ne_of_lt (ht1.trans ht12), ne_of_lt ((ht1.trans ht12).trans ht2)]
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly]
      simp only [R, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | ht_eq | ht_eq | rfl
      · simpa using hvan.1
      · rw [ht_eq, hpt t1, ← hp1]; exact hvan.2.1
      · rw [ht_eq, hpt t2, ← hp2]; exact hvan.2.2.1
      · have h1 : q.1 + (1 : ℝ) • v = q.2.2.2 := by
          rw [hpt 1]; simp
        rw [h1]; exact hvan.2.2.2
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le F q.1 v).trans hd
    omega
  intro x hdet
  have hrec := (eq_add_proj_smul_of_chirotope_zero h03 hdet).2
  set tx : ℝ := ((x 0 - q.1 0) * (q.2.2.2 - q.1) 0 + (x 1 - q.1 1) * (q.2.2.2 - q.1) 1) /
    (((q.2.2.2 - q.1) 0) ^ 2 + ((q.2.2.2 - q.1) 1) ^ 2)
  have hx_eq : x = q.1 + tx • v := hrec
  have hev : g.eval tx = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hx_eq, ← eval_line_poly F q.1 v tx]
  exact hev

lemma quad_collinear {q : ℝ² × ℝ² × ℝ² × ℝ²}
    {t1 t2 : ℝ}
    (hp1 : q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2)
    (hp2 : q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) :
    ∀ a ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²),
    ∀ b ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²),
    ∀ c ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²),
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  have hparam : ∀ x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²),
      ∃ t : ℝ, x = (1 - t) • q.1 + t • q.2.2.2 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨t1, hp1⟩
    · exact ⟨t2, hp2⟩
    · exact ⟨1, by simp⟩
  intro a ha b hb c hc
  obtain ⟨ta, rfl⟩ := hparam a ha
  obtain ⟨tb, rfl⟩ := hparam b hb
  obtain ⟨tc, rfl⟩ := hparam c hc
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Any nonzero polynomial `F ∈ ℝ[X, Y]` of total degree `≤ 3` vanishes on all four points of `q`
for at most `3` convex-ordered quadruples `q ∈ Q`. -/
lemma ordered_quad_le_three_of_deg_le_three {U : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (h5 : ∀ G : Finset ℝ², G ⊆ U → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
        (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0))
    (hqU : ∀ q ∈ Q,
      q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2 ∈ U ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
        q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
        q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2)
    (huniq : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r)
    {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) (hd : F.totalDegree ≤ 3) :
    (Q.filter (fun q =>
      MvPolynomial.eval (fun i => q.1 i) F = 0 ∧
      MvPolynomial.eval (fun i => q.2.1 i) F = 0 ∧
      MvPolynomial.eval (fun i => q.2.2.1 i) F = 0 ∧
      MvPolynomial.eval (fun i => q.2.2.2 i) F = 0)).card ≤ 3 := by
  let QF := Q.filter (fun q =>
    MvPolynomial.eval (fun i => q.1 i) F = 0 ∧
    MvPolynomial.eval (fun i => q.2.1 i) F = 0 ∧
    MvPolynomial.eval (fun i => q.2.2.1 i) F = 0 ∧
    MvPolynomial.eval (fun i => q.2.2.2 i) F = 0)
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) F ≠ 0 := by
    by_contra! hall
    apply hF
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall (WithLp.toLp 2 x)
  obtain ⟨p0, hp0F⟩ := hp0_ex
  let n0 : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ := fun q => -(q.2.2.2 1 - q.1 1)
  let n1 : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ := fun q => q.2.2.2 0 - q.1 0
  let c0 : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ := fun q => n0 q * q.1 0 + n1 q * q.1 1
  let r : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ := fun q => c0 q - (n0 q * p0 0 + n1 q * p0 1)
  have hline_van : ∀ q ∈ QF, ∀ x : ℝ², n0 q * x 0 + n1 q * x 1 = c0 q →
      MvPolynomial.eval (fun i => x i) F = 0 := by
    intro q hq x hx
    obtain ⟨hqQ, hqvan⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, _, _, _, _, _, h03, _, _, _, t1, t2, ht1, ht12, ht2, hp1, hp2⟩ := hqU q hqQ
    have hdet : (q.2.2.2 0 - q.1 0) * (x 1 - q.1 1) - (q.2.2.2 1 - q.1 1) * (x 0 - q.1 0) = 0 := by
      dsimp [n0, n1, c0] at hx
      linarith
    exact ordered_quad_vanish_line h03 ht1 ht12 ht2 hp1 hp2 hd hqvan x hdet
  have hr_nz : ∀ q ∈ QF, r q ≠ 0 := by
    intro q hq hr0
    have hx : n0 q * p0 0 + n1 q * p0 1 = c0 q := by dsimp [r] at hr0; linarith
    exact hp0F (hline_van q hq p0 hx)
  have hnorm_pos : ∀ q ∈ QF, 0 < (n0 q) ^ 2 + (n1 q) ^ 2 := by
    intro q hq
    obtain ⟨hqQ, _⟩ := Finset.mem_filter.mp hq
    have h03 := (hqU q hqQ).2.2.2.2.2.2.1
    by_contra! hle
    have hz0 : n0 q = 0 := by nlinarith [sq_nonneg (n0 q), sq_nonneg (n1 q)]
    have hz1 : n1 q = 0 := by nlinarith [sq_nonneg (n0 q), sq_nonneg (n1 q)]
    apply h03
    ext i
    fin_cases i
    · change q.1 0 = q.2.2.2 0; dsimp [n1] at hz1; linarith
    · change q.1 1 = q.2.2.2 1; dsimp [n0] at hz0; linarith
  let bad1 : Finset ℝ := QF.image (fun q => -n0 q / n1 q)
  let bad2 : Finset ℝ := (QF ×ˢ QF).image (fun qq =>
    (r qq.2 * n0 qq.1 - r qq.1 * n0 qq.2) / (r qq.1 * n1 qq.2 - r qq.2 * n1 qq.1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ q ∈ QF, n0 q + s * n1 q ≠ 0 := by
    intro q hq h0
    by_cases hn1_0 : n1 q = 0
    · rw [hn1_0, mul_zero, add_zero] at h0
      have hpos := hnorm_pos q hq
      rw [h0, hn1_0] at hpos
      norm_num at hpos
    · apply hs1
      refine Finset.mem_image.mpr ⟨q, hq, ?_⟩
      field_simp [hn1_0]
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
  let tval : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ := fun q => r q / (n0 q + s * n1 q)
  have ht_inj : Set.InjOn tval (QF : Set (ℝ² × ℝ² × ℝ² × ℝ²)) := by
    intro q1 hq1 q2 hq2 hxy
    have hd1 : n0 q1 + s * n1 q1 ≠ 0 := hden_nz q1 hq1
    have hd2 : n0 q2 + s * n1 q2 ≠ 0 := hden_nz q2 hq2
    have hcross : r q1 * (n0 q2 + s * n1 q2) = r q2 * (n0 q1 + s * n1 q1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r q1 * n1 q2 - r q2 * n1 q1 = 0
    · have hnum : r q2 * n0 q1 - r q1 * n0 q2 = 0 := by
        linear_combination -hcross + s * hcoef
      have hr1_nz : r q1 ≠ 0 := hr_nz q1 hq1
      obtain ⟨hq1Q, _⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2Q, _⟩ := Finset.mem_filter.mp hq2
      obtain ⟨h10U, h11U, h12U, h13U, h1d01, h1d02, h1d03, h1d12, h1d13, h1d23,
        t1a, t2a, _, _, _, hp1a, hp2a⟩ := hqU q1 hq1Q
      obtain ⟨h20U, h21U, h22U, h23U, h2d01, h2d02, h2d03, h2d12, h2d13, h2d23,
        t1b, t2b, _, _, _, hp1b, hp2b⟩ := hqU q2 hq2Q
      have hon2 : ∀ x : ℝ², n0 q1 * x 0 + n1 q1 * x 1 = c0 q1 →
          (q2.2.2.2 0 - q2.1 0) * (x 1 - q2.1 1) - (q2.2.2.2 1 - q2.1 1) * (x 0 - q2.1 0) = 0 := by
        intro x hx
        have hid : r q1 * ((q2.2.2.2 0 - q2.1 0) * (x 1 - q2.1 1) -
            (q2.2.2.2 1 - q2.1 1) * (x 0 - q2.1 0)) = 0 := by
          have hx' : n0 q1 * x 0 + n1 q1 * x 1 - c0 q1 = 0 := by linarith
          dsimp [r, c0, n0, n1] at hcoef hnum hx' ⊢
          linear_combination -(x 0 - p0 0) * hnum + (x 1 - p0 1) * hcoef +
            (-(q2.2.2.2 1 - q2.1 1) * q2.1 0 + (q2.2.2.2 0 - q2.1 0) * q2.1 1 -
             (-(q2.2.2.2 1 - q2.1 1) * p0 0 + (q2.2.2.2 0 - q2.1 0) * p0 1)) * hx'
        exact (mul_eq_zero.mp hid).resolve_left hr1_nz
      have hq1_0_on : n0 q1 * q1.1 0 + n1 q1 * q1.1 1 = c0 q1 := rfl
      have hq1_3_on : n0 q1 * q1.2.2.2 0 + n1 q1 * q1.2.2.2 1 = c0 q1 := by
        dsimp [n0, n1, c0]; ring
      let B2 : Finset ℝ² := {q2.1, q2.2.1, q2.2.2.1, q2.2.2.2}
      have hB2U : B2 ⊆ U := by
        intro x hx
        simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hB2card : B2.card = 4 :=
        quad_block_card ⟨h2d01, h2d02, h2d03, h2d12, h2d13, h2d23⟩
      have hmem_B2 : ∀ w ∈ U, n0 q1 * w 0 + n1 q1 * w 1 = c0 q1 → w ∈ B2 := by
        intro w hwU hwon
        by_contra hwnot
        let G : Finset ℝ² := insert w B2
        have hGU : G ⊆ U := Finset.insert_subset hwU hB2U
        have hGcard : G.card = 5 := by rw [Finset.card_insert_of_notMem hwnot, hB2card]
        apply h5 G hGU hGcard
        have hparam : ∀ z ∈ G, ∃ t : ℝ, z = q2.1 + t • (q2.2.2.2 - q2.1) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzw | hzB2
          · rw [hzw]; exact ⟨_, (eq_add_proj_smul_of_chirotope_zero h2d03 (hon2 w hwon)).2⟩
          · have hcol := quad_collinear hp1b hp2b q2.1 (by simp) q2.2.2.2 (by simp) z hzB2
            exact ⟨_, (eq_add_proj_smul_of_chirotope_zero h2d03 hcol).2⟩
        intro a ha b hb c hc
        obtain ⟨ta, rfl⟩ := hparam a ha
        obtain ⟨tb, rfl⟩ := hparam b hb
        obtain ⟨tc, rfl⟩ := hparam c hc
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      have hu2 : q1.1 ∈ B2 := hmem_B2 q1.1 h10U hq1_0_on
      have hv2 : q1.2.2.2 ∈ B2 := hmem_B2 q1.2.2.2 h13U hq1_3_on
      have hsub2 : ({q1.1, q1.2.2.2} : Finset ℝ²) ⊆
          ({q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} : Finset ℝ²) ∩ B2 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by simp, hu2⟩
        · exact Finset.mem_inter.mpr ⟨by simp, hv2⟩
      have hp : ({q1.1, q1.2.2.2} : Finset ℝ²).card = 2 := Finset.card_pair h1d03
      have hle_c := Finset.card_le_card hsub2
      dsimp [B2] at hle_c
      exact huniq q1 hq1Q q2 hq2Q (by omega)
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
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    have hinc : n0 q * (p0 + tval q • v) 0 + n1 q * (p0 + tval q • v) 1 = c0 q := by
      have hden := hden_nz q hqQF
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, tval, r]
      have hmul : (c0 q - (n0 q * p0 0 + n1 q * p0 1)) / (n0 q + s * n1 q) * (n0 q + s * n1 q) =
          c0 q - (n0 q * p0 0 + n1 q * p0 1) := div_mul_cancel₀ _ hden
      linear_combination hmul
    exact hline_van q hqQF _ hinc
  have hle : R.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_le F p0 v).trans hd
  change QF.card ≤ 3
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12.H2 := by
  intro h1 h2 η hη
  obtain ⟨ρ, hρ, hreg⟩ := h1 η hη
  obtain ⟨N1, hsparse⟩ := h2 ρ hρ
  obtain ⟨K, hK⟩ := exists_nat_gt ((N1 : ℝ) / ρ)
  refine ⟨max K 1, ?_⟩
  intro S Q hScard h5 hGP hQord hQuniq _hdeg
  by_contra! hQdense
  have hK_le : K ≤ S.card := (le_max_left K 1).trans hScard
  have h1_le : 1 ≤ S.card := (le_max_right K 1).trans hScard
  have hQdist : ∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro q hq
    obtain ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23, _⟩ := hQord q hq
    exact ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
  obtain ⟨P0, P1, P2, P3, Q', h0S, h1S, h2S, h3S, hQ'Q,
    hd01, hd02, hd03, hd12, hd13, hd23, hQ'dense, hQ'part, hQ'deg⟩ :=
    hreg S Q hQdist hQdense
  let U : Finset ℝ² := P0 ∪ P1 ∪ P2 ∪ P3
  have hU_sub : U ⊆ S := by
    intro p hp
    simp only [U, Finset.mem_union] at hp
    rcases hp with ((h | h) | h) | h
    · exact h0S h
    · exact h1S h
    · exact h2S h
    · exact h3S h
  have hU_le_S : (U.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hU_sub
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hQ'uniq : ∀ q ∈ Q', ∀ r ∈ Q',
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r :=
    fun q hq r hr => hQuniq q (hQ'Q hq) r (hQ'Q hr)
  have hpart_lb : ∀ {X Y : Finset ℝ²}, Disjoint X Y → Y ⊆ S →
      (∀ q ∈ Q',
        (∃ a ∈ X, a ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²)) ∧
        (∃ b ∈ Y, b ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))) →
      ρ * (S.card : ℝ) ≤ X.card := by
    intro X Y hXY hYS hXYq
    have hprod : Q'.card ≤ X.card * Y.card := ordered_quad_card_le_prod_parts hXY hQ'uniq hXYq
    have hprod2 : Q'.card ≤ X.card * S.card :=
      hprod.trans (Nat.mul_le_mul_left X.card (Finset.card_le_card hYS))
    have hreal : (Q'.card : ℝ) ≤ (X.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hprod2
    have hmul : (ρ * (S.card : ℝ)) * (S.card : ℝ) ≤ (X.card : ℝ) * (S.card : ℝ) := by
      have hsq : (ρ * (S.card : ℝ)) * (S.card : ℝ) = ρ * (S.card : ℝ) ^ 2 := by ring
      rw [hsq]
      exact hQ'dense.trans hreal
    exact le_of_mul_le_mul_right hmul hSpos
  have hP0_lb : ρ * (S.card : ℝ) ≤ P0.card :=
    hpart_lb hd01 h1S fun q hq =>
      ⟨⟨q.1, (hQ'part q hq).1, by simp⟩, ⟨q.2.1, (hQ'part q hq).2.1, by simp⟩⟩
  have hP1_lb : ρ * (S.card : ℝ) ≤ P1.card :=
    hpart_lb hd01.symm h0S fun q hq =>
      ⟨⟨q.2.1, (hQ'part q hq).2.1, by simp⟩, ⟨q.1, (hQ'part q hq).1, by simp⟩⟩
  have hP2_lb : ρ * (S.card : ℝ) ≤ P2.card :=
    hpart_lb hd02.symm h0S fun q hq =>
      ⟨⟨q.2.2.1, (hQ'part q hq).2.2.1, by simp⟩, ⟨q.1, (hQ'part q hq).1, by simp⟩⟩
  have hP3_lb : ρ * (S.card : ℝ) ≤ P3.card :=
    hpart_lb hd03.symm h0S fun q hq =>
      ⟨⟨q.2.2.2, (hQ'part q hq).2.2.2, by simp⟩, ⟨q.1, (hQ'part q hq).1, by simp⟩⟩
  have hU_lb : ρ * (S.card : ℝ) ≤ U.card := by
    have h0U : P0 ⊆ U := by intro p hp; simp [U, hp]
    exact hP0_lb.trans (by exact_mod_cast Finset.card_le_card h0U)
  have hN1_le_U : N1 ≤ U.card := by
    have hlt : (N1 : ℝ) < (K : ℝ) * ρ := (div_lt_iff₀ hρ).mp hK
    have hKS : (K : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hK_le
    have hNU : (N1 : ℝ) ≤ (U.card : ℝ) :=
      le_trans hlt.le (le_trans (mul_le_mul_of_nonneg_right hKS hρ.le) (by rw [mul_comm]; exact hU_lb))
    exact_mod_cast hNU
  have hU_5 : ∀ G : Finset ℝ², G ⊆ U → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
        (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) :=
    fun G hGU => h5 G (hGU.trans hU_sub)
  have hU_GP : ∀ o ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
      ((a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0)) *
        ((c 0 - o 0) * (d 1 - o 1) - (c 1 - o 1) * (d 0 - o 0)) -
      ((a 0 - o 0) * (c 1 - o 1) - (a 1 - o 1) * (c 0 - o 0)) *
        ((b 0 - o 0) * (d 1 - o 1) - (b 1 - o 1) * (d 0 - o 0)) +
      ((a 0 - o 0) * (d 1 - o 1) - (a 1 - o 1) * (d 0 - o 0)) *
        ((b 0 - o 0) * (c 1 - o 1) - (b 1 - o 1) * (c 0 - o 0)) = 0 :=
    fun o ho a ha b hb c hc d hd =>
      hGP o (hU_sub ho) a (hU_sub ha) b (hU_sub hb) c (hU_sub hc) d (hU_sub hd)
  have hQ'_in_U : ∀ q ∈ Q',
      q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2 ∈ U ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
        q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
        q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2 := by
    intro q hq
    obtain ⟨hp0, hp1, hp2, hp3⟩ := hQ'part q hq
    obtain ⟨_, _, _, _, d01, d02, d03, d12, d13, d23, hbary⟩ := hQord q (hQ'Q hq)
    exact ⟨by simp [U, hp0], by simp [U, hp1], by simp [U, hp2], by simp [U, hp3],
      d01, d02, d03, d12, d13, d23, hbary⟩
  have hpack_U : 12 * Q'.card ≤ U.card * (U.card - 1) :=
    ordered_quad_pair_packing
      (fun q hq => by
        obtain ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23, _⟩ := hQ'_in_U q hq
        exact ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩)
      hQ'uniq
  have hP0_U : ρ * (U.card : ℝ) ≤ P0.card := (mul_le_mul_of_nonneg_left hU_le_S hρ.le).trans hP0_lb
  have hP1_U : ρ * (U.card : ℝ) ≤ P1.card := (mul_le_mul_of_nonneg_left hU_le_S hρ.le).trans hP1_lb
  have hP2_U : ρ * (U.card : ℝ) ≤ P2.card := (mul_le_mul_of_nonneg_left hU_le_S hρ.le).trans hP2_lb
  have hP3_U : ρ * (U.card : ℝ) ≤ P3.card := (mul_le_mul_of_nonneg_left hU_le_S hρ.le).trans hP3_lb
  have hQ'_ord_part : ∀ q ∈ Q',
      q.1 ∈ P0 ∧ q.2.1 ∈ P1 ∧ q.2.2.1 ∈ P2 ∧ q.2.2.2 ∈ P3 ∧
      ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
        q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
        q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2 := by
    intro q hq
    obtain ⟨hp0, hp1, hp2, hp3⟩ := hQ'part q hq
    exact ⟨hp0, hp1, hp2, hp3, (hQord q (hQ'Q hq)).2.2.2.2.2.2.2.2.2.2⟩
  have hdeg_U : ∀ p ∈ U, ρ * (U.card : ℝ) ≤
      (Q'.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card :=
    fun p hp => (mul_le_mul_of_nonneg_left hU_le_S hρ.le).trans (hQ'deg p hp)
  have hcubic_U : ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
      (Q'.filter (fun q =>
        MvPolynomial.eval (fun i => q.1 i) F = 0 ∧
        MvPolynomial.eval (fun i => q.2.1 i) F = 0 ∧
        MvPolynomial.eval (fun i => q.2.2.1 i) F = 0 ∧
        MvPolynomial.eval (fun i => q.2.2.2 i) F = 0)).card ≤ 3 :=
    fun F hF0 hFdeg => ordered_quad_le_three_of_deg_le_three hU_5 hQ'_in_U hQ'uniq hF0 hFdeg
  have hlt := hsparse P0 P1 P2 P3 Q' hN1_le_U
    hd01 hd02 hd03 hd12 hd13 hd23 hU_5 hU_GP hpack_U
    hP0_U hP1_U hP2_U hP3_U hQ'_ord_part hQ'uniq hdeg_U hcubic_U
  have hUsq_le : ρ * (U.card : ℝ) ^ 2 ≤ ρ * (S.card : ℝ) ^ 2 := by gcongr
  linarith

end OMA.R_Erdos101_erdos_101_R12_H2_R3
