import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3

/-!
# Removing the discriminant locus from a family of four-secants

Use the chart x = m y + b. A point p determines the polynomial
b = p₀ - m p₁ in the slope variable. For an exceptional curve P(m,b) of
bidegree at most K, at most K such pencil polynomials are roots of P over
ℝ[m]. Each other pencil contains at most 2K members of the exceptional
family. Counting incidences gives a linear bound, uniformly in P.

H1 asks for a bounded-degree discriminant for the covering components.
H2 asks for the incidence bound just on lines whose restrictions have full
degree and are squarefree. This excludes multiple complex roots as well as
real ones, including tangencies away from the marked set.
-/

-- Credit: @UlteriorAI. The chart, four-point count, and pencil bound are from
-- @ubuwaits's merged Erdos101.erdos_101.R1. The bounded-degree four-secant
-- theorem is Theorem 4.3 of G. Elekes and E. Szabó, On Triple Lines and Cubic Curves.

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4

open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open scoped Classical Polynomial

/-- One polynomial in slope and intercept cuts out all exceptional parameters. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
    (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d) →
    ∃ P : Polynomial (Polynomial ℝ), P ≠ 0 ∧ P.natDegree ≤ K ∧
      (∀ j, (P.coeff j).natDegree ≤ K) ∧ ∀ m b : ℝ,
      P.eval₂ (Polynomial.evalRingHom m) b ≠ 0 → ∀ G ∈ C,
        let f := eval₂Hom Polynomial.C ![Polynomial.C m * Polynomial.X + Polynomial.C b, Polynomial.X] G
        f.natDegree = G.totalDegree ∧ Squarefree f

/-- The remaining incidence estimate on simultaneous full-degree, squarefree sections. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
        (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d) →
        (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
            ∃ m b : ℝ, (∀ p : ℝ², p ∈ L ↔ p 0 = m * p 1 + b) ∧ ∀ G ∈ C,
              let f := eval₂Hom Polynomial.C ![Polynomial.C m * Polynomial.X + Polynomial.C b, Polynomial.X] G
              f.natDegree = G.totalDegree ∧ Squarefree f) →
          12 * A.card ≤ S.card * (S.card - 1) → (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

lemma pencil_injective : Function.Injective (fun p : ℝ² =>
    Polynomial.C (-(p 1)) * Polynomial.X + Polynomial.C (p 0)) := by
  intro p q h
  have h₀ := congrArg (fun f : ℝ[X] => f.eval 0) h
  have h₁ := congrArg (fun f : ℝ[X] => f.eval 1) h
  simp at h₀ h₁
  ext i
  fin_cases i
  · exact h₀
  · change p 1 = q 1
    linarith

lemma degree_eval_affine {K : ℕ} {P : Polynomial (Polynomial ℝ)}
    (hK : P.natDegree ≤ K) (hc : ∀ j, (P.coeff j).natDegree ≤ K)
    {T : ℝ[X]} (hT : T.natDegree ≤ 1) : (P.eval T).natDegree ≤ 2 * K := by
  rw [Polynomial.eval_eq_sum_range]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have hjK : j ≤ K := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hK
  have hpow : (T ^ j).natDegree ≤ j := by
    simpa using Polynomial.natDegree_pow_le_of_le j hT
  exact Polynomial.natDegree_mul_le.trans (by have := hc j; omega)

lemma exceptional_parameters {K : ℕ} {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0)
    (hK : P.natDegree ≤ K) (hc : ∀ j, (P.coeff j).natDegree ≤ K)
    (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hfour : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (m b : AffineSubspace ℝ ℝ² → ℝ)
    (hchart : ∀ L ∈ A, ∀ p : ℝ², p ∈ L ↔ p 0 = m L * p 1 + b L)
    (hzero : ∀ L ∈ A, P.eval₂ (Polynomial.evalRingHom (m L)) (b L) = 0) :
    A.card ≤ K * S.card := by
  let pencil := fun p : ℝ² => Polynomial.C (-(p 1)) * Polynomial.X + Polynomial.C (p 0)
  let E := S.filter fun p => P.eval (pencil p) = 0
  have hE : E.card ≤ K := calc
    E.card ≤ P.roots.toFinset.card := Finset.card_le_card_of_injOn pencil
      (fun p hp => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr
        (Finset.mem_filter.mp hp).2)) pencil_injective.injOn
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ K := P.card_roots'.trans hK
  let lines := fun p : ℝ² => A.filter (fun L => p ∈ L)
  have hregular (p : ℝ²) (hn : P.eval (pencil p) ≠ 0) : (lines p).card ≤ 2 * K := by
    have intercept {L : AffineSubspace ℝ ℝ²} (hL : L ∈ lines p) :
        (pencil p).eval (m L) = b L := by
      obtain ⟨hA, hp⟩ := Finset.mem_filter.mp hL
      have e := (hchart L hA p).mp hp
      simp [pencil]
      linarith
    have root : ∀ L ∈ lines p, m L ∈ (P.eval (pencil p)).roots.toFinset := by
      intro L hL
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hn).mpr
      change Polynomial.evalRingHom (m L) (P.eval (pencil p)) = 0
      rw [← Polynomial.eval₂_at_apply]
      change P.eval₂ (Polynomial.evalRingHom (m L)) ((pencil p).eval (m L)) = 0
      rw [intercept hL]
      exact hzero L (Finset.mem_filter.mp hL).1
    have inj : Set.InjOn m (lines p : Set (AffineSubspace ℝ ℝ²)) := by
      intro L hL M hM eq
      have eb : b L = b M := (intercept hL).symm.trans (by rw [eq]; exact intercept hM)
      ext q
      rw [hchart L (Finset.mem_filter.mp hL).1 q, hchart M (Finset.mem_filter.mp hM).1 q, eq, eb]
    exact (Finset.card_le_card_of_injOn m root inj).trans
      ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (degree_eval_affine hK hc
          (show (pencil p).natDegree ≤ 1 from Polynomial.natDegree_linear_le))))
  have hper (p : ℝ²) (hp : p ∈ S) :
      (lines p).card ≤ 2 * K + (if p ∈ E then S.card else 0) := by
    by_cases he : p ∈ E
    · have := pencil_bound hfour hp
      change 3 * (lines p).card ≤ S.card - 1 at this
      rw [if_pos he]
      omega
    · rw [if_neg he, add_zero]
      exact hregular p (fun h => he (Finset.mem_filter.mpr ⟨hp, h⟩))
  have hcount : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ S, (lines p).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hfourSum : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = A.card * 4 := by
    simp [Finset.sum_congr rfl (fun L hL => four_points (hfour L hL))]
  have hfilter : S.filter (fun p => p ∈ E) = E := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (show E ⊆ S from Finset.filter_subset _ _)]
  have htotal : A.card * 4 ≤ 3 * (K * S.card) := calc
    A.card * 4 = ∑ p ∈ S, (lines p).card := hfourSum.symm.trans hcount
    _ ≤ ∑ p ∈ S, (2 * K + if p ∈ E then S.card else 0) := Finset.sum_le_sum hper
    _ = S.card * (2 * K) + E.card * S.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
      simp
    _ ≤ S.card * (2 * K) + K * S.card := Nat.add_le_add_left (Nat.mul_le_mul_right _ hE) _
    _ = 3 * (K * S.card) := by ring
  omega

lemma chart_of_oblique {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hxy : ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) :
    ∃ m b : ℝ, ∀ p : ℝ², p ∈ L ↔ p 0 = m * p 1 + b := by
  obtain ⟨b, hb⟩ | h := charts hL
  · obtain ⟨x, hx, y, hy, hne, hline⟩ := hL.1
    have hxL : x ∈ L := hline ▸ left_mem_affineSpan_pair ℝ x y
    have hyL : y ∈ L := hline ▸ right_mem_affineSpan_pair ℝ x y
    exact False.elim ((hxy x hx y hy hxL hyL hne).2 (((hb x).mp hxL).trans ((hb y).mp hyL).symm))
  · exact h

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3.H2 := by
  intro hdisc hsec d ε hε
  obtain ⟨K, hK⟩ := hdisc d
  obtain ⟨N, hN⟩ := hsec d (ε / 2) (half_pos hε)
  refine ⟨max N ⌈(K : ℝ) / (ε / 2)⌉₊, ?_⟩
  intro n hn S hSn hcap C hC hdeg hcover A hA hpairs
  obtain ⟨P, hP, houter, hcoeff, hgood⟩ := hK C hC hdeg
  choose! m b hchart using fun L (hL : L ∈ A) =>
    chart_of_oblique (hA L hL).1 (hA L hL).2.2
  let exceptional := fun L => P.eval₂ (Polynomial.evalRingHom (m L)) (b L) = 0
  let B := A.filter exceptional
  let T := A.filter (fun L => ¬ exceptional L)
  have hB : B.card ≤ K * S.card :=
    exceptional_parameters hP houter hcoeff S B
      (fun L hL => (hA L (Finset.mem_filter.mp hL).1).1) m b
      (fun L hL => hchart L (Finset.mem_filter.mp hL).1)
      (fun L hL => (Finset.mem_filter.mp hL).2)
  have hT : (T.card : ℝ) ≤ (ε / 2) * (n : ℝ)^2 := by
    apply hN n ((le_max_left ..).trans hn) S hSn hcap C hC hdeg hcover T
    · intro L hL
      obtain ⟨hLA, hreg⟩ := Finset.mem_filter.mp hL
      exact ⟨(hA L hLA).1, (hA L hLA).2.2, m L, b L, hchart L hLA, hgood _ _ hreg⟩
    · exact (Nat.mul_le_mul_left 12 (Finset.card_filter_le ..)).trans hpairs
  have hnceil : ⌈(K : ℝ) / (ε / 2)⌉₊ ≤ n := (le_max_right ..).trans hn
  have hlinear : (K : ℝ) ≤ (n : ℝ) * (ε / 2) :=
    (div_le_iff₀ (half_pos hε)).mp (Nat.ceil_le.mp hnceil)
  have hBr : (B.card : ℝ) ≤ (K : ℝ) * (n : ℝ) := by
    exact_mod_cast hB.trans (Nat.mul_le_mul_left K hSn)
  have hBr' : (B.card : ℝ) ≤ (ε / 2) * (n : ℝ)^2 := by
    calc
      (B.card : ℝ) ≤ (K : ℝ) * n := hBr
      _ ≤ (n * (ε / 2)) * n := mul_le_mul_of_nonneg_right hlinear (Nat.cast_nonneg _)
      _ = (ε / 2) * (n : ℝ)^2 := by ring
  have hsplit : B.card + T.card = A.card := Finset.card_filter_add_card_filter_not _
  have hsplitR : (B.card : ℝ) + (T.card : ℝ) = A.card := by exact_mod_cast hsplit
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4
