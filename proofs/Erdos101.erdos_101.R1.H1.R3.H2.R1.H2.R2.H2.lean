import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2
import Mathlib

/-!
# Steiner Four-Line Packing, Univariate Bézout Restriction, and Star Cap Lemmas
Shared proved hypotheses `H1`, `H2`, `H3` for `Erdos101.R1.H2.R2.H2.R3` and `Erdos101.R1.H2.R3.H2.R3`.
-/

-- Credit: @DPS0340

namespace Scratch101R1H2R2H2R3

open EuclideanGeometry Finset MvPolynomial
open scoped BigOperators Classical

private lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma card_inter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

theorem h1_steiner_four_lines :
    ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A.card ≤ S.card * S.card - S.card := by
  intro S A hA
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [Finset.offDiag_card _, card_inter_eq_four (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne (line_eq_of_two_pts (hA L1 (Finset.mem_coe.mp hL1))
      (hA L2 (Finset.mem_coe.mp hL2)) hpq_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A.card = (A.biUnion F).card := hbi.symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S

private noncomputable def restrictLine (p₀ v : ℝ²) : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X)

private lemma eval_restrictLine (p₀ v : ℝ²) (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (restrictLine p₀ v P).eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) P := by
  let lhs : MvPolynomial (Fin 2) ℝ →+* ℝ := (Polynomial.evalRingHom t).comp (restrictLine p₀ v)
  let rhs : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval (fun i => p₀ i + t * v i)
  change lhs P = rhs P
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [lhs, rhs, restrictLine]
    · intro i; simp [lhs, rhs, restrictLine]; ring
  exact congrArg (fun f => f P) heq

private lemma restrictLine_monomial (p₀ v : ℝ²) (m : Fin 2 →₀ ℕ) (c : ℝ) :
    restrictLine p₀ v (MvPolynomial.monomial m c) =
      Polynomial.C c *
        (Polynomial.C (p₀ 0) + Polynomial.C (v 0) * Polynomial.X) ^ (m 0) *
        (Polynomial.C (p₀ 1) + Polynomial.C (v 1) * Polynomial.X) ^ (m 1) := by
  have h1 : MvPolynomial.monomial m c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    ring
  rw [h1, map_mul, map_mul, map_pow, map_pow]
  simp [restrictLine]

private lemma restrictLine_natDegree_le (p₀ v : ℝ²) (F : MvPolynomial (Fin 2) ℝ) :
    (restrictLine p₀ v F).natDegree ≤ F.totalDegree := by
  have hlin : ∀ i : Fin 2, (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm => ?_⟩
  simp only [Function.comp_apply, restrictLine_monomial]
  have hm_tot : m 0 + m 1 ≤ F.totalDegree := by
    have hs : m.sum (fun _ k => k) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [← hs]
    exact Finset.le_sup (f := fun u : Fin 2 →₀ ℕ => u.sum fun _ k => k) hm
  have d0 : ((Polynomial.C (p₀ 0) + Polynomial.C (v 0) * Polynomial.X) ^ (m 0)).natDegree ≤ m 0 := by
    calc
      _ ≤ m 0 * (Polynomial.C (p₀ 0) + Polynomial.C (v 0) * Polynomial.X).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ m 0 * 1 := Nat.mul_le_mul_left _ (hlin 0)
      _ = m 0 := Nat.mul_one _
  have d1 : ((Polynomial.C (p₀ 1) + Polynomial.C (v 1) * Polynomial.X) ^ (m 1)).natDegree ≤ m 1 := by
    calc
      _ ≤ m 1 * (Polynomial.C (p₀ 1) + Polynomial.C (v 1) * Polynomial.X).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ m 1 * 1 := Nat.mul_le_mul_left _ (hlin 1)
      _ = m 1 := Nat.mul_one _
  have dprod1 : (Polynomial.C (MvPolynomial.coeff m F) *
      (Polynomial.C (p₀ 0) + Polynomial.C (v 0) * Polynomial.X) ^ (m 0)).natDegree ≤ m 0 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact d0
  refine Polynomial.natDegree_mul_le.trans ?_
  omega

theorem h2_univariate_bezout :
    ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
      ∀ (p₀ v : ℝ²) (t₀ : ℝ),
        MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
        ∀ R : Finset ℝ,
          (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d := by
  intro d F hdeg p₀ v t₀ hne0 R
  set g : Polynomial ℝ := restrictLine p₀ v F
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hne0
    rw [← eval_restrictLine p₀ v F t₀]
    change g.eval t₀ = 0
    rw [hg0, Polynomial.eval_zero]
  have hg_deg : g.natDegree ≤ d := (restrictLine_natDegree_le p₀ v F).trans hdeg
  have hr : R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0) ⊆
      g.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
    change (restrictLine p₀ v F).eval t = 0
    rw [eval_restrictLine p₀ v F t]
    exact (Finset.mem_filter.mp ht).2
  exact (Finset.card_le_card hr).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans hg_deg))

theorem h3_point_star_and_incidence :
    ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
      (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) := by
  intro S A hA
  refine ⟨?_, ?_⟩
  · have h1 : ∀ p ∈ S, (A.filter (fun L => p ∈ L)).card =
        ∑ L ∈ A, if p ∈ L then 1 else 0 := fun p _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ L ∈ A, (∑ p ∈ S, if p ∈ L then 1 else 0) = 4 := fun L hL => by
      rw [← Finset.card_filter]
      exact card_inter_eq_four (hA L hL)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    set Ap := A.filter (fun L => p ∈ L)
    let E : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
    have hE3 : ∀ L ∈ Ap, (E L).card = 3 := fun L hL => by
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      dsimp only [E]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), card_inter_eq_four (hA L hLA)]
    have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint E := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hqp, hqS1⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hqS2⟩ := Finset.mem_erase.mp hq2
      obtain ⟨hA1, hp1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL1)
      obtain ⟨hA2, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL2)
      exact hne (line_eq_of_two_pts (hA L1 hA1) (hA L2 hA2) hqp.symm
        hp1 (Finset.mem_filter.mp hqS1).2 hp2 (Finset.mem_filter.mp hqS2).2)
    have hsub : Ap.biUnion E ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hqSL⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqSL).1⟩
    have hbi : (Ap.biUnion E).card = 3 * Ap.card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hE3, Finset.sum_const, smul_eq_mul, mul_comm]
    calc
      3 * Ap.card = (Ap.biUnion E).card := hbi.symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp

end Scratch101R1H2R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2.H2 := Scratch101R1H2R2H2R3.h3_point_star_and_incidence
