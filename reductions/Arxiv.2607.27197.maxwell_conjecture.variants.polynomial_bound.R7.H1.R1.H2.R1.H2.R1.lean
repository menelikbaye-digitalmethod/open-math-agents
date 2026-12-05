import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1

/-! Add the nonnegative contributions of finitely many disjoint regions. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1

open Arxiv.«2607.27197» MeasureTheory Set
open scoped BigOperators

/-- The secant difference dominates the contribution from a local pole-free slab. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    let F := deriv (deriv I)
    let D (y : EuclideanSpace ℝ (Fin 3)) :=
      ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        ‖fderiv ℝ (potential q a) (y + t • EuclideanSpace.single j (1 : ℝ))‖)) 0)
    ∀ x ∈ equilibria q a, ∃ ρ b : ℝ, 0 < ρ ∧
      Disjoint (Metric.ball x ρ) (Set.range a) ∧ potential q a x < b ∧
      ∀ u v : ℝ, potential q a x < u → u < v → v < b →
        (∫⁻ y in Metric.ball x ρ ∩ {y | u < potential q a y ∧ potential q a y ≤ v},
          D y) ≤ ENNReal.ofReal (F v - F u)

/-- Arbitrarily many disjoint local regions each supply a fixed contribution
per unit slab width when the slab lies sufficiently close to the critical value. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let D (y : EuclideanSpace ℝ (Fin 3)) :=
      ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        ‖fderiv ℝ (potential q a) (y + t • EuclideanSpace.single j (1 : ℝ))‖)) 0)
    ∀ x ∈ equilibria q a, ∀ ρ : ℝ, 0 < ρ →
      ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, ∃ (b : ℝ) (A : Fin m → Set (EuclideanSpace ℝ (Fin 3))),
        potential q a x < b ∧ (∀ j, MeasurableSet (A j)) ∧
        Pairwise (fun i j => Disjoint (A i) (A j)) ∧
        (∀ j, A j ⊆ Metric.ball x ρ) ∧
        ∀ u v : ℝ, potential q a x < u → u < v → v < b → ∀ j,
          ENNReal.ofReal (η * (v - u)) ≤
            ∫⁻ y in A j ∩ {y | u < potential q a y ∧ potential q a y ≤ v},
              D y

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1.H2 := by
  intro hPush hLocal n hn q a ha hq htotal hmorse hdistinct
  let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
    let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
  let F := deriv (deriv I)
  let D (y : EuclideanSpace ℝ (Fin 3)) :=
    ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
      ‖fderiv ℝ (potential q a) (y + t • EuclideanSpace.single j (1 : ℝ))‖)) 0)
  change ∀ x ∈ equilibria q a, ∀ K : ℝ, ∃ b : ℝ, potential q a x < b ∧
    ∀ u v : ℝ, potential q a x < u → u < v → v < b → K * (v - u) ≤ F v - F u
  intro x hx K
  obtain ⟨ρ, b₀, hρ, _, hb₀, hpush⟩ := hPush n hn q a ha hq htotal hmorse hdistinct x hx
  obtain ⟨η, hη, hlocal⟩ := hLocal n hn q a ha hq htotal hmorse hdistinct x hx ρ hρ
  obtain ⟨m, hm⟩ := exists_nat_gt (max K 1 / η)
  have hlarge : max K 1 < (m : ℝ) * η := (div_lt_iff₀ hη).mp hm
  obtain ⟨b₁, A, hb₁, hAmeas, hAdisj, hAsub, hAbound⟩ := hlocal m
  refine ⟨min b₀ b₁, lt_min hb₀ hb₁, ?_⟩
  intro u v hu huv hv
  let U := potential q a
  let slab : Set (EuclideanSpace ℝ (Fin 3)) := {y | u < U y ∧ U y ≤ v}
  let pieces (j : Fin m) := A j ∩ slab
  have hSlabMeas : MeasurableSet slab := by
    have hU : Measurable U := by
      unfold U potential
      fun_prop
    exact (measurableSet_lt measurable_const hU).inter (measurableSet_le hU measurable_const)
  have hPiecesMeas (j : Fin m) : MeasurableSet (pieces j) := (hAmeas j).inter hSlabMeas
  have hPiecesDisj : Pairwise (fun i j => Disjoint (pieces i) (pieces j)) :=
    fun _ _ hij => (hAdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hPiecesSub : (⋃ j, pieces j) ⊆ Metric.ball x ρ ∩ slab := by
    refine Set.iUnion_subset fun j y hy => ?_
    exact ⟨hAsub j hy.1, hy.2⟩
  have hηdiff : 0 ≤ η * (v - u) := mul_nonneg hη.le (sub_nonneg.mpr huv.le)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
    hAbound u v hu huv (hv.trans_le (min_le_right _ _)) j
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hηdiff), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at hsum
  have hbound : ENNReal.ofReal ((m : ℝ) * η * (v - u)) ≤ ENNReal.ofReal (F v - F u) := by
    apply hsum.trans
    change (∑ j, ∫⁻ y in pieces j, D y) ≤ _
    have hUnion := lintegral_iUnion (μ := volume) hPiecesMeas hPiecesDisj D
    rw [tsum_fintype] at hUnion
    rw [← hUnion]
    exact (lintegral_mono_set hPiecesSub).trans (hpush u v hu huv
      (hv.trans_le (min_le_left _ _)))
  have hpos : 0 < (m : ℝ) * η * (v - u) :=
    mul_pos (zero_lt_one.trans_le ((le_max_right K 1).trans hlarge.le)) (sub_pos.mpr huv)
  have hreal := (ENNReal.ofReal_le_ofReal_iff').mp hbound
  have hK : K ≤ (m : ℝ) * η := (le_max_left K 1).trans hlarge.le
  exact (mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr huv.le)).trans
    (hreal.resolve_right (not_le_of_gt hpos))

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1
