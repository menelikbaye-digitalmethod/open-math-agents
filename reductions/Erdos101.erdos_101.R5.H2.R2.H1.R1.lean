import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2

/-!
On each four-point line, mark one incident point. The pencil bound controls how
often a point can be marked. By H1, linearly many points are marked on at least
δ |V| / 2 lines each. By H2, one curve contains linearly many of these points,
so it captures the mark on quadratically many distinct lines.

Number the four points on each line and apply this argument successively to
the four marks, restricting the line family after each application. The product
of the four polynomials vanishes at every incident point on the surviving lines.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_points pencil_bound four_lines_finite)

/-- A map with at least δ n² inputs, n possible values and at most n inputs per
value has at least δ n / 2 values of multiplicity at least δ n / 2. -/
def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (f : AffineSubspace ℝ ℝ² → ℝ²),
    (∀ L ∈ A, f L ∈ V) →
    (∀ p ∈ V, (A.filter (fun L => f L = p)).card ≤ V.card) →
    δ * (V.card : ℝ) ^ 2 ≤ A.card →
    δ / 2 * (V.card : ℝ) ≤
      (V.filter (fun p => δ / 2 * (V.card : ℝ) ≤ (A.filter (fun L => f L = p)).card)).card

/-- Point concentration in the normalized focal configuration. From any linear-sized
set of points of linear four-line degree, capture linearly many points on one curve. -/
def H2 : Prop :=
  ∀ η t : ℝ, 0 < η → 0 < t → ∃ d : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
    ∀ V W S : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      W ⊆ V → η * (V.card : ℝ) ≤ W.card →
      (0 : ℝ²) ∈ V → EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      S ⊆ V → t * (V.card : ℝ) ≤ S.card →
      (∀ p ∈ S, t * (V.card : ℝ) ≤
        ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        b * (V.card : ℝ) ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Enumerate the incident points in any order. Induction retains a dense subfamily
after each mark, with all constants chosen before the point configuration is given. -/
lemma capture_marks (P : Finset ℝ² → Prop)
    (oneMark : ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), P V → N ≤ V.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) → δ * (V.card : ℝ) ^ 2 ≤ A.card →
        ∀ f : AffineSubspace ℝ ℝ² → ℝ², (∀ L ∈ A, f L ∈ V ∧ f L ∈ L) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, c * (V.card : ℝ) ^ 2 ≤ B.card ∧
            ∀ L ∈ B, eval (fun i => f L i) F = 0)
    (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), P V → N ≤ V.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) → δ * (V.card : ℝ) ^ 2 ≤ A.card →
        ∀ f : ℕ → AffineSubspace ℝ ℝ² → ℝ², (∀ j < k, ∀ L ∈ A, f j L ∈ V ∧ f j L ∈ L) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, c * (V.card : ℝ) ^ 2 ≤ B.card ∧
            ∀ L ∈ B, ∀ j < k, eval (fun i => f j L i) F = 0 := by
  induction k with
  | zero =>
    refine ⟨0, δ, hδ, 0, ?_⟩
    intro V A _ _ _ hA f _
    exact ⟨1, one_ne_zero, by simp, A, Finset.Subset.rfl, hA, by simp⟩
  | succ k ih =>
    obtain ⟨d, c, hc, N, first⟩ := ih
    obtain ⟨e, b, hb, M, nextMark⟩ := oneMark c hc
    refine ⟨d + e, b, hb, max N M, ?_⟩
    intro V A hP hN hlines hA f hf
    obtain ⟨F, hF, hd, B, hBA, hB, hfirst⟩ :=
      first V A hP (le_trans (le_max_left ..) hN) hlines hA f
        (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    obtain ⟨G, hG, he, C, hCB, hC, hlast⟩ :=
      nextMark V B hP (le_trans (le_max_right ..) hN)
        (fun L hL => hlines L (hBA hL)) hB (f k)
        (fun L hL => hf k (Nat.lt_succ_self _) L (hBA hL))
    refine ⟨F * G, mul_ne_zero hF hG, (totalDegree_mul ..).trans (Nat.add_le_add hd he),
      C, hCB.trans hBA, hC, ?_⟩
    intro L hL j hj
    rw [map_mul]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · rw [hfirst L (hCB hL) j h, zero_mul]
    · rw [hlast L hL, mul_zero]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2.H1 := by
  intro popular concentrate η hη
  let P := fun V : Finset ℝ² => NonCollinearFor 5 (V : Set ℝ²) ∧
    (0 : ℝ²) ∈ V ∧ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V ∧
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V ∧
    ∃ W ⊆ V, η * (V.card : ℝ) ≤ W.card ∧
      ∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V : Set ℝ²)
  obtain ⟨d, c, hc, N, capture⟩ := capture_marks P (by
    intro δ hδ
    let t := δ / 2
    have ht : 0 < t := half_pos hδ
    obtain ⟨d, b, hb, N, curve⟩ := concentrate η t hη ht
    refine ⟨d, b * t, mul_pos hb ht, N, ?_⟩
    intro V A hP hN hlines hA f hf
    obtain ⟨hnc, h0, hx, hy, W, hWV, hW, hweb⟩ := hP
    let S := V.filter (fun p => t * (V.card : ℝ) ≤ (A.filter (fun L => f L = p)).card)
    have sub (p : ℝ²) : A.filter (fun L => f L = p) ⊆ A.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLA, rfl⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hLA, (hf L hLA).2⟩
    have hS : t * (V.card : ℝ) ≤ S.card := by
      apply popular δ hδ V A f (fun L hL => (hf L hL).1) _ hA
      intro p hp
      have := pencil_bound hlines hp
      have := Finset.card_le_card (sub p)
      omega
    obtain ⟨F, hF, hd, hB⟩ := curve V W S hN hnc hWV hW h0 hx hy hweb
      (Finset.filter_subset ..) hS (by
        intro p hp
        apply (Finset.mem_filter.mp hp).2.trans
        exact_mod_cast Finset.card_le_card ((sub p).trans (Finset.filter_subset_filter _
          (show A ⊆ (four_lines_finite V).toFinset from
            fun L hL => (Set.Finite.mem_toFinset _).mpr (hlines L hL)))))
    let T := S.filter (fun p => eval (fun i => p i) F = 0)
    refine ⟨F, hF, hd, A.filter (fun L => f L ∈ T), Finset.filter_subset .., ?_, ?_⟩
    · calc
        b * t * (V.card : ℝ) ^ 2 = (b * V.card) * (t * V.card) := by ring
        _ ≤ (T.card : ℝ) * (t * V.card) := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = ∑ _p ∈ T, (t * (V.card : ℝ)) := by simp
        _ ≤ ∑ p ∈ T, ((A.filter (fun L => f L = p)).card : ℝ) :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        _ = _ := by exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter A T f
    · intro L hL
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hL).2).2)
    4 (η ^ 2 / 4) (by positivity)
  refine ⟨d, c, hc, N, ?_⟩
  intro V W hN hWV hnc h0 hx hy hW hweb _ _ _ _ _ _ A hlines hA
  let points := fun L : AffineSubspace ℝ ℝ² => V.filter (fun p => p ∈ L)
  have enum (L) (hL : L ∈ A) : Fin 4 ≃ ↥(points L) :=
    (Finset.equivFinOfCardEq (four_points (hlines L hL))).symm
  let f := fun (j : ℕ) (L : AffineSubspace ℝ ℝ²) =>
    if hj : j < 4 then if hL : L ∈ A then (enum L hL ⟨j, hj⟩).val else 0 else 0
  obtain ⟨F, hF, hd, B, hBA, hB, hvan⟩ :=
    capture V A ⟨hnc, h0, hx, hy, W, hWV, hW, hweb⟩ hN hlines hA f (by
      intro j hj L hL
      simpa [f, hj, hL] using Finset.mem_filter.mp (enum L hL ⟨j, hj⟩).property)
  refine ⟨F, hF, hd, hB.trans ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro L hL
  refine Finset.mem_filter.mpr ⟨hBA hL, ?_⟩
  intro p hp hpL
  let u : points L := ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩
  let j := (enum L (hBA hL)).symm u
  have hj : f j.val L = p := by simp [f, j.isLt, hBA hL, j, u]
  simpa only [hj] using hvan L hL j.val j.isLt

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1
