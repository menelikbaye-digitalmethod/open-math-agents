import OMAReductions.R_Erdos101_erdos_101_R1

-- Reduction Erdos101.erdos_101.R1.H2.R3 of step Erdos101.erdos_101.R1.H2 (Erdős Problem 101)
-- Credit: @Salofe

/-!
# Four-point lines of a point set on a curve: points on line components, and the rest

The step bounds the number of lines through exactly four points of a set `S` of at most `n`
points with no five on a line, when `S` lies on a plane curve `F = 0` of degree between `4`
and `d`.

* `H1` (elementary algebraic geometry): at most `4 d` points of `S` lie on lines contained in
  the curve `F = 0`. Indeed the curve contains at most `d` lines, and each line carries at
  most four points of `S`.
* `H2` (the open core): the same bound `ε n²` for point sets on the curve with no point on a
  line contained in the curve.

Split `S` into the points `S1` on line components of the curve and the others `S0`. A
four-point line of `S` either meets `S` only inside `S0`, and then it is a four-point line of
`S0`; or it passes through a point `p` of `S1` and another point `q` of `S`, and then it is the
line through `p` and `q`. So the number of four-point lines of `S` is at most the number for
`S0` plus `4 d n`, and `4 d n ≤ (ε / 2) n²` for large `n`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3

open EuclideanGeometry MvPolynomial Filter Asymptotics
open scoped Classical Finset Polynomial

/-- At most `4 d` points of `S` lie on lines contained in a curve of degree at most `d`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      (S.filter (fun p => ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0)).card ≤ 4 * d

/-- The open core: point sets on the curve with no point on a line component of the curve. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) →
        ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε * (n : ℝ)^2

lemma split101_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply Set.Finite.subset (((S ×ˢ S : Finset (ℝ² × ℝ²)).finite_toSet).image
    (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}))
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩
  exact ⟨(p, q), by simpa using ⟨hp, hq⟩, rfl⟩

lemma split101_cover (S : Finset ℝ²) (P : ℝ² → Prop) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((S.filter (fun p => ¬ P p) : Finset ℝ²) : Set ℝ²)).ncard +
        (S.filter P).card * S.card := by
  have hA := split101_lines_finite S
  have hA0 := split101_lines_finite (S.filter (fun p => ¬ P p))
  rw [Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hA0, ← Finset.card_product]
  calc hA.toFinset.card
      ≤ (hA0.toFinset ∪ ((S.filter P) ×ˢ S).image
          (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).card := by
        apply Finset.card_le_card
        intro L hL
        rw [Set.Finite.mem_toFinset] at hL
        obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, h4⟩ := hL
        rw [Finset.mem_coe] at hp hq
        rw [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_image]
        by_cases hPp : P p
        · right
          exact ⟨(p, q), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp, hPp⟩, hq⟩, rfl⟩
        by_cases hPq : P q
        · right
          refine ⟨(q, p), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq, hPq⟩, hp⟩, ?_⟩
          simp only [Set.pair_comm]
        by_cases hsub : ∀ r ∈ S, r ∈ affineSpan ℝ {p, q} → ¬ P r
        · left
          refine ⟨⟨p, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp, hPp⟩),
            q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hq, hPq⟩), hpq, rfl⟩, ?_⟩
          have heq : ((affineSpan ℝ {p, q} : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩
              ((S.filter (fun p => ¬ P p) : Finset ℝ²) : Set ℝ²) =
              ((affineSpan ℝ {p, q} : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (S : Set ℝ²) := by
            ext r
            simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter]
            constructor
            · rintro ⟨h1, h2, -⟩
              exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              exact ⟨h1, h2, hsub r h2 h1⟩
          rw [heq]
          exact h4
        · right
          push_neg at hsub
          obtain ⟨r, hr, hrL, hPr⟩ := hsub
          have hrp : r ≠ p := fun h => hPp (h ▸ hPr)
          refine ⟨(r, p), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hr, hPr⟩, hp⟩, ?_⟩
          exact affineSpan_pair_eq_of_mem_of_mem_of_ne hrL (left_mem_affineSpan_pair _ _ _) hrp
    _ ≤ hA0.toFinset.card + (((S.filter P) ×ˢ S).image
          (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).card := Finset.card_union_le _ _
    _ ≤ hA0.toFinset.card + ((S.filter P) ×ˢ S).card :=
        Nat.add_le_add_left Finset.card_image_le _

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨N, hN⟩ := h2 d (ε / 2) (by positivity)
  refine ⟨max N (⌈8 * (d : ℝ) / ε⌉₊ + 1), fun n hn S hS hNC F hF h4 hd hvan => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : ⌈8 * (d : ℝ) / ε⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hcov := split101_cover S (fun p => ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0)
  have hS1 := h1 d F hF hd S hNC
  have hS0 := hN n hnN (S.filter (fun p => ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0))
    (le_trans (Finset.card_filter_le _ _) hS)
    (hNC.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))) F hF h4 hd
    (fun p hp => hvan p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hcovR : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
      ((linesWithPointsFor 4 ((S.filter (fun p => ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) : Finset ℝ²) :
          Set ℝ²)).ncard : ℝ) +
      ((S.filter (fun p => ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0)).card : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hcov
  have hS1R : ((S.filter (fun p => ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0)).card : ℝ) ≤ 4 * (d : ℝ) := by
    exact_mod_cast hS1
  have hSR : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS
  have hdn : 4 * (d : ℝ) * (n : ℝ) ≤ ε / 2 * (n : ℝ)^2 := by
    have hc := Nat.le_ceil (8 * (d : ℝ) / ε)
    have hn2' : ((⌈8 * (d : ℝ) / ε⌉₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn2
    have h3 : 8 * (d : ℝ) / ε ≤ (n : ℝ) := by linarith
    have h4' : 8 * (d : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp h3
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hprod : ((S.filter (fun p => ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0)).card : ℝ) * (S.card : ℝ) ≤
      4 * (d : ℝ) * (n : ℝ) := by
    apply mul_le_mul hS1R hSR (Nat.cast_nonneg _) (by positivity)
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R3
