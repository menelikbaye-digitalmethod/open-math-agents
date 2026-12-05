import OMAReductions.R_Erdos101_erdos_101_R1

-- Reduction Erdos101.erdos_101.R1.H2.R2 of step Erdos101.erdos_101.R1.H2 (Erdős Problem 101)
-- Credit: @Salofe

/-!
# Four-point lines of a point set on a curve: lines inside the curve, and the rest

The step bounds the number of lines through exactly four points of a set `S` with no five
points on a line, when `S` lies on a plane curve `F = 0` of degree between `4` and `d`.

* `H1` (a lemma of algebraic geometry): a nonzero polynomial of total degree at most `d` in two
  variables vanishes identically on at most `d` lines of the plane.
* `H2` (the open core): the four-point lines of `S` on which `F` does not vanish identically
  number at most `ε n²` once `n` is large.

The four-point lines split into those contained in the curve, at most `d` by `H1`, and the
others, bounded by `H2`; and `d ≤ (ε / 2) n²` for large `n`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2

open EuclideanGeometry MvPolynomial Filter Asymptotics
open scoped Classical Finset Polynomial

/-- A plane curve of degree at most `d` contains at most `d` lines. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, (∃ x y : ℝ², x ≠ y ∧ L = line[ℝ, x, y]) ∧
        ∀ p : ℝ², p ∈ L → eval (fun i => p i) F = 0) →
      A.card ≤ d

/-- The open core: four-point lines not contained in the curve. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) →
          (A.card : ℝ) ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨N, hN⟩ := h2 d (ε / 2) (by positivity)
  refine ⟨max N (⌈2 * (d : ℝ) / ε⌉₊ + 1), fun n hn S hS hNC F hF h4 hd hvan => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : ⌈2 * (d : ℝ) / ε⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hfin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
    apply Set.Finite.subset (((S ×ˢ S : Finset (ℝ² × ℝ²)).finite_toSet).image
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}))
    rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩
    exact ⟨(p, q), by simpa using ⟨hp, hq⟩, rfl⟩
  have hmemA : ∀ L, L ∈ hfin.toFinset ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L => hfin.mem_toFinset
  have hcard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = hfin.toFinset.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hsplit : (hfin.toFinset.filter
        (fun L => ∀ p : ℝ², p ∈ L → eval (fun i => p i) F = 0)).card +
      (hfin.toFinset.filter
        (fun L => ¬ ∀ p : ℝ², p ∈ L → eval (fun i => p i) F = 0)).card = hfin.toFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hin : (hfin.toFinset.filter
      (fun L => ∀ p : ℝ², p ∈ L → eval (fun i => p i) F = 0)).card ≤ d := by
    apply h1 d F hF hd
    intro L hL
    obtain ⟨hLA, hLv⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := (hmemA L).mp hLA
    exact ⟨⟨p, q, hpq, rfl⟩, hLv⟩
  have hout : ((hfin.toFinset.filter
      (fun L => ¬ ∀ p : ℝ², p ∈ L → eval (fun i => p i) F = 0)).card : ℝ) ≤
      ε / 2 * (n : ℝ)^2 := by
    apply hN n hnN S hS hNC F hF h4 hd hvan
    intro L hL
    obtain ⟨hLA, hLv⟩ := Finset.mem_filter.mp hL
    simp only [not_forall] at hLv
    obtain ⟨p, hp, hpv⟩ := hLv
    exact ⟨(hmemA L).mp hLA, p, hp, hpv⟩
  have hdn : (d : ℝ) ≤ ε / 2 * (n : ℝ)^2 := by
    have hc := Nat.le_ceil (2 * (d : ℝ) / ε)
    have hn2' : ((⌈2 * (d : ℝ) / ε⌉₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have h0 : (0 : ℝ) ≤ ((⌈2 * (d : ℝ) / ε⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h3 : 2 * (d : ℝ) / ε ≤ (n : ℝ) := by linarith
    have h4' : 2 * (d : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp h3
    have hnn : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
    nlinarith
  have hin' : ((hfin.toFinset.filter
      (fun L => ∀ p : ℝ², p ∈ L → eval (fun i => p i) F = 0)).card : ℝ) ≤ d := by
    exact_mod_cast hin
  rw [hcard, ← hsplit]
  push_cast
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R2
