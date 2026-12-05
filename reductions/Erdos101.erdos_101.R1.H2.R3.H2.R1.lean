import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3

/-!
# Vertical/non-vertical line splitting for line-component-free curve configurations

We reduce `OMA.R_Erdos101_erdos_101_R1_H2_R3.H2` by separating vertical four-point lines
from non-vertical four-point lines:

1. `H1` (vertical four-point line bound): since distinct vertical four-point lines are
   pairwise disjoint on `S` and each carries four points of `S`, at most `|S| / 4` lines in
   `linesWithPointsFor 4 S` are vertical.
2. `H2` (non-vertical line-component-free bound): the non-vertical four-point lines of a
   line-component-free set `S` on a degree-`[4, d]` curve number at most `ε n^2` for large `n`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Any finite planar set `S` determines at most `|S| / 4` vertical four-point lines. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card

/-- Non-vertical four-point lines of a point set on a degree-`[4, d]` curve with no point on
a line component number at most `ε n^2` for large `n`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

/-- Combining the vertical four-point line bound (`H1`) with the non-vertical bound (`H2`). -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨N₀, hN₀⟩ := h2 d (ε / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (1 / (2 * ε)) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn S hSn hcap F hF hF4 hFd hvan hnol
  have hfin := OMA.R_Erdos101_erdos_101_R1_H2_R3.split101_lines_finite S
  let A := hfin.toFinset
  have hAcard_eq : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  let Av := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Anv := A.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)
  have hAsub : A ⊆ Av ∪ Anv := by
    intro L hL
    by_cases hv : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq h0
      exact hv ⟨p, hp, q, hq, hpL, hqL, hpq, h0⟩
  have hcard_le : A.card ≤ Av.card + Anv.card :=
    (Finset.card_le_card hAsub).trans (Finset.card_union_le Av Anv)
  have hcard_R : (A.card : ℝ) ≤ (Av.card : ℝ) + (Anv.card : ℝ) := by exact_mod_cast hcard_le
  have hvert_nat : 4 * Av.card ≤ n := (h1 S A hA).trans hSn
  have hvert_R : 4 * (Av.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hvert_nat
  have hnonv : (Anv.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    refine hN₀ n ((le_max_left N₀ N₁).trans hn) S hSn hcap F hF hF4 hFd hvan hnol Anv ?_
    intro L hL
    obtain ⟨hLA, hnv⟩ := Finset.mem_filter.mp hL
    exact ⟨hA L hLA, hnv⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hn)
    exact_mod_cast (show 0 < n by omega)
  have hn_ge : 1 / (2 * ε) ≤ (n : ℝ) := by
    have hc : 1 / (2 * ε) ≤ (Nat.ceil (1 / (2 * ε)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / (2 * ε)) ≤ n :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hn))
    exact hc.trans (by exact_mod_cast hle)
  have hlin : (n : ℝ) / 4 ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    have h1' : 1 ≤ 2 * ε * (n : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hn_ge
      linarith
    nlinarith
  rw [hAcard_eq]
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1
