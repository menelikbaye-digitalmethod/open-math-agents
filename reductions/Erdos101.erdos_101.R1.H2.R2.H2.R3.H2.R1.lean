import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R1
open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ S.card

def H3 : Prop :=
  let Regular := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
    eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0
  let tangent := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
    let dx : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
    let dy : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
    AffineSubspace.mk' p ((eval (fun i => p i) (pderiv 0 F) • dx +
      eval (fun i => p i) (pderiv 1 F) • dy).ker)
  let Good := fun (S : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (L : AffineSubspace ℝ ℝ²) =>
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
      ∀ p ∈ S, Regular F p → L ≠ tangent F p
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 5 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, Good S F L ∧ (∃ p ∈ S, p ∈ L ∧ ¬ Regular F p) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2 h3 d ε hε
  obtain ⟨N₀, hN₀⟩ := h3 d (ε / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (1 / ε) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn S hSn hcap F hF h5 hd hvan A hA
  let Av := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Ah := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let A' := A.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hsub : A ⊆ Av ∪ Ah ∪ A' := by
    intro L hL
    by_cases hv : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩))
    by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hpL hqL hpq =>
      ⟨fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩, fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩⟩)
  have hcardR : (A.card : ℝ) ≤ (Av.card : ℝ) + (Ah.card : ℝ) + (A'.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Av Ah) A'.card))
  have hvR : (4 : ℝ) * (Av.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (h1 S A (fun L hL => (hA L hL).1.1)).trans hSn
  have hhR : (4 : ℝ) * (Ah.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (h2 S A (fun L hL => (hA L hL).1.1)).trans hSn
  have hA'le : (A'.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 :=
    hN₀ n ((le_max_left N₀ N₁).trans hn) S hSn hcap F hF h5 hd hvan A'
      (fun L hL => ⟨(hA L (Finset.mem_filter.mp hL).1).1, (hA L (Finset.mem_filter.mp hL).1).2,
        (Finset.mem_filter.mp hL).2⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hn)
    exact_mod_cast (show 0 < n by omega)
  have hn_ge : 1 / ε ≤ (n : ℝ) := by
    have hc' : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / ε) ≤ n := le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hn))
    exact hc'.trans (by exact_mod_cast hle)
  have h1le : (1 : ℝ) ≤ ε * (n : ℝ) := by have := (div_le_iff₀ hε).mp hn_ge; linarith
  have hlin : (n : ℝ) / 2 ≤ (ε / 2) * (n : ℝ) ^ 2 := by nlinarith
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R1
