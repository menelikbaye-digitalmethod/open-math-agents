import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
import Mathlib

/-!
# Barycentric Ratio Law, First-Entry Cherry Energy, and Middle-Pivot Bijection
Proved hypotheses `H1`, `H2`, `H3` for `Erdos101.erdos_101.R2.H1.R3.H2.R3`.
-/

-- Credit: @DPS0340

namespace Scratch101R2H1R3H2R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

theorem h3_middle_pivot_star :
    ∀ η₀ : ℝ, 0 < η₀ →
      ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)),
        1 ≤ S.card → ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
        ∃ y₀ : S,
          η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
          ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
            (T₀.filter (fun e => e.2.1 = y₀)).card := by
  intro η₀ hη₀ S T₀ hS1 hED hT₀
  have hSpos : 0 < S.card := by omega
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hSpos
  have huniv_ne : (Finset.univ : Finset S).Nonempty := ⟨⟨p₀, hp₀⟩, Finset.mem_univ _⟩
  have hsum_nat : ∑ y : S, (T₀.filter (fun e => e.2.1 = y)).card = T₀.card := by
    have h1 : ∀ y ∈ (Finset.univ : Finset S), (T₀.filter (fun e => e.2.1 = y)).card =
        ∑ e ∈ T₀, if e.2.1 = y then 1 else 0 := fun y _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ T₀, (∑ y : S, if e.2.1 = y then 1 else 0) = 1 := fun e _ => by simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum : ∑ y : S, ((T₀.filter (fun e => e.2.1 = y)).card : ℝ) = (T₀.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hex : ∃ y₀ : S, η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card := by
    by_contra! hlt
    have hsum_lt : ∑ y : S, ((T₀.filter (fun e => e.2.1 = y)).card : ℝ) <
        ∑ _y : S, η₀ * (S.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne (fun y _ => hlt y)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum_lt
    nlinarith
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨y₀, hy₀, Finset.card_image_of_injOn ?_⟩
  intro e1 he1 e2 he2 heq
  obtain ⟨h1T, hy1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he1)
  obtain ⟨h2T, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he2)
  rcases e1 with ⟨x1, y1, z1⟩
  rcases e2 with ⟨x2, y2, z2⟩
  dsimp only at heq hy1 hy2
  subst heq; subst hy1; subst hy2
  have hz : z1 = z2 := hED.inj₂ h1T h2T
  subst hz
  rfl

end Scratch101R2H1R3H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H3 := Scratch101R2H1R3H2R3.h3_middle_pivot_star
