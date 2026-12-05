import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R1
import Mathlib.RingTheory.MvPolynomial.Basic

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_lines_finite)

/-- In the focal configuration, a positive proportion of ordered samples from
the rich points fail to determine a polynomial by its values. The sample size
is one larger than the dimension of the interpolation space. -/
def H1 : Prop :=
  ∀ η t : ℝ, 0 < η → 0 < t → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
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
      let P := restrictTotalDegree (Fin 2) ℝ d
      let m := Module.finrank ℝ P + 1
      c * (S.card : ℝ) ^ m ≤
        (Finset.univ.filter (fun u : Fin m → ↥S =>
          ¬ Function.Injective (fun F : P => fun j => eval (fun i => (u j).val i) F.val))).card

/-- Quantitative rank growth for sampling linear functionals with replacement.
If every nonzero vector is killed by fewer than a fraction c/m of the
functionals, at each draw before full rank the fraction of choices failing to
increase rank is less than c/m. A union bound controls all deficient samples. -/
def H2 : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : Type) (S : Finset A) (v : A → E →ₗ[ℝ] ℝ) (c : ℝ), 0 < c → S.Nonempty →
    let m := Module.finrank ℝ E + 1
    c * (S.card : ℝ) ^ m ≤
      (Finset.univ.filter (fun u : Fin m → ↥S =>
        ¬ Function.Injective (fun x : E => fun j => v (u j).val x))).card →
    ∃ x : E, x ≠ 0 ∧ c / m * (S.card : ℝ) ≤ (S.filter (fun a => v a x = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1.H2 := by
  intro samples rankGrowth η t hη ht
  obtain ⟨d, c, hc, N, h⟩ := samples η t hη ht
  let P := restrictTotalDegree (Fin 2) ℝ d
  let m := Module.finrank ℝ P + 1
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  refine ⟨d, c / m * t, by positivity, max N 1, ?_⟩
  intro V W S hN hnc hWV hW hO hX hY hweb hSV hS hdeg
  have hn : 0 < V.card := by omega
  have hs : S.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast lt_of_lt_of_le (mul_pos ht (Nat.cast_pos.mpr hn)) hS
  let v (p : ℝ²) : P →ₗ[ℝ] ℝ :=
    (aeval (fun i => p i)).toLinearMap.comp P.subtype
  obtain ⟨F, hF, count⟩ := rankGrowth P ℝ² S v c hc hs
    (h V W S ((le_max_left ..).trans hN) hnc hWV hW hO hX hY hweb hSV hS hdeg)
  refine ⟨F.val, fun e => hF (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp F.property, ?_⟩
  calc
    c / m * t * (V.card : ℝ) = c / m * (t * V.card) := mul_assoc .. 
    _ ≤ c / m * S.card := mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ _ := count

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1
