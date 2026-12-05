import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4
import Mathlib

/-!
H1 computes the cardinality of an integer box as the product of its natural
side lengths. H2 retains the initial relative absolute rule with the input
density expressed as an unnormalized sum over that box. Main uses H1 and
positivity of the prime side lengths to clear the average's denominator.
The polynomial-patch inverse estimate remains an independent hypothesis.
-/
-- Credit: @weed1231

open Finset Real MvPolynomial
open scoped BigOperators NNReal

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2

def H1 : Prop :=
  ∀ (n : ℕ) (N : Fin n → ℕ),
    (Fintype.piFinset (fun i => Ico (0 : ℤ) (N i))).card = ∏ i, N i

def H2 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 0 < n → ∃ C : ℕ, 2 ≤ C ∧ ∃ ξ : ℝ, 0 < ξ ∧ ∀ p a : ℝ, 2 ≤ p → exp (-p) ≤ a →
  ∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
  (∀ i, exp ((p + 2) ^ (C + 1)) ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
  (∀ x ∈ Fintype.piFinset fun i => Ico (0 : ℤ) (N i), f x ∈ Set.Icc 0 1) →
  (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) →
  a * ((∏ i, N i : ℕ) : ℝ) ≤ ∑ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x →
  let c := (p + 2) ^ (C + 1)
  ∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ)
    (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ ∧
    d ≤ ⌊(p + 2) ^ C⌋₊ ∧ d + log (1 + L) ≤ c ∧
    exp (-c) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (1 + ξ) * a) *
      ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim (fun j => (x j : ℝ))
        fun j => (b (j.castLE i.2.le) : ℝ)) (P i)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.H1 := by
  intro count core k n hk hn
  obtain ⟨C, hC, ξ, hξ, hstep⟩ := core k n hk hn
  refine ⟨C, hC, ξ, hξ, ?_⟩
  intro p a hp ha N hprime hinj hcomparable hlarge f hf hfree hmean
  apply hstep p a hp ha N hprime hinj hcomparable hlarge f hf hfree
  have hprod : 0 < ∏ i, N i := Finset.prod_pos (fun i _ => (hprime i).pos)
  have hprodR : (0 : ℝ) < ((∏ i, N i : ℕ) : ℝ) := Nat.cast_pos.mpr hprod
  rw [Finset.expect_eq_sum_div_card, count n N] at hmean
  exact (le_div_iff₀ hprodR).mp hmean

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2
