import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @carterleffen

/-!
# Sieve error averaged over the moduli

The mean discrepancy of the interval prime counts controls the finite sieve
remainder. An explicit Euler product bound gives the required relative margin.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ (J : Finset ℕ) (m Q L : ℕ) (E S : Finset ℕ) (ρ : ∀ t : ℕ, ZMod t),
  3 ≤ m → 0 < Q → Q * m ^ 480024 ≤ L → (∀ u ∈ E, u < Q ∧ u.Coprime Q) →
  (∀ p ∈ S, p.Prime ∧ p < m ∧ ¬ p ∣ Q ∧ ρ p ≠ 0) → ∀ M : ℕ → ℝ,
  (∀ q ∈ Finset.Icc 1 L, ∀ u : ℕ, u < q → u.Coprime q →
    |((J.filter fun p => p % q = u).card : ℝ) - (J.card : ℝ) / q.totient| ≤ M q) →
  let G := ∏ t ∈ S, (1 - ((t : ℝ) - 1)⁻¹)
  let X := (J.card : ℝ) * ((E.card : ℝ) / Q.totient)
  (99 / 100 : ℝ) * X * G - (E.card : ℝ) * (∑ q ∈ Finset.Icc 1 L, M q) ≤
  ((J.filter fun p => p % Q ∈ E ∧ ∀ t ∈ S, (p : ZMod t) ≠ ρ t).card : ℝ)

def H2 : Prop := ∀ (m : ℕ) (S : Finset ℕ), 3 ≤ m →
  (∀ t ∈ S, t.Prime ∧ 3 ≤ t ∧ t < m) →
  1 / (9 * (Real.log m) ^ 2) ≤ ∏ t ∈ S, (1 - ((t : ℝ) - 1)⁻¹)

def H3 : Prop := ∀ C K x : ℝ, 0 ≤ C → 0 < K → 0 < x →
  ∃ W : ℝ, 3 ≤ W ∧ ∀ w : ℝ, W ≤ w →
  ∀ (m : ℕ) (R V : ℝ), 3 ≤ m → (m : ℝ) ≤ Real.exp (K * (Real.log w) ^ 3) →
  Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ R →
  x / (16 * w ^ (2 * C + 10)) ≤ V / R → V / R ≤ w ^ (-(2 * C + 10)) →
  ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ w ^ (2 * C) →
  let J := Nat.primesLE ⌊R + V⌋₊ \ Nat.primesLE ⌊R⌋₊
  ∃ (L : ℕ) (M : ℕ → ℝ), Q * m ^ 480024 ≤ L ∧
    (∀ q ∈ Finset.Icc 1 L, ∀ u : ℕ, u < q → u.Coprime q →
      |((J.filter fun p => p % q = u).card : ℝ) - (J.card : ℝ) / q.totient| ≤ M q) ∧
    (∑ q ∈ Finset.Icc 1 L, M q) ≤ ((J.card : ℝ) / Q) / (1000 * (Real.log m) ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  classical
  intro h1 h2 h3 C K x hC hK hx
  obtain ⟨W, hW, hw⟩ := h3 C K x hC hK hx
  refine ⟨W, hW, ?_⟩
  intro w hw' m R V hm hm' hR hV hV' Q E S ρ hQ hQ' hE hS
  let J := Nat.primesLE ⌊R + V⌋₊ \ Nat.primesLE ⌊R⌋₊
  let G := ∏ t ∈ S, (1 - ((t : ℝ) - 1)⁻¹)
  change 19 / 20 * ((J.card : ℝ) * ((E.card : ℝ) / Q.totient)) * G ≤ _
  by_cases htwo : 2 ∈ S
  · have hzero : G = 0 := by
      apply Finset.prod_eq_zero htwo
      norm_num
    rw [hzero, mul_zero]
    positivity
  obtain ⟨L, M, hL, hmajor, hmean⟩ := hw w hw' m R V hm hm' hR hV hV' Q hQ hQ'
  have hodd (t : ℕ) (ht : t ∈ S) : t.Prime ∧ 3 ≤ t ∧ t < m := by
    have hp := (hS t ht).1
    have hn : t ≠ 2 := fun he => htwo (he ▸ ht)
    exact ⟨hp, by have := hp.two_le; omega, (hS t ht).2.1⟩
  have hg : 1/(9*(Real.log m)^2) ≤ G := h2 m S hm hodd
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hφ : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hφq : (Q.totient : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hscale : 1/(1000*(Real.log m)^2) ≤ (1/25:ℝ)*G := by
    have hnum : (1 : ℝ)/(1000*(Real.log m)^2) ≤ (1/25)*(1/(9*(Real.log m)^2)) := by
      field_simp; nlinarith [sq_pos_of_pos hl]
    linarith
  have hsum : (∑ q ∈ Finset.Icc 1 L, M q) ≤ ((J.card : ℝ)/Q.totient) * ((1/25)*G) := by
    calc
      _ ≤ ((J.card : ℝ)/Q)/(1000*(Real.log m)^2) := hmean
      _ = ((J.card : ℝ)/Q)*(1/(1000*(Real.log m)^2)) := by ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hφ hφq) hscale (by positivity) (by positivity)
  have hh := h1 J m Q L E S ρ hm hQ hL hE hS M hmajor
  change 99/100*((J.card : ℝ)*((E.card : ℝ)/Q.totient))*G -
    (E.card : ℝ)*(∑ q ∈ Finset.Icc 1 L, M q) ≤ _ at hh
  have hh' := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg E.card)
  apply le_trans _ hh
  apply le_sub_iff_add_le.mpr
  calc
    _ ≤ 19/20*((J.card : ℝ)*((E.card : ℝ)/Q.totient))*G +
          (E.card : ℝ) * (((J.card : ℝ)/Q.totient)*((1/25)*G)) := add_le_add le_rfl hh'
    _ = _ := by ring

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
