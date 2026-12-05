import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2
import Mathlib

/-! Proof of the abundancy upper-bound step. -/

namespace ProofR2H1R3H1R2H3R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro ha3 hrat
  have hevengt : (1 : ℚ) < 1 + ((2 : ℚ) ^ n.factorization 2)⁻¹ := by
    have hinvpos : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
    linarith
  have hRnn : 0 ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hSnn : 0 ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hoddnn : 0 ≤ (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) := mul_nonneg hRnn hSnn
  rw [mul_assoc] at hrat
  have hoddtwo : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    nlinarith only [hrat, hevengt, hoddnn]
  have hRge1 : 1 ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
    Finset.one_le_prod fun q hq => by
      have hx : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
      linarith
  have hStwo : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by nlinarith only [hoddtwo, hRge1, hSnn]
  have hspos : ∀ p ∈ S, (0 : ℚ) < p := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hprodSpos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos hspos
  have hfactor : ∀ p ∈ S, 1 + (p : ℚ)⁻¹ = (1 + (p : ℚ)) / (p : ℚ) := by
    intro p hp
    field_simp [(hspos p hp).ne']
    ring
  have hStwo0 := hStwo
  rw [Finset.prod_congr rfl hfactor, Finset.prod_div_distrib] at hStwo
  have hint : (∏ p ∈ S, (1 + (p : ℚ))) < 2 * ∏ p ∈ S, (p : ℚ) := by
    exact (div_lt_iff₀ hprodSpos).mp hStwo
  have hnat : ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p := by
    have casted : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hint
    exact_mod_cast casted
  exact ⟨hoddtwo, hStwo0, hnat⟩

end ProofR2H1R3H1R2H3R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2.H2 :=
  ProofR2H1R3H1R2H3R2H2.h2
