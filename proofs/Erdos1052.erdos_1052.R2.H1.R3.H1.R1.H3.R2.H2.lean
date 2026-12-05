import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H3.R2.H2

From `1 < 1 + 2 ^ (-a)` and `1 ≤ prod_R`, obtain `prod_R * prod_S < 2`, `prod_S < 2`, and
clear denominators to obtain `∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p`.

Credit: @DPS0340
-/

namespace ProofR2H1R3H1R1H3R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R2.H2 := by
  intro n _
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro _ hrat
  have hpos_inv : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  have hR_ge1 : (1 : ℚ) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
    Finset.one_le_prod fun q _ => by
      have : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
      linarith
  have hS_pos : (0 : ℚ) < ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_pos fun _ _ => by positivity
  have hrat' : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      ((∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹))) = 2 := by
    simpa [mul_assoc] using hrat
  have hprod_pos : (0 : ℚ) <
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) :=
    mul_pos (by linarith) hS_pos
  have hlt2 : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    nlinarith only [hrat', hpos_inv, hprod_pos]
  have hSlt2 : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    nlinarith only [hlt2, hR_ge1, hS_pos]
  have hqS : ∀ p ∈ S, 1 + (p : ℚ)⁻¹ = (1 + (p : ℚ)) / (p : ℚ) := by
    intro p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    field_simp
    ring
  have hSlt2' : (∏ p ∈ S, (1 + (p : ℚ))) / (∏ p ∈ S, (p : ℚ)) < 2 := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_congr rfl hqS]
    exact hSlt2
  have hden_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hQlt : (∏ p ∈ S, (1 + (p : ℚ))) < 2 * (∏ p ∈ S, (p : ℚ)) :=
    (div_lt_iff₀ hden_pos).mp hSlt2'
  have hnat : ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p := by
    have hcast : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
      push_cast; exact hQlt
    exact_mod_cast hcast
  exact ⟨hlt2, hSlt2, hnat⟩

end ProofR2H1R3H1R1H3R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R2.H2 :=
  ProofR2H1R3H1R1H3R2H2.h2
