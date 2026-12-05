import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H1

For a unitary perfect `n`, `prod_eq_two_mul` and `prod_primeFactors_pow_self` give
`∏ (1 + p ^ e) = 2 n` and `∏ p ^ e = n` over the prime powers `p ^ e` exactly dividing `n`, so
`∏ (1 + (p ^ e)⁻¹) = 2` in `ℚ`. Splitting off `p = 2` gives the identity. As `1 ≤ a` and `4 ∣ a`,
`a ≥ 4`, so `1 + 2 ^ (-a) ≤ 17 / 16`, and the odd product is at least `32 / 17`.

The same route was sent earlier in PR #47702 (by DPS0340). That PR was turned away by the static
gate before this step's reduction was merged, so its Lean was never compiled.
-/

-- Credit: @596050

namespace OMAProofR1H2R2H3R3H1

open OMA.R_Erdos1052_erdos_1052_R1

theorem full_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  have hpos : 0 < n := (sum_udiv_of_isUnitaryPerfect hn).1
  have hn0 : n ≠ 0 := hpos.ne'
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hquot : ∀ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hq0 : (p : ℚ) ^ n.factorization p ≠ 0 := pow_ne_zero _ hp0
    first
      | (rw [eq_div_iff hq0, add_mul, one_mul, inv_mul_cancel₀ hq0, add_comm]; done)
      | (field_simp; done)
      | (field_simp; ring)
  first
    | (rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden, mul_div_assoc,
        div_self hnQ, mul_one]; done)
    | (rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]; field_simp)

theorem odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha1 : 1 ≤ padicValNat 2 n)
    (h4a : 4 ∣ padicValNat 2 n) :
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have hpos : 0 < n := (sum_udiv_of_isUnitaryPerfect hn).1
  have hn0 : n ≠ 0 := hpos.ne'
  have ha4 : 4 ≤ padicValNat 2 n := by
    obtain ⟨k, hk⟩ := h4a
    omega
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    first
      | (rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega)
      | exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha1, hn0⟩
  have hsplit := Finset.mul_prod_erase n.primeFactors
    (fun p : ℕ => (1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) h2mem
  have hkey : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    have h := hsplit.trans (full_product hn)
    first
      | (rw [hfa] at h; simpa only [Nat.cast_ofNat] using h)
      | (simp only [hfa, Nat.cast_ofNat] at h; exact h)
      | (rw [hfa] at h; push_cast at h; exact h)
      | (simpa [hfa] using h)
  refine ⟨hkey, ?_⟩
  have hX0 : (0 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h16n : 16 ≤ 2 ^ padicValNat 2 n := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) ha4
  have h16 : (16 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n := by exact_mod_cast h16n
  have hy0 : (2 : ℚ) ^ padicValNat 2 n ≠ 0 := by positivity
  have hu0 : (0 : ℚ) ≤ ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have huy : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ * (2 : ℚ) ^ padicValNat 2 n = 1 :=
    inv_mul_cancel₀ hy0
  have hu : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 16 := by
    nlinarith [mul_le_mul_of_nonneg_left h16 hu0]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) hX0]

end OMAProofR1H2R2H3R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H1 := by
  intro n hn ha1 h4a
  exact OMAProofR1H2R2H3R3H1.odd_part hn ha1 h4a
