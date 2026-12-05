import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H3.R1
-- Credit: @nickolasnielsen23

-- The hypotheses of H1 are contradictory. With p1 = 2478250459649 and e1 = 2 mod 4,
-- 313 divides p1^2 + 1, hence 1 + p1^e1, hence 2n. Neither 313 nor 157 can lie in S
-- (a single admissibility factor already exceeds 2101/2097), so both are simple prime
-- factors of n; then 314 = 2 * 157 and 158 = 2 * 79 force 79 to divide n, but 79 < 152
-- is not on the allowed list.

namespace OMA.Step_H3_R1_H1

lemma dvd_one_add_pow_of_mod4 {b p e : ℕ} (hp : p ∣ b ^ 2 + 1) (hmod : e % 4 = 2) :
    p ∣ 1 + b ^ e := by
  have hq : e = 2 * (2 * (e / 4) + 1) := by omega
  rw [hq, pow_mul, add_comm]
  have hodd : Odd (2 * (e / 4) + 1) := ⟨e / 4, rfl⟩
  exact hp.trans (by simpa using hodd.nat_add_dvd_pow_add_pow (b ^ 2) 1)

lemma dvd_313 : 313 ∣ 2478250459649 ^ 2 + 1 := by
  norm_num

lemma factor_le_prod (S : Finset ℕ) (hc : ∀ z ∈ S, S.card + 3 ≤ z) {a : ℕ} (ha : a ∈ S) :
    ((a : ℚ) + 1) / ((a : ℚ) - 2 - (S.card : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
  rw [← Finset.mul_prod_erase S _ ha]
  have hpos : ∀ z ∈ S, (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
    intro z hz
    have h := hc z hz
    have h' : ((S.card : ℕ) : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast h
    linarith
  have hone : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    rw [one_le_div (hpos z hz)]
    linarith
  have hprod : (1 : ℚ) ≤ ∏ z ∈ S.erase a, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    have := Finset.prod_le_prod (s := S.erase a) (f := fun (_ : ℕ) => (1 : ℚ))
      (g := fun (z : ℕ) => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))
      (fun _ _ => zero_le_one) (fun z hz => hone z (Finset.mem_of_mem_erase hz))
    simpa using this
  have h0 : (0 : ℚ) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 2 - (S.card : ℚ)) :=
    le_trans zero_le_one (hone a ha)
  exact le_mul_of_one_le_right h0 hprod

lemma not_mem_of_small (S : Finset ℕ) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {a : ℕ} (hsmall : (2101 : ℚ) / 2097 * ((a : ℚ) - 2) < (a : ℚ) + 1) : a ∉ S := by
  intro ha
  have hle := (factor_le_prod S (fun z hz => (hadm1 z hz).2) ha).trans hadm2
  have h := (hadm1 a ha).2
  have h' : ((S.card : ℕ) : ℚ) + 3 ≤ (a : ℚ) := by exact_mod_cast h
  have hpos : (0 : ℚ) < (a : ℚ) - 2 - (S.card : ℚ) := by linarith
  rw [div_le_iff₀ hpos] at hle
  have hc0 : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
  nlinarith

end OMA.Step_H3_R1_H1

open OMA.Step_H3_R1_H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R1.H1 := by
  refine ⟨0, fun n h _hsq S hS hadm1 hadm2 _h3 _h5 _h7 _h19 _hres _h31 hgap _h223 _hmod32
    _h65537 _h512 hp1S _hp2S hmod4 _hp2_8 _hp2_not16 => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect h).1.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h
  have hdvd : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n := by
    intro p hp
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp
  -- a prime factor of n outside S has exponent one, so 1 + q divides 2 n
  have hsimple : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q ∉ S → 1 + q ∣ 2 * n := by
    intro q hq hq2 hqn hqS
    have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
    have hge1 : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn0).mp hqn
    have hlt2 : ¬ 2 ≤ n.factorization q := fun h2 =>
      hqS ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    have h1 : n.factorization q = 1 := by omega
    have := hdvd q hmem
    rwa [h1, pow_one] at this
  have hp1_data := (hS 2478250459649).mp hp1S
  have hp1_n : 2478250459649 ∣ n := (dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hp1_data.2.2
  have hp1_mem : 2478250459649 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp1_data.1, hp1_n, hn0⟩
  have h313_2n : 313 ∣ 2 * n := (dvd_one_add_pow_of_mod4 dvd_313 hmod4).trans (hdvd _ hp1_mem)
  have h313_n : 313 ∣ n := (by norm_num : Nat.Coprime 313 2).dvd_of_dvd_mul_left h313_2n
  have h313_S : (313 : ℕ) ∉ S := not_mem_of_small S hadm1 hadm2 (by norm_num)
  have h314 : 1 + 313 ∣ 2 * n := hsimple 313 (by norm_num) (by norm_num) h313_n h313_S
  have h157_n : 157 ∣ n := by
    have h157 : 157 ∣ 2 * n := (by norm_num : (157 : ℕ) ∣ 1 + 313).trans h314
    exact (by norm_num : Nat.Coprime 157 2).dvd_of_dvd_mul_left h157
  have h157_S : (157 : ℕ) ∉ S := not_mem_of_small S hadm1 hadm2 (by norm_num)
  have h158 : 1 + 157 ∣ 2 * n := hsimple 157 (by norm_num) (by norm_num) h157_n h157_S
  have h79_n : 79 ∣ n := by
    have h79 : 79 ∣ 2 * n := (by norm_num : (79 : ℕ) ∣ 1 + 157).trans h158
    exact (by norm_num : Nat.Coprime 79 2).dvd_of_dvd_mul_left h79
  rcases hgap 79 (by norm_num) h79_n (by norm_num) with e | e | e | e | e | e <;> norm_num at e
