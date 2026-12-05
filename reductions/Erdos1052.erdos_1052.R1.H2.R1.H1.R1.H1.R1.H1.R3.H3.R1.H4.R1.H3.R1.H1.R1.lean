import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1

-- Reduction R1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H4.R1.H3.R1.H1
-- Credit: @fullstackzach
/-!
Lifting the dyadic parts of `∏_{p ∈ U} (p + 1)` and clearing the rational gap denominator
reduces the seed-17 finite separation test up to `2^128` to an integer three-ternary-charge
ledger problem in the narrow abundance window `[459/256 * (1 - 2^-90), 459/256)`.

Following the small-prime decomposition pattern of `...R3.H1.R1.H1.R1`, `H1` establishes
the forced small-prime and Mersenne-127 structure (`{5, 7, 11, 13} ⊆ U` together with the
surviving frontier alternatives), and `H2`, `H3`, `H4` exclude the three balanced disjoint
prefix regimes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1
open Finset

theorem lift_dyadic_dvd {U : Finset ℕ}
    (hd : (∏ p ∈ U, ((p + 1) / 2 ^ ((p + 1).factorization 2))) ∣ 27 * (∏ p ∈ U, p)) :
    ∃ a : ℕ, (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ U, p) := by
  classical
  refine ⟨∑ p ∈ U, (p + 1).factorization 2, ?_⟩
  have hmul : (∏ p ∈ U, 2 ^ ((p + 1).factorization 2)) *
      (∏ p ∈ U, ((p + 1) / 2 ^ ((p + 1).factorization 2))) = ∏ p ∈ U, (p + 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hpow : (∏ p ∈ U, 2 ^ ((p + 1).factorization 2)) = 2 ^ (∑ p ∈ U, (p + 1).factorization 2) :=
    Finset.prod_pow_eq_pow_sum U (fun p => (p + 1).factorization 2) 2
  have lhs_eq : 2 ^ (∑ p ∈ U, (p + 1).factorization 2) *
      (∏ p ∈ U, ((p + 1) / 2 ^ ((p + 1).factorization 2))) = ∏ p ∈ U, (p + 1) := by
    rw [← hpow, hmul]
  have rhs_eq : 2 ^ (∑ p ∈ U, (p + 1).factorization 2) * (27 * (∏ p ∈ U, p)) =
      2 ^ (∑ p ∈ U, (p + 1).factorization 2) * 3 ^ 3 * (∏ p ∈ U, p) := by
    ring
  have h1 := Nat.mul_dvd_mul_left (2 ^ (∑ p ∈ U, (p + 1).factorization 2)) hd
  rw [lhs_eq, rhs_eq] at h1
  exact h1

set_option maxRecDepth 8000 in
theorem clear_gap_denom {U : Finset ℕ} (pr : ∀ p ∈ U, p.Prime)
    (hlow : 1 - 1 / (2 : ℚ) ^ 90 ≤
      ((256 * (∏ p ∈ U, (p + 1)) : ℕ) : ℚ) / (27 * 17 * (∏ p ∈ U, p) : ℕ)) :
    (2 ^ 90 - 1) * 459 * (∏ p ∈ U, p) ≤ 2 ^ 90 * 256 * (∏ p ∈ U, (p + 1)) := by
  apply (Nat.cast_le (α := ℚ)).mp
  have ppos : 0 < ∏ p ∈ U, p := prod_pos fun p hp => (pr p hp).pos
  have dpos : (0 : ℚ) < ((27 * 17 * (∏ p ∈ U, p) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 27 * 17) ppos
  have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ dpos).mp hlow)
    (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 90)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by decide : 1 ≤ 2 ^ 90),
    Nat.cast_ofNat, Nat.cast_one] at hmul ⊢
  have eqL : (2 : ℚ) ^ 90 * ((1 - 1 / (2 : ℚ) ^ 90) * (27 * 17 * ((∏ p ∈ U, p : ℕ) : ℚ))) =
      ((2 : ℚ) ^ 90 - 1) * 459 * ((∏ p ∈ U, p : ℕ) : ℚ) := by
    field_simp
    ring
  have eqR : (2 : ℚ) ^ 90 * (256 * ((∏ p ∈ U, (p + 1) : ℕ) : ℚ)) =
      (2 : ℚ) ^ 90 * 256 * ((∏ p ∈ U, (p + 1) : ℕ) : ℚ) := by
    ring
  rw [eqL, eqR] at hmul
  exact hmul

/-- Small-prime and Mersenne-127 structure forced by the narrow abundance interval. -/
def H1 : Prop := ∀ U : Finset ℕ,
    U ⊆ range (2 ^ 128 + 1) →
    (∀ p ∈ U, p.Prime ∧ 3 < p ∧ p ∉ ({17, 23, 137, 547} : Finset ℕ)) →
    (∃ a : ℕ, (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ U, p)) →
    256 * (∏ p ∈ U, (p + 1)) < 459 * (∏ p ∈ U, p) →
    (2 ^ 90 - 1) * 459 * (∏ p ∈ U, p) ≤ 2 ^ 90 * 256 * (∏ p ∈ U, (p + 1)) →
    5 ∈ U ∧ 7 ∈ U ∧ 11 ∈ U ∧ 13 ∈ U ∧
      (19 ∈ U ∨
        (29 ∉ U ∧ 31 ∈ U ∧ 43 ∈ U ∧
          (47 ∈ U ∨ (59 ∉ U ∧ 61 ∈ U ∧ 79 ∈ U ∧ (103 ∉ U ∨ 127 ∈ U)))))

/-- Exclude the branch containing `{5, 7, 11, 13, 19}`. -/
def H2 : Prop := ∀ U : Finset ℕ,
    U ⊆ range (2 ^ 128 + 1) →
    (∀ p ∈ U, p.Prime ∧ 3 < p ∧ p ∉ ({17, 23, 137, 547} : Finset ℕ)) →
    (({5, 7, 11, 13, 19} : Finset ℕ) ⊆ U) →
    (∃ a : ℕ, (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ U, p)) →
    256 * (∏ p ∈ U, (p + 1)) < 459 * (∏ p ∈ U, p) →
    (2 ^ 90 - 1) * 459 * (∏ p ∈ U, p) ≤ 2 ^ 90 * 256 * (∏ p ∈ U, (p + 1)) →
    False

/-- Exclude the `{5, 7, 11, 13, 31, 43}` branches with `19, 29 ∉ U` and either `47 ∈ U`
or `{61, 79, 103, 127} ⊆ U` with `59 ∉ U`. -/
def H3 : Prop := ∀ U : Finset ℕ,
    U ⊆ range (2 ^ 128 + 1) →
    (∀ p ∈ U, p.Prime ∧ 3 < p ∧ p ∉ ({17, 23, 137, 547} : Finset ℕ)) →
    (({5, 7, 11, 13, 31, 43} : Finset ℕ) ⊆ U) →
    (∃ a : ℕ, (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ U, p)) →
    256 * (∏ p ∈ U, (p + 1)) < 459 * (∏ p ∈ U, p) →
    (2 ^ 90 - 1) * 459 * (∏ p ∈ U, p) ≤ 2 ^ 90 * 256 * (∏ p ∈ U, (p + 1)) →
    19 ∉ U →
    29 ∉ U →
    (47 ∈ U ∨ (59 ∉ U ∧ 61 ∈ U ∧ 79 ∈ U ∧ 103 ∈ U ∧ 127 ∈ U)) →
    False

/-- Exclude the remaining `{5, 7, 11, 13, 31, 43, 61, 79}` branch with `19, 29, 47, 59, 103 ∉ U`. -/
def H4 : Prop := ∀ U : Finset ℕ,
    U ⊆ range (2 ^ 128 + 1) →
    (∀ p ∈ U, p.Prime ∧ 3 < p ∧ p ∉ ({17, 23, 137, 547} : Finset ℕ)) →
    (({5, 7, 11, 13, 31, 43, 61, 79} : Finset ℕ) ⊆ U) →
    (∃ a : ℕ, (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ U, p)) →
    256 * (∏ p ∈ U, (p + 1)) < 459 * (∏ p ∈ U, p) →
    (2 ^ 90 - 1) * 459 * (∏ p ∈ U, p) ≤ 2 ^ 90 * 256 * (∏ p ∈ U, (p + 1)) →
    19 ∉ U →
    29 ∉ U →
    47 ∉ U →
    59 ∉ U →
    103 ∉ U →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 U hrange allowed hdvd hub
  by_contra! hlow
  have hled := lift_dyadic_dvd hdvd
  have hub459 : 256 * (∏ p ∈ U, (p + 1)) < 459 * (∏ p ∈ U, p) := by
    rw [show 27 * 17 = 459 by decide] at hub
    exact hub
  have hgap := clear_gap_denom (fun p hp => (allowed p hp).1) hlow
  obtain ⟨h5, h7, h11, h13, hbranch⟩ := h1 U hrange allowed hled hub459 hgap
  by_cases h19 : 19 ∈ U
  · have known : ({5, 7, 11, 13, 19} : Finset ℕ) ⊆ U := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact h2 U hrange allowed known hled hub459 hgap
  · obtain ⟨hn29, h31, h43, hsub⟩ := hbranch.resolve_left h19
    have known43 : ({5, 7, 11, 13, 31, 43} : Finset ℕ) ⊆ U := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    by_cases h47 : 47 ∈ U
    · exact h3 U hrange allowed known43 hled hub459 hgap h19 hn29 (Or.inl h47)
    · obtain ⟨hn59, h61, h79, h103_or_127⟩ := hsub.resolve_left h47
      by_cases h103 : 103 ∈ U
      · have h127 : 127 ∈ U := h103_or_127.resolve_left (fun hn103 => hn103 h103)
        exact h3 U hrange allowed known43 hled hub459 hgap h19 hn29
          (Or.inr ⟨hn59, h61, h79, h103, h127⟩)
      · have known79 : ({5, 7, 11, 13, 31, 43, 61, 79} : Finset ℕ) ⊆ U := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        exact h4 U hrange allowed known79 hled hub459 hgap h19 hn29 h47 hn59 h103

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1
