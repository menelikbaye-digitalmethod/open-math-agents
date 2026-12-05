import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Downward closure, 3-adic leaf budget, small-prime sieve below 200, and `{11, 23}` split

In `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2`, we study the pure-dyadic
residual balance
`(2^(2^t) + 1) * 32768 * (∏ p ∈ Q, (p + 1)) = 2^(2^t + 1) * 19683 * (∏ p ∈ Q, p)`
for `33 ≤ t` where every `p ∈ Q` is a prime with `p ≠ 2, 3` and
`5, 7, 13, 17, 19, 103, 617, 398581 ∉ Q`.

We prove in `theorem main`:
1. **Downward closure**: For any `p ∈ Q` and any prime `q ∉ {2, 3}` dividing `p + 1`, `q ∈ Q`.
2. **Small-prime sieve**: From `5, 7, 13, 17, 19 ∉ Q`, downward closure unconditionally excludes
   `{29, 37, 41, 59, 67, 73, 79, 83, 89, 97, 101, 109, 113, 139, 149, 157, 167, 179, 199}` from `Q`.
3. **3-adic budget**: Since `t ≥ 33 ≥ 1`, `2^t` is even, so `(2^(2^t) + 1) % 3 = 2` is coprime to `3`,
   and any `S ⊆ Q` with `∀ p ∈ S, 3 ∣ p + 1` satisfies `S.card ≤ 9` (`19683 = 3^9`).
4. **Case split on `{11, 23}`**:
   - `H1`: `11 ∈ Q ∨ 23 ∈ Q`, equipped with downward closure, the 19-prime sieve, and the 3-adic budget.
   - `H2`: `11 ∉ Q ∧ 23 ∉ Q`, where downward closure additionally forces `43 ∉ Q`, `47 ∉ Q`, `137 ∉ Q`,
     and `547 ∉ Q` (`11 ∣ 44`, `23 ∣ 48`, `23 ∣ 138`, `137 ∣ 548`).
-/

-- Credit: @dotneet

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open Finset

/-- Bound on `t` when `11 ∈ Q ∨ 23 ∈ Q`, with proved downward closure, small-prime exclusions, and 3-adic budget. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 33 ≤ t →
    (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (∀ r ∈ ({5, 7, 13, 17, 19, 29, 37, 41, 59, 67, 73, 79, 83, 89, 97, 101, 103, 109, 113, 139, 149, 157, 167, 179, 199, 617, 398581} : Finset ℕ), r ∉ Q) →
    (∀ p ∈ Q, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ Q) →
    (∀ S ⊆ Q, (∀ p ∈ S, 3 ∣ p + 1) → S.card ≤ 9) →
    (11 ∈ Q ∨ 23 ∈ Q) →
    (2 ^ (2 ^ t) + 1) * 32768 * (∏ p ∈ Q, (p + 1)) = 2 ^ (2 ^ t + 1) * 19683 * (∏ p ∈ Q, p) → t ≤ T

/-- Bound on `t` when `11 ∉ Q ∧ 23 ∉ Q` (which also excludes `43, 137, 547` from `Q`). -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 33 ≤ t →
    (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (∀ r ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 59, 67, 73, 79, 83, 89, 97, 101, 103, 109, 113, 137, 139, 149, 157, 167, 179, 199, 547, 617, 398581} : Finset ℕ), r ∉ Q) →
    (∀ p ∈ Q, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ Q) →
    (∀ S ⊆ Q, (∀ p ∈ S, 3 ∣ p + 1) → S.card ≤ 9) →
    (2 ^ (2 ^ t) + 1) * 32768 * (∏ p ∈ Q, (p + 1)) = 2 ^ (2 ^ t + 1) * 19683 * (∏ p ∈ Q, p) → t ≤ T

theorem downward_closed {t : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2 ^ (2 ^ t) + 1) * 32768 * (∏ p ∈ Q, (p + 1)) = 2 ^ (2 ^ t + 1) * 19683 * (∏ p ∈ Q, p)) :
    ∀ p ∈ Q, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ Q := by
  intro p hpQ q hq hq2 hq3 hqp
  have hdvd_prod : q ∣ ∏ r ∈ Q, (r + 1) :=
    hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpQ)
  have hdvd_rhs : q ∣ (2 ^ (2 ^ t + 1) * 19683) * (∏ r ∈ Q, r) := by
    rw [← E]
    exact dvd_mul_of_dvd_right hdvd_prod _
  have hcop2 : q.Coprime (2 ^ (2 ^ t + 1)) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow_right _)
  have hcop3 : q.Coprime 19683 := by
    rw [show (19683 : ℕ) = 3 ^ 9 by decide]
    exact (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).pow_right _
  have hdvd_Q : q ∣ ∏ r ∈ Q, r := (hcop2.mul_right hcop3).dvd_of_dvd_mul_left hdvd_rhs
  obtain ⟨r, hrQ, hqr⟩ := Prime.exists_mem_finset_dvd hq.prime hdvd_Q
  have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hQ r hrQ).1).mp hqr
  rwa [hreq]

theorem fermat_coprime_three {t : ℕ} (ht : 1 ≤ t) : Nat.Coprime 3 (2 ^ (2 ^ t) + 1) := by
  have heven : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
  have hmod : (2 ^ (2 ^ t) + 1) % 3 = 2 := by
    rw [heven, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)

theorem three_budget_nine {t : ℕ} {Q S : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hSQ : S ⊆ Q) (hS3 : ∀ p ∈ S, 3 ∣ p + 1)
    (E : (2 ^ (2 ^ t) + 1) * 32768 * (∏ p ∈ Q, (p + 1)) = 2 ^ (2 ^ t + 1) * 19683 * (∏ p ∈ Q, p)) :
    S.card ≤ 9 := by
  have hdvd_lhs : 3 ^ S.card ∣ ∏ p ∈ Q, (p + 1) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hS3).trans (Finset.prod_dvd_prod_of_subset S Q _ hSQ)
  have hdvd_rhs : 3 ^ S.card ∣ 2 ^ (2 ^ t + 1) * (19683 * (∏ p ∈ Q, p)) := by
    rw [← mul_assoc, ← E]
    exact dvd_mul_of_dvd_right hdvd_lhs _
  have hcop2 : (3 ^ S.card).Coprime (2 ^ (2 ^ t + 1)) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have hcopQ : (3 ^ S.card).Coprime (∏ p ∈ Q, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes Nat.prime_three (hQ p hp).1).mpr (hQ p hp).2.2.symm
  have hdvd_19683 : 3 ^ S.card ∣ 19683 :=
    hcopQ.dvd_of_dvd_mul_right (hcop2.dvd_of_dvd_mul_left hdvd_rhs)
  rw [show (19683 : ℕ) = 3 ^ 9 by decide] at hdvd_19683
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdvd_19683

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨T1, hT1⟩ ⟨T2, hT2⟩
  refine ⟨max T1 T2, fun t Q ht hQ h5 h7 h13 h17 h19 h103 h617 h398581 E => ?_⟩
  have hdown := downward_closed hQ E
  have hbudg : ∀ S ⊆ Q, (∀ p ∈ S, 3 ∣ p + 1) → S.card ≤ 9 :=
    fun S hSQ hS3 => three_budget_nine hQ hSQ hS3 E
  have h29 : 29 ∉ Q := fun h => h5 (hdown 29 h 5 (by decide) (by decide) (by decide) (by decide))
  have h37 : 37 ∉ Q := fun h => h19 (hdown 37 h 19 (by decide) (by decide) (by decide) (by decide))
  have h41 : 41 ∉ Q := fun h => h7 (hdown 41 h 7 (by decide) (by decide) (by decide) (by decide))
  have h59 : 59 ∉ Q := fun h => h5 (hdown 59 h 5 (by decide) (by decide) (by decide) (by decide))
  have h67 : 67 ∉ Q := fun h => h17 (hdown 67 h 17 (by decide) (by decide) (by decide) (by decide))
  have h73 : 73 ∉ Q := fun h => h37 (hdown 73 h 37 (by decide) (by decide) (by decide) (by decide))
  have h79 : 79 ∉ Q := fun h => h5 (hdown 79 h 5 (by decide) (by decide) (by decide) (by decide))
  have h83 : 83 ∉ Q := fun h => h7 (hdown 83 h 7 (by decide) (by decide) (by decide) (by decide))
  have h89 : 89 ∉ Q := fun h => h5 (hdown 89 h 5 (by decide) (by decide) (by decide) (by decide))
  have h97 : 97 ∉ Q := fun h => h7 (hdown 97 h 7 (by decide) (by decide) (by decide) (by decide))
  have h101 : 101 ∉ Q := fun h => h17 (hdown 101 h 17 (by decide) (by decide) (by decide) (by decide))
  have h109 : 109 ∉ Q := fun h => h5 (hdown 109 h 5 (by decide) (by decide) (by decide) (by decide))
  have h113 : 113 ∉ Q := fun h => h19 (hdown 113 h 19 (by decide) (by decide) (by decide) (by decide))
  have h139 : 139 ∉ Q := fun h => h5 (hdown 139 h 5 (by decide) (by decide) (by decide) (by decide))
  have h149 : 149 ∉ Q := fun h => h5 (hdown 149 h 5 (by decide) (by decide) (by decide) (by decide))
  have h157 : 157 ∉ Q := fun h => h79 (hdown 157 h 79 (by decide) (by decide) (by decide) (by decide))
  have h167 : 167 ∉ Q := fun h => h7 (hdown 167 h 7 (by decide) (by decide) (by decide) (by decide))
  have h179 : 179 ∉ Q := fun h => h5 (hdown 179 h 5 (by decide) (by decide) (by decide) (by decide))
  have h199 : 199 ∉ Q := fun h => h5 (hdown 199 h 5 (by decide) (by decide) (by decide) (by decide))
  have hsieve1 : ∀ r ∈ ({5, 7, 13, 17, 19, 29, 37, 41, 59, 67, 73, 79, 83, 89, 97, 101, 103, 109, 113, 139, 149, 157, 167, 179, 199, 617, 398581} : Finset ℕ), r ∉ Q := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  by_cases h11_23 : 11 ∈ Q ∨ 23 ∈ Q
  · exact (hT1 t Q ht hQ hsieve1 hdown hbudg h11_23 E).trans (le_max_left T1 T2)
  · have h11 : 11 ∉ Q := fun h => h11_23 (Or.inl h)
    have h23 : 23 ∉ Q := fun h => h11_23 (Or.inr h)
    have h43 : 43 ∉ Q := fun h => h11 (hdown 43 h 11 (by decide) (by decide) (by decide) (by decide))
    have h137 : 137 ∉ Q := fun h => h23 (hdown 137 h 23 (by decide) (by decide) (by decide) (by decide))
    have h547 : 547 ∉ Q := fun h => h137 (hdown 547 h 137 (by decide) (by decide) (by decide) (by decide))
    have hsieve2 : ∀ r ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 59, 67, 73, 79, 83, 89, 97, 101, 103, 109, 113, 137, 139, 149, 157, 167, 179, 199, 547, 617, 398581} : Finset ℕ), r ∉ Q := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact (hT2 t Q ht hQ hsieve2 hdown hbudg E).trans (le_max_right T1 T2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
