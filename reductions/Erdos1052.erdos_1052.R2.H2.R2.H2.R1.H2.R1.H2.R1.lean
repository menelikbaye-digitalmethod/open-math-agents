import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1

/-!
# Core-anchored vs. five-prime simple-support split for double-branching cascades

Reduction of `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2` (`w ∣ c ∨ w ∈ S` with
`q * w ∣ 1 + t` and `p * r ∣ 1 + q`).

Unconditionally proved below:
1. Parity upgrade `2 * (q * w) ∣ 1 + t` using `Odd t`, `Odd q`, and `Odd w`.
2. When `w ∣ c`, we immediately get `1 < c` and `w ∈ c.primeFactors` (`H1`).
3. When `w ∈ S`, we obtain `w < t`, `w ≠ p`, `w ≠ r`, `¬ w ∣ 2 ^ a + 1`, unique parent
   `∀ s ∈ S.erase t, ¬ w ∣ 1 + s`, and five pairwise distinct primes `{t, q, w, p, r} ⊆ S`
   forcing `5 ≤ S.card` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Core-anchored branching parent: the sibling prime `w` divides the odd powerful core `c`
(forcing `1 < c` and `w ∈ c.primeFactors`) with `2 * (q * w) ∣ 1 + t` and `p * r ∣ 1 + q`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → 1 < c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ c.primeFactors →
      p ≠ r → w ≠ q → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      2 * (q * w) ∣ 1 + t → p * r ∣ 1 + q →
      min p r ≤ B

/-- Five-prime simple-support cascade: the sibling prime `w` lies in `S`, forcing five pairwise
distinct primes `{t, q, w, p, r} ⊆ S` (`5 ≤ S.card`), `w < t`, `¬ w ∣ 2 ^ a + 1`, and unique
parent `t` for both `q` and `w`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ S →
      p ≠ r → w ≠ q → w ≠ p → w ≠ r → p < q → r < q → q < t → w < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ w ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s ∧ ¬ w ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      2 * (q * w) ∣ 1 + t → p * r ∣ 1 + q →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow
  have hbody : ∀ B₁ : ℕ,
      (1 < c → ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
        u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
        ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ c.primeFactors →
        p ≠ r → w ≠ q → p < q → r < q → q < t →
        ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
        (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
        (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        2 * (q * w) ∣ 1 + t → p * r ∣ 1 + q →
        min p r ≤ B₁) →
      ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
        u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
        ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
        w.Prime → w ≠ 2 → p ≠ r → w ≠ q → p < q → r < q → q < t →
        ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
        (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
        (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        (w ∣ c ∨ w ∈ S) → q * w ∣ 1 + t → p * r ∣ 1 + q →
        min p r ≤ B := by
    intro B₁ hB₁
    refine ⟨max B₁ B₂, ?_⟩
    intro a S b u ha hcard hsub hS heq t q p r w htS hqS hpS hrS hwP hw2 hpr_ne hwq
      hp_lt_q hr_lt_q hq_lt_t hq_nseed hp_nseed hr_nseed hq_uniq hpr_uniq hw_loc hqw_dvd hpr
    have htP : t.Prime := (hS t htS).1
    have hqP : q.Prime := (hS q hqS).1
    have ht2 : t ≠ 2 := by
      intro h
      have hnb := (hS t htS).2
      rw [h] at hnb
      exact hnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    have hq2 : q ≠ 2 := by
      intro h
      have hnb := (hS q hqS).2
      rw [h] at hnb
      exact hnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    have h2t : 2 ∣ 1 + t := by
      obtain ⟨k, hk⟩ := htP.odd_of_ne_two ht2
      exact ⟨k + 1, by omega⟩
    have hcop2 : Nat.Coprime 2 (q * w) :=
      Nat.coprime_two_left.mpr ((hqP.odd_of_ne_two hq2).mul (hwP.odd_of_ne_two hw2))
    have h2qw : 2 * (q * w) ∣ 1 + t := hcop2.mul_dvd_of_dvd_of_dvd h2t hqw_dvd
    rcases hw_loc with hwc | hwS
    · have hc_pos : 0 < c := hc.pos
      have hc1 : 1 < c := by
        have hw2le := hwP.two_le
        have hle := Nat.le_of_dvd hc_pos hwc
        omega
      have hwpf : w ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hwP, hwc, hc_pos.ne'⟩
      exact (hB₁ hc1 a S ha hcard hsub hS heq t q p r w htS hqS hpS hrS hwpf
        hpr_ne hwq hp_lt_q hr_lt_q hq_lt_t hq_nseed hp_nseed hr_nseed
        hq_uniq hpr_uniq h2qw hpr).trans (le_max_left B₁ B₂)
    · have hw_dvd : w ∣ 1 + t := (dvd_mul_left w q).trans hqw_dvd
      have hq3 : 3 ≤ q := by have := hqP.two_le; omega
      have h2qw_le : 2 * (q * w) ≤ 1 + t := Nat.le_of_dvd (by omega) h2qw
      have hw_lt_t : w < t := by nlinarith
      have ht_er : t ∈ S.erase q := Finset.mem_erase.mpr ⟨by omega, htS⟩
      have hwp : w ≠ p := by
        rintro rfl
        exact (hpr_uniq t ht_er).1 hw_dvd
      have hwr : w ≠ r := by
        rintro rfl
        exact (hpr_uniq t ht_er).2 hw_dvd
      have hw_inv := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.unique_parent_and_nonseed
        (by omega) hc hS heq htS hwS hw_dvd
      have hqw_uniq : ∀ s ∈ S.erase t, ¬ q ∣ 1 + s ∧ ¬ w ∣ 1 + s :=
        fun s hs => ⟨hq_uniq s hs, hw_inv.2 s hs⟩
      let F : Finset ℕ := {t, q, w, p, r}
      have hF_sub : F ⊆ S := by
        intro x hx
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hF5 : F.card = 5 := by
        dsimp [F]
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl)
            · exact hwq rfl
            · omega
            · omega),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact hwp rfl
            · exact hwr rfl),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton]
            exact hpr_ne),
          Finset.card_singleton]
      have hcard5 : 5 ≤ S.card := hF5 ▸ Finset.card_le_card hF_sub
      exact (hB₂ a S ha hcard5 hsub hS heq t q p r w htS hqS hpS hrS hwS
        hpr_ne hwq hwp hwr hp_lt_q hr_lt_q hq_lt_t hw_lt_t
        hq_nseed hw_inv.1 hp_nseed hr_nseed hqw_uniq hpr_uniq h2qw hpr).trans (le_max_right B₁ B₂)
  by_cases hc1 : 1 < c
  · obtain ⟨B₁, hB₁⟩ := h1 c hc hc1 hpow
    exact hbody B₁ (fun _ => hB₁)
  · exact hbody 0 (fun h => False.elim (hc1 h))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1
