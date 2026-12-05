import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2_H3_R1

/-! Control direct repeated-prime supply when four or five odd primes have
exponent one. A large fifth prime leaves the fixed core 3, 5, 7, 13. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2_H3_R1_H2_R1

open Finset
open scoped BigOperators

private theorem bounded_low :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 < 9 → n ≤ B := by
  obtain ⟨T, hT⟩ := OMA.UnitaryCoreAudit.bounded_of_external 257
  refine ⟨256 * T, ?_⟩
  intro n hn ha
  obtain ⟨Q, hQ, _, hself, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.odd_component_data hn
  let a := n.factorization 2
  let m := if a = 0 then 1 else 1 + 2 ^ a
  have hpow : 2 ^ a ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 8 by omega)
  have hm : 0 < m := by dsimp [m]; split <;> positivity
  have hmD : m ≤ 257 := by dsimp [m]; split <;> omega
  have hd : (∏ q ∈ Q, q) ∣ m * ∏ q ∈ Q, (q + 1) := by
    change (∏ q ∈ Q, q) ∣ (if a = 0 then 1 else 1 + 2 ^ a) * ∏ q ∈ Q, (q + 1)
    change (if a = 0 then 1 else 1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
    rw [show (∏ q ∈ Q, (q + 1)) = ∏ q ∈ Q, (1 + q) by simp only [Nat.add_comm _ 1], hsum, hself]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [hself]
  exact Nat.mul_le_mul hpow (hT Q id m hQ hm hmD hd)

private theorem fixed_not_supplier {T : Finset ℕ} {q p : ℕ}
    (hrigid : T = {3, 5, 7, 13}) (hprime : q.Prime) (hq2 : q ≠ 2)
    (hne : ∀ {r}, r ∈ T → q ≠ r) (hp : p ∈ T) : ¬ q ∣ p + 1 := by
  have hq3 := hne (show 3 ∈ T by rw [hrigid]; decide)
  have hq7 := hne (show 7 ∈ T by rw [hrigid]; decide)
  have hnd {r : ℕ} (hr : r.Prime) (hne : q ≠ r) : ¬ q ∣ r :=
    fun h => hne (((Nat.dvd_prime hr).mp h).resolve_left hprime.ne_one)
  have hsmall (p : ℕ) (hp : p ∈ T) : ¬ q ∣ p + 1 := by
    rw [hrigid] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    intro hd
    rcases hp with rfl | rfl | rfl | rfl
    · exact hnd Nat.prime_two hq2 (hprime.dvd_of_dvd_pow (show q ∣ 2^2 from hd))
    · exact (hprime.dvd_mul.mp (show q ∣ 2 * 3 from hd)).elim
        (hnd Nat.prime_two hq2) (hnd Nat.prime_three hq3)
    · exact hnd Nat.prime_two hq2 (hprime.dvd_of_dvd_pow (show q ∣ 2^3 from hd))
    · exact (hprime.dvd_mul.mp (show q ∣ 2 * 7 from hd)).elim
        (hnd Nat.prime_two hq2) (hnd (by decide) hq7)
  exact hsmall p hp

/-- Four simple primes have a rigid support, both on their own and after
removing one large outlier. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    9 ≤ n.factorization 2 → ∀ T : Finset ℕ, T.card = 4 →
      (T = S ∨ ∃ z ∈ S, 1024 ≤ z ∧ T = S.erase z) → T = {3, 5, 7, 13}

/-- Bound the contribution of the unique varying simple prime in the rigid family. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    9 ≤ n.factorization 2 → z ∈ S → 1024 ≤ z → S.erase z = {3, 5, 7, 13} →
      ∀ q ∈ R, q ∣ z + 1 → q ^ min (n.factorization q) ((z + 1).factorization q) ≤ M

/-- Many simple primes remain after the reduction to rigid small supports. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    6 ≤ S.card → ∀ q ∈ R, (∃ p ∈ S, q ∣ p + 1) →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2_H3_R1.H2 := by
  classical
  rintro hFour ⟨M, hM⟩ ⟨D, hD⟩ _ _
  obtain ⟨B, hB⟩ := bounded_low
  refine ⟨max D (max M (max B (1024 ^ 5))), ?_⟩
  intro n hn hpositive hbinary
  dsimp only
  intro hcard q hq hsource
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  change 4 ≤ S.card at hcard
  change (∃ p ∈ S, q ∣ p + 1) at hsource
  change q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ _
  obtain ⟨hqP, hq2, hqrep⟩ := Finset.mem_filter.mp hq
  have hprime := Nat.prime_of_mem_primeFactors hqP
  have hne {r : ℕ} (hr : r ∈ S) : q ≠ r := by
    rintro rfl
    exact hqrep (Finset.mem_filter.mp hr).2.2
  by_cases hmany : 6 ≤ S.card
  · exact (hD n hn hpositive hbinary hmany q hq hsource).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  by_cases ha : 9 ≤ n.factorization 2
  · by_cases hfour : S.card = 4
    · have hrigid : S = {3, 5, 7, 13} := hFour n hn ha S hfour (Or.inl rfl)
      obtain ⟨p, hp, hd⟩ := hsource
      exact False.elim (fixed_not_supplier hrigid hprime hq2 hne hp hd)
    have hfive : S.card = 5 := by omega
    by_cases hbig : ∃ z ∈ S, 1024 ≤ z
    · obtain ⟨z, hz, hzbig⟩ := hbig
      have herase : (S.erase z).card = 4 := by simp only [card_erase_of_mem hz, hfive]
      have hrigid := hFour n hn ha (S.erase z) herase (Or.inr ⟨z, hz, hzbig, rfl⟩)
      change S.erase z = {3, 5, 7, 13} at hrigid
      have hsmall (p : ℕ) (hp : p ∈ S.erase z) : ¬ q ∣ p + 1 :=
        fixed_not_supplier hrigid hprime hq2 (fun hr => hne (Finset.mem_of_mem_erase hr)) hp
      have hzq : q ∣ z + 1 := by
        obtain ⟨p, hp, hd⟩ := hsource
        by_cases hpz : p = z
        · exact hpz ▸ hd
        · exact False.elim (hsmall p (Finset.mem_erase.mpr ⟨hpz, hp⟩) hd)
      have hv : (∑ p ∈ S.erase z, (p + 1).factorization q) = 0 :=
        Finset.sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (hsmall p hp))
      rw [← Finset.sum_erase_add _ _ hz, hv, zero_add]
      exact (hM n z hn hpositive hbinary ha hz hzbig hrigid q hq hzq).trans (le_max_left _ _)
    · have hPpos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos (fun _ _ => by omega)
      have hv : (∏ p ∈ S, (p + 1)).factorization q = ∑ p ∈ S, (p + 1).factorization q := by
        rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
      have hdiv := (hprime.pow_dvd_iff_le_factorization hPpos.ne').mpr
        (show min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ _ by
          rw [hv]; exact min_le_right _ _)
      have huv : (∏ p ∈ S, (p + 1)) ≤ 1024 ^ 5 := calc
        _ ≤ ∏ _p ∈ S, (1024 : ℕ) := by
          apply Finset.prod_le_prod'
          intro p hp
          have : ¬ 1024 ≤ p := fun h => hbig ⟨p, hp, h⟩
          omega
        _ = _ := by simp [hfive]
      exact (Nat.le_of_dvd hPpos hdiv).trans
        (huv.trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hd := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (min_le_left (n.factorization q) (∑ p ∈ S, (p + 1).factorization q))
    exact (Nat.le_of_dvd hn.2 hd).trans
      ((hB n hn (by omega)).trans ((le_max_left _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2_H3_R1_H2_R1
