import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

/-!
The odd primes counted here are 7 mod 8, so none comes from the factor
2^a+1. Outside the fixed odd kernel's unitary divisor sum, balance forces
each one to occur in a shifted support prime. Its odd part either equals
the counted prime (a chain link), or has a nontrivial odd cofactor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1

def H1 : Prop := ∀ q a : ℕ, q.Prime → 32 ∣ 1 + q → ¬ q ∣ 2^a+1

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q => ∃ s ∈ S, ordCompl[2] (1+s) = q)).card ≤ K

def H3 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q => ∃ s ∈ S, q ∣ ordCompl[2] (1+s) ∧ q < ordCompl[2] (1+s))).card ≤ K

theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H1 := by
  classical
  intro hseed hlink hbranch c hc hpow
  obtain ⟨L, hL⟩ := hlink c hc hpow
  obtain ⟨B, hB⟩ := hbranch c hc hpow
  let U := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  refine ⟨U.primeFactors.card + L + B, ?_⟩
  intro a S b u ha hcard hsub hp hbal
  let E := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  let A := E.filter (fun q => ∃ s ∈ S, ordCompl[2] (1+s) = q)
  let D := E.filter (fun q => ∃ s ∈ S, q ∣ ordCompl[2] (1+s) ∧ q < ordCompl[2] (1+s))
  have hA : A.card ≤ L := hL a S ha hcard hsub hp hbal
  have hD : D.card ≤ B := hB a S ha hcard hsub hp hbal
  have fac : u = (2^a+1)*U := sigma_power_two_times (by omega) hc
  have cover : E ⊆ U.primeFactors ∪ A ∪ D := by
    intro q hq
    obtain ⟨hqS, _, h32, _⟩ := Finset.mem_filter.mp hq
    have prime := (hp q hqS).1
    have dvdP : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hqS
    have dv := dvd_mul_of_dvd_right dvdP (2*b)
    rw [← hbal, fac] at dv
    rcases prime.dvd_mul.mp dv with h | h
    · have dU := (prime.dvd_mul.mp h).resolve_left (hseed q a prime h32)
      have hU : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨prime, dU, hU⟩))
    · obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp h
      have odd : ¬ 2 ∣ q := by omega
      have hd := Nat.dvd_ordCompl_of_dvd_not_dvd hqs odd
      have le := Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega : 1+s ≠ 0)) hd
      rcases le.eq_or_lt with he | hl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hq, s, hs, he.symm⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, s, hs, hd, hl⟩)
  have := Finset.card_le_card cover
  have := Finset.card_union_le (U.primeFactors ∪ A) D
  have := Finset.card_union_le U.primeFactors A
  change E.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1
