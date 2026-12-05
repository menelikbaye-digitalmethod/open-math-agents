import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic

/-! Prime-power and two-prime intervals suffice for all odd composites. -/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1

open Finset

/-- The interval from a prime power's totient to the prime power. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → Odd p → 2 ≤ e →
    ∃ q : ℕ, q.Prime ∧ p^(e-1)*(p-1) < q ∧ q ≤ p^e

/-- The interval from the totient of a product of distinct odd primes to that product. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    ∃ r : ℕ, r.Prime ∧ (p-1)*(q-1) < r ∧ r ≤ p*q

lemma primeCounting_lt_of_prime_in_interval {a b p : ℕ} (hp : p.Prime)
    (ha : a < p) (hb : p ≤ b) : a.primeCounting < b.primeCounting := by
  simp only [← Nat.primesLE_card_eq_primeCounting]
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨hqle, hqp⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨hqle.trans (ha.le.trans hb), hqp⟩
  · intro he
    have hpB : p ∈ b.primesLE := Nat.mem_primesLE.mpr ⟨hb, hp⟩
    rw [← he] at hpB
    exact ha.not_ge (Nat.le_of_mem_primesLE hpB)

private lemma odd_prime_above_totient {n q : ℕ} (hn : 1 < n) (ho : Odd n)
    (hq : q.Prime) (h : n.totient < q) : Odd q := by
  apply hq.odd_of_ne_two
  intro he
  have hpos := Nat.totient_pos.mpr (show 0 < n by omega)
  have hsmall := Nat.totient_eq_one_iff.mp (show n.totient = 1 by omega)
  rcases hsmall with h₁ | h₂
  · omega
  · exact (by decide : ¬ Odd 2) (h₂ ▸ ho)

lemma prime_in_composite_interval (hpow : H1) (hpair : H2) :
    ∀ n : ℕ, 1 < n → Odd n → ∃ q : ℕ, q.Prime ∧ n.totient < q ∧ q ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho
    by_cases hnPrime : n.Prime
    · exact ⟨n, hnPrime, by rw [Nat.totient_prime hnPrime]; omega, le_rfl⟩
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hpo : Odd p := hp.odd_of_ne_two (fun he => ho.not_two_dvd_nat (he ▸ hpd))
    let a := p ^ n.factorization p
    let b := n / a
    have hab : a*b = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have had : p ∣ a := Nat.dvd_ordProj_of_dvd (by omega) hp hpd
    have ha0 : 0 < a := pow_pos hp.pos _
    have ha : 1 < a := hp.one_lt.trans_le (Nat.le_of_dvd ha0 had)
    have hb0 : 0 < b := Nat.ordCompl_pos p (by omega : n ≠ 0)
    by_cases hb : b = 1
    · have hnEq : n = p ^ n.factorization p := by
        rw [hb, mul_one] at hab
        exact hab.symm
      have he : 2 ≤ n.factorization p := by
        by_contra! hsmall
        interval_cases hcases : n.factorization p
        · simp only [pow_zero] at hnEq
          omega
        · simp only [pow_one] at hnEq
          exact hnPrime (hnEq ▸ hp)
      obtain ⟨q, hq, hφ, hle⟩ := hpow p (n.factorization p) hp hpo he
      refine ⟨q, hq, ?_, hnEq ▸ hle⟩
      conv_lhs => rw [hnEq]
      rwa [Nat.totient_prime_pow hp (by omega)]
    · have hb1 : 1 < b := by omega
      have hla : a < n := by
        rw [← hab]
        simpa using Nat.mul_lt_mul_of_pos_left hb1 ha0
      have hlb : b < n := by
        rw [← hab]
        simpa using Nat.mul_lt_mul_of_pos_right ha hb0
      have hao : Odd a := (Nat.odd_mul.mp (hab ▸ ho : Odd (a*b))).1
      have hbo : Odd b := (Nat.odd_mul.mp (hab ▸ ho : Odd (a*b))).2
      obtain ⟨u, hu, huφ, hua⟩ := ih a hla ha hao
      obtain ⟨v, hv, hvφ, hvb⟩ := ih b hlb hb1 hbo
      have huOdd := odd_prime_above_totient ha hao hu huφ
      have hvOdd := odd_prime_above_totient hb1 hbo hv hvφ
      have hc : a.Coprime b := (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left _
      have htot : n.totient = a.totient*b.totient := hab ▸ (Nat.totient_mul hc)
      have hlower : n.totient ≤ (u-1)*(v-1) := by
        rw [htot]
        exact Nat.mul_le_mul (by omega) (by omega)
      have hupper : u*v ≤ n := hab ▸ Nat.mul_le_mul hua hvb
      by_cases he : u = v
      · subst v
        obtain ⟨q, hq, hqlo, hqhi⟩ := hpow u 2 hu huOdd (by decide)
        have hbnd : (u-1)*(u-1) ≤ u*(u-1) := Nat.mul_le_mul_right _ (by omega)
        exact ⟨q, hq, hlower.trans_lt (hbnd.trans_lt (by simpa using hqlo)),
          hqhi.trans (by simpa [pow_two] using hupper)⟩
      · obtain ⟨q, hq, hqlo, hqhi⟩ := hpair u v hu hv huOdd hvOdd he
        exact ⟨q, hq, hlower.trans_lt hqlo, hqhi.trans hupper⟩

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1.H1 := by
  intro hpow hpair n ho _ hφ
  obtain ⟨q, hq, hlo, hhi⟩ :=
    prime_in_composite_interval hpow hpair n (by have := Nat.totient_le n; omega) ho
  exact primeCounting_lt_of_prime_in_interval hq hlo hhi

lemma prime_in_interval_of_primeCounting_lt {a b : ℕ} (h : a.primeCounting < b.primeCounting) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b := by
  simp only [← Nat.primesLE_card_eq_primeCounting] at h
  obtain ⟨p, hp, hnp⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  obtain ⟨hpb, hprime⟩ := Nat.mem_primesLE.mp hp
  exact ⟨p, hprime, lt_of_not_ge (fun hpa => hnp (Nat.mem_primesLE.mpr ⟨hpa, hprime⟩)), hpb⟩

/-- Both families are necessary, so the reduction preserves the strength of the target. -/
theorem iff_hypotheses : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1.H1 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hpow, hpair⟩ => main hpow hpair⟩
  · intro p e hp ho he
    have hp3 : 3 ≤ p := by
      have hneq : p ≠ 2 := fun h => (by decide : ¬ Odd 2) (h ▸ ho)
      have := hp.two_le
      omega
    have hpow : p ≤ p^(e-1) := by
      simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e-1 by omega)
    have htot := Nat.totient_prime_pow hp (show 0 < e by omega)
    have hle : p^(e-1) ≤ p^(e-1)*(p-1) := Nat.le_mul_of_pos_right _ (by omega)
    have hφ : 3 ≤ (p^e).totient := htot ▸ (hp3.trans (hpow.trans hle))
    have hne : ¬ (p^e).Prime := Nat.Prime.not_prime_pow he
    exact htot ▸ prime_in_interval_of_primeCounting_lt (h (p^e) ho.pow hne hφ)
  · intro p q hp hq hpo hqo hne
    have hp3 : 3 ≤ p := by
      have hneq : p ≠ 2 := fun he => (by decide : ¬ Odd 2) (he ▸ hpo)
      have := hp.two_le
      omega
    have hq3 : 3 ≤ q := by
      have hneq : q ≠ 2 := fun he => (by decide : ¬ Odd 2) (he ▸ hqo)
      have := hq.two_le
      omega
    have hc := (Nat.coprime_primes hp hq).mpr hne
    have htot : (p*q).totient = (p-1)*(q-1) := by
      rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq]
    have hφ : 3 ≤ (p*q).totient := by
      rw [htot]
      exact (by decide : 3 ≤ 2*2).trans (Nat.mul_le_mul (by omega) (by omega))
    have hpq : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
    have hn := Nat.not_prime_of_dvd_of_lt (dvd_mul_right p q) hp.two_le hpq
    exact htot ▸ prime_in_interval_of_primeCounting_lt (h (p*q) (hpo.mul hqo) hn hφ)

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1
