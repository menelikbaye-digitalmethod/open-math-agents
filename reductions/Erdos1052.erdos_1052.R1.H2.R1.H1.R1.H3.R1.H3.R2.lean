import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.FieldTheory.Finite.Basic

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R2
-- Credit: @Rexarrior
-- Descending through p ↦ (p+1)/2 whenever the latter is a prime of n removes
-- every interior prime of a Cunningham chain of the second kind. A chain based
-- at an odd prime r cannot reach index r-1, by Fermat. H1 bounds terminal
-- primes with composite half-successor. H2 bounds only broken links with a
-- prime half-successor; unitary perfection forces even exponent at each break.
-- Fixed-support-size finiteness is Subbarao–Warren as formalized in R1;
-- the finite-union observation was also recorded by @ayutaz (desk note 195223).
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    ∀ p ∈ n.primeFactors, 3 < p → ¬ ((p+1)/2).Prime → p ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    ∀ p ∈ S, n.factorization p % 2 = 0 → ((p+1)/2).Prime →
      ¬ (p+1)/2 ∣ n → p ≤ A

lemma chain_stop {r k : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hc : ∀ i ≤ k, (2 ^ i * (r - 1) + 1).Prime) : k < r - 1 := by
  by_contra! hk
  have ht := hc (r-1) hk
  have hcop : Nat.Coprime 2 r := (hr.coprime_iff_not_dvd.mpr (by
    intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)).symm
  have hm := ((Nat.ModEq.pow_card_sub_one_eq_one hr hcop).mul_right (r-1)).add_right 1
  have hdiv : r ∣ 2^(r-1)*(r-1)+1 := (hm.dvd_iff (dvd_refl r)).mpr (by
    simp [Nat.sub_add_cancel (by omega : 1 ≤ r)])
  have heq := (Nat.dvd_prime ht).mp hdiv
  have hlarge : 2 ≤ (2:ℕ)^(r-1) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r-1))
  have hprod := Nat.mul_le_mul_right (r-1) hlarge
  omega


lemma chain_descent {P : Finset ℕ} {B : ℕ} (hB : 3 ≤ B)
    (hp : ∀ p ∈ P, p.Prime)
    (step : ∀ p ∈ P, B < p → (p+1)/2 ∈ P) :
    ∀ p ∈ P, 2 < p → ∃ r k : ℕ, r.Prime ∧ 2 < r ∧ r ≤ B ∧
      p = 2^k * (r-1)+1 ∧ ∀ i ≤ k, (2^i * (r-1)+1).Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hm h2
    have hprime := hp p hm
    by_cases hb : p ≤ B
    · refine ⟨p, 0, hprime, h2, hb, by simp; omega, ?_⟩
      intro i hi
      have : i = 0 := by omega
      simpa [this, Nat.sub_add_cancel (by omega : 1 ≤ p)] using hprime
    · let c := (p+1)/2
      have hodd := hprime.eq_two_or_odd
      have he : p+1 = 2*c := by dsimp [c]; omega
      obtain ⟨r,k,hr,hr2,hrB,hc,hchain⟩ :=
        ih c (by omega) (step p hm (by omega)) (by omega)
      have hpk : p = 2^(k+1)*(r-1)+1 := by rw [pow_succ, Nat.mul_right_comm (2^k) 2 (r-1)]; omega
      refine ⟨r,k+1,hr,hr2,hrB,hpk,?_⟩
      intro i hi
      by_cases h : i ≤ k
      · exact hchain i h
      · have hiEq : i = k+1 := by omega
        rw [hiEq, ← hpk]
        exact hprime

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H3 := by
  classical
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  let B := 3+C+D
  let K := 2^B*B+2
  let T : Set ℕ := {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ K}
  have hT : T.Finite := by
    apply ((Set.finite_Iic K).biUnion fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset
    intro n hn
    exact Set.mem_biUnion (Set.mem_Iic.mpr hn.2) ⟨hn.1,rfl⟩
  obtain ⟨A,hA⟩ := (hT.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn S hS hs hbad h3 ha hq
  apply hA
  refine ⟨n, ⟨hn, ?_⟩, rfl⟩
  have hb : 3 ≤ B := by dsimp [B]; omega
  have step : ∀ p ∈ n.primeFactors, B < p → (p+1)/2 ∈ n.primeFactors := by
    intro p hp hl
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hodd := hpr.eq_two_or_odd
    let c := (p+1)/2
    have he : p+1 = 2*c := by dsimp [c]; omega
    have hcp : c.Prime := by
      by_contra h
      have := hC n hn S hS hs hbad h3 ha hq p hp (by omega) h
      dsimp [B] at hl; omega
    apply Nat.mem_primeFactors.mpr
    refine ⟨hcp, ?_, hn.2.ne'⟩
    by_contra hnd
    have hEven : n.factorization p % 2 = 0 := by
      by_contra ho
      have hd : 1+p^1 ∣ 1+p^n.factorization p :=
        one_add_pow_dvd_of_odd_mul (by omega)
      have hdiv : c ∣ 1+p^1 := by rw [pow_one, Nat.add_comm, he]; exact dvd_mul_left _ _
      exact hnd (dvd_of_dvd_two_mul (cop2 hcp (by omega))
        (dvd_two_mul_of_src hn hp (hdiv.trans hd)))
    have hpos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hp
    have hpS := (hS p).mpr ⟨hpr, by omega,
      (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have := hD n hn S hS hs hbad h3 ha hq p hpS hEven hcp hnd
    dsimp [B] at hl; omega
  suffices hsub : n.primeFactors ⊆ Finset.range K by
    simpa using Finset.card_le_card hsub
  intro p hp
  apply Finset.mem_range.mpr
  by_cases h2 : 2 < p
  · obtain ⟨r,k,hr,hr2,hrB,hpk,hchain⟩ :=
      chain_descent hb (fun _ h => Nat.prime_of_mem_primeFactors h) step p hp h2
    have hk := chain_stop hr hr2 hchain
    have hpow : 2^k ≤ (2:ℕ)^B := Nat.pow_le_pow_right (by decide) (by omega)
    have hh := Nat.mul_le_mul hpow (show r-1 ≤ B by omega)
    dsimp [K]; omega
  · dsimp [K]; have := Nat.one_le_pow B 2 (by decide); nlinarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2
