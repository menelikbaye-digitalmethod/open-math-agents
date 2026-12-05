import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Squarefree

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2

/-- A repeated prime of the seed would be a repeated odd prime of n other than 3. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → padicValNat 2 n % 2^25 = 2^24 →
    Squarefree (2 ^ padicValNat 2 n + 1)

/-- Bound the primes indexing the odd part of the exponent, without bounding their multiplicities. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → padicValNat 2 n % 2^25 = 2^24 →
    ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 2^24 → p ≤ B

/-- Bound the number of distinct seed primes, without bounding their sizes. -/
def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → padicValNat 2 n % 2^25 = 2^24 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ K

theorem chain_bound {x B : ℕ} (hx : 1 < x) (hB : 0 < B) (m : ℕ)
    (hm : Odd m) (hs : Squarefree (x^m+1))
    (hb : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B) :
    m ≤ B ^ (x^m+1).primeFactors.card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      exact Nat.one_le_pow _ _ hB
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hpm : p ∣ m := Nat.minFac_dvd m
    obtain ⟨t,eq⟩ := hpm
    have hot : Odd t := (Nat.odd_mul.mp (eq ▸ hm)).2
    have ht : 0 < t := by obtain ⟨k,hk⟩ := hot; omega
    have hlt : t < m := by rw [eq]; nlinarith [hp.one_lt]
    have hdiv : x^t+1 ∣ x^m+1 := by
      rw [eq, mul_comm p t, pow_mul]
      simpa using (Nat.odd_mul.mp (eq ▸ hm)).1.nat_add_dvd_pow_add_pow (x^t) 1
    have small := ih t hlt hot (hs.squarefree_of_dvd hdiv)
      (fun r hr hd => hb r hr (hd.trans (eq ▸ dvd_mul_left t p)))
    obtain ⟨z,hz⟩ := hdiv
    have hdiv' : x^t+1 ∣ x^m+1 := ⟨z,hz⟩
    have bigger : x^t < x^m := Nat.pow_lt_pow_right hx hlt
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz; omega
    let q := z.minFac
    have hq := Nat.minFac_prime hz1
    have hqd := Nat.minFac_dvd z
    have fresh : q ∉ (x^t+1).primeFactors := by
      intro bad
      apply Nat.squarefree_iff_prime_squarefree.mp hs q hq
      rw [hz]
      exact Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors bad) hqd
    have present : q ∈ (x^m+1).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hq,hz ▸ dvd_mul_of_dvd_right hqd _,by positivity⟩
    have cnt := Finset.card_le_card (Finset.insert_subset present
      (Nat.primeFactors_mono hdiv' (by positivity)))
    rw [Finset.card_insert_of_notMem fresh] at cnt
    calc m = p*t := eq
         _ ≤ B * B^(x^t+1).primeFactors.card := Nat.mul_le_mul (hb p hp ⟨t,eq⟩) small
         _ = B^((x^t+1).primeFactors.card+1) := by rw [pow_succ, mul_comm]
         _ ≤ B^(x^m+1).primeFactors.card := Nat.pow_le_pow_right hB cnt

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  rintro h1 ⟨B,hB⟩ ⟨K,hK⟩
  refine ⟨2^24*(B+1)^K, fun n hn hu he hr => ?_⟩
  let a := padicValNat 2 n
  let m := a / 2^24
  change a % 33554432 = 16777216 at hr
  have eq : a = 2^24*m := by dsimp [m]; change a = 16777216*(a/16777216); omega
  have odd : Odd m := by
    refine ⟨a / 33554432, ?_⟩
    change a/16777216 = 2*(a/33554432)+1
    omega
  have hs := h1 n hn hu he hr
  change Squarefree (2^a+1) at hs
  have count := hK n hn hu he hr
  change (2^a+1).primeFactors.card ≤ K at count
  have seed : (2^(2^24))^m = 2^a := by rw [← pow_mul, ← eq]
  have big : 1 < (2 : ℕ)^(2^24) := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have bound := chain_bound (x := 2^(2^24)) (B := B+1)
    big (Nat.zero_lt_succ _) m odd (by rw [seed]; exact hs)
    (fun p hp hd => (hB n hn hu he hr p hp hd).trans (by omega))
  rw [seed] at bound
  change a ≤ _
  rw [eq]
  exact Nat.mul_le_mul_left _ (bound.trans (Nat.pow_le_pow_right (by omega) count))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2
