import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1

/-! The core valuation count adapts npnelson's earlier registered reduction
Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1 to a general numerator.
Here each parent shift has a unique odd prime outside the fixed core. -/

namespace OMA.PureCoreCofactor

open Finset

/-- At a prime of the fixed odd core, all simple-vertex shifts together can
use at most the exponent supplied by the core. -/
theorem core_budget {a c d K : ℕ} {S : Finset ℕ} (odd : Odd c)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hd : d ∈ c.primeFactors) : (∑ p ∈ S, (1+p).factorization d) ≤ c.factorization d := by
  obtain ⟨prime, dvd, hc⟩ := Nat.mem_primeFactors.mp hd
  have hd2 : ¬d ∣ 2 := by
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h
    obtain ⟨u,hu⟩ := odd
    obtain ⟨v,hv⟩ := dvd
    omega
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hshift : (∏ p ∈ S,(1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have simple : (∏ p ∈ S,p).factorization d = 0 := by
    rw [Nat.factorization_prod_apply (g:=fun p : ℕ => p) (fun p hp => (hpr p hp).1.ne_zero)]
    apply sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (hpr p hp).1).mp h
    exact (hpr d hp).2 (dvd_mul_of_dvd_right dvd _)
  have div : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*(∏ p ∈ S,p) := bal ▸ dvd_mul_left _ _
  have le := (Nat.factorization_le_iff_dvd hshift (by positivity)).mpr div d
  rw [Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega),
      Nat.factorization_mul (by positivity : 2*(2^a*c) ≠ 0) hprod,
      Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity : 2^a*c ≠ 0),
      Nat.factorization_mul (by positivity : 2^a ≠ 0) hc] at le
  simpa only [Finsupp.add_apply, simple, Nat.factorization_eq_zero_of_not_dvd hd2,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hd2 (prime.dvd_of_dvd_pow h)),
    zero_add, add_zero] using le

/-- Count each shift meeting the core at least once, and then sum all the
available valuations prime by prime. -/
theorem core_hit_count {a c K : ℕ} {S : Finset ℕ} (odd : Odd c)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (S.filter (fun p => ∃ d ∈ c.primeFactors, d ∣ 1+p)).card ≤
      ∑ d ∈ c.primeFactors, c.factorization d := by
  classical
  let T := S.filter (fun p => ∃ d ∈ c.primeFactors, d ∣ 1+p)
  change T.card ≤ _
  calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, ∑ d ∈ c.primeFactors, (1+p).factorization d := by
      apply sum_le_sum
      intro p hp
      obtain ⟨d, hd, hdiv⟩ := (mem_filter.mp hp).2
      exact (Nat.prime_of_mem_primeFactors hd |>.factorization_pos_of_dvd (by omega) hdiv).trans_le
        (single_le_sum (f:=fun d => (1+p).factorization d) (fun _ _ => Nat.zero_le _) hd)
    _ ≤ ∑ p ∈ S, ∑ d ∈ c.primeFactors, (1+p).factorization d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ d ∈ c.primeFactors, ∑ p ∈ S, (1+p).factorization d := sum_comm
    _ ≤ _ := sum_le_sum fun _ hd => core_budget odd hpr bal hd

/-- In a shift of the form 2^j*k*q with k dividing the core, q is its unique
odd prime factor outside the core. Thus chosen parents distinguish the children. -/
theorem parent_count {a c : ℕ} {S Q : Finset ℕ} (hc : c ≠ 0)
    (hpr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c) (hodd : ∀ q ∈ Q, q ≠ 2)
    (hQ : Q ⊆ S) (hw : ∀ q ∈ Q, ∃ s ∈ S, ∃ j k : ℕ,
      1 < k ∧ k ∣ c ∧ 1+s = 2^j*k*q) :
    Q.card ≤ (S.filter (fun s => ∃ d ∈ c.primeFactors, d ∣ 1+s)).card := by
  classical
  choose! par hs j k hk hd he using hw
  apply card_le_card_of_injOn par
  · intro q hq
    let d := (k q).minFac
    have dp : d.Prime := Nat.minFac_prime (by have := hk q hq; omega)
    have dk : d ∣ k q := Nat.minFac_dvd _
    have dc := dk.trans (hd q hq)
    exact mem_filter.mpr ⟨hs q hq, d, Nat.mem_primeFactors.mpr ⟨dp,dc,hc⟩,
      (he q hq) ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dk _) _⟩
  · intro q hq r hr same
    have prime := (hpr q (hQ hq)).1
    have hno := (hpr q (hQ hq)).2
    have div : q ∣ 2^(j r)*k r*r := by
      rw [← he r hr, ← same, he q hq]
      exact dvd_mul_left _ _
    rcases prime.dvd_mul.mp div with d | d
    · rcases prime.dvd_mul.mp d with two | core
      · exact ((hodd q hq) ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
          (prime.dvd_of_dvd_pow two))).elim
      · exact (hno (dvd_mul_of_dvd_right (core.trans (hd r hr)) _)).elim
    · exact (Nat.prime_dvd_prime_iff_eq prime (hpr r (hQ hr)).1).mp d

end OMA.PureCoreCofactor

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro c odd _
  refine ⟨0, ∑ d ∈ c.primeFactors, c.factorization d, ?_⟩
  intro a S b u T _ _ bounds primes bal _
  have hc : c ≠ 0 := by obtain ⟨k,h⟩ := odd; omega
  apply le_trans _ (OMA.PureCoreCofactor.core_hit_count odd primes bal)
  apply OMA.PureCoreCofactor.parent_count hc primes
  · intro q hq
    have hs : q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have := (Finset.mem_Icc.mp (bounds hs)).1
    omega
  · intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  · intro q hq
    obtain ⟨s, hs, j, k, _, hk, hd, _, _, eq, _⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨s, hs, j, k, hk, hd, eq⟩
