import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1

/-!
# A sparse-core exclusion and a shared bound for two prime half-shifts

The first step requires every ordinary repeated core to have two primes,
reciprocal mass above 1/39, and a seed divisor at least 43 that is 19 modulo 24.
The second step retains the cores satisfying the necessary conditions and the roots
whose first two half-shifts escape the joint five-adic bound proved below.
The terminal argument extends the finite path method for unitary perfect
numbers and the signed Euler estimate from PR #95817. The two endpoint
residues also occur in the sibling reduction for exponents 1 modulo 4.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H2_R2

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1 (shifts_four_mod_five_bound)

private theorem route {a c r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (primes : ∀ p ∈ S, p.Prime)
    (hd : r ∣ 2 ^ (a + 1) * c * ∏ p ∈ S, p) : r ∣ c ∨ r ∈ S := by
  rcases hr.dvd_mul.mp hd with h | h
  · apply Or.inl
    exact (hr.dvd_mul.mp h).resolve_left fun h₂ =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h₂))
  · obtain ⟨p, hp, hrd⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hr (primes p hp)).mp hrd) ▸ hp)

private theorem seed_not_in_shift {a c V r x : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (balance : (2 ^ a + 1) * V * (∏ p ∈ S, (p+1)) = 2 ^ (a+1) * c * (∏ p ∈ S, p))
    (hr : r ∈ S) (hx : x ∈ S) (hr2 : r ≠ 2) (seed : r ∣ 2 ^ a + 1) : ¬ r ∣ x+1 := by
  intro hd
  have hshift := hd.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hx)
  have hboth := Nat.mul_dvd_mul (seed.mul_right V) hshift
  rw [balance, ← mul_prod_erase S (fun p : ℕ => p) hr] at hboth
  have rem : r ∣ 2 ^ (a+1) * c * (∏ p ∈ S.erase r, p) := by
    apply Nat.dvd_of_mul_dvd_mul_left (primes r hr).1.pos
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hboth
  rcases route (primes r hr).1 hr2 (fun p hp => (primes p (mem_erase.mp hp).2).1) rem with d | d
  · exact (primes r hr).2 (dvd_mul_of_dvd_right d _)
  · exact (mem_erase.mp d).1 rfl

/-- Roots in either residue class share one pool of endpoints. Interior
endpoints spend one five each. Exterior endpoints are distinct prime divisors
of the fixed core congruent to 19 modulo 30. -/
theorem budgets {a c V : ℕ} {S T : Finset ℕ} (hc : c ≠ 0)
    (primes : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (balance : (2^a+1)*V*(∏ p ∈ S, (p+1)) = 2^(a+1)*c*(∏ p ∈ S, p))
    (roots : ∀ p ∈ T, p ∈ S ∧ (fun t : ℕ => (t+1)/2) p ∈ S ∧
      ((p % 120 = 97 ∧ p ∣ 2^a+1) ∨ (p % 120 = 73 ∧ ((fun t : ℕ => (t+1)/2) ((fun t : ℕ => (t+1)/2) p)).Prime))) :
    (T.filter (fun p => (fun t : ℕ => if t%120=97 then (t+1)/2 else ((t+1)/2+1)/2) p ∈ S)).card ≤ c.factorization 5 + 1 ∧
    (T.filter (fun p => (fun t : ℕ => if t%120=97 then (t+1)/2 else ((t+1)/2+1)/2) p ∉ S)).card ≤ (c.primeFactors.filter (fun r => r % 30 = 19)).card ∧
    T.card ≤ c.factorization 5 + 1 + (c.primeFactors.filter (fun r => r % 30 = 19)).card := by
  let half (p : ℕ) := (p+1)/2
  let endpoint (p : ℕ) := if p%120=97 then half p else half (half p)
  change ∀ p ∈ T, p ∈ S ∧ half p ∈ S ∧
      ((p % 120 = 97 ∧ p ∣ 2^a+1) ∨ (p % 120 = 73 ∧ (half (half p)).Prime)) at roots
  change (T.filter (fun p => endpoint p ∈ S)).card ≤ c.factorization 5 + 1 ∧
    (T.filter (fun p => endpoint p ∉ S)).card ≤ (c.primeFactors.filter (fun r => r % 30 = 19)).card ∧
    T.card ≤ c.factorization 5 + 1 + (c.primeFactors.filter (fun r => r % 30 = 19)).card
  have no_cross {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (h97 : p % 120 = 97)
      (seed : p ∣ 2^a+1) (h73 : q % 120 = 73) (eq : half p = half (half q)) : False := by
    apply seed_not_in_shift primes balance hp hq (by omega) seed
    use 2
    dsimp [half] at eq
    omega
  have inj : Set.InjOn endpoint T := by
    intro p hp q hq eq
    obtain ⟨hpS,_,hA | hA⟩ := roots p hp <;> obtain ⟨hqS,_,hB | hB⟩ := roots q hq
    · simp only [endpoint, hA.1, hB.1, if_true, half] at eq
      have := hA.1
      have := hB.1
      omega
    · have n97 : q % 120 ≠ 97 := by omega
      exact (no_cross hpS hqS hA.1 hA.2 hB.1 (by simpa [endpoint, hA.1, n97] using eq)).elim
    · have n97 : p % 120 ≠ 97 := by omega
      exact (no_cross hqS hpS hB.1 hB.2 hA.1 (by simpa [endpoint, hB.1, n97] using eq.symm)).elim
    · have hp97 : p % 120 ≠ 97 := by omega
      have hq97 : q % 120 ≠ 97 := by omega
      simp only [endpoint, hp97, hq97, if_false, half] at eq
      have := hA.1
      have := hB.1
      omega
  have endpoint_data (p : ℕ) (hp : p ∈ T) :
      endpoint p % 30 = 19 ∧ (endpoint p ∈ S ∨ endpoint p ∈ c.primeFactors) := by
    obtain ⟨_, hqS, hA | hB⟩ := roots p hp
    · simp only [endpoint, hA.1, if_true]
      exact ⟨by dsimp [half]; have := hA.1; omega, Or.inl hqS⟩
    · have hn97 : p % 120 ≠ 97 := by omega
      simp only [endpoint, hn97, if_false]
      have hm : half (half p) % 30 = 19 := by dsimp [half]; have := hB.1; omega
      refine ⟨hm, ?_⟩
      have hd : half (half p) ∣ half p+1 := ⟨2, by dsimp [half]; have := hB.1; omega⟩
      have all := (hd.trans (dvd_prod_of_mem (fun x : ℕ => x+1) hqS)).mul_left ((2 ^ a + 1) * V)
      rw [balance] at all
      rcases route hB.2 (by omega) (fun x hx => (primes x hx).1) all with d | d
      · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hB.2,d,hc⟩)
      · exact Or.inl d
  have inner : (T.filter (fun p => endpoint p ∈ S)).card ≤ c.factorization 5 + 1 := by
    apply le_trans (Finset.card_le_card_of_injOn endpoint (t := S.filter (fun x => x % 5 = 4)) ?_
      (inj.mono (Finset.filter_subset _ _))) (shifts_four_mod_five_bound hc (fun p hp => (primes p hp).1) balance)
    intro p hp
    obtain ⟨hpT,hs⟩ := mem_filter.mp hp
    have := (endpoint_data p hpT).1
    exact mem_filter.mpr ⟨hs, by omega⟩
  have outer : (T.filter (fun p => endpoint p ∉ S)).card ≤
      (c.primeFactors.filter (fun r => r % 30 = 19)).card := by
    apply Finset.card_le_card_of_injOn endpoint ?_ (inj.mono (Finset.filter_subset _ _))
    intro p hp
    obtain ⟨hpT,hs⟩ := mem_filter.mp hp
    have data := endpoint_data p hpT
    exact mem_filter.mpr ⟨data.2.resolve_left hs,data.1⟩
  refine ⟨inner,outer,?_⟩
  have part := Finset.card_filter_add_card_filter_not (s := T) (fun p => endpoint p ∈ S)
  omega

/-- The joint count for the candidate condition in the registered reduction.
It is independent of the residue of the positive exponent. -/
theorem candidate_bound {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (primes : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (balance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => p ∣ 2^a+1 ∧
      (p % 120 = 97 ∨ (p % 120 = 73 ∧ ((fun t : ℕ => (t+1)/2) ((fun t : ℕ => (t+1)/2) p)).Prime)) ∧
      ((fun t : ℕ => (t+1)/2) p).Prime ∧ (((fun t : ℕ => (t+1)/2) p).Prime → (fun t : ℕ => (t+1)/2) p ∈ S))).card ≤
      c.factorization 5 + 1 + (c.primeFactors.filter (fun r => r % 30 = 19)).card := by
  have E := balance
  rw [sigma_power_two_times ha hc] at E
  have normalized : (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p))*
      (∏ p ∈ S, (p+1)) = 2^(a+1)*c*(∏ p ∈ S, p) := by
    simpa only [pow_succ,Nat.add_comm,mul_assoc,mul_left_comm,mul_comm] using E
  apply (budgets hc.pos.ne' primes normalized ?_).2.2
  intro p hp
  obtain ⟨hpS,seed,hclass,hq,hcond⟩ := mem_filter.mp hp
  exact ⟨hpS,hcond hq,hclass.imp_left (fun h => ⟨h,seed⟩)⟩

/-- At the only smaller binary exponent, both prime seed divisors are outside the count. -/
private theorem seven_count (S : Finset ℕ) (ps : ∀ p∈S,p.Prime) :
    (S.filter (fun p => p∣2^7+1 ∧ (p%120=1 ∨ p%120=73 ∨ p%120=97) ∧
      (((p+1)/2).Prime → (p+1)/2∈S))).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hs,seed,cls,_⟩ := mem_filter.mp hp
  have d : p∣3*43 := by simpa only [show (2:ℕ)^7+1=3*43 by decide] using seed
  have vals : p=3 ∨ p=43 := (Nat.Prime.dvd_mul (ps p hs)).mp d |>.imp
    ((Nat.prime_dvd_prime_iff_eq (ps p hs) Nat.prime_three).mp)
    ((Nat.prime_dvd_prime_iff_eq (ps p hs) (by decide : Nat.Prime 43)).mp)
  omega

/-- A balanced all-ordinary powerful core needs two distinct prime factors,
large reciprocal-prime mass and a marked seed divisor of residue 19 modulo 24. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    (∀ r∈c.primeFactors, r%3=1) →
    ∀ a : ℕ, ∀ S : Finset ℕ, 11≤a → a%4=3 →
      (∀ p∈S, p.Prime ∧ ¬p∣2^a*c) →
      (∏ r∈(2^a*c).primeFactors, (1+r^(2^a*c).factorization r)) *
        (∏ p∈S,(1+p)) = (2*(2^a*c))*(∏ p∈S,p) →
      2≤c.primeFactors.card ∧ 1/39 < (∑ r∈c.primeFactors,1/(r:ℚ)) ∧
      ∃ z∈c.primeFactors, 43≤z ∧ z%24=19 ∧ z∣2^a+1

/-- Bound the remaining roots after the ordinary-core obstruction and the
shared five-adic charge on the one- and two-step prime half-shifts. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ r∈b.primeFactors, (1+r^b.factorization r)
      11≤a → a%4=3 → 4≤S.card → S⊆Finset.Icc 3 u →
      (∀ p∈S, p.Prime ∧ ¬p∣b) →
      u*(∏ p∈S,(1+p)) = (2*b)*(∏ p∈S,p) →
      ((∃ r∈c.primeFactors, r%3≠1) ∨
        (2≤c.primeFactors.card ∧ 1/39 < (∑ r∈c.primeFactors,1/(r:ℚ)) ∧
          ∃ z∈c.primeFactors,43≤z ∧ z%24=19 ∧ z∣2^a+1)) →
      (S.filter (fun p => p∣2^a+1 ∧ (p%120=1 ∨ p%120=73 ∨ p%120=97) ∧
        (((p+1)/2).Prime → (p+1)/2∈S) ∧
        ¬ (((p+1)/2).Prime ∧ (p%120=97 ∨ (p%120=73 ∧ (((p+1)/2+1)/2).Prime))))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1.H2 := by
  classical
  intro necessary remaining c hc repeated
  obtain ⟨K,limited⟩ := remaining c hc repeated
  refine ⟨K + (c.factorization 5 + 1 + (c.primeFactors.filter (fun r => r%30=19)).card),?_⟩
  intro a S
  dsimp only
  intro ha hm count span primes balance
  by_cases a11 : 11≤a
  · have core : (∃r∈c.primeFactors,r%3≠1) ∨
        (2≤c.primeFactors.card ∧ 1/39 < (∑ r∈c.primeFactors,1/(r:ℚ)) ∧
          ∃ z∈c.primeFactors,43≤z ∧ z%24=19 ∧ z∣2^a+1) := by
      by_cases ord : ∀r∈c.primeFactors,r%3=1
      · exact Or.inr (necessary c hc repeated ord a S a11 hm primes balance)
      · push Not at ord
        exact Or.inl ord
    let U := S.filter (fun p => p∣2^a+1 ∧ (p%120=1 ∨ p%120=73 ∨ p%120=97) ∧
      (((p+1)/2).Prime → (p+1)/2∈S))
    let charged (p : ℕ) := ((p+1)/2).Prime ∧
      (p%120=97 ∨ (p%120=73 ∧ (((p+1)/2+1)/2).Prime))
    change U.card ≤ _
    have known := candidate_bound (by omega : 0<a) hc primes balance
    have chargedCount : (U.filter charged).card ≤
        c.factorization 5 + 1 + (c.primeFactors.filter (fun r => r%30=19)).card := by
      refine (card_le_card ?_).trans known
      intro p hp
      obtain ⟨hu,hq,cls⟩ := mem_filter.mp hp
      obtain ⟨hpS,seed,_,child⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hpS,seed,cls,hq,child⟩
    have restCount : (U.filter (fun p => ¬charged p)).card ≤ K := by
      refine (card_le_card ?_).trans (limited a S a11 hm count span primes balance core)
      intro p hp
      obtain ⟨hu,rest⟩ := mem_filter.mp hp
      obtain ⟨hpS,seed,cls,child⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hpS,seed,cls,child,rest⟩
    have partition := card_filter_add_card_filter_not (s:=U) charged
    omega
  · have eq : a=7 := by omega
    subst a
    rw [seven_count S (fun p hp => (primes p hp).1)]
    exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H2_R2
