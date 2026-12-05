import OMAReductions.R_oeis_a081237_R1
import Mathlib

/-! A non-diagonal prime pair about a negative-Möbius divisor lifts whenever
both endpoints avoid the cofactor. On the remaining centers, separate odd
endpoints from twice odd endpoints, which reverses the Möbius sign. -/

-- Reduction oeis-a081237.R1.H2.R1 of step oeis-a081237.R1.H2
-- Credit: @William7743

namespace OMA.R_oeis_a081237_R1_H2_R1

open ArithmeticFunction

/-- Residual odd centers. A negative pair must consist of two odd numbers. -/
def H1 : Prop := ∀ n : ℕ, 21 < n → Odd n → Squarefree n → moebius n = -1 →
    (∀ d t p q : ℕ, n = d*t → moebius d = -1 → p.Prime → q.Prime →
      p < q → p+q = 2*d → p ∣ t ∨ q ∣ t) →
    ∃ a b : ℕ, a < b ∧ a+b = 2*n ∧ Odd a ∧ Odd b ∧
      moebius a = -1 ∧ moebius b = -1

/-- For an even squarefree center n, the even-endpoint case is a positive
Möbius pair summing to n after both endpoints are halved. -/
def H2 : Prop := ∀ n : ℕ, 21 < n → Even n → Squarefree n → moebius n = -1 →
    (∀ d t p q : ℕ, n = d*t → moebius d = -1 → p.Prime → q.Prime →
      p < q → p+q = 2*d → p ∣ t ∨ q ∣ t) →
    ∃ a b : ℕ, a < b ∧ Odd a ∧ Odd b ∧
      ((a+b = 2*n ∧ moebius a = -1 ∧ moebius b = -1) ∨
       (a+b = n ∧ moebius a = 1 ∧ moebius b = 1))

lemma offset_of_sum {n a b : ℕ} (hab : a < b) (hs : a+b = 2*n)
    (ha : moebius a = -1) (hb : moebius b = -1) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = -1 ∧ moebius (n+k) = -1 := by
  have ha0 : 0 < a := by
    by_contra! h
    have hz : a = 0 := by omega
    simp [hz] at ha
  exact ⟨n-a, by omega, by omega, by rwa [show n-(n-a) = a by omega],
    by rwa [show n+(n-a) = b by omega]⟩

lemma lift_prime_pair {d t p q : ℕ} (hs : Squarefree (d*t)) (hn : moebius (d*t) = -1)
    (hd : moebius d = -1) (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (he : p+q = 2*d) (hpt : ¬ p ∣ t) (hqt : ¬ q ∣ t) :
    ∃ k : ℕ, 0 < k ∧ k < d*t ∧ moebius (d*t-k) = -1 ∧ moebius (d*t+k) = -1 := by
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => hs.ne_zero (by simp [h]))
  rw [OMA.R_oeis_a081237_R1.mu_mul _ _ (Nat.coprime_of_squarefree_mul hs), hd] at hn
  apply offset_of_sum (a := p*t) (b := q*t) (Nat.mul_lt_mul_of_pos_right hlt ht)
  · calc p*t+q*t = (p+q)*t := (Nat.add_mul ..).symm
         _ = 2*(d*t) := by rw [he]; ring
  · rwa [OMA.R_oeis_a081237_R1.mu_mul _ _ (hp.coprime_iff_not_dvd.mpr hpt), moebius_apply_prime hp]
  · rwa [OMA.R_oeis_a081237_R1.mu_mul _ _ (hq.coprime_iff_not_dvd.mpr hqt), moebius_apply_prime hq]

/-- Blocking distinct prime pairs forces distinct primes into the cofactor.
Both a cardinality bound and a product bound follow from the same injection. -/
lemma blocking_budget {d t : ℕ} (ht : 0 < t) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p < d ∧ p.Prime ∧ (2*d-p).Prime)
    (hb : ∀ p ∈ P, p ∣ t ∨ 2*d-p ∣ t) :
    P.card ≤ t.primeFactors.card ∧ (∏ p ∈ P, p) ≤ t := by
  classical
  let f (p : ℕ) := if p ∣ t then p else 2*d-p
  have hf (p : ℕ) (hm : p ∈ P) : f p ∈ t.primeFactors := by
    obtain ⟨_,hl,hr⟩ := hp p hm
    by_cases h : p ∣ t
    · simpa [f,h] using Nat.mem_primeFactors.mpr ⟨hl,h,ht.ne'⟩
    · simpa [f,h] using Nat.mem_primeFactors.mpr ⟨hr,(hb p hm).resolve_left h,ht.ne'⟩
  have hinj : Set.InjOn f (P : Set ℕ) := by
    intro a ha b hb he
    have ha' := (hp a ha).1
    have hb' := (hp b hb).1
    dsimp [f] at he
    split_ifs at he <;> omega
  refine ⟨Finset.card_le_card_of_injOn f (fun _ hx => hf _ hx) hinj, ?_⟩
  have hsub : P.image f ⊆ t.primeFactors := by
    intro q hq
    obtain ⟨p,hm,rfl⟩ := Finset.mem_image.mp hq
    exact hf p hm
  have hdvd : (∏ q ∈ P.image f, q) ∣ t := dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd t)
  calc
    (∏ p ∈ P, p) ≤ ∏ p ∈ P, f p := by
      apply Finset.prod_le_prod'
      intro p hm
      have := (hp p hm).1
      dsimp [f]
      split <;> omega
    _ = ∏ q ∈ P.image f, q := (Finset.prod_image (f := id) hinj).symm
    _ ≤ t := Nat.le_of_dvd ht hdvd

lemma budget_witness {d t : ℕ} (hs : Squarefree (d*t)) (hn : moebius (d*t) = -1)
    (hd : moebius d = -1) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p < d ∧ p.Prime ∧ (2*d-p).Prime)
    (hbudget : t.primeFactors.card < P.card ∨ t < ∏ p ∈ P, p) :
    ∃ k : ℕ, 0 < k ∧ k < d*t ∧ moebius (d*t-k) = -1 ∧ moebius (d*t+k) = -1 := by
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => hs.ne_zero (by simp [h]))
  by_contra hbad
  have hb (p : ℕ) (hm : p ∈ P) : p ∣ t ∨ 2*d-p ∣ t := by
    by_contra! h
    obtain ⟨hl,pp,pq⟩ := hp p hm
    exact hbad (lift_prime_pair hs hn hd pp pq (by omega) (by omega) h.1 h.2)
  obtain ⟨hsize,hprod⟩ := blocking_budget ht P hp hb
  omega

/-- Fourteen disjoint prime pairs centered at 102 give a finite certificate
and also cover unbounded cofactors having fewer than fourteen prime factors. -/
lemma multiples_of_102 (t : ℕ) (hs : Squarefree (102*t)) (hn : moebius (102*t) = -1)
    (hsize : t.primeFactors.card < 14 ∨ 102*t < 65908869521573543935470) :
    ∃ k : ℕ, 0 < k ∧ k < 102*t ∧ moebius (102*t-k) = -1 ∧ moebius (102*t+k) = -1 := by
  let P : Finset ℕ := {5,7,11,13,23,31,37,41,47,53,67,73,97,101}
  have h102 : moebius 102 = -1 := by
    rw [show 102 = 6*17 by decide, OMA.R_oeis_a081237_R1.mu_mul _ _ (by decide),
      OMA.R_oeis_a081237_R1.mu_6, moebius_apply_prime (by norm_num : Nat.Prime 17)]
    norm_num
  apply budget_witness hs hn h102 P (by decide +kernel)
  have hcard : P.card = 14 := by decide +kernel
  have hprod : 102*(∏ p ∈ P, p) = 65908869521573543935470 := by decide +kernel
  omega

lemma half_negative {x : ℕ} (h : moebius (2*x) = -1) : Odd x ∧ moebius x = 1 := by
  have hs := moebius_ne_zero_iff_squarefree.mp (by rw [h]; decide : moebius (2*x) ≠ 0)
  have hc := Nat.coprime_of_squarefree_mul hs
  have hn := Nat.prime_two.coprime_iff_not_dvd.mp hc
  rw [OMA.R_oeis_a081237_R1.mu_mul _ _ hc, moebius_apply_prime Nat.prime_two] at h
  exact ⟨by exact ⟨x/2, by omega⟩, by omega⟩

lemma normalized_of_parent (hg : OMA.R_oeis_a081237_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn ho hs hm _
    obtain ⟨k,hp,hk,ha,hb⟩ := hg n hn hs hm
    have hsum : n-k+(n+k) = 2*n := by omega
    rcases Nat.even_or_odd (n-k) with ⟨a,ea⟩ | oa
    · obtain ⟨j,ej⟩ := ho
      have eb : n+k = 2*((n+k)/2) := by omega
      rw [show n-k = 2*a by omega] at ha
      rw [eb] at hb
      obtain ⟨⟨u,hu⟩,_⟩ := half_negative ha
      obtain ⟨⟨v,hv⟩,_⟩ := half_negative hb
      omega
    · refine ⟨n-k,n+k,by omega,hsum,oa,?_,ha,hb⟩
      obtain ⟨i,hi⟩ := oa
      exact ⟨(n+k)/2, by omega⟩
  · intro n hn _ hs hm _
    obtain ⟨k,hp,hk,ha,hb⟩ := hg n hn hs hm
    have hsum : n-k+(n+k) = 2*n := by omega
    rcases Nat.even_or_odd (n-k) with ⟨a,ea⟩ | oa
    · have eb : n+k = 2*((n+k)/2) := by omega
      rw [show n-k = 2*a by omega] at ha
      rw [eb] at hb
      obtain ⟨oa,ma⟩ := half_negative ha
      obtain ⟨ob,mb⟩ := half_negative hb
      exact ⟨a,(n+k)/2,by omega,oa,ob,Or.inr ⟨by omega,ma,mb⟩⟩
    · refine ⟨n-k,n+k,by omega,oa,?_,Or.inl ⟨hsum,ha,hb⟩⟩
      obtain ⟨i,hi⟩ := oa
      exact ⟨(n+k)/2, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a081237_R1.H2 := by
  intro hodd heven n hn hs hmu
  by_cases hblock : (∀ d t p q : ℕ, n = d*t → moebius d = -1 → p.Prime → q.Prime →
      p < q → p+q = 2*d → p ∣ t ∨ q ∣ t)
  · rcases Nat.even_or_odd n with he | ho
    · obtain ⟨a,b,hab,ha,hb,H⟩ := heven n hn he hs hmu hblock
      rcases H with ⟨e,u,v⟩ | ⟨e,u,v⟩
      · exact offset_of_sum hab e u v
      · apply offset_of_sum (a := 2*a) (b := 2*b) (by omega) (by omega)
        · rw [OMA.R_oeis_a081237_R1.mu_mul _ _ (Nat.prime_two.coprime_iff_not_dvd.mpr
            (by obtain ⟨i,hi⟩ := ha; omega)), moebius_apply_prime Nat.prime_two,u]
          norm_num
        · rw [OMA.R_oeis_a081237_R1.mu_mul _ _ (Nat.prime_two.coprime_iff_not_dvd.mpr
            (by obtain ⟨i,hi⟩ := hb; omega)), moebius_apply_prime Nat.prime_two,v]
          norm_num
    · obtain ⟨a,b,hab,e,_,_,u,v⟩ := hodd n hn ho hs hmu hblock
      exact offset_of_sum hab e u v
  · push Not at hblock
    obtain ⟨d,t,p,q,rfl,hd,hp,hq,hlt,e,hpt,hqt⟩ := hblock
    exact lift_prime_pair hs hmu hd hp hq hlt e hpt hqt

end OMA.R_oeis_a081237_R1_H2_R1