import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.Fermat

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1
-- Credit: @cbastean
-- Uses event notes #216974 (@596050), #227555 (@ayutaz), #77035 and #77475 (@aroth01).

/-!
For a fixed odd powerful core, write s = v₂(a) and F = 2^(2^s) + 1.
The first question asks for primality of F at large support and depth.
The second asks whether the odd part of a must equal one on the remaining
prime levels, where every repeated odd prime power of F + 1 divides the core.

The Fermat interpretation follows @596050, and the lower bound on seed primes
and the squarefree argument follow @ayutaz. The square divisor argument is the
diagonal case of @TheLittleOne1234's merged R2.H2.R2.H2.R1, crediting @aroth01.
The full prime-power conclusion uses disjointness of the core and simple support.
The reverse implication below shows that both questions are also necessary.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1 (base_seed_dvd)

/-- On large supports and at large depth, the Fermat divisor of the seed is prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      F.Prime

/-- On prime Fermat levels that pass the full prime-power test in the core,
    the exponent has no odd part beyond one. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      F.Prime → c < F →
      (∀ q k : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ∣ F + 1 → q ^ k ∣ c) →
      a = 2 ^ padicValNat 2 a

lemma squarefree_support {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro x hx y hy hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h x hx) (h y hy)).mpr hne)
  · exact fun p hp => (h p hp).squarefree

lemma seed_dvd_core_product {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (bal : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) *
      (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r)) :
    2^a+1 ∣ c * ∏ p ∈ S, p :=
  (dvd_mul_right _ _).trans
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S bal)

lemma seed_prime_mem {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ r ∈ S, r.Prime) (bal : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) *
      (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r)) (hp : p.Prime)
    (hpc : ¬ p ∣ c) (hd : p ∣ 2^a+1) : p ∈ S := by
  have hprod := (hp.dvd_mul.mp (hd.trans (seed_dvd_core_product ha hc bal))).resolve_left hpc
  obtain ⟨r,hr,hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp hprod
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hS r hr)).mp hpr]

theorem square_in_fermat_successor_dvd_core {a c q : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hS : ∀ r ∈ S, r.Prime) (bal : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) *
      (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r))
    (hF : (2 ^ (2 ^ padicValNat 2 a) + 1).Prime)
    (hFc : c < 2 ^ (2 ^ padicValNat 2 a) + 1)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hsq : q^2 ∣ (2 ^ (2 ^ padicValNat 2 a) + 1) + 1) : q ∣ c := by
  let F := 2 ^ (2 ^ padicValNat 2 a) + 1
  have hmem : F ∈ S := seed_prime_mem ha hc hS bal hF
    (fun h => hFc.not_ge (Nat.le_of_dvd hc.pos h)) (base_seed_dvd ha)
  have hleft : q*q ∣ (2*(2^a*c))*(∏ r ∈ S, r) := by
    rw [← bal]
    apply dvd_mul_of_dvd_right
    exact (show q*q ∣ 1+F by simpa only [F, pow_two, Nat.add_comm 1] using hsq).trans
      (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r) hmem)
  have hbase := (squarefree_support hS).dvd_of_squarefree_of_mul_dvd_mul_left hleft
  have hnot2 : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  exact (hq.dvd_mul.mp ((hq.dvd_mul.mp hbase).resolve_left hnot2)).resolve_left
    (fun h => hnot2 (hq.dvd_of_dvd_pow h))

lemma seed_factor_large {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (h : p ∣ 2 ^ a + 1) :
    2 ^ (padicValNat 2 a + 1) + 1 ≤ p := by
  have hp2 := (even_two.pow_of_ne_zero ha.ne').add_one.ne_two_of_dvd_nat h
  have hd : p ∣ (2 ^ Nat.divMaxPow a 2) ^ (2 ^ padicValNat 2 a) + 1 := by
    rw [← pow_mul, mul_comm, Nat.pow_padicValNat_mul_divMaxPow]
    exact h
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hd
  have hkpos : 0 < k := by
    by_contra! hz
    have : k = 0 := by omega
    exact hp.ne_one (by simpa [this] using hk)
  rw [hk]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hkpos) _

/-- Every repeated odd prime power in the successor is absorbed in full by the fixed core. -/
theorem power_in_fermat_successor_dvd_core {a c q k : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ 2^a*c)
    (bal : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) *
      (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r)) (hF : (2 ^ (2 ^ padicValNat 2 a) + 1).Prime)
    (hFc : c < 2 ^ (2 ^ padicValNat 2 a) + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : 2 ≤ k)
    (hpow : q^k ∣ (2 ^ (2 ^ padicValNat 2 a) + 1) + 1) : q^k ∣ c := by
  let F := 2^(2^padicValNat 2 a)+1
  have hmem : F ∈ S := seed_prime_mem ha hc (fun r hr => (hS r hr).1) bal hF
    (fun h => hFc.not_ge (Nat.le_of_dvd hc.pos h)) (base_seed_dvd ha)
  have hqc := square_in_fermat_successor_dvd_core ha hc (fun r hr => (hS r hr).1)
    bal hF hFc hq hq2 ((pow_dvd_pow q hk).trans hpow)
  have hcop : q.Coprime (∏ r ∈ S, r) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    apply (Nat.coprime_primes hq (hS r hr).1).mpr
    rintro rfl
    exact (hS q hr).2 (dvd_mul_of_dvd_right hqc _)
  have hdiv : q^k ∣ 2^(a+1) * c * (∏ r ∈ S, r) := by
    rw [show 2^(a+1)*c = 2*(2^a*c) by rw [pow_succ]; ac_rfl, ← bal]
    apply dvd_mul_of_dvd_right
    exact (show q^k ∣ 1+F by simpa only [F, Nat.add_comm 1] using hpow).trans
      (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r) hmem)
  have hodd := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact ((hodd.pow_right (a+1)).pow_left k).dvd_of_dvd_mul_left
    ((hcop.pow_left k).dvd_of_dvd_mul_right hdiv)

lemma prime_seed_of_pair_bound {a c D : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ r ∈ S, r.Prime) (bal : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) *
      (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r))
    (hdepth : max c D < 2^(padicValNat 2 a+1)+1)
    (pairs : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p ∣ 2^(2^padicValNat 2 a)+1 →
      r ∣ 2^a+1 → min p r ≤ D) : (2^a+1).Prime := by
  let F := 2^(2^padicValNat 2 a)+1
  have hF : 1 < F := by dsimp [F]; have := Nat.two_pow_pos (2 ^ padicValNat 2 a); omega
  let p := F.minFac
  have hpp : p.Prime := Nat.minFac_prime hF.ne'
  have hpF : p ∣ F := Nat.minFac_dvd _
  have hpseed : p ∣ 2^a+1 := hpF.trans (base_seed_dvd ha)
  have hlarge {r : ℕ} (hr : r.Prime) (hdiv : r ∣ 2^a+1) : max c D < r :=
    hdepth.trans_le (seed_factor_large ha hr hdiv)
  have hout {r : ℕ} (hr : r.Prime) (hdiv : r ∣ 2^a+1) : ¬ r ∣ c :=
    fun h => (lt_of_le_of_lt (Nat.le_max_left _ _) (hlarge hr hdiv)).not_ge (Nat.le_of_dvd hc.pos h)
  have hmem {r : ℕ} (hr : r.Prime) (hdiv : r ∣ 2^a+1) : r ∈ S :=
    seed_prime_mem ha hc hS bal hr (hout hr hdiv) hdiv
  have hcop : (2^a+1).Coprime c := Nat.coprime_of_dvd fun r hr hd => hout hr hd
  have hsq := (squarefree_support hS).squarefree_of_dvd
    (hcop.dvd_of_dvd_mul_left (seed_dvd_core_product ha hc bal))
  have huniq : (2^a+1).primeFactors = {p} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpseed, Nat.succ_ne_zero _⟩, ?_⟩
    intro r hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    by_contra hne
    have hsmall := pairs p (hmem hpp hpseed) r (hmem hrp hrd) (Ne.symm hne) hpF hrd
    have hD := Nat.le_max_right c D
    have h1 := hlarge hpp hpseed
    have h2 := hlarge hrp hrd
    omega
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [huniq, Finset.prod_singleton] at hprod
  exact hprod ▸ hpp

theorem reverse (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.H1) : H1 ∧ H2 := by
  have both (c : ℕ) (hc : Odd c) (hpower : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
      ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        let F := 2 ^ (2 ^ padicValNat 2 a) + 1
        5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
        S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
        F.Prime ∧ a = 2 ^ padicValNat 2 a := by
    obtain ⟨K,T,D,hbound⟩ := parent c hc hpower
    refine ⟨K, max T (max c D), ?_⟩
    intro a S b u F ha hcard hK ht hinter hS bal
    have hT : T < padicValNat 2 a := lt_of_le_of_lt (Nat.le_max_left _ _) ht
    have hcut : max c D < padicValNat 2 a := lt_of_le_of_lt (Nat.le_max_right _ _) ht
    have hd : max c D < 2^(padicValNat 2 a+1)+1 := by
      have hh : padicValNat 2 a+1 < 2^(padicValNat 2 a+1) := Nat.lt_two_pow_self
      omega
    have hp := prime_seed_of_pair_bound (by omega) hc (fun r hr => (hS r hr).1) bal hd
      (hbound a S ha hcard hK hT hinter hS bal)
    obtain ⟨s, hs⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega : a ≠ 0) hp
    have hdy : a = 2^padicValNat 2 a := by rw [hs, padicValNat.prime_pow]
    exact ⟨(show (2 ^ (2 ^ padicValNat 2 a) + 1).Prime from hdy ▸ hp), hdy⟩
  constructor
  · intro c hc hpower
    obtain ⟨K,T,h⟩ := both c hc hpower
    refine ⟨K,T,?_⟩
    intro a S b u F ha hcard hK ht hinter hS bal
    exact (h a S ha hcard hK ht hinter hS bal).1
  · intro c hc hpower
    obtain ⟨K,T,h⟩ := both c hc hpower
    refine ⟨K,T,?_⟩
    intro a S b u F ha hcard hK ht hinter hS bal _ _ _
    exact (h a S ha hcard hK ht hinter hS bal).2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro first second c hc hpower
  obtain ⟨K₁,T₁,h₁⟩ := first c hc hpower
  obtain ⟨K₂,T₂,h₂⟩ := second c hc hpower
  refine ⟨max K₁ K₂, max (max T₁ T₂) c, 0, ?_⟩
  intro a S b u ha hcard hK ht hinter hS bal p hp r hr hne hpF hrseed
  have hKs := max_lt_iff.mp hK
  obtain ⟨hTs, hcdepth⟩ := max_lt_iff.mp ht
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp hTs
  have hF := h₁ a S ha hcard hKs.1 ht₁ hinter hS bal
  have hcF : c < 2 ^ (2 ^ padicValNat 2 a) + 1 := by
    have hlow : padicValNat 2 a < 2 ^ padicValNat 2 a := Nat.lt_two_pow_self
    have hhigh : 2 ^ padicValNat 2 a < 2 ^ (2 ^ padicValNat 2 a) := Nat.lt_two_pow_self
    omega
  have hdy := h₂ a S ha hcard hKs.2 ht₂ hinter hS bal hF hcF
    (fun _ _ hq hq2 hk hdiv =>
      power_in_fermat_successor_dvd_core (by omega) hc hS bal hF hcF hq hq2 hk hdiv)
  have pF := (Nat.prime_dvd_prime_iff_eq (hS p hp).1 hF).mp hpF
  have hrF : r ∣ 2^(2^padicValNat 2 a)+1 := by
    convert hrseed using 1
    rw [← hdy]
  have rF := (Nat.prime_dvd_prime_iff_eq (hS r hr).1 hF).mp hrF
  exact (hne (pF.trans rF.symm)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1
