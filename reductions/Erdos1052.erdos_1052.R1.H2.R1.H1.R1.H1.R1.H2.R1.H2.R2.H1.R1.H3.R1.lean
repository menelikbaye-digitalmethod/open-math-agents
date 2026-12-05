import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H3
-- Credit: @archittyagi06

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1


/-!
A seed prime dividing 1+2^a must lie in U when it divides neither 2 nor
the fixed odd factor 3^7*11*23. The same applies to each prime of its
successor. An excluded prime reached in at most one successor step
therefore rules out an entire odd-multiple class of a.

The following 24 certificates remove additional classes, including
a = 8 modulo 16. Every remaining even a is consequently divisible by
32. The two hypotheses retain the odd and high dyadic branches.
-/

open Finset

private theorem forced {a r : ℕ} {U : Finset ℕ} (hU : (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)))
    (E : (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p))
    (hr : r.Prime) (hr2 : r ≠ 2) (hrC : ¬ r ∣ 3^7*11*23)
    (hd : r ∣ (2^a+1)*2^20*(∏ p∈U,(p+1))) : r ∈ U := by
  rw [E] at hd
  have hpow : ¬ r ∣ 2 ^ (a + 1) := by
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  have hc : ¬ r ∣ 2^(a+1)*(3^7*11*23) := by
    intro h
    exact (hr.dvd_mul.mp h).elim hpow hrC
  have hprod := (hr.dvd_mul.mp hd).resolve_left hc
  obtain ⟨p, hp, hpd⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
  have he := (Nat.prime_dvd_prime_iff_eq hr (hU p hp).1).mp hpd
  rwa [he]

private theorem liftSeed {a d p : ℕ} (h : a % (2*d) = d)
    (hp : p ∣ 2^d+1) : p ∣ 2^a+1 := by
  have ha : a = d * (2 * (a / (2*d)) + 1) := by
    have hb := Nat.div_add_mod a (2*d)
    rw [h] at hb
    nlinarith only [hb]
  have hd := Odd.nat_add_dvd_pow_add_pow (2^d : ℕ) 1
    (n := 2 * (a / (2*d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← ha] at hd
  exact hp.trans hd

private theorem absent {U : Finset ℕ} (hU : (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)))
    {q : ℕ} (hq : q ∈ ({5,7,13,17,19,31,43,103,617,398581} : Finset ℕ)) : q ∉ U := by
  intro hu
  have h := hU q hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all

private theorem rootMem {a p d : ℕ} {U : Finset ℕ} (hU : (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)))
    (E : (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p))
    (h : a % (2*d) = d) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpC : ¬ p ∣ 3^7*11*23) (hpS : p ∣ 2^d+1) : p ∈ U :=
  forced hU E hp hp2 hpC (((liftSeed h hpS).mul_right _).mul_right _)

private theorem excludeChild {a p d q : ℕ} {U : Finset ℕ} (hU : (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)))
    (E : (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p))
    (hp : p.Prime) (hp2 : p ≠ 2) (hpC : ¬ p ∣ 3^7*11*23) (hpS : p ∣ 2^d+1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqC : ¬ q ∣ 3^7*11*23)
    (habs : q ∈ ({5,7,13,17,19,31,43,103,617,398581} : Finset ℕ))
    (hqS : q ∣ p+1) : a % (2*d) ≠ d := by
  intro h
  have hpU := rootMem hU E h hp hp2 hpC hpS
  have hqL := (hqS.trans (Finset.dvd_prod_of_mem (fun r => r+1) hpU)).mul_left
    ((2^a+1)*2^20)
  exact absent hU habs (forced hU E hq hq2 hqC hqL)

set_option maxHeartbeats 1500000 in
private theorem excludeClasses {a : ℕ} {U : Finset ℕ} (hU : (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)))
    (E : (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p)) :
    ∀ d ∈ ({7, 8, 211, 251, 421, 443, 461, 499, 509, 541, 557, 569, 577, 607, 641, 659, 661, 669, 713, 727, 807, 809, 821, 877} : Finset ℕ), a % (2*d) ≠ d := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro h
    exact absent hU (by decide : 43 ∈ ({5,7,13,17,19,31,43,103,617,398581} : Finset ℕ))
      (rootMem hU E h (by norm_num) (by decide) (by decide) (by decide +kernel))
  · exact excludeChild (p := 257) (q := 43) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 4643) (q := 43) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 238451) (q := 31) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 4211) (q := 13) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 48731) (q := 31) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 110641) (q := 7) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 163673) (q := 7) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 1019) (q := 5) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 86561) (q := 7) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 124769) (q := 5) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 10243) (q := 13) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 75011) (q := 7) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 115331) (q := 7) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 139739) (q := 5) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 67219) (q := 5) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 206233) (q := 7) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 247531) (q := 19) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 1427) (q := 7) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 11633) (q := 7) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 11299) (q := 5) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 1619) (q := 5) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 6569) (q := 5) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact excludeChild (p := 29819) (q := 5) hU E (by norm_num) (by decide) (by decide)
      (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem multiple32 {a : ℕ} (hEven : a % 2 = 0) (h2 : a % 4 ≠ 2)
    (h4 : a % 8 ≠ 4) (h8 : a % 16 ≠ 8) (h16 : a % 32 ≠ 16) : 32 ∣ a := by
  omega

def H1 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p) →
    (∃! q : ℕ, q∈U ∧ 11∣q+1) → 
    (∀ d ∈ ({7, 8, 211, 251, 421, 443, 461, 499, 509, 541, 557, 569, 577, 607, 641, 659, 661, 669, 713, 727, 807, 809, 821, 877} : Finset ℕ), a % (2*d) ≠ d) →
    a % 2 = 1 → a ≤ M

def H2 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p) →
    (∃! q : ℕ, q∈U ∧ 11∣q+1) → 
    (∀ d ∈ ({7, 8, 211, 251, 421, 443, 461, 499, 509, 541, 557, 569, 577, 607, 641, 659, 661, 669, 713, 727, 807, 809, 821, 877} : Finset ℕ), a % (2*d) ≠ d) →
    32 ∣ a → a ≤ M

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.H3 := by
  rintro ⟨L, hL⟩ ⟨R, hR⟩
  refine ⟨max L R, ?_⟩
  intro a U ha hsmall hU h11 E huniq
  have hclasses := excludeClasses hU E
  by_cases hEven : a % 2 = 0
  · have h2 := hsmall 2 (by decide)
    have h4 := hsmall 4 (by decide)
    have h8 := hclasses 8 (by decide)
    have h16 := hsmall 16 (by decide)
    exact (hR a U ha hsmall hU h11 E huniq hclasses (multiple32 hEven h2 h4 h8 h16)).trans
      (le_max_right _ _)
  · exact (hL a U ha hsmall hU h11 E huniq hclasses (by omega)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1
