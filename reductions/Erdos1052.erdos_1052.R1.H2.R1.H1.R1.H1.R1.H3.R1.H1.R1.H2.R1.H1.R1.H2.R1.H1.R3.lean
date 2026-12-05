import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! Separate the ordinary primes forced by the binary and ternary sources
from primes supplied by other ordinary successors. At a fixed ternary
exponent, only the latter primes whose own successor avoids three need
a new counting estimate. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R3
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ e K : ℕ, 0 < e → ∃ A : ℕ, ∀ (a : ℕ) (Q : Finset ℕ), Odd a →
    (∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3) →
    (2^a+1)*(1+3^e)*(∏q∈Q,(q+1)) = 2^(a+1)*3^e*(∏q∈Q,q) →
    ((Q.filter (fun q => ¬ q ∣ (2^a+1)*(1+3^e) ∧ ¬ 3 ∣ q+1)).card ≤ K) → a ≤ A

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 2 = 1 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 7 ∣ n → 41 ∣ n → ¬ 13 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 5 ∣ q+1 ∧ ¬ 25 ∣ q+1) →
    ∀ p ∈ (padicValNat 2 n).primeFactors, p % 3 = 1 →
      K < p ^ (padicValNat 2 n).factorization p →
      (((n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))).filter (fun q =>
        ¬ q ∣ (2^(padicValNat 2 n)+1)*(1+3^764) ∧ ¬ 3 ∣ q+1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro finite control
  obtain ⟨K,hK⟩ := control
  obtain ⟨A,hA⟩ := finite 764 K (by decide)
  refine ⟨max A K,?_⟩
  intro n up only3 e odd sieve five seven fortyone thirteen supply p hp good
  by_cases small : p ^ (padicValNat 2 n).factorization p ≤ K
  · exact small.trans (le_max_right ..)
  have hz := (only3 3).mpr rfl
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,((dvd_pow_self 3 (by decide : 2≠0)).trans hz.2.2),up.2.ne'⟩
  have simple (q : ℕ) (hq : q∈n.primeFactors) (ne : q≠2) (off : q≠3) :
      n.factorization q=1 := by
    have pr := Nat.prime_of_mem_primeFactors hq
    have pos := pr.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    by_contra bad
    exact off ((only3 q).mp ⟨pr,ne,(pr.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩)
  obtain ⟨pr,E⟩ := kernel_balance_one up h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two,e] at E
  have oa := Nat.odd_iff.mpr odd
  have cap := hA _ _ oa (fun q h => ⟨(pr q h).1,(pr q h).2,
    fun he => (mem_filter.mp h).2 (mem_singleton.mpr he)⟩) E
    (hK n up only3 e odd sieve five seven fortyone thirteen supply p hp good (lt_of_not_ge small))
  exact (Nat.le_of_dvd oa.pos (Nat.ordProj_dvd ..)).trans (cap.trans (le_max_left ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R3
