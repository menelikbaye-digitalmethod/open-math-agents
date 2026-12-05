import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod exists_prime_mod3 three_dvd_two_pow_add_one)

theorem primePowerSources {p : ℕ} (hp : p.Prime) (ho : Odd p) (h3 : p % 3 = 2) (k : ℕ) :
    ∃ Q : Finset ℕ, Q.card = k ∧ ∀ q ∈ Q, q.Prime ∧ q % 3 = 2 ∧ q ∣ 1 + 2 ^ p ^ k := by
  induction k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨Q, hc, hQ⟩ := ih
    let x : ℕ := 2 ^ p ^ k
    obtain ⟨C,hC,hres⟩ := exists_quot_mod (z := x) ho
    have hx3 : 3 ∣ x + 1 := three_dvd_two_pow_add_one (Nat.odd_iff.mp ho.pow)
    have eq3 : C ≡ p [MOD 3] := Nat.ModEq.of_dvd hx3 hres
    obtain ⟨r,hr,hrC,hr3⟩ := exists_prime_mod3 C (Eq.trans eq3 h3)
    have hfree : ¬ r ∣ x + 1 := by
      intro hd
      have hh : C ≡ p [MOD r] := Nat.ModEq.of_dvd hd hres
      have hrp : r ∣ p := Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm hh) (Nat.mod_eq_zero_of_dvd hrC))
      have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      subst r
      letI : Fact p.Prime := ⟨hp⟩
      have hzero : ((x + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      simp only [x, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ZMod.pow_card_pow] at hzero
      have hz : ((3 : ℕ) : ZMod p) = 0 := by norm_num at hzero ⊢; exact hzero
      have hh3 := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hh3
      omega
    have he : 1 + 2 ^ p ^ (k+1) = (x+1)*C := by
      rw [pow_succ p, pow_mul]
      exact hC
    have hnot : r ∉ Q := fun h => hfree (by simpa [x,add_comm] using (hQ r h).2.2)
    refine ⟨insert r Q, by simp [hnot,hc], ?_⟩
    intro q hq
    rw [he]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hr,hr3,hrC.trans (dvd_mul_left _ _)⟩
    · obtain ⟨hq1,hq3,hqd⟩ := hQ q hq
      exact ⟨hq1,hq3,(show q ∣ x+1 by simpa [x,add_comm] using hqd).trans (dvd_mul_right _ _)⟩

-- Roots from coprime exponent towers cannot coincide, because their common square order is at most two.
def H1 : Prop := ∀ u v q : ℕ, u.Coprime v → q.Prime → q % 3 = 2 →
  q ∣ 1 + 2 ^ u → q ∣ 1 + 2 ^ v → False

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7) →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 2 = 1 →
    (∑ p ∈ (padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2), (padicValNat 2 n).factorization p) + 1 ≤ n.factorization 3 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7) →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 2 = 0 → padicValNat 2 n ≤ A

theorem tower_ledger {m e : ℕ} {P : Finset ℕ} (hsep : H1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m + 1) * (1 + 3^e) * ∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P,p)
    (hm : m % 2 = 1) :
    (∑ p ∈ m.primeFactors.filter (fun p => p % 3 = 2), m.factorization p) + 1 ≤ e := by
  classical
  let F := m.primeFactors.filter (fun p => p % 3 = 2)
  have src (p : ℕ) : ∃ Q : Finset ℕ, p ∈ F → Q.card = m.factorization p ∧
      ∀ q ∈ Q, q.Prime ∧ q % 3 = 2 ∧ q ∣ 1 + 2 ^ p ^ m.factorization p := by
    by_cases hp : p ∈ F
    · have hpf := (Finset.mem_filter.mp hp).1
      have hprime := Nat.prime_of_mem_primeFactors hpf
      have ho : Odd p := (Nat.odd_iff.mpr hm).of_dvd_nat (Nat.dvd_of_mem_primeFactors hpf)
      obtain ⟨Q,hc,hQ⟩ := primePowerSources hprime ho (Finset.mem_filter.mp hp).2 (m.factorization p)
      exact ⟨Q,fun _ => ⟨hc,hQ⟩⟩
    · exact ⟨∅,fun h => (hp h).elim⟩
  choose Q hQ using src
  have disj : (F : Set ℕ).PairwiseDisjoint Q := by
    intro p hp r hr hpr
    refine Finset.disjoint_left.mpr fun q hqp hqr => ?_
    have hu := (hQ p hp).2 q hqp
    have hv := (hQ r hr).2 q hqr
    have cp := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mpr hpr
    exact hsep _ _ q ((cp.pow_left _).pow_right _) hu.1 hu.2.1 hu.2.2 hv.2.2
  let T := F.biUnion Q
  have card : T.card = ∑ p ∈ F, m.factorization p :=
    (Finset.card_biUnion disj).trans (Finset.sum_congr rfl fun p hp => (hQ p hp).1)
  have lift (p : ℕ) (hp : p ∈ F) : 1+2^(p^m.factorization p) ∣ 2^m+1 := by
    obtain ⟨t,ht⟩ := Nat.ordProj_dvd m p
    change m = p ^ m.factorization p * t at ht
    have ho : Odd t := (Nat.odd_iff.mpr hm).of_dvd_nat ⟨p ^ m.factorization p, ht.trans (Nat.mul_comm _ _)⟩
    have hd := ho.nat_add_dvd_pow_add_pow (2^(p^m.factorization p)) 1
    rw [one_pow, ← pow_mul, ← ht] at hd
    simpa only [add_comm 1] using hd
  have hK := prime_dvd_prime_pow (z := 3) (e := e) Nat.prime_three
  obtain ⟨_,S2,_,_,_,_,_,_⟩ := facts hP hK E
  have htP : T ⊆ P := by
    intro q hq
    obtain ⟨p,hp,hqp⟩ := Finset.mem_biUnion.mp hq
    have hu := (hQ p hp).2 q hqp
    have hd := hu.2.2.trans (lift p hp)
    refine S2 q hu.1 ?_ ?_ hd
    · rintro rfl
      have := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : m ≠ 0))).mp hd
      omega
    · intro he
      have hh := hu.2.1
      rw [Finset.mem_singleton.mp he] at hh
      omega
  have h3 : 3 ^ T.card ∣ ∏ q ∈ T, (q+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    obtain ⟨p,hp,hqp⟩ := Finset.mem_biUnion.mp hq
    have := ((hQ p hp).2 q hqp).2.1
    omega
  by_contra! hh
  refine budget_kernel3 hP h3P E htP ?_
  refine (Nat.pow_dvd_pow 3 (show e+1 ≤ 1+T.card by change e < (∑ p ∈ F, m.factorization p)+1 at hh; omega)).trans ?_
  rw [pow_add,pow_one]
  exact mul_dvd_mul (three_dvd_two_pow_add_one hm) h3

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hsep ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, fun n h hs he sieve => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 n) with hm | hm
  · exact (hB n h hs he sieve hm).trans (le_max_right _ _)
  · apply le_trans (hA n h hs he sieve hm ?_) (le_max_left _ _)
    have hn : n ≠ 0 := h.2.ne'
    have hf (r : ℕ) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr3 : r ≠ 3) : n.factorization r = 1 := by
      have hpr := Nat.prime_of_mem_primeFactors hr
      have hpos := hpr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
      have hlt : ¬ 2 ≤ n.factorization r := fun hle => hr3 ((hs r).mp ⟨hpr,hr2,(hpr.pow_dvd_iff_le_factorization hn).mpr hle⟩)
      omega
    have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
      Nat.dvd_of_factorization_pos (by rcases he with he | he <;> omega),hn⟩
    obtain ⟨hP,E⟩ := kernel_balance_one h h3 (by decide) hf
    rw [← Nat.factorization_def n Nat.prime_two] at hm ⊢
    exact tower_ledger hsep hP (by simp) E hm

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2
