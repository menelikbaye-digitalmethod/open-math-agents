import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2
import Mathlib.NumberTheory.Fermat

/-!
The weighted set requires the repeated odd prime to be two modulo three. For an odd repeated
exponent, the odd seed already supplies three. The binary seed has even exponent, and its Fermat
layer must be divisible by the repeated prime. The exact table of possible small prime divisors
and the three short successor contradictions leave only five and a binary exponent two modulo four.
The two remaining hypotheses separate this case from even repeated exponents.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H2_R1

open Finset
open scoped BigOperators Classical

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one two_dvd_of_isUnitaryPerfect)

namespace OddRepeatedFermatTable

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem smallCases : ∀ (i : Fin 8) (j : Fin 131),
    let t := i.val+2
    let z := (j.val+1)*2^(t+2)+1
    z < 2100 → z%3 = 2 → z ∣ Nat.fermatNumber t →
    (z = 17 ∧ t = 2) ∨ (z = 257 ∧ t = 3) ∨ (z = 641 ∧ t = 5) := by
  decide +kernel


end OddRepeatedFermatTable

namespace OddRepeatedFermat

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow three_dvd_two_pow_add_one exists_prime_mod3)

private theorem fermat_mod_three {t : ℕ} (ht : 1 ≤ t) : Nat.fermatNumber t % 3 = 2 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have h := (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow (2^s)
  change (2^(2^(s+1))+1) % 3 = 2
  rw [show 2^(s+1) = 2*2^s from pow_succ' _ _,pow_mul]
  simpa [Nat.ModEq] using h.add_right 1

/-- If the sole repeated odd prime is two modulo three and its exponent is odd, it is five. -/
theorem oddExponent_forces_five {P : Finset ℕ} {z e a : ℕ} (hz : z.Prime) (h5 : 5 ≤ z)
    (hmax : z < 2100) (zm : z % 3 = 2) (oe : Odd e) (ha : a ≠ 0)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(z^e+1)*(∏ p ∈ P,(p+1)) = 2^(a+1)*z^e*(∏ p ∈ P,p)) :
    z = 5 ∧ a % 4 = 2 := by
  classical
  have core := prime_dvd_prime_pow (e := e) hz
  obtain ⟨shift,bin,_,_,_,_,oddSeed,exclusive⟩ := facts pr core balance
  have dseed : z+1 ∣ z^e+1 := by simpa using oe.nat_add_dvd_pow_add_pow z 1
  have d3 : 3 ∣ z^e+1 := (show 3 ∣ z+1 by omega).trans dseed
  have n3 : 3 ∉ ({z} : Finset ℕ) := by simp; omega
  have no9 := S_sq pr core balance Nat.prime_three (by decide) n3
  have evenA : Even a := by
    by_contra h
    have oa := Nat.not_even_iff_odd.mp h
    have db := three_dvd_two_pow_add_one (Nat.odd_iff.mp oa)
    exact no9 ((Nat.mul_dvd_mul db d3).mul_right _)
  obtain ⟨t,u,ou,split⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have ht : 1 ≤ t := by
    by_contra! bad
    have eq : t=0 := by omega
    rw [eq,pow_zero,one_mul] at split
    exact (Nat.not_even_iff_odd.mpr ou) (split ▸ evenA)
  have hf : Nat.fermatNumber t ∣ 2^a+1 := by
    simpa [Nat.fermatNumber,split,pow_mul] using ou.nat_add_dvd_pow_add_pow (2^(2^t)) 1
  obtain ⟨q,pq,dq,qm⟩ := exists_prime_mod3 (Nat.fermatNumber t) (fermat_mod_three ht)
  have q2 : q ≠ 2 := by
    intro eq
    subst q
    have powEven : 2 ∣ 2^(2^t) := dvd_pow_self _ (by positivity)
    change 2 ∣ 2^(2^t)+1 at dq
    omega
  have qz : q = z := by
    by_contra ne
    have out : q ∉ ({z} : Finset ℕ) := by simpa using ne
    have inP := bin q pq q2 out (dq.trans hf)
    exact exclusive 3 Nat.prime_three (by decide) n3 d3 q inP (by omega)
  have zF : z ∣ Nat.fermatNumber t := qz ▸ dq
  by_cases ht1 : t=1
  · have zle : z ≤ 5 := Nat.le_of_dvd (by decide) (by simpa [ht1] using zF)
    refine ⟨by omega,?_⟩
    rw [ht1] at split
    obtain ⟨l,hl⟩ := ou
    norm_num at split
    omega
  have ht2 : 2 ≤ t := by omega
  obtain ⟨k,formula⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) hz zF
  have kpos : 0 < k := by by_contra! eq; rw [show k=0 by omega,zero_mul,zero_add] at formula; omega
  have twoBound : 2^(t+2) ≤ z-1 := by
    have h : 2^(t+2) ≤ k*2^(t+2) := by
      simpa using Nat.mul_le_mul_right (2^(t+2)) (show 1 ≤ k by omega)
    omega
  have th : t ≤ 9 := by
    by_contra! bad
    have lower := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ t+2 by omega)
    norm_num at lower
    omega
  have kh : k ≤ 131 := by
    have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ t+2 by omega)
    have m := Nat.mul_le_mul_left k low
    norm_num at m
    omega
  let i : Fin 8 := ⟨t-2,by omega⟩
  let j : Fin 131 := ⟨k-1,by omega⟩
  have it : i.val+2=t := by dsimp only [i]; omega
  have jk : j.val+1=k := by dsimp only [j]; omega
  have table := OddRepeatedFermatTable.smallCases i j
  dsimp only at table
  rw [it,jk,← formula] at table
  rcases table hmax zm zF with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact (no9 (((show 3*3 ∣ 17+1 by decide).trans dseed).mul_left _ |>.mul_right _)).elim
  · have h43 := oddSeed 43 (by decide) (by decide) (by decide) ((show 43 ∣ 257+1 by decide).trans dseed)
    have h11 := shift 11 (by decide) (by decide) (by decide) 43 h43 (by decide)
    exact (exclusive 3 Nat.prime_three (by decide) n3 d3 11 h11 (by decide)).elim
  · have h107 := oddSeed 107 (by decide) (by decide) (by decide) ((show 107 ∣ 641+1 by decide).trans dseed)
    exact (exclusive 3 Nat.prime_three (by decide) n3 d3 107 h107 (by decide)).elim


end OddRepeatedFermat

/-- The remaining odd repeated exponent case, with repeated prime five. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 2 % 4 = 2 → n.factorization 5 % 6 = 1 → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    let w := fun p : ℕ => (p+1).factorization 2
    let S := P.filter fun p => p+1 ≠ 2^w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[5] (ordCompl[2] (p+1))).primeFactors, q % 3 = 1
    let supplied := fun p : ℕ => (¬ p ∣ 1+5^(n.factorization 5)) ∧ ((w p = 2 ∧ p ∣ 2^(n.factorization 2)+1) ∨ ∃ q ∈ P, p < q ∧ p ∣ q+1)
    (S.filter (fun p => good p ∧ Even (w p) ∧ 5%3 = 2 ∧ Odd ((p+1).factorization 5) ∧ supplied p)).sum w ≤ C

/-- The remaining even repeated exponent cases. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    z % 3 = 2 → Even (n.factorization z) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p+1).factorization 2
    let S := P.filter fun p => p+1 ≠ 2^w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p+1))).primeFactors, q % 3 = 1
    let supplied := fun p : ℕ => (¬ p ∣ 1+z^(n.factorization z)) ∧ ((w p = 2 ∧ p ∣ 2^(n.factorization 2)+1) ∨ ∃ q ∈ P, p < q ∧ p ∣ q+1)
    (S.filter (fun p => good p ∧ Even (w p) ∧ z%3 = 2 ∧ Odd ((p+1).factorization z) ∧ supplied p)).sum w ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2.H2 := by
  rintro ⟨C₁, oddCase⟩ ⟨C₂, evenCase⟩
  refine ⟨max C₁ C₂, ?_⟩
  intro n hn z zp zlo zhi unique modOdd five seven
  by_cases zm : z % 3 = 2
  · rcases Nat.even_or_odd (n.factorization z) with even | odd
    · exact (evenCase n hn z zp zlo zhi unique zm even five seven).trans (le_max_right _ _)
    · have z2 : z ≠ 2 := by omega
      have square : z ^ 2 ∣ n := ((unique z).mpr rfl).2.2
      have zDiv : z ∣ n := (dvd_pow_self z (by decide : (2 : ℕ) ≠ 0)).trans square
      have zMem := Nat.mem_primeFactors.mpr ⟨zp, zDiv, hn.2.ne'⟩
      have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → n.factorization p = 1 := by
        intro p hp p2 pz
        have prime := Nat.prime_of_mem_primeFactors hp
        have positive := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
        have small : ¬ 2 ≤ n.factorization p := fun large =>
          pz ((unique p).mp ⟨prime, p2, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr large⟩)
        omega
      obtain ⟨primes, balance⟩ := kernel_balance_one hn zMem z2 simple
      have a0 := (Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
        (two_dvd_of_isUnitaryPerfect hn)).ne'
      obtain ⟨rfl, residue2⟩ := OddRepeatedFermat.oddExponent_forces_five
        zp zlo zhi zm odd a0 primes (by simpa only [Nat.add_comm] using balance)
      have info := five rfl
      have large : 41 ≤ n.factorization 5 := by
        obtain ⟨j, hj⟩ := odd
        rcases info.1 with h | h | h <;> omega
      exact (oddCase n hn unique residue2 (modOdd zm odd) large info.2).trans (le_max_left _ _)
  · dsimp only
    simp [zm]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H2_R1
