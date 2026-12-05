import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R2
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Rename
import Mathlib.Tactic.Ext
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp

/-!
A finite Pell certificate for equal prime supports at separations through 38.

Equality of the two prime supports makes the final three terms of the first
block 37-smooth. Continued-fraction recovery certificates and elementary
valuation and growth bounds classify these triples. Small prime witnesses
then check the remaining finite block cases.

The witnesses required by H1 are obtained abstractly for every permitted D: the
positive unit comes from Pell existence, and the modular periods and growth
bound come from the reduction module's general index certificate theorem.
The numerical tables are confined to the smooth-triple classification and the
finite block checks.
-/

/- Core -/

open Finset
namespace S561

def smallPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37}

def Smooth37 (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 37

def tripleStarts : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 44, 48, 49, 50, 54, 55, 56, 62, 63, 64, 68, 74, 75, 76, 90, 91, 98, 110, 114, 115, 119, 124, 143, 152, 153, 154, 160, 168, 169, 174, 184, 185, 207, 208, 220, 230, 259, 288, 322, 323, 340, 341, 350, 390, 405, 406, 440, 493, 494, 527, 550, 665, 702, 713, 782, 960, 999, 1274, 1330, 1443, 1518, 1519, 1664, 1700, 2000, 2023, 2430, 2736, 3248, 3625, 5290, 7104, 9800, 13310, 13454, 17575]

def TripleClassification : Prop :=
  ∀ t : ℕ, 0 < t → Smooth37 t → Smooth37 (t+1) → Smooth37 (t+2) →
    t ∈ tripleStarts

end S561

/- Blocks -/

open Finset
namespace S561

def blockProduct (n k : ℕ) : ℕ := ∏ i ∈ Icc 1 k, (n+i)

def BoundedSeparation : Prop :=
  ∀ n d k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → k₁ ≤ d → d ≤ 38 →
    (blockProduct n k₁).primeFactors = (blockProduct (n+d) k₂).primeFactors →
      ∃ p ∈ Icc n (n+d), p.Prime

theorem blockProduct_pos (n k : ℕ) : 0 < blockProduct n k := by
  apply Finset.prod_pos
  intro i hi
  have := (mem_Icc.mp hi).1
  omega

theorem prime_le_thirty_seven {p : ℕ} (hp : p.Prime) (h : p ≤ 40) : p ≤ 37 := by
  by_contra! h'
  have hcases : p = 38 ∨ p = 39 ∨ p = 40 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num at hp

theorem last_three_smooth {n d k₁ k₂ : ℕ}
    (hk₂ : 3 ≤ k₂) (hkk : k₂ ≤ k₁) (hkd : k₁ ≤ d) (hd : d ≤ 38)
    (h : (blockProduct n k₁).primeFactors = (blockProduct (n+d) k₂).primeFactors) :
    Smooth37 (n+k₁-2) ∧ Smooth37 (n+k₁-2+1) ∧ Smooth37 (n+k₁-2+2) := by
  have smooth (i : ℕ) (hi : k₁-2 ≤ i) (hi' : i ≤ k₁) : Smooth37 (n+i) := by
    intro p hp hpi
    have hi1 : 1 ≤ i := by omega
    have hleft : p ∈ (blockProduct n k₁).primeFactors := by
      apply hp.mem_primeFactors
      · exact hpi.trans (dvd_prod_of_mem (n+·) (mem_Icc.mpr ⟨hi1,hi'⟩))
      · exact (blockProduct_pos n k₁).ne'
    rw [h] at hleft
    have hpR := Nat.dvd_of_mem_primeFactors hleft
    obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpR
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    have hdiff : p ∣ (n+d+j)-(n+i) := Nat.dvd_sub hpj hpi
    have hpos : 0 < (n+d+j)-(n+i) := by omega
    have hsmall : (n+d+j)-(n+i) ≤ 40 := by omega
    exact prime_le_thirty_seven hp ((Nat.le_of_dvd hpos hdiff).trans hsmall)
  have h0 := smooth (k₁-2) (by omega) (by omega)
  have h1 := smooth (k₁-1) (by omega) (by omega)
  have h2 := smooth k₁ (by omega) (by omega)
  have e0 : n+(k₁-2) = n+k₁-2 := by omega
  have e1 : n+(k₁-1) = n+k₁-2+1 := by omega
  have e2 : n+k₁ = n+k₁-2+2 := by omega
  exact ⟨e0 ▸ h0,e1 ▸ h1,e2 ▸ h2⟩

def blockDiv (p n k : ℕ) : Bool :=
  (List.range k).any fun i => (n+i+1) % p == 0

theorem blockDiv_eq_true_iff {p n k : ℕ} (hp : p.Prime) :
    blockDiv p n k = true ↔ p ∣ blockProduct n k := by
  rw [blockProduct, hp.prime.dvd_finsetProd_iff]
  simp only [blockDiv, List.any_eq_true, List.mem_range, beq_iff_eq,
    Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,by simpa [Nat.add_assoc] using h⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    have he : n+(i-1)+1 = n+i := by omega
    exact ⟨i-1,by omega,by simpa only [he] using h⟩

theorem blockDiv_eq_of_support_eq {p n d k₁ k₂ : ℕ} (hp : p.Prime)
    (h : (blockProduct n k₁).primeFactors = (blockProduct (n+d) k₂).primeFactors) :
    blockDiv p n k₁ = blockDiv p (n+d) k₂ := by
  apply Bool.eq_iff_iff.mpr
  rw [blockDiv_eq_true_iff hp,blockDiv_eq_true_iff hp]
  constructor
  · intro hdiv
    apply Nat.dvd_of_mem_primeFactors
    rw [← h]
    exact hp.mem_primeFactors hdiv (blockProduct_pos n k₁).ne'
  · intro hdiv
    apply Nat.dvd_of_mem_primeFactors
    rw [h]
    exact hp.mem_primeFactors hdiv (blockProduct_pos (n+d) k₂).ne'

def blockPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]

def primeTrialCheck (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range (Nat.sqrt q+1)).all
    (fun m => decide (m < 2) || q % m != 0)

theorem primeTrialCheck_sound {q : ℕ} (h : primeTrialCheck q = true) : q.Prime := by
  obtain ⟨h2,ht⟩ := Bool.and_eq_true_iff.mp h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h2,?_⟩
  intro m hm2 hms
  have hc := List.all_eq_true.mp ht m (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp hc with hsmall | hn
  · have : m < 2 := of_decide_eq_true hsmall
    omega
  · simpa [Nat.dvd_iff_mod_eq_zero] using hn

def blockPrimeRow : ℕ → List ℕ
  | 1 => [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 2 => [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 3 => [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 4 => [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 5 => [5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 6 => [5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 7 => [7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 8 => [7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 9 => [11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 10 => [11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 11 => [11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 12 => [11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 13 => [13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 14 => [13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 15 => [17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 16 => [17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 17 => [17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 18 => [17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 19 => [19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 20 => [19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 21 => [23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 22 => [23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 23 => [23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 24 => [23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 25 => [29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 26 => [29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 27 => [29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 28 => [29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 29 => [29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 30 => [29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 31 => [31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2]
  | 32 => [31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2]
  | 33 => [37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2, 2]
  | 34 => [37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2, 2]
  | 35 => [37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2, 2]
  | 36 => [37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 2]
  | 37 => [37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2]
  | 38 => [37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2]
  | 44 => [43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11]
  | 48 => [47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13]
  | 49 => [53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13]
  | 50 => [53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17]
  | 54 => [53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19]
  | 55 => [59, 53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19]
  | 56 => [59, 59, 53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23]
  | 62 => [61, 61, 59, 59, 59, 59, 59, 59, 53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29]
  | 63 => [67, 61, 61, 59, 59, 59, 59, 59, 59, 53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29]
  | 64 => [67, 67, 61, 61, 59, 59, 59, 59, 59, 59, 53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29]
  | 68 => [67, 67, 67, 67, 67, 67, 61, 61, 59, 59, 59, 59, 59, 59, 53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37]
  | 74 => [73, 73, 71, 71, 71, 71, 67, 67, 67, 67, 67, 67, 61, 61, 59, 59, 59, 59, 59, 59, 53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41]
  | 75 => [79, 73, 73, 71, 71, 71, 71, 67, 67, 67, 67, 67, 67, 61, 61, 59, 59, 59, 59, 59, 59, 53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41, 41]
  | 76 => [79, 79, 73, 73, 71, 71, 71, 71, 67, 67, 67, 67, 67, 67, 61, 61, 59, 59, 59, 59, 59, 59, 53, 53, 53, 53, 53, 53, 47, 47, 47, 47, 43, 43, 41, 41]
  | 90 => [89, 89, 89, 89, 89, 89, 83, 83, 83, 83, 79, 79, 79, 79, 79, 79, 73, 73, 71, 71, 71, 71, 67, 67, 67, 67, 67, 67, 61, 61, 59, 59, 59, 59, 59, 59]
  | 91 => [97, 89, 89, 89, 89, 89, 89, 83, 83, 83, 83, 79, 79, 79, 79, 79, 79, 73, 73, 71, 71, 71, 71, 67, 67, 67, 67, 67, 67, 61, 61, 59, 59, 59, 59, 59]
  | 98 => [97, 97, 97, 97, 97, 97, 97, 97, 89, 89, 89, 89, 89, 89, 83, 83, 83, 83, 79, 79, 79, 79, 79, 79, 73, 73, 71, 71, 71, 71, 67, 67, 67, 67, 67, 67]
  | 110 => [109, 109, 107, 107, 107, 107, 103, 103, 101, 101, 101, 101, 97, 97, 97, 97, 97, 97, 97, 97, 89, 89, 89, 89, 89, 89, 83, 83, 83, 83, 79, 79, 79, 79, 79, 79]
  | 114 => [113, 113, 113, 113, 109, 109, 107, 107, 107, 107, 103, 103, 101, 101, 101, 101, 97, 97, 97, 97, 97, 97, 97, 97, 89, 89, 89, 89, 89, 89, 83, 83, 83, 83, 79, 79]
  | 115 => [127, 113, 113, 113, 113, 109, 109, 107, 107, 107, 107, 103, 103, 101, 101, 101, 101, 97, 97, 97, 97, 97, 97, 97, 97, 89, 89, 89, 89, 89, 89, 83, 83, 83, 83, 79]
  | 119 => [127, 127, 127, 127, 127, 113, 113, 113, 113, 109, 109, 107, 107, 107, 107, 103, 103, 101, 101, 101, 101, 97, 97, 97, 97, 97, 97, 97, 97, 89, 89, 89, 89, 89, 89, 83]
  | 124 => [127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 113, 113, 113, 113, 109, 109, 107, 107, 107, 107, 103, 103, 101, 101, 101, 101, 97, 97, 97, 97, 97, 97, 97, 97, 89, 89]
  | 143 => [149, 149, 149, 139, 139, 137, 137, 137, 137, 137, 137, 131, 131, 131, 131, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 113, 113, 113, 113, 109, 109, 107]
  | 152 => [151, 151, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 139, 139, 137, 137, 137, 137, 137, 137, 131, 131, 131, 131, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127]
  | 153 => [157, 151, 151, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 139, 139, 137, 137, 137, 137, 137, 137, 131, 131, 131, 131, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127]
  | 154 => [157, 157, 151, 151, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 139, 139, 137, 137, 137, 137, 137, 137, 131, 131, 131, 131, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127]
  | 160 => [163, 163, 157, 157, 157, 157, 157, 157, 151, 151, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 139, 139, 137, 137, 137, 137, 137, 137, 131, 131, 131, 131, 127, 127, 127, 127]
  | 168 => [167, 167, 167, 167, 163, 163, 163, 163, 163, 163, 157, 157, 157, 157, 157, 157, 151, 151, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 139, 139, 137, 137, 137, 137, 137, 137]
  | 169 => [173, 167, 167, 167, 167, 163, 163, 163, 163, 163, 163, 157, 157, 157, 157, 157, 157, 151, 151, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 139, 139, 137, 137, 137, 137, 137]
  | 174 => [173, 173, 173, 173, 173, 173, 167, 167, 167, 167, 163, 163, 163, 163, 163, 163, 157, 157, 157, 157, 157, 157, 151, 151, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 139, 139]
  | 184 => [191, 191, 181, 181, 179, 179, 179, 179, 179, 179, 173, 173, 173, 173, 173, 173, 167, 167, 167, 167, 163, 163, 163, 163, 163, 163, 157, 157, 157, 157, 157, 157, 151, 151, 149, 149]
  | 185 => [191, 191, 191, 181, 181, 179, 179, 179, 179, 179, 179, 173, 173, 173, 173, 173, 173, 167, 167, 167, 167, 163, 163, 163, 163, 163, 163, 157, 157, 157, 157, 157, 157, 151, 151, 149]
  | 207 => [211, 211, 211, 211, 211, 211, 211, 199, 199, 197, 197, 197, 197, 193, 193, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 181, 181, 179, 179, 179, 179, 179, 179, 173, 173, 173]
  | 208 => [211, 211, 211, 211, 211, 211, 211, 211, 199, 199, 197, 197, 197, 197, 193, 193, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 181, 181, 179, 179, 179, 179, 179, 179, 173, 173]
  | 220 => [223, 223, 223, 223, 223, 223, 223, 223, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 199, 199, 197, 197, 197, 197, 193, 193, 191, 191, 191, 191, 191, 191, 191, 191]
  | 230 => [229, 229, 227, 227, 227, 227, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 199, 199, 197, 197, 197, 197]
  | 259 => [263, 257, 257, 257, 257, 257, 257, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 241, 241, 239, 239, 239, 239, 239, 239, 233, 233, 233, 233, 229, 229, 227, 227, 227, 227, 223]
  | 288 => [293, 293, 293, 293, 283, 283, 281, 281, 281, 281, 277, 277, 277, 277, 277, 277, 271, 271, 269, 269, 269, 269, 269, 269, 263, 263, 263, 263, 263, 263, 257, 257, 257, 257, 257, 257]
  | 322 => [331, 331, 331, 331, 317, 317, 317, 317, 313, 313, 311, 311, 311, 311, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 293, 293, 293, 293, 293, 293, 293, 293]
  | 323 => [331, 331, 331, 331, 331, 317, 317, 317, 317, 313, 313, 311, 311, 311, 311, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 293, 293, 293, 293, 293, 293, 293]
  | 340 => [347, 347, 337, 337, 337, 337, 337, 337, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 317, 317, 317, 317, 313, 313, 311, 311, 311, 311, 307, 307, 307, 307]
  | 341 => [347, 347, 347, 337, 337, 337, 337, 337, 337, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 317, 317, 317, 317, 313, 313, 311, 311, 311, 311, 307, 307, 307]
  | 350 => [349, 349, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 337, 337, 337, 337, 337, 337, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 317, 317, 317, 317]
  | 390 => [389, 389, 389, 389, 389, 389, 383, 383, 383, 383, 379, 379, 379, 379, 379, 379, 373, 373, 373, 373, 373, 373, 367, 367, 367, 367, 367, 367, 367, 367, 359, 359, 359, 359, 359, 359]
  | 405 => [409, 409, 409, 401, 401, 401, 401, 397, 397, 397, 397, 397, 397, 397, 397, 389, 389, 389, 389, 389, 389, 383, 383, 383, 383, 379, 379, 379, 379, 379, 379, 373, 373, 373, 373, 373]
  | 406 => [409, 409, 409, 409, 401, 401, 401, 401, 397, 397, 397, 397, 397, 397, 397, 397, 389, 389, 389, 389, 389, 389, 383, 383, 383, 383, 379, 379, 379, 379, 379, 379, 373, 373, 373, 373]
  | 440 => [439, 439, 439, 439, 439, 439, 433, 433, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 421, 421, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 409, 409, 409, 409, 409, 409]
  | 493 => [499, 491, 491, 491, 491, 487, 487, 487, 487, 487, 487, 487, 487, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 467, 467, 467, 467, 463, 463, 461, 461, 461, 461, 457]
  | 494 => [499, 499, 491, 491, 491, 491, 487, 487, 487, 487, 487, 487, 487, 487, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 467, 467, 467, 467, 463, 463, 461, 461, 461, 461]
  | 527 => [541, 541, 541, 523, 523, 521, 521, 521, 521, 521, 521, 521, 521, 521, 521, 521, 521, 509, 509, 509, 509, 509, 509, 503, 503, 503, 503, 499, 499, 499, 499, 499, 499, 499, 499, 491]
  | 550 => [557, 557, 547, 547, 547, 547, 547, 547, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 523, 523, 521, 521, 521, 521, 521, 521, 521, 521]
  | 665 => [673, 673, 673, 661, 661, 659, 659, 659, 659, 659, 659, 653, 653, 653, 653, 653, 653, 647, 647, 647, 647, 643, 643, 641, 641, 641, 641, 641, 641, 641, 641, 641, 641, 631, 631, 631]
  | 702 => [701, 701, 701, 701, 701, 701, 701, 701, 701, 701, 691, 691, 691, 691, 691, 691, 691, 691, 683, 683, 683, 683, 683, 683, 677, 677, 677, 677, 673, 673, 673, 673, 673, 673, 673, 673]
  | 713 => [719, 719, 719, 709, 709, 709, 709, 709, 709, 709, 709, 701, 701, 701, 701, 701, 701, 701, 701, 701, 701, 691, 691, 691, 691, 691, 691, 691, 691, 683, 683, 683, 683, 683, 683, 677]
  | 782 => [787, 787, 787, 787, 787, 787, 787, 787, 773, 773, 773, 773, 769, 769, 769, 769, 769, 769, 769, 769, 761, 761, 761, 761, 757, 757, 757, 757, 757, 757, 751, 751, 751, 751, 751, 751]
  | 960 => [967, 967, 967, 967, 967, 967, 953, 953, 953, 953, 953, 953, 947, 947, 947, 947, 947, 947, 941, 941, 941, 941, 937, 937, 937, 937, 937, 937, 937, 937, 929, 929, 929, 929, 929, 929]
  | 999 => [1009, 997, 997, 997, 997, 997, 997, 991, 991, 991, 991, 991, 991, 991, 991, 983, 983, 983, 983, 983, 983, 977, 977, 977, 977, 977, 977, 971, 971, 971, 971, 967, 967, 967, 967, 967]
  | 1274 => [1277, 1277, 1277, 1277, 1277, 1277, 1277, 1277, 1277, 1277, 1277, 1277, 1277, 1277, 1259, 1259, 1259, 1259, 1259, 1259, 1259, 1259, 1259, 1259, 1249, 1249, 1249, 1249, 1249, 1249, 1249, 1249, 1249, 1249, 1249, 1249]
  | 1330 => [1361, 1361, 1327, 1327, 1327, 1327, 1327, 1327, 1321, 1321, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1307, 1307, 1307, 1307, 1303, 1303, 1301, 1301, 1301, 1301, 1297, 1297, 1297, 1297]
  | 1443 => [1447, 1447, 1447, 1439, 1439, 1439, 1439, 1439, 1439, 1433, 1433, 1433, 1433, 1429, 1429, 1427, 1427, 1427, 1427, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1409, 1409, 1409]
  | 1518 => [1523, 1523, 1523, 1523, 1523, 1523, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1499, 1499, 1499, 1499, 1499, 1499, 1493, 1493, 1493, 1493, 1489, 1489, 1487, 1487, 1487, 1487, 1483, 1483]
  | 1519 => [1523, 1523, 1523, 1523, 1523, 1523, 1523, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1511, 1499, 1499, 1499, 1499, 1499, 1499, 1493, 1493, 1493, 1493, 1489, 1489, 1487, 1487, 1487, 1487, 1483]
  | 1664 => [1663, 1663, 1663, 1663, 1663, 1663, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1657, 1637, 1637, 1637, 1637, 1637, 1637, 1637, 1637, 1637, 1637]
  | 1700 => [1699, 1699, 1697, 1697, 1697, 1697, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1693, 1669, 1669, 1667, 1667, 1667, 1667]
  | 2000 => [1999, 1999, 1997, 1997, 1997, 1997, 1993, 1993, 1993, 1993, 1993, 1993, 1987, 1987, 1987, 1987, 1987, 1987, 1987, 1987, 1979, 1979, 1979, 1979, 1979, 1979, 1973, 1973, 1973, 1973, 1973, 1973, 1973, 1973, 1973, 1973]
  | 2023 => [2027, 2027, 2027, 2027, 2027, 2017, 2017, 2017, 2017, 2017, 2017, 2011, 2011, 2011, 2011, 2011, 2011, 2011, 2011, 2003, 2003, 2003, 2003, 1999, 1999, 1997, 1997, 1997, 1997, 1993, 1993, 1993, 1993, 1993, 1993, 1987]
  | 2430 => [2437, 2437, 2437, 2437, 2437, 2437, 2423, 2423, 2423, 2423, 2423, 2423, 2417, 2417, 2417, 2417, 2417, 2417, 2411, 2411, 2411, 2411, 2411, 2411, 2411, 2411, 2411, 2411, 2411, 2411, 2399, 2399, 2399, 2399, 2399, 2399]
  | 2736 => [2741, 2741, 2741, 2741, 2731, 2731, 2729, 2729, 2729, 2729, 2729, 2729, 2729, 2729, 2729, 2729, 2719, 2719, 2719, 2719, 2719, 2719, 2713, 2713, 2711, 2711, 2711, 2711, 2707, 2707, 2707, 2707, 2707, 2707, 2707, 2707]
  | 3248 => [3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3251, 3229, 3229, 3229, 3229, 3229, 3229, 3229, 3229, 3221, 3221, 3221, 3221, 3217, 3217, 3217, 3217, 3217, 3217]
  | 3625 => [3631, 3623, 3623, 3623, 3623, 3623, 3623, 3617, 3617, 3617, 3617, 3613, 3613, 3613, 3613, 3613, 3613, 3607, 3607, 3607, 3607, 3607, 3607, 3607, 3607, 3607, 3607, 3607, 3607, 3607, 3607, 3593, 3593, 3593, 3593, 3593]
  | 5290 => [5297, 5297, 5297, 5297, 5297, 5297, 5297, 5297, 5281, 5281, 5279, 5279, 5279, 5279, 5279, 5279, 5273, 5273, 5273, 5273, 5273, 5273, 5273, 5273, 5273, 5273, 5273, 5273, 5261, 5261, 5261, 5261, 5261, 5261, 5261, 5261]
  | 7104 => [7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7103, 7079, 7079, 7079, 7079, 7079, 7079, 7079, 7079, 7079, 7079, 7069, 7069]
  | 9800 => [9803, 9803, 9803, 9803, 9803, 9803, 9803, 9803, 9791, 9791, 9791, 9791, 9787, 9787, 9787, 9787, 9787, 9787, 9781, 9781, 9781, 9781, 9781, 9781, 9781, 9781, 9781, 9781, 9781, 9781, 9769, 9769, 9767, 9767, 9767, 9767]
  | 13310 => [13309, 13309, 13309, 13309, 13309, 13309, 13309, 13309, 13309, 13309, 13309, 13309, 13297, 13297, 13297, 13297, 13297, 13297, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291, 13291]
  | 13454 => [13457, 13457, 13451, 13451, 13451, 13451, 13451, 13451, 13451, 13451, 13451, 13451, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13441, 13421, 13421, 13421, 13421]
  | 17575 => [17579, 17573, 17573, 17573, 17573, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17569, 17551, 17551, 17551, 17551, 17551, 17551, 17551, 17551, 17551, 17551, 17551, 17551, 17539]
  | _ => []

def blockAtCheck (t k : ℕ) : Bool :=
  if k ≤ t+2 then
    let n := t+2-k
    let q := (blockPrimeRow t).getD (k-3) 2
    (primeTrialCheck q && decide (n ≤ q)) &&
      (List.range (39-k)).all (fun r =>
        let d := k+r
        decide (q ≤ n+d) || (List.range (k-2)).all (fun j =>
          let l := j+3
          blockPrimes.any (fun p => blockDiv p n k != blockDiv p (n+d) l)))
  else true

def blockCheck (t : ℕ) : Bool := (List.range 36).all fun i => blockAtCheck t (i+3)

/-- Small independent certificates bound the memory used by each finite check. -/
def blockChunk000 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk000_checked : blockChunk000.all blockCheck = true := by
  decide +kernel

def blockChunk001 : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk001_checked : blockChunk001.all blockCheck = true := by
  decide +kernel

def blockChunk002 : List ℕ := [17, 18, 19, 20, 21, 22, 23, 24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk002_checked : blockChunk002.all blockCheck = true := by
  decide +kernel

def blockChunk003 : List ℕ := [25, 26, 27, 28, 29, 30, 31, 32]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk003_checked : blockChunk003.all blockCheck = true := by
  decide +kernel

def blockChunk004 : List ℕ := [33, 34, 35, 36, 37, 38, 44, 48]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk004_checked : blockChunk004.all blockCheck = true := by
  decide +kernel

def blockChunk005 : List ℕ := [49, 50, 54, 55, 56, 62, 63, 64]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk005_checked : blockChunk005.all blockCheck = true := by
  decide +kernel

def blockChunk006 : List ℕ := [68, 74, 75, 76, 90, 91, 98, 110]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk006_checked : blockChunk006.all blockCheck = true := by
  decide +kernel

def blockChunk007 : List ℕ := [114, 115, 119, 124, 143, 152, 153, 154]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk007_checked : blockChunk007.all blockCheck = true := by
  decide +kernel

def blockChunk008 : List ℕ := [160, 168, 169, 174, 184, 185, 207, 208]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk008_checked : blockChunk008.all blockCheck = true := by
  decide +kernel

def blockChunk009 : List ℕ := [220, 230, 259, 288, 322, 323, 340, 341]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk009_checked : blockChunk009.all blockCheck = true := by
  decide +kernel

def blockChunk010 : List ℕ := [350, 390, 405, 406, 440, 493, 494, 527]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk010_checked : blockChunk010.all blockCheck = true := by
  decide +kernel

def blockChunk011 : List ℕ := [550, 665, 702, 713, 782, 960, 999, 1274]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk011_checked : blockChunk011.all blockCheck = true := by
  decide +kernel

def blockChunk012 : List ℕ := [1330, 1443, 1518, 1519, 1664, 1700, 2000, 2023]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk012_checked : blockChunk012.all blockCheck = true := by
  decide +kernel

def blockChunk013 : List ℕ := [2430, 2736, 3248, 3625, 5290, 7104, 9800, 13310]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk013_checked : blockChunk013.all blockCheck = true := by
  decide +kernel

def blockChunk014 : List ℕ := [13454, 17575]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockChunk014_checked : blockChunk014.all blockCheck = true := by
  decide +kernel

def blockChunks : List (List ℕ) :=
  [blockChunk000, blockChunk001, blockChunk002, blockChunk003, blockChunk004, blockChunk005, blockChunk006, blockChunk007, blockChunk008, blockChunk009, blockChunk010, blockChunk011, blockChunk012, blockChunk013, blockChunk014]

theorem blockChunks_cover : tripleStarts = blockChunks.flatten := by
  decide +kernel

theorem all_block_checks : tripleStarts.all blockCheck = true := by
  apply List.all_eq_true.mpr
  intro t ht
  rw [blockChunks_cover] at ht
  obtain ⟨xs,hxs,ht⟩ := List.mem_flatten.mp ht
  change xs ∈ [blockChunk000, blockChunk001, blockChunk002, blockChunk003, blockChunk004, blockChunk005, blockChunk006, blockChunk007, blockChunk008, blockChunk009, blockChunk010, blockChunk011, blockChunk012, blockChunk013, blockChunk014] at hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · subst xs
    exact List.all_eq_true.mp blockChunk000_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk001_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk002_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk003_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk004_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk005_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk006_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk007_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk008_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk009_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk010_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk011_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk012_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk013_checked t ht
  · subst xs
    exact List.all_eq_true.mp blockChunk014_checked t ht

theorem finite_block_case {t k₁ d k₂ : ℕ} (ht : t ∈ tripleStarts)
    (hk₁ : 3 ≤ k₁) (hkmax : k₁ ≤ 38) (hkt : k₁ ≤ t+2)
    (hkd : k₁ ≤ d) (hd : d ≤ 38) (hk₂ : 3 ≤ k₂) (hkk : k₂ ≤ k₁)
    (h : (blockProduct (t+2-k₁) k₁).primeFactors =
      (blockProduct (t+2-k₁+d) k₂).primeFactors) :
    ∃ p ∈ Icc (t+2-k₁) (t+2-k₁+d), p.Prime := by
  have hall := List.all_eq_true.mp all_block_checks t ht
  have hidx : k₁-3 ∈ List.range 36 := List.mem_range.mpr (by omega)
  have hcheck := List.all_eq_true.mp hall (k₁-3) hidx
  have hrestore : k₁-3+3 = k₁ := by omega
  change blockAtCheck t (k₁-3+3) = true at hcheck
  rw [hrestore,blockAtCheck,if_pos hkt] at hcheck
  let n := t+2-k₁
  let q := (blockPrimeRow t).getD (k₁-3) 2
  change ((primeTrialCheck q && decide (n ≤ q)) && _) = true at hcheck
  obtain ⟨hq,hrest⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hqprime,hqn⟩ := Bool.and_eq_true_iff.mp hq
  have hq' : q.Prime ∧ n ≤ q := ⟨primeTrialCheck_sound hqprime,of_decide_eq_true hqn⟩
  have hdidx : d-k₁ ∈ List.range (39-k₁) := List.mem_range.mpr (by omega)
  have hdc := List.all_eq_true.mp hrest (d-k₁) hdidx
  have hdd : k₁+(d-k₁) = d := by omega
  simp only [hdd] at hdc
  rcases Bool.or_eq_true_iff.mp hdc with hgood | hbad
  · exact ⟨q,mem_Icc.mpr ⟨hq'.2,of_decide_eq_true hgood⟩,hq'.1⟩
  have hkidx : k₂-3 ∈ List.range (k₁-2) := List.mem_range.mpr (by omega)
  have hkc := List.all_eq_true.mp hbad (k₂-3) hkidx
  have hll : k₂-3+3 = k₂ := by omega
  simp only [hll] at hkc
  obtain ⟨p,hp,hne⟩ := List.any_eq_true.mp hkc
  have hprime : p.Prime := by
    have hallprime : blockPrimes.all primeTrialCheck = true := by decide +kernel
    exact primeTrialCheck_sound (List.all_eq_true.mp hallprime p hp)
  have heq := blockDiv_eq_of_support_eq hprime h
  exact False.elim (by simpa [n,heq] using hne)

theorem boundedSeparation_of_tripleClassification
    (classification : TripleClassification) : BoundedSeparation := by
  intro n d k₁ k₂ hk₂ hkk hkd hd h
  obtain ⟨hs0,hs1,hs2⟩ := last_three_smooth hk₂ hkk hkd hd h
  have ht : n+k₁-2 ∈ tripleStarts :=
    classification (n+k₁-2) (by omega) hs0 hs1 hs2
  have heq : n+k₁-2+2-k₁ = n := by omega
  have hfinite := finite_block_case (t := n+k₁-2) (k₁ := k₁) (d := d) (k₂ := k₂)
    ht (by omega) (by omega) (by omega) hkd hd hk₂ hkk
    (by simpa [heq] using h)
  simpa [heq] using hfinite

def BoundedPellStepStatement : Prop :=
  ∀ d ∈ Icc 3 38, ∀ k₂ ∈ Icc 3 d,
    let S := insert 2 (∏ j ∈ Icc 0 k₂, (d - 1 + j)).primeFactors
    let M := ∏ p ∈ S, p
    ∀ D : ℕ, D ∈ M.divisors → ¬IsSquare (D : ℤ) →
      ∃ U V : ℕ, 1 < U ∧ 0 < V ∧ (U : ℤ)^2 - (D : ℤ) * (V : ℤ)^2 = 1 ∧
        ∀ u ∈ Icc 2 U, ∀ v ∈ Icc 1 V, (u : ℤ)^2 - (D : ℤ) * (v : ℤ)^2 = 1 →
          let y := fun t : ℕ => (2 * ((⟨u, v⟩ : ℤ√(D : ℤ))^t).im).toNat
          ∃ (E : ℕ → ℕ) (T : ℕ),
            (∀ p ∈ S, ∃ t ∈ Icc 1 (p^4), p^2 ∣ y t ∧ ¬p^(E p+1) ∣ y t) ∧
            (∏ p ∈ S, p^(E p)) * (T+1) < y (T+1) ∧
            ∀ e ∈ Icc 1 T, (y e).primeFactors ⊆ S →
              let n := ((((⟨u, v⟩ : ℤ√(D : ℤ))^e).re.toNat) - 3) / 2
              ∀ k₁ ∈ Icc k₂ d,
                (∏ i ∈ Icc 1 k₁, (n + i)).primeFactors =
                  (∏ j ∈ Icc 1 k₂, (n + d + j)).primeFactors →
                ∃ p ∈ Icc n (n+d), p.Prime

def StepIndexCertificateSupply : Prop :=
  ∀ {D : ℤ} (a : Pell.Solution₁ D), 1 < a.x → 0 < a.y →
    ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∃ (E : ℕ → ℕ) (T : ℕ),
        (∀ p ∈ S, ∃ t ∈ Icc 1 (p^4),
          p^2 ∣ (2*(a^t).y).toNat ∧ ¬p^(E p+1) ∣ (2*(a^t).y).toNat) ∧
        (∏ p ∈ S, p^(E p))*(T+1) < (2*(a^(T+1)).y).toNat

theorem boundedPellStep_of_blocks (certs : StepIndexCertificateSupply)
    (blocks : BoundedSeparation) : BoundedPellStepStatement := by
  intro d hd k₂ hk₂
  dsimp only
  intro D hD hns
  let S := insert 2 (∏ j ∈ Icc 0 k₂, (d-1+j)).primeFactors
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp
  have hDpos : 0 < D := Nat.pos_of_mem_divisors hD
  obtain ⟨a,hax,hay⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (d := (D : ℤ)) (by exact_mod_cast hDpos) hns
  have hUx : (a.x.toNat : ℤ) = a.x := Int.toNat_of_nonneg (by omega)
  have hVy : (a.y.toNat : ℤ) = a.y := Int.toNat_of_nonneg hay.le
  refine ⟨a.x.toNat,a.y.toNat,by omega,by omega,?_,?_⟩
  · rw [hUx,hVy]
    exact a.prop
  intro u hu v hv heq
  let b : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk u v heq
  have hbx : 1 < b.x := by
    change 1 < (u : ℤ)
    have := (mem_Icc.mp hu).1
    omega
  have hby : 0 < b.y := by
    change 0 < (v : ℤ)
    have := (mem_Icc.mp hv).1
    omega
  obtain ⟨E,T,hE,hT⟩ :=
    certs b hbx hby S hS
  have hy (j : ℕ) :
      ((⟨(u : ℤ),(v : ℤ)⟩ : ℤ√(D : ℤ))^j).im = (b^j).y := by
    have hc : (⟨(u : ℤ),(v : ℤ)⟩ : ℤ√(D : ℤ)) = (b : ℤ√(D : ℤ)) := rfl
    rw [hc,← (SubmonoidClass.coe_pow b j : (↑(b^j) : ℤ√(D : ℤ)) = _)]
    rfl
  refine ⟨E,T,?_,?_,?_⟩
  · simpa only [hy] using hE
  · simpa only [hy] using hT
  intro e he hs
  intro k₁ hk₁ hequal
  exact blocks _ d k₁ k₂ (mem_Icc.mp hk₂).1 (mem_Icc.mp hk₁).1
    (mem_Icc.mp hk₁).2 (mem_Icc.mp hd).2 hequal

end S561

/- Smooth -/

open Finset
namespace S561

def primeList37 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]

theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

theorem mem_smallPrimes_le {p : ℕ} (hp : p ∈ smallPrimes) : p ≤ 37 := by
  simp only [smallPrimes, mem_insert, mem_singleton] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega

theorem prime_mem_smallPrimes {p : ℕ} (hp : p.Prime) (h : p ≤ 37) :
    p ∈ smallPrimes := by
  have hlow := hp.two_le
  interval_cases p <;> norm_num [smallPrimes] at *

theorem mem_primeList37 {p : ℕ} : p ∈ primeList37 ↔ p ∈ smallPrimes := by
  simp [primeList37, smallPrimes]

theorem primeList37_prime : ∀ p ∈ primeList37, p.Prime := by decide

theorem smallPrimes_prod : (∏ p ∈ smallPrimes, p) = 7420738134810 := by
  norm_num [smallPrimes]

theorem primeList37_prod : primeList37.prod = 7420738134810 := by decide

theorem smooth37_iff_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Smooth37 n ↔ n.primeFactors ⊆ smallPrimes := by
  constructor
  · intro h p hp
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact prime_mem_smallPrimes hp (h p hp hpd)
  · intro h p hp hpd
    exact mem_smallPrimes_le (h (Nat.mem_primeFactors.mpr ⟨hp, hpd, hn⟩))

theorem smooth37_of_dvd {a b : ℕ} (h : a ∣ b) (hb : Smooth37 b) : Smooth37 a := by
  intro p hp hpa
  exact hb p hp (hpa.trans h)

theorem smooth37_mul {a b : ℕ} (ha : Smooth37 a) (hb : Smooth37 b) :
    Smooth37 (a*b) := by
  intro p hp h
  rcases hp.dvd_mul.mp h with h | h
  · exact ha p hp h
  · exact hb p hp h

theorem smooth37_two : Smooth37 2 := by
  intro p hp hpd
  have := Nat.le_of_dvd (by decide : 0 < 2) hpd
  omega

def productDivisors : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => productDivisors ps ++ (productDivisors ps).map (p * ·)

theorem mem_productDivisors_of_dvd {ps : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime) {D : ℕ} (hD : D ∣ ps.prod) :
    D ∈ productDivisors ps := by
  induction ps generalizing D with
  | nil =>
    have heq : D = 1 := Nat.dvd_one.mp hD
    simp [productDivisors, heq]
  | cons p ps ih =>
    have hpp : p.Prime := hp p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
    change D ∣ p * ps.prod at hD
    by_cases hpd : p ∣ D
    · obtain ⟨E, rfl⟩ := hpd
      have hE : E ∣ ps.prod := (Nat.mul_dvd_mul_iff_left hpp.pos).mp hD
      have hmem := ih hps hE
      simp only [productDivisors, List.mem_append, List.mem_map]
      exact Or.inr ⟨E, hmem, rfl⟩
    · have hco : D.Coprime p := (hpp.coprime_iff_not_dvd.mpr hpd).symm
      have hmem := ih hps (hco.dvd_of_dvd_mul_left hD)
      exact List.mem_append_left _ hmem

def stripPrimeList : List ℕ → ℕ → ℕ
  | [], n => n
  | p :: ps, n => stripPrimeList ps (n.divMaxPow p)

theorem divMaxPow_pos {n p : ℕ} (hn : 0 < n) : 0 < n.divMaxPow p := by
  have h := Nat.divMaxPow_mul_pow_padicValNat p n
  by_contra! hz
  have : n.divMaxPow p = 0 := by omega
  rw [this, zero_mul] at h
  omega

theorem prime_dvd_divMaxPow_iff {q n p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hn : n ≠ 0) :
    q ∣ n.divMaxPow p ↔ q ∣ n ∧ q ≠ p := by
  constructor
  · intro h
    constructor
    · exact h.trans ⟨p ^ padicValNat p n, (Nat.divMaxPow_mul_pow_padicValNat p n).symm⟩
    · rintro rfl
      exact Nat.not_dvd_divMaxPow hp.one_lt hn h
  · rintro ⟨h, hne⟩
    rw [← Nat.divMaxPow_mul_pow_padicValNat p n] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact h
    · have hqp := hq.dvd_of_dvd_pow h
      exact False.elim (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp))

theorem stripPrimeList_eq_one_iff {ps : List ℕ} {n : ℕ}
    (hps : ∀ p ∈ ps, p.Prime) (hn : 0 < n) :
    stripPrimeList ps n = 1 ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ ps := by
  induction ps generalizing n with
  | nil =>
    simp only [stripPrimeList, List.not_mem_nil]
    constructor
    · intro heq p hp hpd
      rw [heq] at hpd
      exact hp.not_dvd_one hpd
    · intro h
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      exact h p hp hpd
  | cons p ps ih =>
    have hp : p.Prime := hps p (by simp)
    have htail : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    rw [stripPrimeList, ih htail (divMaxPow_pos hn)]
    constructor
    · intro h q hq hqn
      by_cases hqp : q = p
      · simp [hqp]
      · exact List.mem_cons_of_mem _ (h q hq
          ((prime_dvd_divMaxPow_iff hq hp hn.ne').mpr ⟨hqn, hqp⟩))
    · intro h q hq hqn
      obtain ⟨hqn, hqp⟩ := (prime_dvd_divMaxPow_iff hq hp hn.ne').mp hqn
      simpa only [List.mem_cons, hqp, false_or] using h q hq hqn

def smooth37Check (n : ℕ) : Bool := decide (stripPrimeList primeList37 n = 1)

theorem smooth37Check_iff {n : ℕ} (hn : 0 < n) :
    smooth37Check n = true ↔ Smooth37 n := by
  rw [smooth37Check, decide_eq_true_eq,
    stripPrimeList_eq_one_iff primeList37_prime hn]
  constructor
  · intro h p hp hpd
    exact mem_smallPrimes_le (mem_primeList37.mp (h p hp hpd))
  · intro h p hp hpd
    exact mem_primeList37.mpr (prime_mem_smallPrimes hp (h p hp hpd))

def smoothPartCheck (Y Z : ℕ) : Bool :=
  decide (0 < Z ∧ Z ∣ Y ∧ ∀ p ∈ smallPrimes, ¬ p ∣ Y / Z)

theorem le_of_smoothPartCheck {y Y Z : ℕ} (hy : 0 < y)
    (hs : Smooth37 y) (hd : y ∣ Y) (hc : smoothPartCheck Y Z = true) : y ≤ Z := by
  have hc' : 0 < Z ∧ Z ∣ Y ∧ ∀ p ∈ smallPrimes, ¬ p ∣ Y / Z := by
    simpa only [smoothPartCheck, decide_eq_true_eq] using hc
  have hco : y.Coprime (Y / Z) := Nat.coprime_of_dvd fun p hp hpy =>
    hc'.2.2 p (prime_mem_smallPrimes hp (hs p hp hpy))
  have hmul : Z * (Y / Z) = Y := Nat.mul_div_cancel' hc'.2.1
  have hyd : y ∣ Z := hco.dvd_of_dvd_mul_right (hmul.symm ▸ hd)
  exact Nat.le_of_dvd hc'.1 hyd

end S561

/- UnitCore -/

namespace S561

structure UnitRecord where
  D : ℕ
  X : ℕ
  Y : ℕ
  Z : ℕ
  fuel : ℕ
  smooth : Bool
  deriving DecidableEq

def UnitRecord.check (r : UnitRecord) : Bool :=
  decide (1 < r.X ∧ 0 < r.Y ∧ r.X*r.X = r.D*(r.Y*r.Y)+1 ∧
    (Nat.sqrt r.D)^2 < r.D ∧ r.D < (Nat.sqrt r.D+1)^2 ∧
    smoothPartCheck r.Y r.Z = true ∧ r.smooth = decide (r.Y = r.Z))

/-- The last two convergents and the next coefficient. -/
structure UnitCFState where
  a : ℕ
  p₀ : ℕ
  p₁ : ℕ
  q₀ : ℕ
  q₁ : ℕ

/-- A bounded, entirely natural-number continued-fraction calculation. -/
def unitCFPrefix (D s : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → UnitCFState
  | 0, _, _, a, p₀, p₁, q₀, q₁ => ⟨a,p₀,p₁,q₀,q₁⟩
  | n+1, m, q, a, p₀, p₁, q₀, q₁ =>
    let p := a*p₁+p₀
    let v := a*q₁+q₀
    let m' := q*a-m
    let q' := (D-m'*m')/q
    unitCFPrefix D s n m' q' ((s+m')/q') p₁ p q₁ v

/-- Produce a candidate unit from a bounded continued-fraction calculation.
The norm and every other required property are checked separately. -/
def recoverUnit (D period : ℕ) : ℕ × ℕ :=
  let s := Nat.sqrt D
  let t := unitCFPrefix D s ((period+1)/2) 0 1 s 0 1 1 0
  if period % 2 = 0 then
    (t.a*t.p₁*t.q₁+t.p₀*t.q₁+t.p₁*t.q₀,
      t.a*t.q₁*t.q₁+2*t.q₁*t.q₀)
  else
    let x := t.p₁*t.q₁+t.p₀*t.q₀
    let y := t.q₁*t.q₁+t.q₀*t.q₀
    (x*x+D*y*y,2*x*y)

/-- Keep the inexpensive metadata independent of unit reconstruction. -/
def mkUnit (D period Z fuel : ℕ) (smooth : Bool) : UnitRecord :=
  let xy := recoverUnit D period
  ⟨D,xy.1,xy.2,Z,fuel,smooth⟩

end S561

/- UnitDataBase -/

namespace S561

noncomputable def unitChunk000 : List UnitRecord := [
  mkUnit 2 1 2 3 true,
  mkUnit 3 2 1 3 true,
  mkUnit 6 2 2 3 true,
  mkUnit 5 1 4 3 true,
  mkUnit 10 1 6 3 true,
  mkUnit 15 2 1 3 true,
  mkUnit 30 2 2 3 true,
  mkUnit 7 4 3 5 true,
  mkUnit 14 4 4 5 true,
  mkUnit 21 6 12 7 true,
  mkUnit 42 2 2 3 true,
  mkUnit 35 2 1 3 true,
  mkUnit 70 6 30 7 true,
  mkUnit 105 2 4 3 true,
  mkUnit 210 2 2 3 true,
  mkUnit 11 2 3 3 true,
  mkUnit 22 6 42 7 true,
  mkUnit 33 4 4 5 true,
  mkUnit 66 2 8 3 true,
  mkUnit 55 4 12 5 true,
  mkUnit 110 2 2 3 true,
  mkUnit 165 6 84 7 true,
  mkUnit 330 2 6 3 true,
  mkUnit 77 6 40 7 true,
  mkUnit 154 10 1716 11 true,
  mkUnit 231 2 5 3 true,
  mkUnit 462 2 2 3 true,
  mkUnit 385 16 4884 17 true,
  mkUnit 770 4 4 5 true,
  mkUnit 1155 2 1 3 true,
  mkUnit 2310 2 16 3 true,
  mkUnit 13 5 180 11 true,
  mkUnit 26 1 10 3 true,
  mkUnit 39 2 4 3 true,
  mkUnit 78 4 6 5 true,
  mkUnit 65 1 16 3 true,
  mkUnit 130 3 570 7 true,
  mkUnit 195 2 1 3 true,
  mkUnit 390 4 4 5 true,
  mkUnit 91 8 165 9 true,
  mkUnit 182 2 2 3 true,
  mkUnit 273 6 44 7 true,
  mkUnit 546 6 30 7 true,
  mkUnit 455 2 3 3 true,
  mkUnit 910 2 6 3 true,
  mkUnit 1365 6 684 7 true,
  mkUnit 2730 2 4 3 true,
  mkUnit 143 2 1 3 true,
  mkUnit 286 10 294 8 false,
  mkUnit 429 12 1008 9 false,
  mkUnit 858 4 24 5 true,
  mkUnit 715 10 69 7 false,
  mkUnit 1430 8 352 9 true,
  mkUnit 2145 6 608 7 true,
  mkUnit 4290 2 2 3 true,
  mkUnit 1001 14 4 6 false,
  mkUnit 2002 12 24 6 false,
  mkUnit 3003 4 5 5 true,
  mkUnit 6006 2 2 3 true,
  mkUnit 5005 18 1512 8 false,
  mkUnit 10010 2 20 3 true,
  mkUnit 15015 6 28 7 true,
  mkUnit 30030 4 24 5 true,
  mkUnit 17 1 8 3 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk000_checked : ∀ r ∈ unitChunk000, r.check = true := by decide +kernel

noncomputable def unitChunk001 : List UnitRecord := [
  mkUnit 34 4 6 5 true,
  mkUnit 51 2 7 3 true,
  mkUnit 102 2 10 3 true,
  mkUnit 85 5 756 8 false,
  mkUnit 170 1 26 3 true,
  mkUnit 255 2 1 3 true,
  mkUnit 510 6 12 7 true,
  mkUnit 119 4 11 5 true,
  mkUnit 238 8 756 9 true,
  mkUnit 357 6 180 7 true,
  mkUnit 714 10 154 11 true,
  mkUnit 595 10 759 11 true,
  mkUnit 1190 2 2 3 true,
  mkUnit 1785 2 4 3 true,
  mkUnit 3570 4 4 5 true,
  mkUnit 187 6 3 5 false,
  mkUnit 374 6 174 7 true,
  mkUnit 561 14 248 10 false,
  mkUnit 1122 2 2 3 true,
  mkUnit 935 8 45 9 true,
  mkUnit 1870 12 36 4 false,
  mkUnit 2805 6 1404 7 true,
  mkUnit 5610 4 10 5 true,
  mkUnit 1309 30 204516 14 false,
  mkUnit 2618 2 6 3 true,
  mkUnit 3927 4 3 5 true,
  mkUnit 7854 14 2 5 false,
  mkUnit 6545 10 2024 9 false,
  mkUnit 13090 14 66 6 false,
  mkUnit 19635 2 8 3 true,
  mkUnit 39270 2 6 3 true,
  mkUnit 221 6 112 7 true,
  mkUnit 442 1 42 3 true,
  mkUnit 663 4 4 5 true,
  mkUnit 1326 6 70 7 true,
  mkUnit 1105 5 48 5 false,
  mkUnit 2210 1 2 3 false,
  mkUnit 3315 10 217 11 true,
  mkUnit 6630 8 266 9 true,
  mkUnit 1547 2 3 3 true,
  mkUnit 3094 34 3978 14 false,
  mkUnit 4641 2 8 3 true,
  mkUnit 9282 6 102 7 true,
  mkUnit 7735 10 7644 11 true,
  mkUnit 15470 14 222 9 false,
  mkUnit 23205 8 1368 7 false,
  mkUnit 46410 6 812 7 true,
  mkUnit 2431 28 585 12 false,
  mkUnit 4862 10 22 7 false,
  mkUnit 7293 10 60 6 false,
  mkUnit 14586 14 2 4 false,
  mkUnit 12155 2 4 3 true,
  mkUnit 24310 4 12 5 true,
  mkUnit 36465 22 294060 13 false,
  mkUnit 72930 2 18 3 true,
  mkUnit 17017 18 3348 13 false,
  mkUnit 34034 14 17298 10 false,
  mkUnit 51051 10 5 4 false,
  mkUnit 102102 12 176 8 false,
  mkUnit 85085 18 900 8 false,
  mkUnit 170170 6 60 7 true,
  mkUnit 255255 10 2508 11 true,
  mkUnit 510510 2 2 3 true,
  mkUnit 19 6 39 7 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk001_checked : ∀ r ∈ unitChunk001, r.check = true := by decide +kernel

noncomputable def unitChunk002 : List UnitRecord := [
  mkUnit 38 2 6 3 true,
  mkUnit 57 6 20 7 true,
  mkUnit 114 6 96 7 true,
  mkUnit 95 4 4 5 true,
  mkUnit 190 14 3774 15 true,
  mkUnit 285 6 144 7 true,
  mkUnit 570 4 8 5 true,
  mkUnit 133 16 5220 14 false,
  mkUnit 266 4 42 5 true,
  mkUnit 399 2 1 3 true,
  mkUnit 798 2 4 3 true,
  mkUnit 665 10 532 11 true,
  mkUnit 1330 14 162 9 false,
  mkUnit 1995 4 3 5 true,
  mkUnit 3990 2 6 3 true,
  mkUnit 209 8 3220 9 true,
  mkUnit 418 6 1656 7 true,
  mkUnit 627 2 25 3 true,
  mkUnit 1254 10 238 7 false,
  mkUnit 1045 8 14112 9 true,
  mkUnit 2090 10 448 11 true,
  mkUnit 3135 2 1 3 true,
  mkUnit 6270 4 60 5 true,
  mkUnit 1463 2 4 3 true,
  mkUnit 2926 16 1710 7 false,
  mkUnit 4389 2 4 3 true,
  mkUnit 8778 8 754 9 true,
  mkUnit 7315 6 36 7 true,
  mkUnit 14630 4 22 5 true,
  mkUnit 21945 10 44 5 false,
  mkUnit 43890 2 2 3 true,
  mkUnit 247 12 81 9 false,
  mkUnit 494 10 62 7 false,
  mkUnit 741 10 108 6 false,
  mkUnit 1482 2 2 3 true,
  mkUnit 1235 2 7 3 true,
  mkUnit 2470 12 432 9 false,
  mkUnit 3705 24 240 11 false,
  mkUnit 7410 6 3626 7 true,
  mkUnit 1729 30 132 11 false,
  mkUnit 3458 6 210 7 true,
  mkUnit 5187 2 48 3 true,
  mkUnit 10374 18 44 8 false,
  mkUnit 8645 6 92 5 false,
  mkUnit 17290 22 4224 12 false,
  mkUnit 25935 2 23 3 true,
  mkUnit 51870 4 4 5 true,
  mkUnit 2717 2 8 3 true,
  mkUnit 5434 16 3510 11 false,
  mkUnit 8151 12 145 9 false,
  mkUnit 16302 8 1400 9 true,
  mkUnit 13585 34 48 6 false,
  mkUnit 27170 4 6 5 true,
  mkUnit 40755 6 272 7 true,
  mkUnit 81510 2 2 3 true,
  mkUnit 19019 8 12 5 false,
  mkUnit 38038 2 30 3 true,
  mkUnit 57057 6 112 7 true,
  mkUnit 114114 12 70 6 false,
  mkUnit 95095 24 33 6 false,
  mkUnit 190190 14 2 3 false,
  mkUnit 285285 22 2484 8 false,
  mkUnit 570570 18 2 4 false,
  mkUnit 323 2 1 3 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk002_checked : ∀ r ∈ unitChunk002, r.check = true := by decide +kernel

noncomputable def unitChunk003 : List UnitRecord := [
  mkUnit 646 4 12 5 true,
  mkUnit 969 16 5980 14 false,
  mkUnit 1938 2 44 3 true,
  mkUnit 1615 10 588 8 false,
  mkUnit 3230 4 6 5 true,
  mkUnit 4845 20 5544 12 false,
  mkUnit 9690 10 3360 11 true,
  mkUnit 2261 6 20 7 true,
  mkUnit 4522 14 2136750 15 true,
  mkUnit 6783 6 39 7 true,
  mkUnit 13566 14 30 6 false,
  mkUnit 11305 30 276 6 false,
  mkUnit 22610 14 4 5 false,
  mkUnit 33915 4 156 5 true,
  mkUnit 67830 16 14 6 false,
  mkUnit 3553 34 12 7 false,
  mkUnit 7106 18 312 10 false,
  mkUnit 10659 6 33 5 false,
  mkUnit 21318 2 2 3 false,
  mkUnit 17765 10 28 6 false,
  mkUnit 35530 28 18 4 false,
  mkUnit 53295 4 7 5 true,
  mkUnit 106590 18 8 4 false,
  mkUnit 24871 30 455700 15 false,
  mkUnit 49742 10 110 5 false,
  mkUnit 74613 10 1154400 8 false,
  mkUnit 149226 12 4 4 false,
  mkUnit 124355 14 23200 15 true,
  mkUnit 248710 6 24 7 true,
  mkUnit 373065 26 52 8 false,
  mkUnit 746130 22 200 11 false,
  mkUnit 4199 4 5 5 true,
  mkUnit 8398 16 44160 17 true,
  mkUnit 12597 14 679140 12 false,
  mkUnit 25194 34 2 4 false,
  mkUnit 20995 26 39 8 false,
  mkUnit 41990 16 28 6 false,
  mkUnit 62985 14 12 4 false,
  mkUnit 125970 16 28 6 false,
  mkUnit 29393 22 5180 11 false,
  mkUnit 58786 42 66 6 false,
  mkUnit 88179 14 185 8 false,
  mkUnit 176358 4 20 5 true,
  mkUnit 146965 20 2208 10 false,
  mkUnit 293930 18 96 6 false,
  mkUnit 440895 2 1 3 true,
  mkUnit 881790 14 110 5 false,
  mkUnit 46189 62 288 7 false,
  mkUnit 92378 4 16 5 true,
  mkUnit 138567 14 35 4 false,
  mkUnit 277134 28 20 6 false,
  mkUnit 230945 16 7392 13 false,
  mkUnit 461890 66 18 8 false,
  mkUnit 692835 22 4 5 false,
  mkUnit 1385670 30 4116 11 false,
  mkUnit 323323 12 2496 13 true,
  mkUnit 646646 6 14 5 false,
  mkUnit 969969 36 92 8 false,
  mkUnit 1939938 30 1736 9 false,
  mkUnit 1616615 14 9 4 false,
  mkUnit 3233230 44 714 10 false,
  mkUnit 4849845 14 5940 6 false,
  mkUnit 9699690 36 484 8 false,
  mkUnit 23 4 5 5 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk003_checked : ∀ r ∈ unitChunk003, r.check = true := by decide +kernel

noncomputable def unitChunk004 : List UnitRecord := [
  mkUnit 46 12 3588 13 true,
  mkUnit 69 8 936 9 true,
  mkUnit 138 4 4 5 true,
  mkUnit 115 10 105 11 true,
  mkUnit 230 2 6 3 true,
  mkUnit 345 10 364 11 true,
  mkUnit 690 6 56 7 true,
  mkUnit 161 10 928 11 true,
  mkUnit 322 4 18 5 true,
  mkUnit 483 2 1 3 true,
  mkUnit 966 6 1850 7 true,
  mkUnit 805 18 1224 9 false,
  mkUnit 1610 2 8 3 true,
  mkUnit 2415 2 7 3 true,
  mkUnit 4830 2 2 3 true,
  mkUnit 253 22 202604220 23 true,
  mkUnit 506 2 2 3 true,
  mkUnit 759 6 20 7 true,
  mkUnit 1518 4 26 5 true,
  mkUnit 1265 10 60 7 false,
  mkUnit 2530 10 234 8 false,
  mkUnit 3795 10 280 11 true,
  mkUnit 7590 6 1650 7 true,
  mkUnit 1771 2 12 3 true,
  mkUnit 3542 6 68 7 true,
  mkUnit 5313 10 620 7 false,
  mkUnit 10626 6 6 3 false,
  mkUnit 8855 4 99 5 true,
  mkUnit 17710 14 2730 7 false,
  mkUnit 26565 6 324 6 false,
  mkUnit 53130 2 2 3 true,
  mkUnit 299 4 24 5 true,
  mkUnit 598 10 64380 11 true,
  mkUnit 897 4 20 5 true,
  mkUnit 1794 14 8 5 false,
  mkUnit 1495 4 3 5 true,
  mkUnit 2990 10 2 4 false,
  mkUnit 4485 6 2244 7 true,
  mkUnit 8970 8 238 9 true,
  mkUnit 2093 4 4 5 true,
  mkUnit 4186 24 6 5 false,
  mkUnit 6279 6 25 5 false,
  mkUnit 12558 2 16 3 true,
  mkUnit 10465 32 15180 12 false,
  mkUnit 20930 6 186 7 true,
  mkUnit 31395 8 864 9 true,
  mkUnit 62790 14 2622 15 true,
  mkUnit 3289 40 3648 10 false,
  mkUnit 6578 8 38 6 false,
  mkUnit 9867 2 3 3 true,
  mkUnit 19734 16 22 5 false,
  mkUnit 16445 12 252 6 false,
  mkUnit 32890 18 6 5 false,
  mkUnit 49335 8 1820 9 true,
  mkUnit 98670 6 68 5 false,
  mkUnit 23023 6 15 7 true,
  mkUnit 46046 6 12 7 true,
  mkUnit 69069 32 60 7 false,
  mkUnit 138138 14 54560 13 false,
  mkUnit 115115 6 3325 7 true,
  mkUnit 230230 42 74100 13 false,
  mkUnit 345345 26 380 9 false,
  mkUnit 690690 22 320 8 false,
  mkUnit 391 16 63 9 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk004_checked : ∀ r ∈ unitChunk004, r.check = true := by decide +kernel

noncomputable def unitChunk005 : List UnitRecord := [
  mkUnit 782 4 28 5 true,
  mkUnit 1173 2 4 3 true,
  mkUnit 2346 18 6 4 false,
  mkUnit 1955 6 65 7 true,
  mkUnit 3910 30 42 7 false,
  mkUnit 5865 6 12 7 true,
  mkUnit 11730 14 6 4 false,
  mkUnit 2737 26 792 9 false,
  mkUnit 5474 4 74 5 true,
  mkUnit 8211 14 1 4 false,
  mkUnit 16422 6 182 7 true,
  mkUnit 13685 6 116 5 false,
  mkUnit 27370 12 114 9 false,
  mkUnit 41055 14 777 15 true,
  mkUnit 82110 14 558 9 false,
  mkUnit 4301 26 2268 12 false,
  mkUnit 8602 18 78 6 false,
  mkUnit 12903 10 2156 11 true,
  mkUnit 25806 26 406 9 false,
  mkUnit 21505 8 48 9 true,
  mkUnit 43010 16 592 11 false,
  mkUnit 64515 2 1 3 true,
  mkUnit 129030 18 8580 14 false,
  mkUnit 30107 12 28 5 false,
  mkUnit 60214 32 1080 8 false,
  mkUnit 90321 10 840 11 true,
  mkUnit 180642 2 50 3 true,
  mkUnit 150535 24 135 5 false,
  mkUnit 301070 16 2046 10 false,
  mkUnit 451605 2 64 3 true,
  mkUnit 903210 32 70 6 false,
  mkUnit 5083 24 36 7 false,
  mkUnit 10166 24 1120 11 false,
  mkUnit 15249 4 76 5 true,
  mkUnit 30498 10 22 7 false,
  mkUnit 25415 12 19 8 false,
  mkUnit 50830 22 78 5 false,
  mkUnit 76245 2 8 3 true,
  mkUnit 152490 2 2 3 true,
  mkUnit 35581 18 8556 11 false,
  mkUnit 71162 18 18 6 false,
  mkUnit 106743 16 5 6 false,
  mkUnit 213486 2 22 3 true,
  mkUnit 177905 22 296 8 false,
  mkUnit 355810 46 24 4 false,
  mkUnit 533715 22 1 4 false,
  mkUnit 1067430 18 56 4 false,
  mkUnit 55913 30 192 10 false,
  mkUnit 111826 74 42 5 false,
  mkUnit 167739 18 40 8 false,
  mkUnit 335478 18 2254 10 false,
  mkUnit 279565 62 13320 13 false,
  mkUnit 559130 4 4 5 true,
  mkUnit 838695 10 1 4 false,
  mkUnit 1677390 14 4 3 false,
  mkUnit 391391 10 80 11 true,
  mkUnit 782782 62 12 6 false,
  mkUnit 1174173 34 8100 10 false,
  mkUnit 2348346 30 2 4 false,
  mkUnit 1956955 8 1035 9 true,
  mkUnit 3913910 16 18 6 false,
  mkUnit 5870865 46 8 4 false,
  mkUnit 11741730 14 10556 15 true,
  mkUnit 437 6 220 7 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk005_checked : ∀ r ∈ unitChunk005, r.check = true := by decide +kernel

noncomputable def unitChunk006 : List UnitRecord := [
  mkUnit 874 8 126 9 true,
  mkUnit 1311 10 1 3 false,
  mkUnit 2622 12 14 5 false,
  mkUnit 2185 38 36 6 false,
  mkUnit 4370 10 434 8 false,
  mkUnit 6555 4 27 5 true,
  mkUnit 13110 2 2 3 true,
  mkUnit 3059 10 1700 9 false,
  mkUnit 6118 14 24 7 false,
  mkUnit 9177 22 84 7 false,
  mkUnit 18354 10 81770 11 true,
  mkUnit 15295 6 3 5 false,
  mkUnit 30590 4 10 5 true,
  mkUnit 45885 18 758880 11 false,
  mkUnit 91770 14 1274 9 false,
  mkUnit 4807 2 3 3 true,
  mkUnit 9614 14 40 6 false,
  mkUnit 14421 34 2604 11 false,
  mkUnit 28842 10 2 4 false,
  mkUnit 24035 2 31 3 true,
  mkUnit 48070 32 312 5 false,
  mkUnit 72105 16 368 6 false,
  mkUnit 144210 4 4 5 true,
  mkUnit 33649 28 816 9 false,
  mkUnit 67298 12 10 6 false,
  mkUnit 100947 12 36 8 false,
  mkUnit 201894 30 14 4 false,
  mkUnit 168245 30 68 7 false,
  mkUnit 336490 30 12 4 false,
  mkUnit 504735 16 1 3 false,
  mkUnit 1009470 26 74 10 false,
  mkUnit 5681 44 8 6 false,
  mkUnit 11362 36 3990 8 false,
  mkUnit 17043 14 31 9 false,
  mkUnit 34086 18 196 9 false,
  mkUnit 28405 60 36 6 false,
  mkUnit 56810 6 66 7 true,
  mkUnit 85215 6 143 7 true,
  mkUnit 170430 14 10 6 false,
  mkUnit 39767 4 12 5 true,
  mkUnit 79534 50 1680 6 false,
  mkUnit 119301 10 8640 8 false,
  mkUnit 238602 22 66 7 false,
  mkUnit 198835 6 99 5 false,
  mkUnit 397670 26 4620 11 false,
  mkUnit 596505 38 4 5 false,
  mkUnit 1193010 2 4 3 true,
  mkUnit 62491 52 4620 10 false,
  mkUnit 124982 10 72 7 false,
  mkUnit 187473 22 84 5 false,
  mkUnit 374946 26 208 6 false,
  mkUnit 312455 4 1 4 false,
  mkUnit 624910 14 126 8 false,
  mkUnit 937365 18 980 9 false,
  mkUnit 1874730 14 6 5 false,
  mkUnit 437437 32 540 8 false,
  mkUnit 874874 32 2 4 false,
  mkUnit 1312311 34 66248 15 false,
  mkUnit 2624622 38 5290 10 false,
  mkUnit 2187185 50 12 6 false,
  mkUnit 4374370 74 24 4 false,
  mkUnit 6561555 10 441 8 false,
  mkUnit 13123110 6 12 7 true,
  mkUnit 7429 94 11340 11 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk006_checked : ∀ r ∈ unitChunk006, r.check = true := by decide +kernel

noncomputable def unitChunk007 : List UnitRecord := [
  mkUnit 14858 22 10206 13 false,
  mkUnit 22287 6 385 7 true,
  mkUnit 44574 22 70 5 false,
  mkUnit 37145 34 308 11 false,
  mkUnit 74290 26 1176 11 false,
  mkUnit 111435 10 1584 11 true,
  mkUnit 222870 10 16 5 false,
  mkUnit 52003 2 24 3 true,
  mkUnit 104006 2 2 3 true,
  mkUnit 156009 42 16940 10 false,
  mkUnit 312018 8 70 9 true,
  mkUnit 260015 4 12 5 true,
  mkUnit 520030 56 12 5 false,
  mkUnit 780045 6 640 7 true,
  mkUnit 1560090 8 1628 7 false,
  mkUnit 81719 22 7220 10 false,
  mkUnit 163438 52 8214 15 false,
  mkUnit 245157 10 180 6 false,
  mkUnit 490314 38 4080 12 false,
  mkUnit 408595 10 84 7 false,
  mkUnit 817190 24 222 7 false,
  mkUnit 1225785 60 1044 9 false,
  mkUnit 2451570 40 186 6 false,
  mkUnit 572033 16 40 4 false,
  mkUnit 1144066 104 750 11 false,
  mkUnit 1716099 2 1 3 true,
  mkUnit 3432198 22 480 10 false,
  mkUnit 2860165 30 4332 9 false,
  mkUnit 5720330 50 6510 15 false,
  mkUnit 8580495 18 65076 11 false,
  mkUnit 17160990 38 2 5 false,
  mkUnit 96577 58 157464 12 false,
  mkUnit 193154 24 90 6 false,
  mkUnit 289731 4 15 5 true,
  mkUnit 579462 6 558 7 true,
  mkUnit 482885 14 72 6 false,
  mkUnit 965770 40 18 7 false,
  mkUnit 1448655 10 20 7 false,
  mkUnit 2897310 54 84 8 false,
  mkUnit 676039 86 33 7 false,
  mkUnit 1352078 8 90 9 true,
  mkUnit 2028117 60 7503600 18 false,
  mkUnit 4056234 2 2 3 false,
  mkUnit 3380195 10 17 7 false,
  mkUnit 6760390 30 18 4 false,
  mkUnit 10140585 34 340 6 false,
  mkUnit 20281170 60 124 5 false,
  mkUnit 1062347 34 15 7 false,
  mkUnit 2124694 136 240 12 false,
  mkUnit 3187041 130 2900 9 false,
  mkUnit 6374082 62 70 8 false,
  mkUnit 5311735 92 3 5 false,
  mkUnit 10623470 98 9744 12 false,
  mkUnit 15935205 84 972 9 false,
  mkUnit 31870410 70 4 5 false,
  mkUnit 7436429 128 4588 11 false,
  mkUnit 14872858 112 12 5 false,
  mkUnit 22309287 48 145 8 false,
  mkUnit 44618574 92 12 6 false,
  mkUnit 37182145 48 756 9 false,
  mkUnit 74364290 110 338 8 false,
  mkUnit 111546435 64 35 6 false,
  mkUnit 223092870 38 114 6 false,
  mkUnit 29 5 1820 11 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk007_checked : ∀ r ∈ unitChunk007, r.check = true := by decide +kernel

noncomputable def unitChunk008 : List UnitRecord := [
  mkUnit 58 7 2574 15 true,
  mkUnit 87 2 3 3 true,
  mkUnit 174 4 110 5 true,
  mkUnit 145 1 24 3 true,
  mkUnit 290 1 34 3 true,
  mkUnit 435 4 7 5 true,
  mkUnit 870 2 2 3 true,
  mkUnit 203 2 4 3 true,
  mkUnit 406 14 72 6 false,
  mkUnit 609 12 416 9 false,
  mkUnit 1218 4 10 5 true,
  mkUnit 1015 8 156 7 false,
  mkUnit 2030 2 18 3 true,
  mkUnit 3045 10 20064 8 false,
  mkUnit 6090 2 26 3 true,
  mkUnit 319 14 722361 15 true,
  mkUnit 638 8 1674 9 true,
  mkUnit 957 6 480 7 true,
  mkUnit 1914 4 4 5 true,
  mkUnit 1595 4 16 5 true,
  mkUnit 3190 10 18 4 false,
  mkUnit 4785 18 220 7 false,
  mkUnit 9570 10 3450 11 true,
  mkUnit 2233 6 216 7 true,
  mkUnit 4466 14 1664 11 false,
  mkUnit 6699 12 1 4 false,
  mkUnit 13398 4 4 5 true,
  mkUnit 11165 10 36 6 false,
  mkUnit 22330 22 7038 7 false,
  mkUnit 33495 2 1 3 false,
  mkUnit 66990 10 1360 11 true,
  mkUnit 377 4 12 5 true,
  mkUnit 754 9 90 9 false,
  mkUnit 1131 16 10948 17 true,
  mkUnit 2262 14 50 9 false,
  mkUnit 1885 4 12 5 true,
  mkUnit 3770 3 10 5 false,
  mkUnit 5655 2 5 3 true,
  mkUnit 11310 6 66 7 true,
  mkUnit 2639 12 4340 13 true,
  mkUnit 5278 22 1650 10 false,
  mkUnit 7917 6 3960 7 true,
  mkUnit 15834 4 6 5 true,
  mkUnit 13195 16 1140 10 false,
  mkUnit 26390 4 20 5 true,
  mkUnit 39585 18 68 6 false,
  mkUnit 79170 20 263120 17 false,
  mkUnit 4147 16 21 6 false,
  mkUnit 8294 2 14 3 true,
  mkUnit 12441 10 1300 11 true,
  mkUnit 24882 18 72 8 false,
  mkUnit 20735 2 1 3 true,
  mkUnit 41470 26 210 9 false,
  mkUnit 62205 22 3240 8 false,
  mkUnit 124410 22 4750 13 false,
  mkUnit 29029 66 1008 12 false,
  mkUnit 58058 8 9660 9 true,
  mkUnit 87087 8 57 6 false,
  mkUnit 174174 14 3876 11 false,
  mkUnit 145145 32 12 4 false,
  mkUnit 290290 38 270 8 false,
  mkUnit 435435 4 8 5 true,
  mkUnit 870870 22 34 5 false,
  mkUnit 493 9 86580 11 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk008_checked : ∀ r ∈ unitChunk008, r.check = true := by decide +kernel

noncomputable def unitChunk009 : List UnitRecord := [
  mkUnit 986 3 10 5 false,
  mkUnit 1479 16 225 10 false,
  mkUnit 2958 8 80 9 true,
  mkUnit 2465 11 832 13 false,
  mkUnit 4930 10 4440 8 false,
  mkUnit 7395 2 1 3 true,
  mkUnit 14790 12 806 13 true,
  mkUnit 3451 22 2025 11 false,
  mkUnit 6902 10 230 7 false,
  mkUnit 10353 4 4 5 true,
  mkUnit 20706 22 44 7 false,
  mkUnit 17255 8 187 9 true,
  mkUnit 34510 8 1794 9 true,
  mkUnit 51765 6 52 7 true,
  mkUnit 103530 18 4 5 false,
  mkUnit 5423 8 39 9 true,
  mkUnit 10846 8 75480 9 true,
  mkUnit 16269 6 20 7 true,
  mkUnit 32538 24 112 10 false,
  mkUnit 27115 4 3 5 true,
  mkUnit 54230 24 728 11 false,
  mkUnit 81345 26 2784 9 false,
  mkUnit 162690 6 66 7 true,
  mkUnit 37961 34 4 4 false,
  mkUnit 75922 22 330 8 false,
  mkUnit 113883 14 4 4 false,
  mkUnit 227766 16 8 4 false,
  mkUnit 189805 10 36 6 false,
  mkUnit 379610 2 8 3 true,
  mkUnit 569415 8 245 9 true,
  mkUnit 1138830 22 14 4 false,
  mkUnit 6409 15 4560 13 false,
  mkUnit 12818 9 22 7 false,
  mkUnit 19227 8 192 9 true,
  mkUnit 38454 18 228 6 false,
  mkUnit 32045 5 148 5 false,
  mkUnit 64090 7 18 4 false,
  mkUnit 96135 14 28 5 false,
  mkUnit 192270 12 3078 9 false,
  mkUnit 44863 26 57 6 false,
  mkUnit 89726 18 2 5 false,
  mkUnit 134589 40 4062240 16 false,
  mkUnit 269178 10 7140 11 true,
  mkUnit 224315 8 21 9 true,
  mkUnit 448630 32 340992 12 false,
  mkUnit 672945 34 8 4 false,
  mkUnit 1345890 2 8 3 true,
  mkUnit 70499 26 247 8 false,
  mkUnit 140998 62 294 6 false,
  mkUnit 211497 10 500 8 false,
  mkUnit 422994 38 138 10 false,
  mkUnit 352495 36 3 5 false,
  mkUnit 704990 28 64 7 false,
  mkUnit 1057485 34 61824 11 false,
  mkUnit 2114970 30 250 8 false,
  mkUnit 493493 6 32 4 false,
  mkUnit 986986 78 30 5 false,
  mkUnit 1480479 34 64 6 false,
  mkUnit 2960958 44 60 8 false,
  mkUnit 2467465 6 60 7 true,
  mkUnit 4934930 8 34 6 false,
  mkUnit 7402395 40 76 8 false,
  mkUnit 14804790 14 10 6 false,
  mkUnit 551 6 357 7 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk009_checked : ∀ r ∈ unitChunk009, r.check = true := by decide +kernel

noncomputable def unitChunk010 : List UnitRecord := [
  mkUnit 1102 10 18 4 false,
  mkUnit 1653 18 5040 11 false,
  mkUnit 3306 2 2 3 true,
  mkUnit 2755 4 84 5 true,
  mkUnit 5510 14 558 10 false,
  mkUnit 8265 18 4 4 false,
  mkUnit 16530 8 420 9 true,
  mkUnit 3857 16 24 6 false,
  mkUnit 7714 40 66 7 false,
  mkUnit 11571 16 8 6 false,
  mkUnit 23142 2 8 3 true,
  mkUnit 19285 28 2232 11 false,
  mkUnit 38570 14 2 4 false,
  mkUnit 57855 10 17 7 false,
  mkUnit 115710 6 2294 7 true,
  mkUnit 6061 62 14040 11 false,
  mkUnit 12122 2 10 3 true,
  mkUnit 18183 16 5 4 false,
  mkUnit 36366 26 30 6 false,
  mkUnit 30305 2 12 3 true,
  mkUnit 60610 6 42 5 false,
  mkUnit 90915 8 23 6 false,
  mkUnit 181830 22 870 11 false,
  mkUnit 42427 22 12675 12 false,
  mkUnit 84854 28 1836 10 false,
  mkUnit 127281 42 46800 11 false,
  mkUnit 254562 18 170 9 false,
  mkUnit 212135 30 3 5 false,
  mkUnit 424270 62 6 5 false,
  mkUnit 636405 4 4 5 true,
  mkUnit 1272810 22 24 5 false,
  mkUnit 7163 12 539 13 true,
  mkUnit 14326 26 34865424 18 false,
  mkUnit 21489 26 2860 10 false,
  mkUnit 42978 20 1426 12 false,
  mkUnit 35815 20 153 4 false,
  mkUnit 71630 22 6 6 false,
  mkUnit 107445 30 5544 11 false,
  mkUnit 214890 34 6 5 false,
  mkUnit 50141 50 3128 9 false,
  mkUnit 100282 6 150 7 true,
  mkUnit 150423 14 25 6 false,
  mkUnit 300846 28 150 5 false,
  mkUnit 250705 30 324 10 false,
  mkUnit 501410 20 364 7 false,
  mkUnit 752115 18 28 4 false,
  mkUnit 1504230 8 170 6 false,
  mkUnit 78793 42 13524 10 false,
  mkUnit 157586 44 280 7 false,
  mkUnit 236379 4 85 5 true,
  mkUnit 472758 30 570 9 false,
  mkUnit 393965 10 36 6 false,
  mkUnit 787930 40 1320 9 false,
  mkUnit 1181895 28 4 3 false,
  mkUnit 2363790 14 14 5 false,
  mkUnit 551551 58 3 6 false,
  mkUnit 1103102 30 10 5 false,
  mkUnit 1654653 8 180 4 false,
  mkUnit 3309306 28 170 6 false,
  mkUnit 2757755 42 69 10 false,
  mkUnit 5515510 82 6 5 false,
  mkUnit 8273265 50 420 5 false,
  mkUnit 16546530 46 2738 11 false,
  mkUnit 9367 30 3 4 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk010_checked : ∀ r ∈ unitChunk010, r.check = true := by decide +kernel

noncomputable def unitChunk011 : List UnitRecord := [
  mkUnit 18734 44 338 10 false,
  mkUnit 28101 32 12 8 false,
  mkUnit 56202 18 14 4 false,
  mkUnit 46835 14 13685 11 false,
  mkUnit 93670 2 18 3 true,
  mkUnit 140505 42 196 6 false,
  mkUnit 281010 18 198 8 false,
  mkUnit 65569 110 1452 7 false,
  mkUnit 131138 22 1184 9 false,
  mkUnit 196707 24 8547 13 false,
  mkUnit 393414 22 10584 9 false,
  mkUnit 327845 58 2812 14 false,
  mkUnit 655690 56 24960 11 false,
  mkUnit 983535 6 15 7 true,
  mkUnit 1967070 6 44 7 true,
  mkUnit 103037 6 51520 7 true,
  mkUnit 206074 100 24 6 false,
  mkUnit 309111 18 9620 8 false,
  mkUnit 618222 32 2 3 false,
  mkUnit 515185 6 72 7 true,
  mkUnit 1030370 2 14 3 true,
  mkUnit 1545555 34 489288 16 false,
  mkUnit 3091110 46 2 3 false,
  mkUnit 721259 30 5 5 false,
  mkUnit 1442518 12 18 3 false,
  mkUnit 2163777 28 73872 11 false,
  mkUnit 4327554 84 2 3 false,
  mkUnit 3606295 16 1596 6 false,
  mkUnit 7212590 42 24 7 false,
  mkUnit 10818885 86 312 10 false,
  mkUnit 21637770 20 56 9 false,
  mkUnit 121771 68 3 4 false,
  mkUnit 243542 2 2 3 true,
  mkUnit 365313 68 24 6 false,
  mkUnit 730626 58 250 8 false,
  mkUnit 608855 34 21 5 false,
  mkUnit 1217710 88 48 4 false,
  mkUnit 1826565 6 4 5 false,
  mkUnit 3653130 38 16 4 false,
  mkUnit 852397 66 47520 12 false,
  mkUnit 1704794 30 42 7 false,
  mkUnit 2557191 10 80 6 false,
  mkUnit 5114382 2 2 3 true,
  mkUnit 4261985 14 8 4 false,
  mkUnit 8523970 10 1848 11 true,
  mkUnit 12785955 16 142709 13 false,
  mkUnit 25571910 78 112 8 false,
  mkUnit 1339481 106 4 5 false,
  mkUnit 2678962 76 2940 10 false,
  mkUnit 4018443 54 20 7 false,
  mkUnit 8036886 114 54 7 false,
  mkUnit 6697405 202 2016 10 false,
  mkUnit 13394810 12 630 9 false,
  mkUnit 20092215 20 4 4 false,
  mkUnit 40184430 28 490 6 false,
  mkUnit 9376367 54 7 3 false,
  mkUnit 18752734 54 36 6 false,
  mkUnit 28129101 62 9000 7 false,
  mkUnit 56258202 20 50 7 false,
  mkUnit 46881835 116 192 4 false,
  mkUnit 93763670 46 26 4 false,
  mkUnit 140645505 124 24 5 false,
  mkUnit 281291010 112 2 4 false,
  mkUnit 667 14 252 8 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk011_checked : ∀ r ∈ unitChunk011, r.check = true := by decide +kernel

noncomputable def unitChunk012 : List UnitRecord := [
  mkUnit 1334 22 2112 10 false,
  mkUnit 2001 22 8 6 false,
  mkUnit 4002 6 88 7 true,
  mkUnit 3335 4 4 5 true,
  mkUnit 6670 6 294 7 true,
  mkUnit 10005 2 40 3 true,
  mkUnit 20010 24 32 5 false,
  mkUnit 4669 8 612 7 false,
  mkUnit 9338 8 30 9 true,
  mkUnit 14007 12 37 8 false,
  mkUnit 28014 14 74 6 false,
  mkUnit 23345 14 36 8 false,
  mkUnit 46690 8 3876 9 true,
  mkUnit 70035 18 407 12 false,
  mkUnit 140070 10 54 7 false,
  mkUnit 7337 24 520 7 false,
  mkUnit 14674 56 102 6 false,
  mkUnit 22011 20 65 8 false,
  mkUnit 44022 20 12 6 false,
  mkUnit 36685 16 360 6 false,
  mkUnit 73370 22 14 6 false,
  mkUnit 110055 22 323 10 false,
  mkUnit 220110 24 9386 10 false,
  mkUnit 51359 10 4144 11 true,
  mkUnit 102718 34 826848 16 false,
  mkUnit 154077 10 76 7 false,
  mkUnit 308154 12 310 9 false,
  mkUnit 256795 22 3 5 false,
  mkUnit 513590 32 276 9 false,
  mkUnit 770385 22 544 8 false,
  mkUnit 1540770 34 17250 13 false,
  mkUnit 8671 16 64380 13 false,
  mkUnit 17342 18 24 7 false,
  mkUnit 26013 10 840 7 false,
  mkUnit 52026 18 4 3 false,
  mkUnit 43355 24 52 8 false,
  mkUnit 86710 34 42 6 false,
  mkUnit 130065 14 248 9 false,
  mkUnit 260130 2 34 3 true,
  mkUnit 60697 32 2808 13 false,
  mkUnit 121394 28 2 4 false,
  mkUnit 182091 24 666333 16 false,
  mkUnit 364182 6 798 7 true,
  mkUnit 303485 12 76 6 false,
  mkUnit 606970 54 18 4 false,
  mkUnit 910455 22 4 3 false,
  mkUnit 1820910 32 4 4 false,
  mkUnit 95381 40 92 8 false,
  mkUnit 190762 20 14136 11 false,
  mkUnit 286143 18 609 7 false,
  mkUnit 572286 10 7350 6 false,
  mkUnit 476905 150 12 8 false,
  mkUnit 953810 46 18 8 false,
  mkUnit 1430715 2 8 3 true,
  mkUnit 2861430 46 34 9 false,
  mkUnit 667667 30 1092 8 false,
  mkUnit 1335334 132 4440 12 false,
  mkUnit 2003001 78 1700 10 false,
  mkUnit 4006002 2 2 3 true,
  mkUnit 3338335 2 9 3 true,
  mkUnit 6676670 42 136 8 false,
  mkUnit 10015005 70 7992 15 false,
  mkUnit 20030010 50 8 4 false,
  mkUnit 11339 22 245 6 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk012_checked : ∀ r ∈ unitChunk012, r.check = true := by decide +kernel

noncomputable def unitChunk013 : List UnitRecord := [
  mkUnit 22678 38 30 8 false,
  mkUnit 34017 46 28 6 false,
  mkUnit 68034 4 6 5 true,
  mkUnit 56695 36 3 3 false,
  mkUnit 113390 28 666 10 false,
  mkUnit 170085 12 6032 13 true,
  mkUnit 340170 20 5202 9 false,
  mkUnit 79373 8 56 9 true,
  mkUnit 158746 88 60 5 false,
  mkUnit 238119 22 28 4 false,
  mkUnit 476238 2 10 3 true,
  mkUnit 396865 4 36 5 true,
  mkUnit 793730 10 4 4 false,
  mkUnit 1190595 30 55 5 false,
  mkUnit 2381190 26 170 4 false,
  mkUnit 124729 100 12 5 false,
  mkUnit 249458 34 20 5 false,
  mkUnit 374187 26 21 7 false,
  mkUnit 748374 56 10 3 false,
  mkUnit 623645 26 2516 11 false,
  mkUnit 1247290 38 36 8 false,
  mkUnit 1870935 34 4 4 false,
  mkUnit 3741870 14 21294 11 false,
  mkUnit 873103 68 63 6 false,
  mkUnit 1746206 70 170 9 false,
  mkUnit 2619309 30 20 6 false,
  mkUnit 5238618 18 124062 12 false,
  mkUnit 4365515 14 21 9 false,
  mkUnit 8731030 80 302760 16 false,
  mkUnit 13096545 80 4 4 false,
  mkUnit 26193090 56 8 4 false,
  mkUnit 147407 20 7140 10 false,
  mkUnit 294814 118 14322 7 false,
  mkUnit 442221 6 2664 6 false,
  mkUnit 884442 28 6 4 false,
  mkUnit 737035 54 21 5 false,
  mkUnit 1474070 36 364 7 false,
  mkUnit 2211105 62 384 6 false,
  mkUnit 4422210 82 9660 15 false,
  mkUnit 1031849 126 68 6 false,
  mkUnit 2063698 64 8880 8 false,
  mkUnit 3095547 4 12 5 true,
  mkUnit 6191094 4 110 5 true,
  mkUnit 5159245 216 2052 12 false,
  mkUnit 10318490 66 12 4 false,
  mkUnit 15477735 14 19 6 false,
  mkUnit 30955470 72 380 9 false,
  mkUnit 1621477 22 2564100 13 false,
  mkUnit 3242954 108 10 6 false,
  mkUnit 4864431 64 147 7 false,
  mkUnit 9728862 6 792 7 true,
  mkUnit 8107385 94 456 8 false,
  mkUnit 16214770 118 912 7 false,
  mkUnit 24322155 22 1 4 false,
  mkUnit 48644310 32 4 5 false,
  mkUnit 11350339 118 9 3 false,
  mkUnit 22700678 66 3256 12 false,
  mkUnit 34051017 104 700 9 false,
  mkUnit 68102034 8 230 9 true,
  mkUnit 56751695 12 37 7 false,
  mkUnit 113503390 180 102 7 false,
  mkUnit 170255085 148 339264 9 false,
  mkUnit 340510170 114 18 5 false,
  mkUnit 12673 64 48 8 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk013_checked : ∀ r ∈ unitChunk013, r.check = true := by decide +kernel

noncomputable def unitChunk014 : List UnitRecord := [
  mkUnit 25346 28 38038 14 false,
  mkUnit 38019 4 65 5 true,
  mkUnit 76038 4 4 5 true,
  mkUnit 63365 56 14582736 22 false,
  mkUnit 126730 50 150 6 false,
  mkUnit 190095 2 1 3 true,
  mkUnit 380190 10 84 7 false,
  mkUnit 88711 32 3 4 false,
  mkUnit 177422 36 2720 11 false,
  mkUnit 266133 42 60 8 false,
  mkUnit 532266 28 26 7 false,
  mkUnit 443555 2 1 3 true,
  mkUnit 887110 44 570 9 false,
  mkUnit 1330665 12 8 5 false,
  mkUnit 2661330 46 1276 10 false,
  mkUnit 139403 28 4 5 false,
  mkUnit 278806 2 48 3 true,
  mkUnit 418209 118 544 10 false,
  mkUnit 836418 54 2 5 false,
  mkUnit 697015 64 24 6 false,
  mkUnit 1394030 6 42 7 true,
  mkUnit 2091045 62 24 4 false,
  mkUnit 4182090 10 780 5 false,
  mkUnit 975821 24 4 4 false,
  mkUnit 1951642 40 126 5 false,
  mkUnit 2927463 4 1 4 false,
  mkUnit 5854926 78 3200 11 false,
  mkUnit 4879105 186 432 7 false,
  mkUnit 9758210 48 1740 12 false,
  mkUnit 14637315 56 171 6 false,
  mkUnit 29274630 50 130 9 false,
  mkUnit 164749 200 2772 8 false,
  mkUnit 329498 10 162 4 false,
  mkUnit 494247 2 37 3 true,
  mkUnit 988494 54 2480 12 false,
  mkUnit 823745 30 12 7 false,
  mkUnit 1647490 78 594 8 false,
  mkUnit 2471235 38 392 7 false,
  mkUnit 4942470 2 6 3 true,
  mkUnit 1153243 26 24 5 false,
  mkUnit 2306486 46 11856 12 false,
  mkUnit 3459729 126 740 6 false,
  mkUnit 6919458 64 2618 12 false,
  mkUnit 5766215 46 52 7 false,
  mkUnit 11532430 42 6 4 false,
  mkUnit 17298645 4 372 5 true,
  mkUnit 34597290 54 10 4 false,
  mkUnit 1812239 14 1395 9 false,
  mkUnit 3624478 100 3720 11 false,
  mkUnit 5436717 58 540 11 false,
  mkUnit 10873434 88 10 4 false,
  mkUnit 9061195 18 33 5 false,
  mkUnit 18122390 88 8 3 false,
  mkUnit 27183585 110 32 8 false,
  mkUnit 54367170 22 38 7 false,
  mkUnit 12685673 100 4928 11 false,
  mkUnit 25371346 4 6 4 false,
  mkUnit 38057019 94 45 5 false,
  mkUnit 76114038 48 2 4 false,
  mkUnit 63428365 86 6084 11 false,
  mkUnit 126856730 112 272 6 false,
  mkUnit 190285095 38 2420 8 false,
  mkUnit 380570190 12 120 6 false,
  mkUnit 215441 28 1628 8 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk014_checked : ∀ r ∈ unitChunk014, r.check = true := by decide +kernel

noncomputable def unitChunk015 : List UnitRecord := [
  mkUnit 430882 38 38640 12 false,
  mkUnit 646323 22 44 5 false,
  mkUnit 1292646 70 1568 7 false,
  mkUnit 1077205 94 2772 10 false,
  mkUnit 2154410 52 40 8 false,
  mkUnit 3231615 64 364 7 false,
  mkUnit 6463230 70 1104 8 false,
  mkUnit 1508087 14 75 5 false,
  mkUnit 3016174 60 330 8 false,
  mkUnit 4524261 44 100 4 false,
  mkUnit 9048522 38 46 4 false,
  mkUnit 7540435 56 12 4 false,
  mkUnit 15080870 16 918 10 false,
  mkUnit 22621305 12 312 9 false,
  mkUnit 45242610 82 638 8 false,
  mkUnit 2369851 120 15 5 false,
  mkUnit 4739702 68 42 6 false,
  mkUnit 7109553 94 460 7 false,
  mkUnit 14219106 22 1638 13 false,
  mkUnit 11849255 66 152 10 false,
  mkUnit 23698510 152 18 5 false,
  mkUnit 35547765 58 756 8 false,
  mkUnit 71095530 14 4 4 false,
  mkUnit 16588957 236 140760 10 false,
  mkUnit 33177914 126 364 6 false,
  mkUnit 49766871 114 312 9 false,
  mkUnit 99533742 20 2 5 false,
  mkUnit 82944785 164 60 5 false,
  mkUnit 165889570 102 5106 6 false,
  mkUnit 248834355 110 39 5 false,
  mkUnit 497668710 138 116 7 false,
  mkUnit 2800733 118 20 7 false,
  mkUnit 5601466 198 222 10 false,
  mkUnit 8402199 66 1 4 false,
  mkUnit 16804398 82 8 4 false,
  mkUnit 14003665 110 6624 10 false,
  mkUnit 28007330 130 4 3 false,
  mkUnit 42010995 36 1612 12 false,
  mkUnit 84021990 28 154 10 false,
  mkUnit 19605131 108 40365 12 false,
  mkUnit 39210262 98 65910 13 false,
  mkUnit 58815393 48 12 4 false,
  mkUnit 117630786 180 2940 8 false,
  mkUnit 98025655 180 1395 10 false,
  mkUnit 196051310 132 46 6 false,
  mkUnit 294076965 70 4 5 false,
  mkUnit 588153930 92 374 9 false,
  mkUnit 30808063 150 99 5 false,
  mkUnit 61616126 150 3330 12 false,
  mkUnit 92424189 4 4 5 true,
  mkUnit 184848378 170 444 12 false,
  mkUnit 154040315 120 27 6 false,
  mkUnit 308080630 394 144 6 false,
  mkUnit 462120945 122 204 4 false,
  mkUnit 924241890 30 2 4 false,
  mkUnit 215656441 522 336 7 false,
  mkUnit 431312882 50 14352 11 false,
  mkUnit 646969323 50 8556 14 false,
  mkUnit 1293938646 22 190 10 false,
  mkUnit 1078282205 130 2880 11 false,
  mkUnit 2156564410 474 18 7 false,
  mkUnit 3234846615 82 5 5 false,
  mkUnit 6469693230 244 310 8 false,
  mkUnit 31 8 273 9 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk015_checked : ∀ r ∈ unitChunk015, r.check = true := by decide +kernel

noncomputable def unitChunk016 : List UnitRecord := [
  mkUnit 62 4 8 5 true,
  mkUnit 93 10 1260 11 true,
  mkUnit 186 10 550 11 true,
  mkUnit 155 4 20 5 true,
  mkUnit 310 16 468 12 false,
  mkUnit 465 10 736 11 true,
  mkUnit 930 2 2 3 true,
  mkUnit 217 16 24 8 false,
  mkUnit 434 4 6 5 true,
  mkUnit 651 6 68 7 true,
  mkUnit 1302 2 12 3 true,
  mkUnit 1085 6 544 7 true,
  mkUnit 2170 6 12 7 true,
  mkUnit 3255 2 19 3 true,
  mkUnit 6510 10 38 7 false,
  mkUnit 341 14 4140 11 false,
  mkUnit 682 10 330 8 false,
  mkUnit 1023 2 1 3 true,
  mkUnit 2046 12 696 10 false,
  mkUnit 1705 4 24 5 true,
  mkUnit 3410 12 162 9 false,
  mkUnit 5115 6 52 7 true,
  mkUnit 10230 6 28 5 false,
  mkUnit 2387 4 7 5 true,
  mkUnit 4774 28 30 6 false,
  mkUnit 7161 22 12 8 false,
  mkUnit 14322 10 2 4 false,
  mkUnit 11935 10 51 4 false,
  mkUnit 23870 2 2 3 true,
  mkUnit 35805 10 183816 8 false,
  mkUnit 71610 10 10 7 false,
  mkUnit 403 10 147 7 false,
  mkUnit 806 14 2 4 false,
  mkUnit 1209 18 532 11 false,
  mkUnit 2418 8 1334 9 true,
  mkUnit 2015 4 9 5 true,
  mkUnit 4030 22 4998 12 false,
  mkUnit 6045 4 4 5 true,
  mkUnit 12090 4 22 5 true,
  mkUnit 2821 42 432 8 false,
  mkUnit 5642 6 468 7 true,
  mkUnit 8463 2 1 3 true,
  mkUnit 16926 2 10 3 true,
  mkUnit 14105 22 20 6 false,
  mkUnit 28210 4 24 5 true,
  mkUnit 42315 10 17 7 false,
  mkUnit 84630 16 6960 13 false,
  mkUnit 4433 22 2380 12 false,
  mkUnit 8866 46 6 4 false,
  mkUnit 13299 6 775 7 true,
  mkUnit 26598 4 506 5 true,
  mkUnit 22165 38 153900 12 false,
  mkUnit 44330 14 31360 15 true,
  mkUnit 66495 10 1 4 false,
  mkUnit 132990 12 4 5 false,
  mkUnit 31031 14 63 6 false,
  mkUnit 62062 6 294 5 false,
  mkUnit 93093 16 1744200 10 false,
  mkUnit 186186 34 18 4 false,
  mkUnit 155155 16 27 6 false,
  mkUnit 310310 12 2 3 false,
  mkUnit 465465 2 4 3 true,
  mkUnit 930930 26 130 8 false,
  mkUnit 527 4 23 5 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk016_checked : ∀ r ∈ unitChunk016, r.check = true := by decide +kernel

noncomputable def unitChunk017 : List UnitRecord := [
  mkUnit 1054 36 24 6 false,
  mkUnit 1581 14 52668 12 false,
  mkUnit 3162 6 26 5 false,
  mkUnit 2635 2 3 3 true,
  mkUnit 5270 10 74 7 false,
  mkUnit 7905 24 276 7 false,
  mkUnit 15810 22 4 6 false,
  mkUnit 3689 26 3432 10 false,
  mkUnit 7378 10 1824 11 true,
  mkUnit 11067 2 5 3 true,
  mkUnit 22134 6 40 7 true,
  mkUnit 18445 38 3168 8 false,
  mkUnit 36890 18 36 5 false,
  mkUnit 55335 8 17 6 false,
  mkUnit 110670 12 2 4 false,
  mkUnit 5797 10 300 5 false,
  mkUnit 11594 6 114 7 true,
  mkUnit 17391 4 8 5 true,
  mkUnit 34782 2 2 3 true,
  mkUnit 28985 2 4 3 true,
  mkUnit 57970 42 4536 12 false,
  mkUnit 86955 14 7 4 false,
  mkUnit 173910 18 650 8 false,
  mkUnit 40579 30 585 8 false,
  mkUnit 81158 18 54 7 false,
  mkUnit 121737 14 200 8 false,
  mkUnit 243474 18 1794 9 false,
  mkUnit 202895 18 8 5 false,
  mkUnit 405790 38 1104 6 false,
  mkUnit 608685 42 21767616 16 false,
  mkUnit 1217370 20 68 7 false,
  mkUnit 6851 18 105 8 false,
  mkUnit 13702 2 18 3 true,
  mkUnit 20553 26 3000 10 false,
  mkUnit 41106 30 6 6 false,
  mkUnit 34255 42 128700 11 false,
  mkUnit 68510 14 54 8 false,
  mkUnit 102765 8 616 9 true,
  mkUnit 205530 6 48 7 true,
  mkUnit 47957 6 220 6 false,
  mkUnit 95914 30 6 5 false,
  mkUnit 143871 28 184 9 false,
  mkUnit 287742 12 2116 9 false,
  mkUnit 239785 76 1596 8 false,
  mkUnit 479570 22 36 5 false,
  mkUnit 719355 10 1 3 false,
  mkUnit 1438710 28 136 7 false,
  mkUnit 75361 24 42180 13 false,
  mkUnit 150722 22 210 9 false,
  mkUnit 226083 18 5 4 false,
  mkUnit 452166 54 70 7 false,
  mkUnit 376805 18 7560 8 false,
  mkUnit 753610 68 184800 10 false,
  mkUnit 1130415 28 1 3 false,
  mkUnit 2260830 34 12 7 false,
  mkUnit 527527 10 87 7 false,
  mkUnit 1055054 6 76 5 false,
  mkUnit 1582581 2 148 3 true,
  mkUnit 3165162 30 38 4 false,
  mkUnit 2637635 20 4 3 false,
  mkUnit 5275270 40 3150 11 false,
  mkUnit 7912905 70 20 4 false,
  mkUnit 15825810 2 6 3 true,
  mkUnit 589 40 2142000 15 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk017_checked : ∀ r ∈ unitChunk017, r.check = true := by decide +kernel

noncomputable def unitChunk018 : List UnitRecord := [
  mkUnit 1178 6 1736 7 true,
  mkUnit 1767 2 28 3 true,
  mkUnit 3534 12 130 7 false,
  mkUnit 2945 6 56 7 true,
  mkUnit 5890 30 2604 12 false,
  mkUnit 8835 2 1 3 true,
  mkUnit 17670 4 14 5 true,
  mkUnit 4123 14 12 5 false,
  mkUnit 8246 14 40 6 false,
  mkUnit 12369 14 500 9 false,
  mkUnit 24738 12 2 3 false,
  mkUnit 20615 14 3344 15 true,
  mkUnit 41230 18 12 3 false,
  mkUnit 61845 26 3868020 15 false,
  mkUnit 123690 12 684 9 false,
  mkUnit 6479 14 7 4 false,
  mkUnit 12958 4 6 5 true,
  mkUnit 19437 4 12 5 true,
  mkUnit 38874 18 874 9 false,
  mkUnit 32395 4 72 5 true,
  mkUnit 64790 16 30 7 false,
  mkUnit 97185 34 16 6 false,
  mkUnit 194370 16 58 6 false,
  mkUnit 45353 28 6900 11 false,
  mkUnit 90706 14 390 9 false,
  mkUnit 136059 32 4 4 false,
  mkUnit 272118 22 46930 13 false,
  mkUnit 226765 18 264 5 false,
  mkUnit 453530 6 522 7 true,
  mkUnit 680295 4 5 5 true,
  mkUnit 1360590 10 2 4 false,
  mkUnit 7657 42 12 5 false,
  mkUnit 15314 4 4 5 true,
  mkUnit 22971 30 4 5 false,
  mkUnit 45942 18 222 6 false,
  mkUnit 38285 10 1764 8 false,
  mkUnit 76570 48 6 5 false,
  mkUnit 114855 14 300 8 false,
  mkUnit 229710 16 3712 10 false,
  mkUnit 53599 42 6660 12 false,
  mkUnit 107198 18 34 6 false,
  mkUnit 160797 6 1200 6 false,
  mkUnit 321594 36 110 6 false,
  mkUnit 267995 14 1404 10 false,
  mkUnit 535990 44 2058 9 false,
  mkUnit 803985 24 12 6 false,
  mkUnit 1607970 26 11934 11 false,
  mkUnit 84227 12 1 3 false,
  mkUnit 168454 48 30 5 false,
  mkUnit 252681 66 20 5 false,
  mkUnit 505362 12 4 4 false,
  mkUnit 421135 46 1053 8 false,
  mkUnit 842270 30 290 7 false,
  mkUnit 1263405 46 200928 13 false,
  mkUnit 2526810 18 465850 19 true,
  mkUnit 589589 10 1196 11 true,
  mkUnit 1179178 66 690 8 false,
  mkUnit 1768767 4 20 5 true,
  mkUnit 3537534 4 6 5 true,
  mkUnit 2947945 46 43152 11 false,
  mkUnit 5895890 54 10 5 false,
  mkUnit 8843835 40 1 4 false,
  mkUnit 17687670 6 222 7 true,
  mkUnit 10013 24 720 8 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk018_checked : ∀ r ∈ unitChunk018, r.check = true := by decide +kernel

noncomputable def unitChunk019 : List UnitRecord := [
  mkUnit 20026 60 24 5 false,
  mkUnit 30039 8 44 6 false,
  mkUnit 60078 12 6 3 false,
  mkUnit 50065 80 36 5 false,
  mkUnit 100130 22 928 8 false,
  mkUnit 150195 6 20 7 true,
  mkUnit 300390 6 650 7 true,
  mkUnit 70091 14 5 6 false,
  mkUnit 140182 38 6 5 false,
  mkUnit 210273 20 44 6 false,
  mkUnit 420546 14 380 7 false,
  mkUnit 350455 40 15 4 false,
  mkUnit 700910 12 8 5 false,
  mkUnit 1051365 50 2051280 14 false,
  mkUnit 2102730 32 2 3 false,
  mkUnit 110143 22 9 5 false,
  mkUnit 220286 32 2 4 false,
  mkUnit 330429 26 1680 8 false,
  mkUnit 660858 22 100 8 false,
  mkUnit 550715 8 3381 9 true,
  mkUnit 1101430 22 342 7 false,
  mkUnit 1652145 66 364 10 false,
  mkUnit 3304290 24 52 8 false,
  mkUnit 771001 170 24 4 false,
  mkUnit 1542002 20 12 6 false,
  mkUnit 2313003 28 84 6 false,
  mkUnit 4626006 66 50 7 false,
  mkUnit 3855005 4 12 5 true,
  mkUnit 7710010 6 42 7 true,
  mkUnit 11565015 46 3 5 false,
  mkUnit 23130030 22 46 7 false,
  mkUnit 130169 74 28 8 false,
  mkUnit 260338 74 120 6 false,
  mkUnit 390507 22 1 4 false,
  mkUnit 781014 4 4 5 true,
  mkUnit 650845 78 828 8 false,
  mkUnit 1301690 46 2 4 false,
  mkUnit 1952535 38 51 4 false,
  mkUnit 3905070 2 8 3 true,
  mkUnit 911183 36 75 9 false,
  mkUnit 1822366 106 6 4 false,
  mkUnit 2733549 28 16 5 false,
  mkUnit 5467098 38 53856 12 false,
  mkUnit 4555915 44 33 7 false,
  mkUnit 9111830 24 6 6 false,
  mkUnit 13667745 42 6776 10 false,
  mkUnit 27335490 62 10 5 false,
  mkUnit 1431859 140 16269 12 false,
  mkUnit 2863718 10 18 5 false,
  mkUnit 4295577 10 168 11 true,
  mkUnit 8591154 6 30 5 false,
  mkUnit 7159295 38 3 5 false,
  mkUnit 14318590 38 42 4 false,
  mkUnit 21477885 38 2288 10 false,
  mkUnit 42955770 98 58 6 false,
  mkUnit 10023013 38 576 8 false,
  mkUnit 20046026 20 72 8 false,
  mkUnit 30069039 68 580 10 false,
  mkUnit 60138078 92 4600 10 false,
  mkUnit 50115065 18 1332 6 false,
  mkUnit 100230130 170 270 4 false,
  mkUnit 150345195 8 15 6 false,
  mkUnit 300690390 18 26 6 false,
  mkUnit 713 14 24 7 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk019_checked : ∀ r ∈ unitChunk019, r.check = true := by decide +kernel

noncomputable def unitChunk020 : List UnitRecord := [
  mkUnit 1426 18 12 5 false,
  mkUnit 2139 2 4 3 true,
  mkUnit 4278 10 5824 11 true,
  mkUnit 3565 52 252 12 false,
  mkUnit 7130 20 1302 13 false,
  mkUnit 10695 4 12 5 true,
  mkUnit 21390 6 312 7 true,
  mkUnit 4991 12 17 8 false,
  mkUnit 9982 20 33048 10 false,
  mkUnit 14973 24 188100 13 false,
  mkUnit 29946 18 10 3 false,
  mkUnit 24955 12 429 6 false,
  mkUnit 49910 24 22 5 false,
  mkUnit 74865 18 84 8 false,
  mkUnit 149730 16 12 4 false,
  mkUnit 7843 26 384 14 false,
  mkUnit 15686 14 4 4 false,
  mkUnit 23529 20 20 6 false,
  mkUnit 47058 4 14 5 true,
  mkUnit 39215 2 36 3 true,
  mkUnit 78430 50 1848 6 false,
  mkUnit 117645 6 1368 6 false,
  mkUnit 235290 16 578 6 false,
  mkUnit 54901 82 36 6 false,
  mkUnit 109802 22 26 7 false,
  mkUnit 164703 16 20 5 false,
  mkUnit 329406 30 390 8 false,
  mkUnit 274505 10 384 8 false,
  mkUnit 549010 62 18 4 false,
  mkUnit 823515 4 44 5 true,
  mkUnit 1647030 6 30 7 true,
  mkUnit 9269 14 312 9 false,
  mkUnit 18538 10 2268 9 false,
  mkUnit 27807 6 232 7 true,
  mkUnit 55614 26 24 7 false,
  mkUnit 46345 10 900 11 true,
  mkUnit 92690 18 2958 11 false,
  mkUnit 139035 20 880 9 false,
  mkUnit 278070 26 20 4 false,
  mkUnit 64883 18 481 11 false,
  mkUnit 129766 62 18 6 false,
  mkUnit 194649 60 200 6 false,
  mkUnit 389298 4 16 5 true,
  mkUnit 324415 18 396 10 false,
  mkUnit 648830 2 2 3 true,
  mkUnit 973245 58 300 9 false,
  mkUnit 1946490 2 6 3 true,
  mkUnit 101959 62 3 4 false,
  mkUnit 203918 30 7830 10 false,
  mkUnit 305877 24 780 7 false,
  mkUnit 611754 44 76 6 false,
  mkUnit 509795 2 1 3 true,
  mkUnit 1019590 32 1890 9 false,
  mkUnit 1529385 34 112 7 false,
  mkUnit 3058770 34 50 5 false,
  mkUnit 713713 114 12 6 false,
  mkUnit 1427426 44 3680 10 false,
  mkUnit 2141139 40 1 3 false,
  mkUnit 4282278 54 20 7 false,
  mkUnit 3568565 4 480 5 true,
  mkUnit 7137130 36 6 5 false,
  mkUnit 10705695 42 85 8 false,
  mkUnit 21411390 66 2738 9 false,
  mkUnit 12121 6 5712 7 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk020_checked : ∀ r ∈ unitChunk020, r.check = true := by decide +kernel

noncomputable def unitChunk021 : List UnitRecord := [
  mkUnit 24242 10 126 7 false,
  mkUnit 36363 12 16720 13 true,
  mkUnit 72726 44 748 10 false,
  mkUnit 60605 26 2649348 16 false,
  mkUnit 121210 34 6 4 false,
  mkUnit 181815 22 8 6 false,
  mkUnit 363630 18 22620 7 false,
  mkUnit 84847 44 15 6 false,
  mkUnit 169694 24 8 4 false,
  mkUnit 254541 40 248292 14 false,
  mkUnit 509082 2 2 3 true,
  mkUnit 424235 2 3 3 true,
  mkUnit 848470 30 17784 12 false,
  mkUnit 1272705 50 192 4 false,
  mkUnit 2545410 30 2 4 false,
  mkUnit 133331 16 275 7 false,
  mkUnit 266662 16 924 9 false,
  mkUnit 399993 4 20 5 true,
  mkUnit 799986 14 434 9 false,
  mkUnit 666655 26 21 4 false,
  mkUnit 1333310 54 6 5 false,
  mkUnit 1999965 68 1428 9 false,
  mkUnit 3999930 50 78 5 false,
  mkUnit 933317 2 12 3 true,
  mkUnit 1866634 90 114 4 false,
  mkUnit 2799951 44 4 4 false,
  mkUnit 5599902 42 874 8 false,
  mkUnit 4666585 42 36 7 false,
  mkUnit 9333170 6 80 4 false,
  mkUnit 13999755 60 5 7 false,
  mkUnit 27999510 10 4 4 false,
  mkUnit 157573 110 346500 14 false,
  mkUnit 315146 34 6 6 false,
  mkUnit 472719 14 95 7 false,
  mkUnit 945438 46 130500 10 false,
  mkUnit 787865 96 168 10 false,
  mkUnit 1575730 64 126 10 false,
  mkUnit 2363595 22 3256 8 false,
  mkUnit 4727190 8 3078 9 true,
  mkUnit 1103011 78 75 5 false,
  mkUnit 2206022 42 2 3 false,
  mkUnit 3309033 58 67048 12 false,
  mkUnit 6618066 26 38 9 false,
  mkUnit 5515055 18 980 9 false,
  mkUnit 11030110 18 24 4 false,
  mkUnit 16545165 28 20 7 false,
  mkUnit 33090330 44 900 10 false,
  mkUnit 1733303 40 1 4 false,
  mkUnit 3466606 116 10350 10 false,
  mkUnit 5199909 66 756 7 false,
  mkUnit 10399818 78 42 6 false,
  mkUnit 8666515 40 81 6 false,
  mkUnit 17333030 70 228 11 false,
  mkUnit 25999545 44 1760 7 false,
  mkUnit 51999090 82 163800 11 false,
  mkUnit 12133121 86 400 8 false,
  mkUnit 24266242 70 138 6 false,
  mkUnit 36399363 46 361 8 false,
  mkUnit 72798726 58 570 12 false,
  mkUnit 60665605 288 144 7 false,
  mkUnit 121331210 32 10 3 false,
  mkUnit 181996815 102 184 10 false,
  mkUnit 363993630 138 6 7 false,
  mkUnit 13547 20 29 7 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk021_checked : ∀ r ∈ unitChunk021, r.check = true := by decide +kernel

noncomputable def unitChunk022 : List UnitRecord := [
  mkUnit 27094 76 20358 12 false,
  mkUnit 40641 32 132 8 false,
  mkUnit 81282 2 10 3 true,
  mkUnit 67735 26 225 8 false,
  mkUnit 135470 2 16 3 true,
  mkUnit 203205 42 1428 10 false,
  mkUnit 406410 6 340 7 true,
  mkUnit 94829 56 612 8 false,
  mkUnit 189658 44 114 4 false,
  mkUnit 284487 20 748 10 false,
  mkUnit 568974 50 510 10 false,
  mkUnit 474145 124 240 9 false,
  mkUnit 948290 24 108 6 false,
  mkUnit 1422435 36 148335 16 false,
  mkUnit 2844870 6 132 7 true,
  mkUnit 149017 80 84 5 false,
  mkUnit 298034 66 110 6 false,
  mkUnit 447051 44 10472 16 false,
  mkUnit 894102 46 22 6 false,
  mkUnit 745085 62 19760 11 false,
  mkUnit 1490170 74 18870 14 false,
  mkUnit 2235255 2 13 3 true,
  mkUnit 4470510 10 1092 11 true,
  mkUnit 1043119 116 8436 8 false,
  mkUnit 2086238 18 6 6 false,
  mkUnit 3129357 6 26520 6 false,
  mkUnit 6258714 76 480 9 false,
  mkUnit 5215595 42 2205 14 false,
  mkUnit 10431190 124 6 6 false,
  mkUnit 15646785 10 580 11 true,
  mkUnit 31293570 86 812 6 false,
  mkUnit 176111 42 225 10 false,
  mkUnit 352222 22 12 4 false,
  mkUnit 528333 24 260876 16 false,
  mkUnit 1056666 72 28 5 false,
  mkUnit 880555 86 36 8 false,
  mkUnit 1761110 34 22 5 false,
  mkUnit 2641665 50 8 4 false,
  mkUnit 5283330 24 266 10 false,
  mkUnit 1232777 30 100 9 false,
  mkUnit 2465554 134 6 5 false,
  mkUnit 3698331 12 7 3 false,
  mkUnit 7396662 86 320 10 false,
  mkUnit 6163885 108 4952304 14 false,
  mkUnit 12327770 30 176 8 false,
  mkUnit 18491655 10 1 3 false,
  mkUnit 36983310 98 5032 13 false,
  mkUnit 1937221 170 36978480 17 false,
  mkUnit 3874442 42 2 4 false,
  mkUnit 5811663 70 23 8 false,
  mkUnit 11623326 110 20 6 false,
  mkUnit 9686105 146 29988 8 false,
  mkUnit 19372210 30 3570 11 false,
  mkUnit 29058315 70 1 4 false,
  mkUnit 58116630 90 8 6 false,
  mkUnit 13560547 148 12528 14 false,
  mkUnit 27121094 24 690 8 false,
  mkUnit 40681641 196 4 4 false,
  mkUnit 81363282 88 10 4 false,
  mkUnit 67802735 60 128 6 false,
  mkUnit 135605470 202 18 4 false,
  mkUnit 203408205 206 1584 7 false,
  mkUnit 406816410 18 22 6 false,
  mkUnit 230299 86 47025 12 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk022_checked : ∀ r ∈ unitChunk022, r.check = true := by decide +kernel

noncomputable def unitChunk023 : List UnitRecord := [
  mkUnit 460598 30 70 6 false,
  mkUnit 690897 12 72 5 false,
  mkUnit 1381794 24 71050 13 false,
  mkUnit 1151495 6 2340 7 true,
  mkUnit 2302990 120 14196 14 false,
  mkUnit 3454485 70 1656 9 false,
  mkUnit 6908970 54 2 4 false,
  mkUnit 1612093 110 5940 9 false,
  mkUnit 3224186 38 286 8 false,
  mkUnit 4836279 62 96 5 false,
  mkUnit 9672558 60 8 3 false,
  mkUnit 8060465 96 92 6 false,
  mkUnit 16120930 158 864 9 false,
  mkUnit 24181395 70 4 4 false,
  mkUnit 48362790 74 2 4 false,
  mkUnit 2533289 62 2736 12 false,
  mkUnit 5066578 130 2220 10 false,
  mkUnit 7599867 12 140 8 false,
  mkUnit 15199734 146 18 5 false,
  mkUnit 12666445 102 648648 15 false,
  mkUnit 25332890 14 14 6 false,
  mkUnit 37999335 84 32 7 false,
  mkUnit 75998670 62 6 6 false,
  mkUnit 17733023 14 91 6 false,
  mkUnit 35466046 126 690 8 false,
  mkUnit 53199069 80 36 6 false,
  mkUnit 106398138 94 16 4 false,
  mkUnit 88665115 148 108 8 false,
  mkUnit 177330230 62 78 9 false,
  mkUnit 265995345 146 12 7 false,
  mkUnit 531990690 158 114 5 false,
  mkUnit 2993887 90 363 7 false,
  mkUnit 5987774 178 4 4 false,
  mkUnit 8981661 56 20 5 false,
  mkUnit 17963322 76 2 3 false,
  mkUnit 14969435 50 56 4 false,
  mkUnit 29938870 22 53460 13 false,
  mkUnit 44908305 174 4 5 false,
  mkUnit 89816610 22 170 7 false,
  mkUnit 20957209 442 420 8 false,
  mkUnit 41914418 102 4 3 false,
  mkUnit 62871627 106 841 9 false,
  mkUnit 125743254 152 460 10 false,
  mkUnit 104786045 226 107892 11 false,
  mkUnit 209572090 236 3864 14 false,
  mkUnit 314358135 24 75 7 false,
  mkUnit 628716270 68 1702 12 false,
  mkUnit 32932757 178 9100 11 false,
  mkUnit 65865514 420 546 8 false,
  mkUnit 98798271 140 4 6 false,
  mkUnit 197596542 28 884 10 false,
  mkUnit 164663785 146 48 6 false,
  mkUnit 329327570 138 4 5 false,
  mkUnit 493991355 40 72800 12 false,
  mkUnit 987982710 194 189658 13 false,
  mkUnit 230529299 66 11 4 false,
  mkUnit 461058598 316 234 10 false,
  mkUnit 691587897 74 4 3 false,
  mkUnit 1383175794 2 14 3 true,
  mkUnit 1152646495 350 15 6 false,
  mkUnit 2305292990 106 2 4 false,
  mkUnit 3457939485 194 912 8 false,
  mkUnit 6915878970 150 490 8 false,
  mkUnit 899 2 1 3 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk023_checked : ∀ r ∈ unitChunk023, r.check = true := by decide +kernel

noncomputable def unitChunk024 : List UnitRecord := [
  mkUnit 1798 22 6 5 false,
  mkUnit 2697 22 92 7 false,
  mkUnit 5394 26 1334 9 false,
  mkUnit 4495 16 204 6 false,
  mkUnit 8990 14 6 5 false,
  mkUnit 13485 2 8 3 true,
  mkUnit 26970 14 21450 10 false,
  mkUnit 6293 4 204 5 true,
  mkUnit 12586 24 1638 8 false,
  mkUnit 18879 6 5 5 false,
  mkUnit 37758 10 1044 7 false,
  mkUnit 31465 20 276 11 false,
  mkUnit 62930 26 2 4 false,
  mkUnit 94395 10 143 8 false,
  mkUnit 188790 2 2 3 true,
  mkUnit 9889 74 19380 13 false,
  mkUnit 19778 14 186 10 false,
  mkUnit 29667 16 204 8 false,
  mkUnit 59334 8 70 9 true,
  mkUnit 49445 18 23184 11 false,
  mkUnit 98890 62 126 7 false,
  mkUnit 148335 2 7 3 true,
  mkUnit 296670 14 442 9 false,
  mkUnit 69223 10 39 7 false,
  mkUnit 138446 2 12 3 true,
  mkUnit 207669 8 140 9 true,
  mkUnit 415338 22 38 5 false,
  mkUnit 346115 14 11 4 false,
  mkUnit 692230 26 1260 6 false,
  mkUnit 1038345 18 148 5 false,
  mkUnit 2076690 34 54 5 false,
  mkUnit 11687 14 15 4 false,
  mkUnit 23374 18 19734 12 false,
  mkUnit 35061 46 33086880 16 false,
  mkUnit 70122 12 30 5 false,
  mkUnit 58435 6 15 7 true,
  mkUnit 116870 22 24750 13 false,
  mkUnit 175305 66 44 8 false,
  mkUnit 350610 6 1330 6 false,
  mkUnit 81809 2 44 3 true,
  mkUnit 163618 54 18 4 false,
  mkUnit 245427 18 1 3 false,
  mkUnit 490854 56 462 10 false,
  mkUnit 409045 30 84 10 false,
  mkUnit 818090 44 16192 12 false,
  mkUnit 1227135 26 644 8 false,
  mkUnit 2454270 46 8 7 false,
  mkUnit 128557 38 17811360 17 false,
  mkUnit 257114 54 2 3 false,
  mkUnit 385671 34 13 3 false,
  mkUnit 771342 10 2 3 false,
  mkUnit 642785 30 12 6 false,
  mkUnit 1285570 48 17664 9 false,
  mkUnit 1928355 34 1 4 false,
  mkUnit 3856710 32 88 9 false,
  mkUnit 899899 36 483 11 false,
  mkUnit 1799798 10 3496 11 true,
  mkUnit 2699697 70 200 6 false,
  mkUnit 5399394 14 2 5 false,
  mkUnit 4499495 48 651 9 false,
  mkUnit 8998990 114 54 6 false,
  mkUnit 13498485 20 4 3 false,
  mkUnit 26996970 30 42 6 false,
  mkUnit 15283 42 897 10 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk024_checked : ∀ r ∈ unitChunk024, r.check = true := by decide +kernel

noncomputable def unitChunk025 : List UnitRecord := [
  mkUnit 30566 38 10 6 false,
  mkUnit 45849 18 12 4 false,
  mkUnit 91698 24 92 7 false,
  mkUnit 76415 30 1 3 false,
  mkUnit 152830 42 14430 9 false,
  mkUnit 229245 68 512820 18 false,
  mkUnit 458490 36 364 8 false,
  mkUnit 106981 134 324 9 false,
  mkUnit 213962 34 2 5 false,
  mkUnit 320943 24 44 6 false,
  mkUnit 641886 18 2 3 false,
  mkUnit 534905 34 88 8 false,
  mkUnit 1069810 34 12936 11 false,
  mkUnit 1604715 10 1364 11 true,
  mkUnit 3209430 48 130 7 false,
  mkUnit 168113 24 12 3 false,
  mkUnit 336226 106 1378944 14 false,
  mkUnit 504339 20 15 5 false,
  mkUnit 1008678 28 1216 8 false,
  mkUnit 840565 20 84 8 false,
  mkUnit 1681130 42 238 8 false,
  mkUnit 2521695 42 13 4 false,
  mkUnit 5043390 62 4 6 false,
  mkUnit 1176791 4 5 5 true,
  mkUnit 2353582 42 546 6 false,
  mkUnit 3530373 40 6189300 12 false,
  mkUnit 7060746 84 10 5 false,
  mkUnit 5883955 114 36 6 false,
  mkUnit 11767910 62 138 10 false,
  mkUnit 17651865 120 84 7 false,
  mkUnit 35303730 88 78 8 false,
  mkUnit 198679 48 21 7 false,
  mkUnit 397358 26 14 6 false,
  mkUnit 596037 24 97440 10 false,
  mkUnit 1192074 74 44 8 false,
  mkUnit 993395 34 57 6 false,
  mkUnit 1986790 42 42 8 false,
  mkUnit 2980185 74 4 4 false,
  mkUnit 5960370 34 24288 14 false,
  mkUnit 1390753 166 684 7 false,
  mkUnit 2781506 94 22 8 false,
  mkUnit 4172259 82 33 8 false,
  mkUnit 8344518 52 56 7 false,
  mkUnit 6953765 6 4 4 false,
  mkUnit 13907530 34 3234 9 false,
  mkUnit 20861295 4 12 5 true,
  mkUnit 41722590 24 4550 9 false,
  mkUnit 2185469 8 36 4 false,
  mkUnit 4370938 140 180 9 false,
  mkUnit 6556407 76 2025 11 false,
  mkUnit 13112814 106 169050 12 false,
  mkUnit 10927345 288 108 9 false,
  mkUnit 21854690 4 10 5 true,
  mkUnit 32782035 68 112 8 false,
  mkUnit 65564070 94 1330 8 false,
  mkUnit 15298283 52 16 5 false,
  mkUnit 30596566 124 1326 9 false,
  mkUnit 45894849 198 20 7 false,
  mkUnit 91789698 112 4400 11 false,
  mkUnit 76491415 38 3105 10 false,
  mkUnit 152982830 136 2 5 false,
  mkUnit 229474245 86 1140 8 false,
  mkUnit 458948490 142 2 3 false,
  mkUnit 17081 22 60 8 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk025_checked : ∀ r ∈ unitChunk025, r.check = true := by decide +kernel

noncomputable def unitChunk026 : List UnitRecord := [
  mkUnit 34162 52 96 8 false,
  mkUnit 51243 16 1183200 17 true,
  mkUnit 102486 22 50 5 false,
  mkUnit 85405 28 5220 9 false,
  mkUnit 170810 4 24 5 true,
  mkUnit 256215 36 91760 14 false,
  mkUnit 512430 10 266 7 false,
  mkUnit 119567 8 65 9 true,
  mkUnit 239134 128 4320 6 false,
  mkUnit 358701 18 41400 8 false,
  mkUnit 717402 4 242 5 true,
  mkUnit 597835 20 1488 7 false,
  mkUnit 1195670 46 12 4 false,
  mkUnit 1793505 28 8 5 false,
  mkUnit 3587010 40 200 7 false,
  mkUnit 187891 92 3 4 false,
  mkUnit 375782 10 1530 6 false,
  mkUnit 563673 30 28 8 false,
  mkUnit 1127346 26 210 10 false,
  mkUnit 939455 28 76 6 false,
  mkUnit 1878910 10 30 7 false,
  mkUnit 2818365 50 52416 15 false,
  mkUnit 5636730 14 2 3 false,
  mkUnit 1315237 158 217620 13 false,
  mkUnit 2630474 86 20 6 false,
  mkUnit 3945711 56 4 5 false,
  mkUnit 7891422 14 54 5 false,
  mkUnit 6576185 86 648 8 false,
  mkUnit 13152370 42 1650 13 false,
  mkUnit 19728555 52 1 4 false,
  mkUnit 39457110 30 34 4 false,
  mkUnit 222053 4 40 5 true,
  mkUnit 444106 104 12 6 false,
  mkUnit 666159 12 140 8 false,
  mkUnit 1332318 46 1218 8 false,
  mkUnit 1110265 78 5304 10 false,
  mkUnit 2220530 74 18 5 false,
  mkUnit 3330795 36 784 6 false,
  mkUnit 6661590 2 2 3 false,
  mkUnit 1554371 22 400 8 false,
  mkUnit 3108742 86 306 6 false,
  mkUnit 4663113 140 36 8 false,
  mkUnit 9326226 90 15300 12 false,
  mkUnit 7771855 98 13200 11 false,
  mkUnit 15543710 72 6422 12 false,
  mkUnit 23315565 32 44 9 false,
  mkUnit 46631130 72 22 6 false,
  mkUnit 2442583 78 39 5 false,
  mkUnit 4885166 18 30 6 false,
  mkUnit 7327749 82 9660 9 false,
  mkUnit 14655498 2 4 3 true,
  mkUnit 12212915 64 21 6 false,
  mkUnit 24425830 122 6 4 false,
  mkUnit 36638745 30 4 4 false,
  mkUnit 73277490 8 17820 9 true,
  mkUnit 17098081 190 204 6 false,
  mkUnit 34196162 42 41070 13 false,
  mkUnit 51294243 2 1 3 true,
  mkUnit 102588486 130 42 6 false,
  mkUnit 85490405 170 144 8 false,
  mkUnit 170980810 70 150 5 false,
  mkUnit 256471215 24 13260 11 false,
  mkUnit 512942430 184 20 5 false,
  mkUnit 290377 114 12 5 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk026_checked : ∀ r ∈ unitChunk026, r.check = true := by decide +kernel

noncomputable def unitChunk027 : List UnitRecord := [
  mkUnit 580754 50 100 7 false,
  mkUnit 871131 70 112 7 false,
  mkUnit 1742262 66 166656 14 false,
  mkUnit 1451885 76 25760 10 false,
  mkUnit 2903770 50 378 6 false,
  mkUnit 4355655 38 21 3 false,
  mkUnit 8711310 72 238 6 false,
  mkUnit 2032639 150 363 9 false,
  mkUnit 4065278 46 8 5 false,
  mkUnit 6097917 36 780 11 false,
  mkUnit 12195834 8 150 7 false,
  mkUnit 10163195 62 5 4 false,
  mkUnit 20326390 72 546 9 false,
  mkUnit 30489585 22 4 6 false,
  mkUnit 60979170 76 46 6 false,
  mkUnit 3194147 10 3588 11 true,
  mkUnit 6388294 84 18 5 false,
  mkUnit 9582441 204 4 5 false,
  mkUnit 19164882 32 148 8 false,
  mkUnit 15970735 94 69 7 false,
  mkUnit 31941470 114 2730 9 false,
  mkUnit 47912205 170 3108 11 false,
  mkUnit 95824410 86 90 4 false,
  mkUnit 22359029 10 6240 11 true,
  mkUnit 44718058 82 1458 8 false,
  mkUnit 67077087 96 12 3 false,
  mkUnit 134154174 170 170 5 false,
  mkUnit 111795145 138 660 8 false,
  mkUnit 223590290 76 10 4 false,
  mkUnit 335385435 114 184 9 false,
  mkUnit 670770870 174 4 4 false,
  mkUnit 3774901 194 144 6 false,
  mkUnit 7549802 30 62 8 false,
  mkUnit 11324703 74 319 8 false,
  mkUnit 22649406 8 4 3 false,
  mkUnit 18874505 138 4 4 false,
  mkUnit 37749010 100 6 3 false,
  mkUnit 56623515 108 16 5 false,
  mkUnit 113247030 112 56 7 false,
  mkUnit 26424307 122 165 7 false,
  mkUnit 52848614 22 30 8 false,
  mkUnit 79272921 270 440 10 false,
  mkUnit 158545842 150 6 4 false,
  mkUnit 132121535 122 4 4 false,
  mkUnit 264243070 8 1980 9 true,
  mkUnit 396364605 34 6048 10 false,
  mkUnit 792729210 46 22 5 false,
  mkUnit 41523911 158 2800 11 false,
  mkUnit 83047822 118 114 5 false,
  mkUnit 124571733 46 10421208000 18 false,
  mkUnit 249143466 246 90 9 false,
  mkUnit 207619555 50 152880 12 false,
  mkUnit 415239110 4 12 5 true,
  mkUnit 622858665 378 92 5 false,
  mkUnit 1245717330 90 2 4 false,
  mkUnit 290667377 50 2200 8 false,
  mkUnit 581334754 644 18 7 false,
  mkUnit 872002131 232 15 5 false,
  mkUnit 1744004262 206 2 3 false,
  mkUnit 1453336885 86 276 10 false,
  mkUnit 2906673770 228 72 8 false,
  mkUnit 4360010655 24 44 7 false,
  mkUnit 8720021310 126 2 3 false,
  mkUnit 20677 42 293760 15 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk027_checked : ∀ r ∈ unitChunk027, r.check = true := by decide +kernel

noncomputable def unitChunk028 : List UnitRecord := [
  mkUnit 41354 34 72 6 false,
  mkUnit 62031 30 8 3 false,
  mkUnit 124062 10 312 7 false,
  mkUnit 103385 66 76 8 false,
  mkUnit 206770 82 66 8 false,
  mkUnit 310155 24 1 4 false,
  mkUnit 620310 42 14 6 false,
  mkUnit 144739 94 255 7 false,
  mkUnit 289478 26 18 3 false,
  mkUnit 434217 22 2376 10 false,
  mkUnit 868434 46 41470 13 false,
  mkUnit 723695 42 253 8 false,
  mkUnit 1447390 100 6 3 false,
  mkUnit 2171085 30 1628 14 false,
  mkUnit 4342170 58 2 4 false,
  mkUnit 227447 38 13 6 false,
  mkUnit 454894 114 1470 7 false,
  mkUnit 682341 104 4284 9 false,
  mkUnit 1364682 42 8 4 false,
  mkUnit 1137235 82 663 8 false,
  mkUnit 2274470 22 234 6 false,
  mkUnit 3411705 4 312 5 true,
  mkUnit 6823410 52 4 3 false,
  mkUnit 1592129 122 180 7 false,
  mkUnit 3184258 110 216 8 false,
  mkUnit 4776387 4 4 4 false,
  mkUnit 9552774 122 242 8 false,
  mkUnit 7960645 106 15531588 13 false,
  mkUnit 15921290 30 4186 9 false,
  mkUnit 23881935 18 34408 13 false,
  mkUnit 47763870 80 208 6 false,
  mkUnit 268801 262 264 10 false,
  mkUnit 537602 22 4417500 15 false,
  mkUnit 806403 2 1 3 true,
  mkUnit 1612806 54 8 4 false,
  mkUnit 1344005 20 400 7 false,
  mkUnit 2688010 126 2850 8 false,
  mkUnit 4032015 60 143 6 false,
  mkUnit 8064030 40 20 9 false,
  mkUnit 1881607 90 3663 11 false,
  mkUnit 3763214 108 66 5 false,
  mkUnit 5644821 16 16 6 false,
  mkUnit 11289642 2 160 3 true,
  mkUnit 9408035 10 21 5 false,
  mkUnit 18816070 94 30 6 false,
  mkUnit 28224105 116 136 8 false,
  mkUnit 56448210 36 30 5 false,
  mkUnit 2956811 24 4 5 false,
  mkUnit 5913622 194 888 10 false,
  mkUnit 8870433 126 7068 11 false,
  mkUnit 17740866 4 108 5 true,
  mkUnit 14784055 108 525 5 false,
  mkUnit 29568110 76 98 8 false,
  mkUnit 44352165 114 8568 12 false,
  mkUnit 88704330 146 238 8 false,
  mkUnit 20697677 140 740 10 false,
  mkUnit 41395354 144 90 7 false,
  mkUnit 62093031 28 25 7 false,
  mkUnit 124186062 10 950 7 false,
  mkUnit 103488385 298 144 7 false,
  mkUnit 206976770 186 216 6 false,
  mkUnit 310465155 110 8 3 false,
  mkUnit 620930310 158 38 6 false,
  mkUnit 351509 6 144 7 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk028_checked : ∀ r ∈ unitChunk028, r.check = true := by decide +kernel

noncomputable def unitChunk029 : List UnitRecord := [
  mkUnit 703018 90 132 5 false,
  mkUnit 1054527 12 64220 9 false,
  mkUnit 2109054 22 638 8 false,
  mkUnit 1757545 238 53856 14 false,
  mkUnit 3515090 6 28 5 false,
  mkUnit 5272635 70 1 3 false,
  mkUnit 10545270 84 74 7 false,
  mkUnit 2460563 10 55 11 true,
  mkUnit 4921126 78 210 8 false,
  mkUnit 7381689 196 12 4 false,
  mkUnit 14763378 106 4 4 false,
  mkUnit 12302815 106 252 10 false,
  mkUnit 24605630 112 2 4 false,
  mkUnit 36908445 46 1452 9 false,
  mkUnit 73816890 60 444 6 false,
  mkUnit 3866599 92 15 7 false,
  mkUnit 7733198 80 6 4 false,
  mkUnit 11599797 54 328025880 22 false,
  mkUnit 23199594 142 4 5 false,
  mkUnit 19332995 16 7 4 false,
  mkUnit 38665990 214 12420 10 false,
  mkUnit 57998985 162 12 6 false,
  mkUnit 115997970 178 62 5 false,
  mkUnit 27066193 358 240 8 false,
  mkUnit 54132386 162 30 5 false,
  mkUnit 81198579 12 276 6 false,
  mkUnit 162397158 154 2 5 false,
  mkUnit 135330965 108 69920 11 false,
  mkUnit 270661930 152 6 5 false,
  mkUnit 405992895 110 5 5 false,
  mkUnit 811985790 84 3600 12 false,
  mkUnit 4569617 116 84 6 false,
  mkUnit 9139234 300 1710 11 false,
  mkUnit 13708851 124 1140 10 false,
  mkUnit 27417702 20 15246 12 false,
  mkUnit 22848085 372 27216 14 false,
  mkUnit 45696170 52 102 7 false,
  mkUnit 68544255 90 2277 9 false,
  mkUnit 137088510 40 16 4 false,
  mkUnit 31987319 136 40 8 false,
  mkUnit 63974638 232 3168 10 false,
  mkUnit 95961957 178 3960 6 false,
  mkUnit 191923914 210 68 8 false,
  mkUnit 159936595 54 168 8 false,
  mkUnit 319873190 4 14 4 false,
  mkUnit 479809785 330 4 5 false,
  mkUnit 959619570 40 10 7 false,
  mkUnit 50265787 194 63 7 false,
  mkUnit 100531574 94 350 8 false,
  mkUnit 150797361 382 144 8 false,
  mkUnit 301594722 186 5750 8 false,
  mkUnit 251328935 182 21 7 false,
  mkUnit 502657870 462 42 5 false,
  mkUnit 753986805 126 8 6 false,
  mkUnit 1507973610 92 28 8 false,
  mkUnit 351860509 208 36 5 false,
  mkUnit 703721018 56 144 8 false,
  mkUnit 1055581527 200 1 4 false,
  mkUnit 2111163054 390 74 9 false,
  mkUnit 1759302545 42 36 5 false,
  mkUnit 3518605090 274 144 8 false,
  mkUnit 5277907635 284 3 3 false,
  mkUnit 10555815270 282 10 4 false,
  mkUnit 392863 114 21 7 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk029_checked : ∀ r ∈ unitChunk029, r.check = true := by decide +kernel

noncomputable def unitChunk030 : List UnitRecord := [
  mkUnit 785726 34 1870 10 false,
  mkUnit 1178589 80 4524 11 false,
  mkUnit 2357178 52 2 3 false,
  mkUnit 1964315 48 15 7 false,
  mkUnit 3928630 66 384 7 false,
  mkUnit 5892945 130 136 7 false,
  mkUnit 11785890 32 686 5 false,
  mkUnit 2750041 310 12 4 false,
  mkUnit 5500082 74 12 5 false,
  mkUnit 8250123 14 17408 10 false,
  mkUnit 16500246 138 66 4 false,
  mkUnit 13750205 134 44 5 false,
  mkUnit 27500410 2 12 3 true,
  mkUnit 41250615 46 24 6 false,
  mkUnit 82501230 100 682 8 false,
  mkUnit 4321493 142 302400 14 false,
  mkUnit 8642986 310 6 4 false,
  mkUnit 12964479 76 3332 15 false,
  mkUnit 25928958 102 100320 14 false,
  mkUnit 21607465 318 1260 11 false,
  mkUnit 43214930 102 143374 10 false,
  mkUnit 64822395 42 135036 10 false,
  mkUnit 129644790 180 2 3 false,
  mkUnit 30250451 104 5 3 false,
  mkUnit 60500902 78 6 4 false,
  mkUnit 90751353 216 4 5 false,
  mkUnit 181502706 42 76 6 false,
  mkUnit 151252255 240 3 4 false,
  mkUnit 302504510 106 58 8 false,
  mkUnit 453756765 82 27040 13 false,
  mkUnit 907513530 90 2108 9 false,
  mkUnit 5107219 60 9 4 false,
  mkUnit 10214438 76 2 3 false,
  mkUnit 15321657 160 48 6 false,
  mkUnit 30643314 248 13090 15 false,
  mkUnit 25536095 90 221 6 false,
  mkUnit 51072190 114 2508 10 false,
  mkUnit 76608285 46 6732 11 false,
  mkUnit 153216570 8 12936 9 true,
  mkUnit 35750533 154 22500 12 false,
  mkUnit 71501066 202 2 4 false,
  mkUnit 107251599 146 1 3 false,
  mkUnit 214503198 68 4 4 false,
  mkUnit 178752665 292 4 4 false,
  mkUnit 357505330 62 90 7 false,
  mkUnit 536257995 6 12397 7 true,
  mkUnit 1072515990 6 238 7 true,
  mkUnit 56179409 362 20 6 false,
  mkUnit 112358818 156 12 4 false,
  mkUnit 168538227 144 60 7 false,
  mkUnit 337076454 334 3910 11 false,
  mkUnit 280897045 138 11188800 17 false,
  mkUnit 561794090 238 42 4 false,
  mkUnit 842691135 2 7 3 true,
  mkUnit 1685382270 108 496 8 false,
  mkUnit 393255863 142 20 5 false,
  mkUnit 786511726 614 10608 10 false,
  mkUnit 1179767589 586 4320 10 false,
  mkUnit 2359535178 266 168 6 false,
  mkUnit 1966279315 112 15984 13 false,
  mkUnit 3932558630 346 36 7 false,
  mkUnit 5898837945 394 300 6 false,
  mkUnit 11797675890 304 18 4 false,
  mkUnit 6678671 114 20088 8 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk030_checked : ∀ r ∈ unitChunk030, r.check = true := by decide +kernel

noncomputable def unitChunk031 : List UnitRecord := [
  mkUnit 13357342 218 1920 9 false,
  mkUnit 20036013 68 4615380 16 false,
  mkUnit 40072026 100 2 3 false,
  mkUnit 33393355 46 3 5 false,
  mkUnit 66786710 206 22 5 false,
  mkUnit 100180065 164 28 4 false,
  mkUnit 200360130 204 342 10 false,
  mkUnit 46750697 192 1116 7 false,
  mkUnit 93501394 490 420 12 false,
  mkUnit 140252091 22 4 4 false,
  mkUnit 280504182 198 110 6 false,
  mkUnit 233753485 350 24336 10 false,
  mkUnit 467506970 198 2 4 false,
  mkUnit 701260455 204 22015 11 false,
  mkUnit 1402520910 180 80 6 false,
  mkUnit 73465381 208 1140 8 false,
  mkUnit 146930762 2 2 3 true,
  mkUnit 220396143 78 372 11 false,
  mkUnit 440792286 98 990 8 false,
  mkUnit 367326905 230 28 6 false,
  mkUnit 734653810 548 2400 8 false,
  mkUnit 1101980715 200 7 3 false,
  mkUnit 2203961430 40 6 5 false,
  mkUnit 514257667 74 408 4 false,
  mkUnit 1028515334 194 16 4 false,
  mkUnit 1542773001 126 2340 12 false,
  mkUnit 3085546002 266 2 4 false,
  mkUnit 2571288335 246 99 7 false,
  mkUnit 5142576670 584 22134 12 false,
  mkUnit 7713865005 88 4292 12 false,
  mkUnit 15427730010 126 754 11 false,
  mkUnit 86822723 194 13 6 false,
  mkUnit 173645446 598 702 9 false,
  mkUnit 260468169 424 35640 9 false,
  mkUnit 520936338 90 4 3 false,
  mkUnit 434113615 190 3 5 false,
  mkUnit 868227230 48 15540 8 false,
  mkUnit 1302340845 150 2940 10 false,
  mkUnit 2604681690 344 10 3 false,
  mkUnit 607759061 438 8100 12 false,
  mkUnit 1215518122 196 2400 10 false,
  mkUnit 1823277183 50 60 8 false,
  mkUnit 3646554366 80 10 6 false,
  mkUnit 3038795305 960 1452 8 false,
  mkUnit 6077590610 398 4 4 false,
  mkUnit 9116385915 40 525 10 false,
  mkUnit 18232771830 554 242 10 false,
  mkUnit 955049953 214 2436 11 false,
  mkUnit 1910099906 562 1950 9 false,
  mkUnit 2865149859 398 1 3 false,
  mkUnit 5730299718 40 2 4 false,
  mkUnit 4775249765 234 1944 7 false,
  mkUnit 9550499530 800 24 6 false,
  mkUnit 14325749295 34 60 6 false,
  mkUnit 28651498590 782 14 6 false,
  mkUnit 6685349671 1042 15 4 false,
  mkUnit 13370699342 134 24 7 false,
  mkUnit 20056049013 90 580 10 false,
  mkUnit 40112098026 738 50 5 false,
  mkUnit 33426748355 196 9 5 false,
  mkUnit 66853496710 1262 18 5 false,
  mkUnit 100280245065 1002 148 8 false,
  mkUnit 200560490130 244 920 10 false,
  mkUnit 37 1 12 3 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk031_checked : ∀ r ∈ unitChunk031, r.check = true := by decide +kernel

noncomputable def unitChunk032 : List UnitRecord := [
  mkUnit 74 5 10 7 false,
  mkUnit 111 6 28 7 true,
  mkUnit 222 4 10 5 true,
  mkUnit 185 5 680 11 true,
  mkUnit 370 3 102 5 false,
  mkUnit 555 8 77 9 true,
  mkUnit 1110 4 60 5 true,
  mkUnit 259 10 12 5 false,
  mkUnit 518 6 104 7 true,
  mkUnit 777 4 8 5 true,
  mkUnit 1554 12 38 8 false,
  mkUnit 1295 2 1 3 true,
  mkUnit 2590 14 6 4 false,
  mkUnit 3885 8 1116 8 false,
  mkUnit 7770 8 1836 9 true,
  mkUnit 407 6 132 7 true,
  mkUnit 814 28 30 7 false,
  mkUnit 1221 6 612 7 true,
  mkUnit 2442 4 12 5 true,
  mkUnit 2035 2 9 3 true,
  mkUnit 4070 8 290 9 true,
  mkUnit 6105 14 4 3 false,
  mkUnit 12210 2 2 3 true,
  mkUnit 2849 10 16 7 false,
  mkUnit 5698 22 288 8 false,
  mkUnit 8547 4 20 5 true,
  mkUnit 17094 18 16150 12 false,
  mkUnit 14245 40 72 6 false,
  mkUnit 28490 14 100 7 false,
  mkUnit 42735 14 29 9 false,
  mkUnit 85470 8 34 6 false,
  mkUnit 481 13 120 8 false,
  mkUnit 962 1 62 3 true,
  mkUnit 1443 2 1 3 true,
  mkUnit 2886 20 83398 14 false,
  mkUnit 2405 5 196 6 false,
  mkUnit 4810 6 48 7 true,
  mkUnit 7215 4 17 5 true,
  mkUnit 14430 2 8 3 true,
  mkUnit 3367 16 3 3 false,
  mkUnit 6734 10 1050 7 false,
  mkUnit 10101 6 4 5 false,
  mkUnit 20202 6 60 5 false,
  mkUnit 16835 4 4 5 true,
  mkUnit 33670 24 228 5 false,
  mkUnit 50505 30 52 8 false,
  mkUnit 101010 14 78 9 false,
  mkUnit 5291 14 675 9 false,
  mkUnit 10582 24 396 10 false,
  mkUnit 15873 4 84 5 true,
  mkUnit 31746 28 12 5 false,
  mkUnit 26455 28 21 8 false,
  mkUnit 52910 2 46 3 true,
  mkUnit 79365 18 468 8 false,
  mkUnit 158730 22 8 5 false,
  mkUnit 37037 4 20 5 true,
  mkUnit 74074 30 522 8 false,
  mkUnit 111111 2 3 3 true,
  mkUnit 222222 18 18 5 false,
  mkUnit 185185 74 60 4 false,
  mkUnit 370370 34 370 13 false,
  mkUnit 555555 14 703 9 false,
  mkUnit 1111110 26 108 6 false,
  mkUnit 629 5 100 6 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk032_checked : ∀ r ∈ unitChunk032, r.check = true := by decide +kernel

noncomputable def unitChunk033 : List UnitRecord := [
  mkUnit 1258 9 1674 10 false,
  mkUnit 1887 8 207 9 true,
  mkUnit 3774 24 180 7 false,
  mkUnit 3145 13 53040 10 false,
  mkUnit 6290 4 42 5 true,
  mkUnit 9435 4 112 5 true,
  mkUnit 18870 12 3306 13 true,
  mkUnit 4403 10 3751 11 true,
  mkUnit 8806 10 3450 11 true,
  mkUnit 13209 36 580 9 false,
  mkUnit 26418 10 56 7 false,
  mkUnit 22015 24 132 6 false,
  mkUnit 44030 4 6 5 true,
  mkUnit 66045 6 768 6 false,
  mkUnit 132090 14 2 4 false,
  mkUnit 6919 28 15 6 false,
  mkUnit 13838 16 12 8 false,
  mkUnit 20757 32 79800 12 false,
  mkUnit 41514 4 4 5 true,
  mkUnit 34595 2 1 3 true,
  mkUnit 69190 20 143412 9 false,
  mkUnit 103785 28 8 4 false,
  mkUnit 207570 8 10 6 false,
  mkUnit 48433 44 3588 7 false,
  mkUnit 96866 6 442 7 true,
  mkUnit 145299 22 5 4 false,
  mkUnit 290598 2 14 3 true,
  mkUnit 242165 6 380 7 true,
  mkUnit 484330 52 396 8 false,
  mkUnit 726495 34 7 5 false,
  mkUnit 1452990 6 70 5 false,
  mkUnit 8177 17 8 6 false,
  mkUnit 16354 7 6090 9 false,
  mkUnit 24531 22 35 8 false,
  mkUnit 49062 2 2 3 true,
  mkUnit 40885 9 3420 7 false,
  mkUnit 81770 4 22 5 true,
  mkUnit 122655 18 33 6 false,
  mkUnit 245310 22 62 5 false,
  mkUnit 57239 12 20 4 false,
  mkUnit 114478 22 6 5 false,
  mkUnit 171717 8 80 9 true,
  mkUnit 343434 46 180 5 false,
  mkUnit 286195 30 483 8 false,
  mkUnit 572390 40 18 7 false,
  mkUnit 858585 50 16 6 false,
  mkUnit 1717170 6 120 7 true,
  mkUnit 89947 36 4320 10 false,
  mkUnit 179894 8 6440 7 false,
  mkUnit 269841 50 114608 11 false,
  mkUnit 539682 26 2 5 false,
  mkUnit 449735 12 464 13 true,
  mkUnit 899470 56 6 5 false,
  mkUnit 1349205 62 252 8 false,
  mkUnit 2698410 50 28 6 false,
  mkUnit 629629 24 204 6 false,
  mkUnit 1259258 2 6 3 true,
  mkUnit 1888887 36 5 5 false,
  mkUnit 3777774 58 192 9 false,
  mkUnit 3148145 32 108 7 false,
  mkUnit 6296290 76 36366 16 false,
  mkUnit 9444435 14 29 6 false,
  mkUnit 18888870 50 4 3 false,
  mkUnit 703 10 741 8 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk033_checked : ∀ r ∈ unitChunk033, r.check = true := by decide +kernel

noncomputable def unitChunk034 : List UnitRecord := [
  mkUnit 1406 2 2 3 true,
  mkUnit 2109 26 1092 10 false,
  mkUnit 4218 18 10 4 false,
  mkUnit 3515 6 7 5 false,
  mkUnit 7030 32 24 6 false,
  mkUnit 10545 14 8 5 false,
  mkUnit 21090 16 38 5 false,
  mkUnit 4921 48 48 6 false,
  mkUnit 9842 8 174 6 false,
  mkUnit 14763 6 324 7 true,
  mkUnit 29526 18 28 6 false,
  mkUnit 24605 28 52 6 false,
  mkUnit 49210 4 6 5 true,
  mkUnit 73815 24 15 6 false,
  mkUnit 147630 6 234 7 true,
  mkUnit 7733 4 16 5 true,
  mkUnit 15466 8 792 9 true,
  mkUnit 23199 18 1 3 false,
  mkUnit 46398 12 416 6 false,
  mkUnit 38665 80 1836 11 false,
  mkUnit 77330 18 84 4 false,
  mkUnit 115995 26 4 5 false,
  mkUnit 231990 22 434 10 false,
  mkUnit 54131 10 1 4 false,
  mkUnit 108262 36 42 4 false,
  mkUnit 162393 42 1496 8 false,
  mkUnit 324786 4 10 5 true,
  mkUnit 270655 34 13260 12 false,
  mkUnit 541310 14 816 10 false,
  mkUnit 811965 6 176 5 false,
  mkUnit 1623930 8 1480 7 false,
  mkUnit 9139 48 4263 11 false,
  mkUnit 18278 4 260 5 true,
  mkUnit 27417 26 36 9 false,
  mkUnit 54834 2 6 3 true,
  mkUnit 45695 6 72 7 true,
  mkUnit 91390 6 78 5 false,
  mkUnit 137085 2 4 3 true,
  mkUnit 274170 38 1444 16 false,
  mkUnit 63973 16 36 5 false,
  mkUnit 127946 20 32 8 false,
  mkUnit 191919 8 35 6 false,
  mkUnit 383838 30 8 5 false,
  mkUnit 319865 38 816 12 false,
  mkUnit 639730 20 6 6 false,
  mkUnit 959595 10 17 7 false,
  mkUnit 1919190 10 46 7 false,
  mkUnit 100529 68 168 7 false,
  mkUnit 201058 68 83700 11 false,
  mkUnit 301587 18 704 8 false,
  mkUnit 603174 40 30 8 false,
  mkUnit 502645 70 432 8 false,
  mkUnit 1005290 14 4 6 false,
  mkUnit 1507935 40 21 4 false,
  mkUnit 3015870 66 2880 11 false,
  mkUnit 703703 22 196 9 false,
  mkUnit 1407406 106 348 6 false,
  mkUnit 2111109 102 720 7 false,
  mkUnit 4222218 48 11774 14 false,
  mkUnit 3518515 62 405 9 false,
  mkUnit 7037030 50 78 9 false,
  mkUnit 10555545 52 500 6 false,
  mkUnit 21111090 28 16 5 false,
  mkUnit 11951 34 5859 12 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk034_checked : ∀ r ∈ unitChunk034, r.check = true := by decide +kernel

noncomputable def unitChunk035 : List UnitRecord := [
  mkUnit 23902 12 594 9 false,
  mkUnit 35853 24 443700 12 false,
  mkUnit 71706 18 5474 11 false,
  mkUnit 59755 10 87 7 false,
  mkUnit 119510 26 50 9 false,
  mkUnit 179265 28 140 9 false,
  mkUnit 358530 24 6 5 false,
  mkUnit 83657 26 124 6 false,
  mkUnit 167314 98 180 7 false,
  mkUnit 250971 24 49 5 false,
  mkUnit 501942 14 10 4 false,
  mkUnit 418285 30 149688 10 false,
  mkUnit 836570 34 10 6 false,
  mkUnit 1254855 18 8 5 false,
  mkUnit 2509710 42 2 3 false,
  mkUnit 131461 52 1848 10 false,
  mkUnit 262922 40 1612 11 false,
  mkUnit 394383 2 1 3 true,
  mkUnit 788766 2 8 3 true,
  mkUnit 657305 18 924 10 false,
  mkUnit 1314610 66 1890 13 false,
  mkUnit 1971915 32 867 5 false,
  mkUnit 3943830 50 80 8 false,
  mkUnit 920227 62 524880 10 false,
  mkUnit 1840454 8 30 9 true,
  mkUnit 2760681 102 768740 18 false,
  mkUnit 5521362 24 1104 10 false,
  mkUnit 4601135 2 39 3 true,
  mkUnit 9202270 88 234 8 false,
  mkUnit 13803405 38 3600 13 false,
  mkUnit 27606810 78 26 7 false,
  mkUnit 155363 16 34375 11 false,
  mkUnit 310726 46 312 7 false,
  mkUnit 466089 106 20 7 false,
  mkUnit 932178 12 1734 8 false,
  mkUnit 776815 72 5103 14 false,
  mkUnit 1553630 62 895050 17 false,
  mkUnit 2330445 72 24 9 false,
  mkUnit 4660890 38 6118 7 false,
  mkUnit 1087541 96 20196 15 false,
  mkUnit 2175082 14 174 8 false,
  mkUnit 3262623 10 11 7 false,
  mkUnit 6525246 78 10 4 false,
  mkUnit 5437705 94 132 6 false,
  mkUnit 10875410 66 18 7 false,
  mkUnit 16313115 12 1 4 false,
  mkUnit 32626230 4 16 5 true,
  mkUnit 1708993 20 7560 12 false,
  mkUnit 3417986 98 36 7 false,
  mkUnit 5126979 70 552 8 false,
  mkUnit 10253958 8 616 9 true,
  mkUnit 8544965 46 1364 8 false,
  mkUnit 17089930 4 6 4 false,
  mkUnit 25634895 50 1147 7 false,
  mkUnit 51269790 94 2 3 false,
  mkUnit 11962951 70 135 6 false,
  mkUnit 23925902 14 100 8 false,
  mkUnit 35888853 132 300 10 false,
  mkUnit 71777706 16 2 3 false,
  mkUnit 59814755 2 1 3 true,
  mkUnit 119629510 50 72 8 false,
  mkUnit 179444265 138 28 7 false,
  mkUnit 358888530 148 56 7 false,
  mkUnit 851 12 5445 10 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk035_checked : ∀ r ∈ unitChunk035, r.check = true := by decide +kernel

noncomputable def unitChunk036 : List UnitRecord := [
  mkUnit 1702 26 2850 8 false,
  mkUnit 2553 16 4 5 false,
  mkUnit 5106 12 320 9 false,
  mkUnit 4255 18 34485 13 false,
  mkUnit 8510 2 4 3 true,
  mkUnit 12765 6 6384 7 true,
  mkUnit 25530 14 2604 10 false,
  mkUnit 5957 10 74800 8 false,
  mkUnit 11914 46 3564 12 false,
  mkUnit 17871 22 1463 12 false,
  mkUnit 35742 2 18 3 true,
  mkUnit 29785 6 12 7 true,
  mkUnit 59570 24 16560 11 false,
  mkUnit 89355 4 13 5 true,
  mkUnit 178710 20 14 6 false,
  mkUnit 9361 82 4620 10 false,
  mkUnit 18722 18 2 4 false,
  mkUnit 28083 10 119 11 true,
  mkUnit 56166 4 2 4 false,
  mkUnit 46805 18 36 6 false,
  mkUnit 93610 18 105792 11 false,
  mkUnit 140415 14 52052 10 false,
  mkUnit 280830 10 54 5 false,
  mkUnit 65527 30 24 4 false,
  mkUnit 131054 38 44 3 false,
  mkUnit 196581 38 600 7 false,
  mkUnit 393162 2 38 3 true,
  mkUnit 327635 18 19 6 false,
  mkUnit 655270 6 78 5 false,
  mkUnit 982905 56 4200 10 false,
  mkUnit 1965810 16 980 12 false,
  mkUnit 11063 8 11 6 false,
  mkUnit 22126 50 242730 13 false,
  mkUnit 33189 52 94248 13 false,
  mkUnit 66378 30 728 12 false,
  mkUnit 55315 16 456 7 false,
  mkUnit 110630 28 952 10 false,
  mkUnit 165945 34 28 6 false,
  mkUnit 331890 34 2 3 false,
  mkUnit 77441 16 1140 9 false,
  mkUnit 154882 8 198 9 true,
  mkUnit 232323 2 1 3 true,
  mkUnit 464646 48 2 5 false,
  mkUnit 387205 110 5220 8 false,
  mkUnit 774410 2 176 3 true,
  mkUnit 1161615 30 9 7 false,
  mkUnit 2323230 36 874 10 false,
  mkUnit 121693 6 84 7 true,
  mkUnit 243386 6 120 7 true,
  mkUnit 365079 30 2700 9 false,
  mkUnit 730158 18 20 4 false,
  mkUnit 608465 2 24 3 true,
  mkUnit 1216930 6 378 7 true,
  mkUnit 1825395 6 28 5 false,
  mkUnit 3650790 52 54 9 false,
  mkUnit 851851 88 12 4 false,
  mkUnit 1703702 42 12 5 false,
  mkUnit 2555553 20 35640 14 false,
  mkUnit 5111106 10 98 7 false,
  mkUnit 4259255 24 899 9 false,
  mkUnit 8518510 86 6 6 false,
  mkUnit 12777765 12 2160 6 false,
  mkUnit 25555530 74 2 3 false,
  mkUnit 14467 18 105 10 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk036_checked : ∀ r ∈ unitChunk036, r.check = true := by decide +kernel

noncomputable def unitChunk037 : List UnitRecord := [
  mkUnit 28934 2 10 3 true,
  mkUnit 43401 58 233240 13 false,
  mkUnit 86802 42 49742 16 false,
  mkUnit 72335 10 17980 11 true,
  mkUnit 144670 64 1056 12 false,
  mkUnit 217005 40 36 6 false,
  mkUnit 434010 30 44 7 false,
  mkUnit 101269 136 42120 12 false,
  mkUnit 202538 22 220 6 false,
  mkUnit 303807 22 784 9 false,
  mkUnit 607614 42 4 4 false,
  mkUnit 506345 18 4 5 false,
  mkUnit 1012690 78 60 6 false,
  mkUnit 1519035 4 116 5 true,
  mkUnit 3038070 2 2 3 false,
  mkUnit 159137 42 56 6 false,
  mkUnit 318274 98 840 7 false,
  mkUnit 477411 54 5 4 false,
  mkUnit 954822 28 2 3 false,
  mkUnit 795685 20 467712 8 false,
  mkUnit 1591370 56 70 4 false,
  mkUnit 2387055 2 1 3 false,
  mkUnit 4774110 4 38 5 true,
  mkUnit 1113959 8 9 6 false,
  mkUnit 2227918 20 30 9 false,
  mkUnit 3341877 66 180 5 false,
  mkUnit 6683754 82 336 12 false,
  mkUnit 5569795 32 27 4 false,
  mkUnit 11139590 66 532 10 false,
  mkUnit 16709385 102 44 6 false,
  mkUnit 33418770 24 8 4 false,
  mkUnit 188071 120 315 7 false,
  mkUnit 376142 42 42 6 false,
  mkUnit 564213 44 900 7 false,
  mkUnit 1128426 26 414 9 false,
  mkUnit 940355 46 1064 12 false,
  mkUnit 1880710 30 16500 12 false,
  mkUnit 2821065 10 380 11 true,
  mkUnit 5642130 66 4774 11 false,
  mkUnit 1316497 166 312 8 false,
  mkUnit 2632994 10 40 7 false,
  mkUnit 3949491 52 4 4 false,
  mkUnit 7898982 14 42 6 false,
  mkUnit 6582485 40 48 8 false,
  mkUnit 13164970 136 162 7 false,
  mkUnit 19747455 46 4 4 false,
  mkUnit 39494910 90 76 4 false,
  mkUnit 2068781 142 69160 12 false,
  mkUnit 4137562 6 228 4 false,
  mkUnit 6206343 50 231 6 false,
  mkUnit 12412686 30 6 4 false,
  mkUnit 10343905 74 312 7 false,
  mkUnit 20687810 14 192 9 false,
  mkUnit 31031715 112 60 9 false,
  mkUnit 62063430 102 34 5 false,
  mkUnit 14481467 8 440 9 true,
  mkUnit 28962934 44 102300 11 false,
  mkUnit 43444401 24 3600 10 false,
  mkUnit 86888802 12 190 6 false,
  mkUnit 72407335 170 240 4 false,
  mkUnit 144814670 126 224 8 false,
  mkUnit 217222005 192 24 6 false,
  mkUnit 434444010 4 78 5 true,
  mkUnit 16169 58 4 3 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk037_checked : ∀ r ∈ unitChunk037, r.check = true := by decide +kernel

noncomputable def unitChunk038 : List UnitRecord := [
  mkUnit 32338 34 522 9 false,
  mkUnit 48507 18 9 4 false,
  mkUnit 97014 42 36 5 false,
  mkUnit 80845 8 252 4 false,
  mkUnit 161690 30 52 6 false,
  mkUnit 242535 16 4 4 false,
  mkUnit 485070 8 1088 9 true,
  mkUnit 113183 22 585 8 false,
  mkUnit 226366 90 66 7 false,
  mkUnit 339549 6 24 7 true,
  mkUnit 679098 42 26 5 false,
  mkUnit 565915 78 10647 11 false,
  mkUnit 1131830 4 8 5 true,
  mkUnit 1697745 28 884 9 false,
  mkUnit 3395490 40 26 7 false,
  mkUnit 177859 6 15 7 true,
  mkUnit 355718 30 966 9 false,
  mkUnit 533577 70 532 10 false,
  mkUnit 1067154 22 2 3 false,
  mkUnit 889295 2 1 3 false,
  mkUnit 1778590 62 72 8 false,
  mkUnit 2667885 28 88 10 false,
  mkUnit 5335770 4 14 5 true,
  mkUnit 1245013 136 7020 12 false,
  mkUnit 2490026 60 1972 10 false,
  mkUnit 3735039 62 1 4 false,
  mkUnit 7470078 20 14 5 false,
  mkUnit 6225065 74 20 3 false,
  mkUnit 12450130 38 1122 8 false,
  mkUnit 18675195 22 63 6 false,
  mkUnit 37350390 38 8 4 false,
  mkUnit 210197 26 202860 12 false,
  mkUnit 420394 10 336 11 true,
  mkUnit 630591 14 17 4 false,
  mkUnit 1261182 34 58 4 false,
  mkUnit 1050985 142 72 7 false,
  mkUnit 2101970 40 58 6 false,
  mkUnit 3152955 64 21 6 false,
  mkUnit 6305910 62 42 6 false,
  mkUnit 1471379 38 527 6 false,
  mkUnit 2942758 34 12144 12 false,
  mkUnit 4414137 58 4 4 false,
  mkUnit 8828274 60 120 6 false,
  mkUnit 7356895 52 12 6 false,
  mkUnit 14713790 74 14 6 false,
  mkUnit 22070685 40 6732 12 false,
  mkUnit 44141370 104 3072 10 false,
  mkUnit 2312167 108 135 11 false,
  mkUnit 4624334 106 6090 8 false,
  mkUnit 6936501 146 12 8 false,
  mkUnit 13873002 94 3996 10 false,
  mkUnit 11560835 14 11 4 false,
  mkUnit 23121670 176 864 4 false,
  mkUnit 34682505 78 116 7 false,
  mkUnit 69365010 94 34 7 false,
  mkUnit 16185169 184 21924 9 false,
  mkUnit 32370338 104 6 4 false,
  mkUnit 48555507 22 72 8 false,
  mkUnit 97111014 130 14 4 false,
  mkUnit 80925845 62 73780 10 false,
  mkUnit 161851690 242 48 6 false,
  mkUnit 242777535 40 68 5 false,
  mkUnit 485555070 56 390 8 false,
  mkUnit 274873 184 12 6 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk038_checked : ∀ r ∈ unitChunk038, r.check = true := by decide +kernel

noncomputable def unitChunk039 : List UnitRecord := [
  mkUnit 549746 18 260 8 false,
  mkUnit 824619 58 1280 10 false,
  mkUnit 1649238 20 52 6 false,
  mkUnit 1374365 8 36 4 false,
  mkUnit 2748730 16 30 5 false,
  mkUnit 4123095 72 5 5 false,
  mkUnit 8246190 68 6 7 false,
  mkUnit 1924111 86 69 5 false,
  mkUnit 3848222 24 66 9 false,
  mkUnit 5772333 42 33264000 16 false,
  mkUnit 11544666 48 1050 8 false,
  mkUnit 9620555 54 1 4 false,
  mkUnit 19241110 126 6 4 false,
  mkUnit 28861665 68 4 4 false,
  mkUnit 57723330 90 1386 14 false,
  mkUnit 3023603 72 18375 11 false,
  mkUnit 6047206 280 624 9 false,
  mkUnit 9070809 114 8 6 false,
  mkUnit 18141618 108 10 6 false,
  mkUnit 15118015 122 12 4 false,
  mkUnit 30236030 38 30 8 false,
  mkUnit 45354045 56 3480 11 false,
  mkUnit 90708090 76 1428 11 false,
  mkUnit 21165221 32 623968 14 false,
  mkUnit 42330442 192 12 5 false,
  mkUnit 63495663 74 5 5 false,
  mkUnit 126991326 170 10 3 false,
  mkUnit 105826105 360 1848 7 false,
  mkUnit 211652210 32 204 8 false,
  mkUnit 317478315 34 2380 9 false,
  mkUnit 634956630 204 10 5 false,
  mkUnit 3573349 282 360 6 false,
  mkUnit 7146698 34 2560 6 false,
  mkUnit 10720047 12 1369 9 false,
  mkUnit 21440094 174 112 7 false,
  mkUnit 17866745 160 120 9 false,
  mkUnit 35733490 176 6 6 false,
  mkUnit 53600235 76 28 7 false,
  mkUnit 107200470 134 2 4 false,
  mkUnit 25013443 46 1492260 15 false,
  mkUnit 50026886 150 36 6 false,
  mkUnit 75040329 332 586960 15 false,
  mkUnit 150080658 50 450 9 false,
  mkUnit 125067215 94 341 8 false,
  mkUnit 250134430 332 21978 13 false,
  mkUnit 375201645 296 36 4 false,
  mkUnit 750403290 158 58 5 false,
  mkUnit 39306839 84 5 5 false,
  mkUnit 78613678 80 6 4 false,
  mkUnit 117920517 16 116 5 false,
  mkUnit 235841034 246 28 6 false,
  mkUnit 196534195 50 9 3 false,
  mkUnit 393068390 200 4 4 false,
  mkUnit 589602585 316 1520 11 false,
  mkUnit 1179205170 64 90 8 false,
  mkUnit 275147873 256 20 8 false,
  mkUnit 550295746 250 30 8 false,
  mkUnit 825443619 266 63365 18 false,
  mkUnit 1650887238 18 38 5 false,
  mkUnit 1375739365 222 2592 11 false,
  mkUnit 2751478730 202 441090 16 false,
  mkUnit 4127218095 86 1 3 false,
  mkUnit 8254436190 294 36 6 false,
  mkUnit 1073 7 80 6 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk039_checked : ∀ r ∈ unitChunk039, r.check = true := by decide +kernel

noncomputable def unitChunk040 : List UnitRecord := [
  mkUnit 2146 21 1170 8 false,
  mkUnit 3219 10 345 11 true,
  mkUnit 6438 16 177100 17 true,
  mkUnit 5365 15 3713580 14 false,
  mkUnit 10730 8 70 9 true,
  mkUnit 16095 6 112 7 true,
  mkUnit 32190 26 10 5 false,
  mkUnit 7511 4 3 5 true,
  mkUnit 15022 30 36 8 false,
  mkUnit 22533 24 540 9 false,
  mkUnit 45066 10 24480 11 true,
  mkUnit 37555 34 135 9 false,
  mkUnit 75110 16 8 3 false,
  mkUnit 112665 30 288 10 false,
  mkUnit 225330 32 96 8 false,
  mkUnit 11803 42 45 8 false,
  mkUnit 23606 36 336 10 false,
  mkUnit 35409 16 17952 13 false,
  mkUnit 70818 8 884 9 true,
  mkUnit 59015 14 5145 12 false,
  mkUnit 118030 46 5106 8 false,
  mkUnit 177045 32 756 10 false,
  mkUnit 354090 22 20020 9 false,
  mkUnit 82621 110 4968 14 false,
  mkUnit 165242 2 2 3 true,
  mkUnit 247863 12 19 5 false,
  mkUnit 495726 34 3240 6 false,
  mkUnit 413105 18 33728 14 false,
  mkUnit 826210 50 6 4 false,
  mkUnit 1239315 6 2793 7 true,
  mkUnit 2478630 44 1690 11 false,
  mkUnit 13949 19 340 7 false,
  mkUnit 27898 10 24 3 false,
  mkUnit 41847 18 1547 9 false,
  mkUnit 83694 22 90 6 false,
  mkUnit 69745 41 4704 9 false,
  mkUnit 139490 12 4 4 false,
  mkUnit 209235 34 9 6 false,
  mkUnit 418470 20 2 4 false,
  mkUnit 97643 16 9 4 false,
  mkUnit 195286 88 900 6 false,
  mkUnit 292929 86 8 4 false,
  mkUnit 585858 40 460 9 false,
  mkUnit 488215 24 9 7 false,
  mkUnit 976430 38 360 6 false,
  mkUnit 1464645 52 10032 13 false,
  mkUnit 2929290 40 4 5 false,
  mkUnit 153439 30 33 6 false,
  mkUnit 306878 26 234 6 false,
  mkUnit 460317 14 20160 9 false,
  mkUnit 920634 86 4840 9 false,
  mkUnit 767195 34 207 7 false,
  mkUnit 1534390 124 909090 11 false,
  mkUnit 2301585 62 16 4 false,
  mkUnit 4603170 2 2 3 true,
  mkUnit 1074073 152 1872 8 false,
  mkUnit 2148146 74 10 6 false,
  mkUnit 3222219 8 481 6 false,
  mkUnit 6444438 54 2 5 false,
  mkUnit 5370365 80 364140 17 false,
  mkUnit 10740730 134 6 4 false,
  mkUnit 16111095 8 1276 9 true,
  mkUnit 32222190 40 18088 12 false,
  mkUnit 18241 57 10200 9 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk040_checked : ∀ r ∈ unitChunk040, r.check = true := by decide +kernel

noncomputable def unitChunk041 : List UnitRecord := [
  mkUnit 36482 1 2 3 false,
  mkUnit 54723 18 16 5 false,
  mkUnit 109446 52 30 7 false,
  mkUnit 91205 1 4 3 false,
  mkUnit 182410 25 6 3 false,
  mkUnit 273615 16 33 4 false,
  mkUnit 547230 4 4 5 true,
  mkUnit 127687 2 3 3 true,
  mkUnit 255374 16 150 8 false,
  mkUnit 383061 30 2800 10 false,
  mkUnit 766122 26 6 5 false,
  mkUnit 638435 2 1 3 false,
  mkUnit 1276870 42 1428 6 false,
  mkUnit 1915305 50 17556 8 false,
  mkUnit 3830610 22 418 6 false,
  mkUnit 200651 10 62868 11 true,
  mkUnit 401302 46 35910 9 false,
  mkUnit 601953 32 40 6 false,
  mkUnit 1203906 36 128 7 false,
  mkUnit 1003255 92 87 7 false,
  mkUnit 2006510 34 672 8 false,
  mkUnit 3009765 22 400 9 false,
  mkUnit 6019530 56 46 6 false,
  mkUnit 1404557 76 20 4 false,
  mkUnit 2809114 60 6156 9 false,
  mkUnit 4213671 68 2635 12 false,
  mkUnit 8427342 74 14 4 false,
  mkUnit 7022785 210 204 7 false,
  mkUnit 14045570 10 124 7 false,
  mkUnit 21068355 2 36 3 true,
  mkUnit 42136710 12 50 8 false,
  mkUnit 237133 49 39060 9 false,
  mkUnit 474266 45 1250 8 false,
  mkUnit 711399 36 4 4 false,
  mkUnit 1422798 54 700 10 false,
  mkUnit 1185665 23 128 7 false,
  mkUnit 2371330 47 6 4 false,
  mkUnit 3556995 2 1 3 true,
  mkUnit 7113990 74 124 7 false,
  mkUnit 1659931 144 69 9 false,
  mkUnit 3319862 6 368 6 false,
  mkUnit 4979793 92 44 6 false,
  mkUnit 9959586 8 850 9 true,
  mkUnit 8299655 32 33 6 false,
  mkUnit 16599310 164 8370 10 false,
  mkUnit 24898965 12 264 10 false,
  mkUnit 49797930 70 8064 11 false,
  mkUnit 2608463 52 60 6 false,
  mkUnit 5216926 108 240 6 false,
  mkUnit 7825389 48 20 7 false,
  mkUnit 15650778 86 16 4 false,
  mkUnit 13042315 114 624 10 false,
  mkUnit 26084630 26 1450 11 false,
  mkUnit 39126945 252 408 7 false,
  mkUnit 78253890 22 392 6 false,
  mkUnit 18259241 142 4 3 false,
  mkUnit 36518482 104 12 3 false,
  mkUnit 54777723 70 272 5 false,
  mkUnit 109555446 48 110 8 false,
  mkUnit 91296205 12 5796 6 false,
  mkUnit 182592410 32 6 5 false,
  mkUnit 273888615 60 16 8 false,
  mkUnit 547777230 164 6 6 false,
  mkUnit 20387 28 115 11 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk041_checked : ∀ r ∈ unitChunk041, r.check = true := by decide +kernel

noncomputable def unitChunk042 : List UnitRecord := [
  mkUnit 40774 8 108 6 false,
  mkUnit 61161 80 123200 10 false,
  mkUnit 122322 22 130 9 false,
  mkUnit 101935 68 15 6 false,
  mkUnit 203870 48 204 8 false,
  mkUnit 305805 6 552 5 false,
  mkUnit 611610 20 62 4 false,
  mkUnit 142709 40 612 8 false,
  mkUnit 285418 10 1794 7 false,
  mkUnit 428127 6 608 7 true,
  mkUnit 856254 66 300 6 false,
  mkUnit 713545 138 4488 13 false,
  mkUnit 1427090 50 2496 10 false,
  mkUnit 2140635 2 11 3 true,
  mkUnit 4281270 36 138 6 false,
  mkUnit 224257 26 144 9 false,
  mkUnit 448514 12 28 6 false,
  mkUnit 672771 14 241604 10 false,
  mkUnit 1345542 4 40 5 true,
  mkUnit 1121285 112 980 9 false,
  mkUnit 2242570 138 3570 9 false,
  mkUnit 3363855 8 196 8 false,
  mkUnit 6727710 66 20 8 false,
  mkUnit 1569799 20 3 4 false,
  mkUnit 3139598 26 416 8 false,
  mkUnit 4709397 100 60 7 false,
  mkUnit 9418794 2 186 3 true,
  mkUnit 7848995 50 228 9 false,
  mkUnit 15697990 152 78 6 false,
  mkUnit 23546985 26 8 5 false,
  mkUnit 47093970 86 260 6 false,
  mkUnit 265031 28 152 7 false,
  mkUnit 530062 144 3906 6 false,
  mkUnit 795093 68 3060 10 false,
  mkUnit 1590186 66 238 6 false,
  mkUnit 1325155 46 3 3 false,
  mkUnit 2650310 4 44 5 true,
  mkUnit 3975465 54 84 6 false,
  mkUnit 7950930 80 364 8 false,
  mkUnit 1855217 6 992 7 true,
  mkUnit 3710434 30 348 5 false,
  mkUnit 5565651 24 3315 9 false,
  mkUnit 11131302 34 1610 11 false,
  mkUnit 9276085 10 144 6 false,
  mkUnit 18552170 46 2 3 false,
  mkUnit 27828255 74 8 4 false,
  mkUnit 55656510 90 66 4 false,
  mkUnit 2915341 402 437472 14 false,
  mkUnit 5830682 48 32 7 false,
  mkUnit 8746023 54 20 8 false,
  mkUnit 17492046 50 6 5 false,
  mkUnit 14576705 138 9396 10 false,
  mkUnit 29153410 210 6 6 false,
  mkUnit 43730115 22 21 6 false,
  mkUnit 87460230 40 6 3 false,
  mkUnit 20407387 166 12288 11 false,
  mkUnit 40814774 168 58 8 false,
  mkUnit 61222161 270 36 7 false,
  mkUnit 122444322 54 1470 8 false,
  mkUnit 102036935 2 3 3 true,
  mkUnit 204073870 226 6 4 false,
  mkUnit 306110805 210 180 6 false,
  mkUnit 612221610 16 2 3 false,
  mkUnit 346579 58 1344 10 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk042_checked : ∀ r ∈ unitChunk042, r.check = true := by decide +kernel

noncomputable def unitChunk043 : List UnitRecord := [
  mkUnit 693158 30 2 5 false,
  mkUnit 1039737 82 4 5 false,
  mkUnit 2079474 76 110 5 false,
  mkUnit 1732895 28 15 6 false,
  mkUnit 3465790 134 42 6 false,
  mkUnit 5198685 2 16 3 true,
  mkUnit 10397370 114 128 6 false,
  mkUnit 2426053 32 33480 12 false,
  mkUnit 4852106 106 138 6 false,
  mkUnit 7278159 34 715 8 false,
  mkUnit 14556318 92 6 5 false,
  mkUnit 12130265 158 76 7 false,
  mkUnit 24260530 62 7938 8 false,
  mkUnit 36390795 80 2145 6 false,
  mkUnit 72781590 22 120042 13 false,
  mkUnit 3812369 246 5002500 15 false,
  mkUnit 7624738 254 252 8 false,
  mkUnit 11437107 76 399 10 false,
  mkUnit 22874214 62 120 6 false,
  mkUnit 19061845 166 1345500 11 false,
  mkUnit 38123690 32 2 4 false,
  mkUnit 57185535 74 4 3 false,
  mkUnit 114371070 142 6 4 false,
  mkUnit 26686583 108 26136 16 false,
  mkUnit 53373166 280 7038 12 false,
  mkUnit 80059749 34 1276 12 false,
  mkUnit 160119498 4 6 5 true,
  mkUnit 133432915 214 39 5 false,
  mkUnit 266865830 6 630 5 false,
  mkUnit 400298745 10 4 4 false,
  mkUnit 800597490 80 16 6 false,
  mkUnit 4505527 114 483 9 false,
  mkUnit 9011054 120 62 6 false,
  mkUnit 13516581 88 108 5 false,
  mkUnit 27033162 86 10 5 false,
  mkUnit 22527635 138 11 4 false,
  mkUnit 45055270 274 1890 9 false,
  mkUnit 67582905 76 48 6 false,
  mkUnit 135165810 134 2 3 false,
  mkUnit 31538689 282 12 4 false,
  mkUnit 63077378 122 22 5 false,
  mkUnit 94616067 108 92 7 false,
  mkUnit 189232134 102 150 5 false,
  mkUnit 157693445 74 109440 18 false,
  mkUnit 315386890 340 6 3 false,
  mkUnit 473080335 24 11 5 false,
  mkUnit 946160670 36 550 12 false,
  mkUnit 49560797 30 56 7 false,
  mkUnit 99121594 392 312 7 false,
  mkUnit 148682391 222 896 10 false,
  mkUnit 297364782 204 12 6 false,
  mkUnit 247803985 146 2220 12 false,
  mkUnit 495607970 206 14 5 false,
  mkUnit 743411955 166 3 5 false,
  mkUnit 1486823910 116 8 5 false,
  mkUnit 346925579 220 1 4 false,
  mkUnit 693851158 452 6 3 false,
  mkUnit 1040776737 294 380 5 false,
  mkUnit 2081553474 308 22 4 false,
  mkUnit 1734627895 386 84 9 false,
  mkUnit 3469255790 82 16 7 false,
  mkUnit 5203883685 466 3318084 19 false,
  mkUnit 10407767370 356 238 8 false,
  mkUnit 24679 16 9 3 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk043_checked : ∀ r ∈ unitChunk043, r.check = true := by decide +kernel

noncomputable def unitChunk044 : List UnitRecord := [
  mkUnit 49358 2 6 3 true,
  mkUnit 74037 34 120 6 false,
  mkUnit 148074 6 260 7 true,
  mkUnit 123395 22 195 11 false,
  mkUnit 246790 20 6 6 false,
  mkUnit 370185 64 6468 9 false,
  mkUnit 740370 22 22 5 false,
  mkUnit 172753 146 48 8 false,
  mkUnit 345506 50 4 5 false,
  mkUnit 518259 30 33 5 false,
  mkUnit 1036518 28 77748 10 false,
  mkUnit 863765 70 181412 15 false,
  mkUnit 1727530 70 6 5 false,
  mkUnit 2591295 4 4 5 true,
  mkUnit 5182590 58 152 8 false,
  mkUnit 271469 44 4 3 false,
  mkUnit 542938 20 30 7 false,
  mkUnit 814407 20 7 4 false,
  mkUnit 1628814 2 4 3 true,
  mkUnit 1357345 158 288 8 false,
  mkUnit 2714690 48 20 9 false,
  mkUnit 4072035 22 12 4 false,
  mkUnit 8144070 108 198 11 false,
  mkUnit 1900283 30 92 7 false,
  mkUnit 3800566 96 48 5 false,
  mkUnit 5700849 114 7752 10 false,
  mkUnit 11401698 78 14520 12 false,
  mkUnit 9501415 64 189 9 false,
  mkUnit 19002830 98 2 3 false,
  mkUnit 28504245 52 312 8 false,
  mkUnit 57008490 52 4 5 false,
  mkUnit 320827 54 5445 10 false,
  mkUnit 641654 32 10 3 false,
  mkUnit 962481 60 68 6 false,
  mkUnit 1924962 58 28 5 false,
  mkUnit 1604135 62 5460 12 false,
  mkUnit 3208270 186 2046 8 false,
  mkUnit 4812405 86 3423420 17 false,
  mkUnit 9624810 30 14 7 false,
  mkUnit 2245789 218 9900 13 false,
  mkUnit 4491578 72 204 5 false,
  mkUnit 6737367 50 4 6 false,
  mkUnit 13474734 8 190 9 true,
  mkUnit 11228945 36 12 4 false,
  mkUnit 22457890 148 186 5 false,
  mkUnit 33686835 74 4 3 false,
  mkUnit 67373670 60 594 9 false,
  mkUnit 3529097 48 304 11 false,
  mkUnit 7058194 84 294 10 false,
  mkUnit 10587291 6 85 7 true,
  mkUnit 21174582 108 30 7 false,
  mkUnit 17645485 306 252 10 false,
  mkUnit 35290970 66 12 8 false,
  mkUnit 52936455 90 18241 9 false,
  mkUnit 105872910 50 114 8 false,
  mkUnit 24703679 102 38280 12 false,
  mkUnit 49407358 270 2004504 14 false,
  mkUnit 74111037 10 224 8 false,
  mkUnit 148222074 232 10 6 false,
  mkUnit 123518395 222 312 9 false,
  mkUnit 247036790 18 580 7 false,
  mkUnit 370555185 52 36 7 false,
  mkUnit 741110370 42 28 5 false,
  mkUnit 419543 44 20 8 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk044_checked : ∀ r ∈ unitChunk044, r.check = true := by decide +kernel

noncomputable def unitChunk045 : List UnitRecord := [
  mkUnit 839086 138 80262 9 false,
  mkUnit 1258629 46 252 8 false,
  mkUnit 2517258 46 8 6 false,
  mkUnit 2097715 14 60 7 false,
  mkUnit 4195430 18 1178 9 false,
  mkUnit 6293145 134 42504 12 false,
  mkUnit 12586290 20 832 11 false,
  mkUnit 2936801 168 1092 9 false,
  mkUnit 5873602 126 22572 13 false,
  mkUnit 8810403 52 5 4 false,
  mkUnit 17620806 60 2 4 false,
  mkUnit 14684005 262 1980 6 false,
  mkUnit 29368010 114 1250 8 false,
  mkUnit 44052015 54 104 6 false,
  mkUnit 88104030 152 22344 11 false,
  mkUnit 4614973 58 12 4 false,
  mkUnit 9229946 34 1560 9 false,
  mkUnit 13844919 142 7 4 false,
  mkUnit 27689838 138 238 9 false,
  mkUnit 23074865 164 108 10 false,
  mkUnit 46149730 242 294 12 false,
  mkUnit 69224595 52 3 3 false,
  mkUnit 138449190 68 46 6 false,
  mkUnit 32304811 300 9 6 false,
  mkUnit 64609622 136 4 3 false,
  mkUnit 96914433 182 12 5 false,
  mkUnit 193828866 110 6 4 false,
  mkUnit 161524055 138 31 7 false,
  mkUnit 323048110 312 4278 12 false,
  mkUnit 484572165 6 36 4 false,
  mkUnit 969144330 214 38 4 false,
  mkUnit 5454059 16 3 5 false,
  mkUnit 10908118 258 18 6 false,
  mkUnit 16362177 140 140 4 false,
  mkUnit 32724354 142 20 5 false,
  mkUnit 27270295 156 3 3 false,
  mkUnit 54540590 144 1302 6 false,
  mkUnit 81810885 92 8 4 false,
  mkUnit 163621770 234 10 4 false,
  mkUnit 38178413 204 3456000 17 false,
  mkUnit 76356826 414 30 6 false,
  mkUnit 114535239 174 2048 12 false,
  mkUnit 229070478 80 90 5 false,
  mkUnit 190892065 550 96 8 false,
  mkUnit 381784130 68 22 6 false,
  mkUnit 572676195 164 7436 9 false,
  mkUnit 1145352390 88 42 4 false,
  mkUnit 59994649 916 24 8 false,
  mkUnit 119989298 246 54 6 false,
  mkUnit 179983947 106 5 5 false,
  mkUnit 359967894 254 300 10 false,
  mkUnit 299973245 88 588 12 false,
  mkUnit 599946490 480 378 9 false,
  mkUnit 899919735 24 65 6 false,
  mkUnit 1799839470 104 2 5 false,
  mkUnit 419962543 4 81 5 true,
  mkUnit 839925086 138 26 6 false,
  mkUnit 1259887629 710 161280 13 false,
  mkUnit 2519775258 254 120 6 false,
  mkUnit 2099812715 72 3 5 false,
  mkUnit 4199625430 558 144 6 false,
  mkUnit 6299438145 132 124 4 false,
  mkUnit 12598876290 112 98 9 false,
  mkUnit 468901 90 12 5 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk045_checked : ∀ r ∈ unitChunk045, r.check = true := by decide +kernel

noncomputable def unitChunk046 : List UnitRecord := [
  mkUnit 937802 14 168 6 false,
  mkUnit 1406703 26 176 6 false,
  mkUnit 2813406 82 238 8 false,
  mkUnit 2344505 146 6160 12 false,
  mkUnit 4689010 202 744 9 false,
  mkUnit 7033515 26 136 6 false,
  mkUnit 14067030 64 374 10 false,
  mkUnit 3282307 84 567 7 false,
  mkUnit 6564614 10 3720 11 true,
  mkUnit 9846921 146 238280 11 false,
  mkUnit 19693842 128 1040 9 false,
  mkUnit 16411535 68 25 5 false,
  mkUnit 32823070 182 72 4 false,
  mkUnit 49234605 24 118404 10 false,
  mkUnit 98469210 136 1058 6 false,
  mkUnit 5157911 120 609 7 false,
  mkUnit 10315822 234 702 13 false,
  mkUnit 15473733 10 12600 7 false,
  mkUnit 30947466 20 186354 12 false,
  mkUnit 25789555 224 21 5 false,
  mkUnit 51579110 120 6 4 false,
  mkUnit 77368665 8 740 6 false,
  mkUnit 154737330 144 1856 9 false,
  mkUnit 36105377 6 40 7 true,
  mkUnit 72210754 316 30 6 false,
  mkUnit 108316131 82 6200 10 false,
  mkUnit 216632262 76 16224 14 false,
  mkUnit 180526885 454 3420 5 false,
  mkUnit 361053770 230 2 4 false,
  mkUnit 541580655 156 26877 15 false,
  mkUnit 1083161310 44 640 8 false,
  mkUnit 6095713 162 30420 10 false,
  mkUnit 12191426 232 6 7 false,
  mkUnit 18287139 46 280 8 false,
  mkUnit 36574278 130 418880 13 false,
  mkUnit 30478565 166 396 10 false,
  mkUnit 60957130 310 1044 8 false,
  mkUnit 91435695 108 128 5 false,
  mkUnit 182871390 40 42 4 false,
  mkUnit 42669991 418 3 3 false,
  mkUnit 85339982 132 640 7 false,
  mkUnit 128009973 114 4080 10 false,
  mkUnit 256019946 234 2 5 false,
  mkUnit 213349955 50 12 5 false,
  mkUnit 426699910 14 6 6 false,
  mkUnit 640049865 318 1932 8 false,
  mkUnit 1280099730 210 6 4 false,
  mkUnit 67052843 174 825 13 false,
  mkUnit 134105686 10 18 5 false,
  mkUnit 201158529 308 2340 10 false,
  mkUnit 402317058 176 2 4 false,
  mkUnit 335264215 290 1609356 8 false,
  mkUnit 670528430 58 2 5 false,
  mkUnit 1005792645 280 252 7 false,
  mkUnit 2011585290 74 50 6 false,
  mkUnit 469369901 226 180 8 false,
  mkUnit 938739802 390 96 6 false,
  mkUnit 1408109703 246 20 7 false,
  mkUnit 2816219406 494 116 7 false,
  mkUnit 2346849505 920 33480 15 false,
  mkUnit 4693699010 374 24 7 false,
  mkUnit 7040548515 58 3885 6 false,
  mkUnit 14081097030 60 10 6 false,
  mkUnit 7971317 62 1288 11 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk046_checked : ∀ r ∈ unitChunk046, r.check = true := by decide +kernel

noncomputable def unitChunk047 : List UnitRecord := [
  mkUnit 15942634 434 9702 12 false,
  mkUnit 23913951 32 1 3 false,
  mkUnit 47827902 130 10 6 false,
  mkUnit 39856585 352 36 7 false,
  mkUnit 79713170 38 736 8 false,
  mkUnit 119569755 154 1 4 false,
  mkUnit 239139510 268 16422 11 false,
  mkUnit 55799219 8 9 6 false,
  mkUnit 111598438 148 150 5 false,
  mkUnit 167397657 252 12936 13 false,
  mkUnit 334795314 288 150 9 false,
  mkUnit 278996095 400 57 6 false,
  mkUnit 557992190 72 62 5 false,
  mkUnit 836988285 168 4 6 false,
  mkUnit 1673976570 214 1566 11 false,
  mkUnit 87684487 26 2772 6 false,
  mkUnit 175368974 432 14 7 false,
  mkUnit 263053461 362 420 6 false,
  mkUnit 526106922 230 2 3 false,
  mkUnit 438422435 42 9 5 false,
  mkUnit 876844870 192 990 11 false,
  mkUnit 1315267305 566 8 7 false,
  mkUnit 2630534610 16 648 10 false,
  mkUnit 613791409 1350 1260 11 false,
  mkUnit 1227582818 260 4 4 false,
  mkUnit 1841374227 70 80 6 false,
  mkUnit 3682748454 506 170 9 false,
  mkUnit 3068957045 126 28 5 false,
  mkUnit 6137914090 766 306 8 false,
  mkUnit 9206871135 294 1080 10 false,
  mkUnit 18413742270 426 6 4 false,
  mkUnit 103627121 422 8932 9 false,
  mkUnit 207254242 52 888 6 false,
  mkUnit 310881363 218 805 8 false,
  mkUnit 621762726 82 4 3 false,
  mkUnit 518135605 502 38808 12 false,
  mkUnit 1036271210 342 2 3 false,
  mkUnit 1554406815 224 4 4 false,
  mkUnit 3108813630 314 110 9 false,
  mkUnit 725389847 110 60 4 false,
  mkUnit 1450779694 944 2178 6 false,
  mkUnit 2176169541 222 280 6 false,
  mkUnit 4352339082 218 210 8 false,
  mkUnit 3626949235 488 3 3 false,
  mkUnit 7253898470 74 264 8 false,
  mkUnit 10880847705 598 24 5 false,
  mkUnit 21761695410 262 2 4 false,
  mkUnit 1139898331 714 324 10 false,
  mkUnit 2279796662 390 8 5 false,
  mkUnit 3419694993 782 644 8 false,
  mkUnit 6839389986 746 10 7 false,
  mkUnit 5699491655 414 308 7 false,
  mkUnit 11398983310 70 168 5 false,
  mkUnit 17098474965 744 1044 9 false,
  mkUnit 34196949930 278 2 3 false,
  mkUnit 7979288317 1534 39060 14 false,
  mkUnit 15958576634 398 96 7 false,
  mkUnit 23937864951 600 29 6 false,
  mkUnit 47875729902 520 1280 10 false,
  mkUnit 39896441585 506 552 7 false,
  mkUnit 79792883170 354 1920 6 false,
  mkUnit 119689324755 52 32 6 false,
  mkUnit 239378649510 314 12 6 false,
  mkUnit 1147 24 278945403 25 true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk047_checked : ∀ r ∈ unitChunk047, r.check = true := by decide +kernel

noncomputable def unitChunk048 : List UnitRecord := [
  mkUnit 2294 14 2 4 false,
  mkUnit 3441 38 12 6 false,
  mkUnit 6882 10 190 8 false,
  mkUnit 5735 16 3549 10 false,
  mkUnit 11470 26 6 3 false,
  mkUnit 17205 16 5148 6 false,
  mkUnit 34410 2 2 3 true,
  mkUnit 8029 64 108 9 false,
  mkUnit 16058 16 486 10 false,
  mkUnit 24087 2 5 3 true,
  mkUnit 48174 42 8 4 false,
  mkUnit 40145 36 1292 10 false,
  mkUnit 80290 46 1218 8 false,
  mkUnit 120435 10 21 3 false,
  mkUnit 240870 14 242 10 false,
  mkUnit 12617 22 2052 10 false,
  mkUnit 25234 58 42 7 false,
  mkUnit 37851 14 2100 9 false,
  mkUnit 75702 32 216108 14 false,
  mkUnit 63085 6 12 5 false,
  mkUnit 126170 6 240 7 true,
  mkUnit 189255 2 29 3 true,
  mkUnit 378510 6 26 5 false,
  mkUnit 88319 34 57 6 false,
  mkUnit 176638 42 7128 11 false,
  mkUnit 264957 14 16 6 false,
  mkUnit 529914 40 6630 9 false,
  mkUnit 441595 22 1500 8 false,
  mkUnit 883190 44 6 6 false,
  mkUnit 1324785 50 36 4 false,
  mkUnit 2649570 4 4 5 true,
  mkUnit 14911 38 9 4 false,
  mkUnit 29822 6 42 7 true,
  mkUnit 44733 6 12 5 false,
  mkUnit 89466 10 60 6 false,
  mkUnit 74555 2 21 3 true,
  mkUnit 149110 48 204 8 false,
  mkUnit 223665 14 90440 15 true,
  mkUnit 447330 58 11662 16 false,
  mkUnit 104377 82 26220 14 false,
  mkUnit 208754 46 462 11 false,
  mkUnit 313131 24 77 11 false,
  mkUnit 626262 42 48 9 false,
  mkUnit 521885 18 25500 13 false,
  mkUnit 1043770 82 816 11 false,
  mkUnit 1565655 6 88 7 true,
  mkUnit 3131310 34 18 6 false,
  mkUnit 164021 6 812 6 false,
  mkUnit 328042 114 48720 12 false,
  mkUnit 492063 34 5 4 false,
  mkUnit 984126 2 32 3 true,
  mkUnit 820105 116 45084 10 false,
  mkUnit 1640210 50 18 7 false,
  mkUnit 2460315 16 13 7 false,
  mkUnit 4920630 54 70 4 false,
  mkUnit 1148147 30 56576 14 false,
  mkUnit 2296294 142 2046 10 false,
  mkUnit 3444441 10 1900 11 true,
  mkUnit 6888882 6 6 5 false,
  mkUnit 5740735 86 3 4 false,
  mkUnit 11481470 64 38 5 false,
  mkUnit 17222205 60 1176 9 false,
  mkUnit 34444410 76 36 7 false,
  mkUnit 19499 38 5 6 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk048_checked : ∀ r ∈ unitChunk048, r.check = true := by decide +kernel

noncomputable def unitChunk049 : List UnitRecord := [
  mkUnit 38998 66 54 6 false,
  mkUnit 58497 40 1760 8 false,
  mkUnit 116994 32 4 3 false,
  mkUnit 97495 26 276 6 false,
  mkUnit 194990 26 22 7 false,
  mkUnit 292485 30 84 7 false,
  mkUnit 584970 4 6 5 true,
  mkUnit 136493 50 2420 10 false,
  mkUnit 272986 86 174 7 false,
  mkUnit 409479 12 95 9 false,
  mkUnit 818958 26 2 4 false,
  mkUnit 682465 14 8112 10 false,
  mkUnit 1364930 14 232 8 false,
  mkUnit 2047395 44 363 9 false,
  mkUnit 4094790 44 5016 10 false,
  mkUnit 214489 212 2184 10 false,
  mkUnit 428978 46 276 8 false,
  mkUnit 643467 12 832 5 false,
  mkUnit 1286934 28 64 7 false,
  mkUnit 1072445 92 11771032 23 false,
  mkUnit 2144890 96 114 8 false,
  mkUnit 3217335 38 51 7 false,
  mkUnit 6434670 70 4 6 false,
  mkUnit 1501423 38 3 4 false,
  mkUnit 3002846 32 4840 10 false,
  mkUnit 4504269 26 66120 8 false,
  mkUnit 9008538 88 256 10 false,
  mkUnit 7507115 44 21 5 false,
  mkUnit 15014230 44 546 8 false,
  mkUnit 22521345 78 700 8 false,
  mkUnit 45042690 114 10 6 false,
  mkUnit 253487 28 1540 8 false,
  mkUnit 506974 130 5130 7 false,
  mkUnit 760461 50 8 3 false,
  mkUnit 1520922 22 1472 11 false,
  mkUnit 1267435 94 21 5 false,
  mkUnit 2534870 76 418 8 false,
  mkUnit 3802305 4 20 5 true,
  mkUnit 7604610 66 98 10 false,
  mkUnit 1774409 82 4 3 false,
  mkUnit 3548818 154 90 8 false,
  mkUnit 5323227 42 185 10 false,
  mkUnit 10646454 100 800 8 false,
  mkUnit 8872045 30 9072 10 false,
  mkUnit 17744090 42 864 10 false,
  mkUnit 26616135 28 9 3 false,
  mkUnit 53232270 90 2 3 false,
  mkUnit 2788357 176 190080 17 false,
  mkUnit 5576714 44 26 5 false,
  mkUnit 8365071 22 196 5 false,
  mkUnit 16730142 78 2 3 false,
  mkUnit 13941785 108 2584 10 false,
  mkUnit 27883570 12 10920 9 false,
  mkUnit 41825355 86 19 5 false,
  mkUnit 83650710 120 56 4 false,
  mkUnit 19518499 96 960 8 false,
  mkUnit 39036998 108 8 4 false,
  mkUnit 58555497 72 80 7 false,
  mkUnit 117110994 60 2 4 false,
  mkUnit 97592495 82 6460 9 false,
  mkUnit 195184990 32 18 5 false,
  mkUnit 292777485 198 23940 12 false,
  mkUnit 585554970 146 10 4 false,
  mkUnit 21793 90 276 9 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk049_checked : ∀ r ∈ unitChunk049, r.check = true := by decide +kernel

noncomputable def unitChunk050 : List UnitRecord := [
  mkUnit 43586 60 5152 10 false,
  mkUnit 65379 18 56 7 false,
  mkUnit 130758 30 41990 13 false,
  mkUnit 108965 30 55692 10 false,
  mkUnit 217930 52 6 6 false,
  mkUnit 326895 46 84 6 false,
  mkUnit 653790 44 32 7 false,
  mkUnit 152551 8 45 9 true,
  mkUnit 305102 8 308 9 true,
  mkUnit 457653 6 44 5 false,
  mkUnit 915306 48 234 9 false,
  mkUnit 762755 32 2096640 15 false,
  mkUnit 1525510 96 2376 6 false,
  mkUnit 2288265 34 748 9 false,
  mkUnit 4576530 42 98 8 false,
  mkUnit 239723 12 65 8 false,
  mkUnit 479446 26 30 8 false,
  mkUnit 719169 84 320 6 false,
  mkUnit 1438338 48 704 8 false,
  mkUnit 1198615 70 153 7 false,
  mkUnit 2397230 74 2 3 false,
  mkUnit 3595845 28 5096 10 false,
  mkUnit 7191690 20 10 6 false,
  mkUnit 1678061 10 20 6 false,
  mkUnit 3356122 134 5616 11 false,
  mkUnit 5034183 42 11 6 false,
  mkUnit 10068366 34 10 3 false,
  mkUnit 8390305 246 48 7 false,
  mkUnit 16780610 6 70 7 true,
  mkUnit 25170915 12 1 3 false,
  mkUnit 50341830 18 4 3 false,
  mkUnit 283309 30 3672 11 false,
  mkUnit 566618 44 68 8 false,
  mkUnit 849927 8 552 9 true,
  mkUnit 1699854 82 3990 12 false,
  mkUnit 1416545 42 92 6 false,
  mkUnit 2833090 56 12 6 false,
  mkUnit 4249635 4 28 5 true,
  mkUnit 8499270 24 42 7 false,
  mkUnit 1983163 42 396 7 false,
  mkUnit 3966326 116 6 5 false,
  mkUnit 5949489 26 112 7 false,
  mkUnit 11898978 84 2208 10 false,
  mkUnit 9915815 10 620 7 false,
  mkUnit 19831630 222 38148 11 false,
  mkUnit 29747445 36 60 6 false,
  mkUnit 59494890 122 2 3 false,
  mkUnit 3116399 66 5488 7 false,
  mkUnit 6232798 108 78 9 false,
  mkUnit 9349197 144 37800 17 false,
  mkUnit 18698394 50 1870 8 false,
  mkUnit 15581995 164 9 5 false,
  mkUnit 31163990 132 90 6 false,
  mkUnit 46745985 10 232 7 false,
  mkUnit 93491970 116 72 4 false,
  mkUnit 21814793 218 8 7 false,
  mkUnit 43629586 380 1836 8 false,
  mkUnit 65444379 128 115 9 false,
  mkUnit 130888758 32 1122 9 false,
  mkUnit 109073965 152 33581664 16 false,
  mkUnit 218147930 142 14 6 false,
  mkUnit 327221895 108 884 11 false,
  mkUnit 654443790 146 41990 8 false,
  mkUnit 370481 118 348 9 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk050_checked : ∀ r ∈ unitChunk050, r.check = true := by decide +kernel

noncomputable def unitChunk051 : List UnitRecord := [
  mkUnit 740962 86 4116 12 false,
  mkUnit 1111443 2 4 3 true,
  mkUnit 2222886 28 2000 10 false,
  mkUnit 1852405 294 22932 10 false,
  mkUnit 3704810 78 54 10 false,
  mkUnit 5557215 34 3179 10 false,
  mkUnit 11114430 78 2 4 false,
  mkUnit 2593367 54 13 6 false,
  mkUnit 5186734 206 4111296 15 false,
  mkUnit 7780101 200 5768100 16 false,
  mkUnit 15560202 54 10 6 false,
  mkUnit 12966835 14 660 9 false,
  mkUnit 25933670 98 290 7 false,
  mkUnit 38900505 130 140 4 false,
  mkUnit 77801010 114 2 4 false,
  mkUnit 4075291 32 15 7 false,
  mkUnit 8150582 26 756 7 false,
  mkUnit 12225873 208 52 8 false,
  mkUnit 24451746 192 168070 18 false,
  mkUnit 20376455 70 69 5 false,
  mkUnit 40752910 54 72 5 false,
  mkUnit 61129365 86 24012 14 false,
  mkUnit 122258730 32 32 5 false,
  mkUnit 28527037 252 5400 9 false,
  mkUnit 57054074 10 270 8 false,
  mkUnit 85581111 120 208 4 false,
  mkUnit 171162222 68 2 4 false,
  mkUnit 142635185 62 12 4 false,
  mkUnit 285270370 140 11220 9 false,
  mkUnit 427905555 116 29 5 false,
  mkUnit 855811110 54 1334 7 false,
  mkUnit 4816253 122 19040 11 false,
  mkUnit 9632506 312 1176 10 false,
  mkUnit 14448759 60 5049 11 false,
  mkUnit 28897518 100 10 6 false,
  mkUnit 24081265 266 168 6 false,
  mkUnit 48162530 150 238 6 false,
  mkUnit 72243795 114 8232 14 false,
  mkUnit 144487590 66 10 6 false,
  mkUnit 33713771 158 2500 12 false,
  mkUnit 67427542 234 6 5 false,
  mkUnit 101141313 272 884 9 false,
  mkUnit 202282626 226 1050 12 false,
  mkUnit 168568855 18 9 5 false,
  mkUnit 337137710 18 620194 11 false,
  mkUnit 505706565 158 4620 10 false,
  mkUnit 1011413130 222 20 8 false,
  mkUnit 52978783 168 21 6 false,
  mkUnit 105957566 140 154 8 false,
  mkUnit 158936349 30 125736 9 false,
  mkUnit 317872698 42 72 6 false,
  mkUnit 264893915 118 4060 13 false,
  mkUnit 529787830 366 12 4 false,
  mkUnit 794681745 322 28 5 false,
  mkUnit 1589363490 252 2 4 false,
  mkUnit 370851481 782 60 5 false,
  mkUnit 741702962 76 966 9 false,
  mkUnit 1112554443 16 5 4 false,
  mkUnit 2225108886 384 8 3 false,
  mkUnit 1854257405 444 36 4 false,
  mkUnit 3708514810 580 6 6 false,
  mkUnit 5562772215 238 8 4 false,
  mkUnit 11125544430 18 14 6 false,
  mkUnit 26381 70 16 6 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk051_checked : ∀ r ∈ unitChunk051, r.check = true := by decide +kernel

noncomputable def unitChunk052 : List UnitRecord := [
  mkUnit 52762 38 264 6 false,
  mkUnit 79143 28 55 5 false,
  mkUnit 158286 22 10 6 false,
  mkUnit 131905 146 108 6 false,
  mkUnit 263810 34 2 5 false,
  mkUnit 395715 2 17 3 true,
  mkUnit 791430 44 9548 12 false,
  mkUnit 184667 30 255 9 false,
  mkUnit 369334 42 270 8 false,
  mkUnit 554001 66 216 6 false,
  mkUnit 1108002 58 10 8 false,
  mkUnit 923335 58 36 6 false,
  mkUnit 1846670 52 6 4 false,
  mkUnit 2770005 8 164736 8 false,
  mkUnit 5540010 34 2 4 false,
  mkUnit 290191 46 15 7 false,
  mkUnit 580382 22 6 6 false,
  mkUnit 870573 70 1749300 13 false,
  mkUnit 1741146 102 140 8 false,
  mkUnit 1450955 10 9 7 false,
  mkUnit 2901910 104 468 4 false,
  mkUnit 4352865 98 45012 13 false,
  mkUnit 8705730 14 190 9 false,
  mkUnit 2031337 204 720 4 false,
  mkUnit 4062674 76 240 11 false,
  mkUnit 6094011 68 5 7 false,
  mkUnit 12188022 68 34 5 false,
  mkUnit 10156685 128 1856 8 false,
  mkUnit 20313370 30 6 3 false,
  mkUnit 30470055 4 32 5 true,
  mkUnit 60940110 90 42 7 false,
  mkUnit 342953 72 4 6 false,
  mkUnit 685906 32 168 6 false,
  mkUnit 1028859 42 5 4 false,
  mkUnit 2057718 12 32 5 false,
  mkUnit 1714765 42 4356 9 false,
  mkUnit 3429530 66 1044 9 false,
  mkUnit 5144295 34 1044 10 false,
  mkUnit 10288590 26 2 5 false,
  mkUnit 2400671 34 68 9 false,
  mkUnit 4801342 156 6 4 false,
  mkUnit 7202013 44 464 10 false,
  mkUnit 14404026 46 22 7 false,
  mkUnit 12003355 20 1999200 21 true,
  mkUnit 24006710 92 168 8 false,
  mkUnit 36010065 184 20 5 false,
  mkUnit 72020130 102 92 6 false,
  mkUnit 3772483 118 555 7 false,
  mkUnit 7544966 196 40 7 false,
  mkUnit 11317449 182 1508 7 false,
  mkUnit 22634898 86 1210 12 false,
  mkUnit 18862415 16 152 6 false,
  mkUnit 37724830 206 114 5 false,
  mkUnit 56587245 248 43092 14 false,
  mkUnit 113174490 58 38 6 false,
  mkUnit 26407381 412 19836 14 false,
  mkUnit 52814762 64 34 7 false,
  mkUnit 79222143 46 9 5 false,
  mkUnit 158444286 122 4 4 false,
  mkUnit 132036905 174 4 6 false,
  mkUnit 264073810 340 684 8 false,
  mkUnit 396110715 136 7 5 false,
  mkUnit 792221430 8 70 6 false,
  mkUnit 448477 36 548100 12 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk052_checked : ∀ r ∈ unitChunk052, r.check = true := by decide +kernel

noncomputable def unitChunk053 : List UnitRecord := [
  mkUnit 896954 44 90 4 false,
  mkUnit 1345431 60 65 8 false,
  mkUnit 2690862 58 162 7 false,
  mkUnit 2242385 78 4 4 false,
  mkUnit 4484770 142 7392 12 false,
  mkUnit 6727155 58 8 5 false,
  mkUnit 13454310 128 4312 8 false,
  mkUnit 3139339 86 12 6 false,
  mkUnit 6278678 34 10032 10 false,
  mkUnit 9418017 106 22724 7 false,
  mkUnit 18836034 2 20 3 true,
  mkUnit 15696695 78 10989 13 false,
  mkUnit 31393390 64 702 7 false,
  mkUnit 47090085 190 216 8 false,
  mkUnit 94180170 20 78 8 false,
  mkUnit 4933247 80 56 5 false,
  mkUnit 9866494 88 12 4 false,
  mkUnit 14799741 38 432 7 false,
  mkUnit 29599482 34 4 5 false,
  mkUnit 24666235 200 3 5 false,
  mkUnit 49332470 28 30 8 false,
  mkUnit 73998705 2 4 3 true,
  mkUnit 147997410 164 16 7 false,
  mkUnit 34532729 320 1900 8 false,
  mkUnit 69065458 188 6 5 false,
  mkUnit 103598187 62 1 3 false,
  mkUnit 207196374 54 130 8 false,
  mkUnit 172663645 456 354312 11 false,
  mkUnit 345327290 64 2088 6 false,
  mkUnit 517990935 74 10212 12 false,
  mkUnit 1035981870 122 2 4 false,
  mkUnit 5830201 452 86640 14 false,
  mkUnit 11660402 12 30 8 false,
  mkUnit 17490603 120 493 8 false,
  mkUnit 34981206 32 20 4 false,
  mkUnit 29151005 6 2508 7 true,
  mkUnit 58302010 108 216 11 false,
  mkUnit 87453015 24 429 9 false,
  mkUnit 174906030 30 4 4 false,
  mkUnit 40811407 64 42240 14 false,
  mkUnit 81622814 48 2420 10 false,
  mkUnit 122434221 6 264 4 false,
  mkUnit 244868442 24 2 3 false,
  mkUnit 204057035 128 7 6 false,
  mkUnit 408114070 4 6 5 true,
  mkUnit 612171105 362 3136 11 false,
  mkUnit 1224342210 250 228 8 false,
  mkUnit 64132211 156 24 5 false,
  mkUnit 128264422 342 4200 13 false,
  mkUnit 192396633 378 32 6 false,
  mkUnit 384793266 374 14 5 false,
  mkUnit 320661055 316 3 3 false,
  mkUnit 641322110 96 290 9 false,
  mkUnit 961983165 308 3360 10 false,
  mkUnit 1923966330 220 8 3 false,
  mkUnit 448925477 328 20 5 false,
  mkUnit 897850954 684 279450 13 false,
  mkUnit 1346776431 332 120 8 false,
  mkUnit 2693552862 288 2000 10 false,
  mkUnit 2244627385 410 65664 9 false,
  mkUnit 4489254770 52 6 4 false,
  mkUnit 6733882155 280 16 5 false,
  mkUnit 13467764310 372 14 6 false,
  mkUnit 501239 50 65 6 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk053_checked : ∀ r ∈ unitChunk053, r.check = true := by decide +kernel

noncomputable def unitChunk054 : List UnitRecord := [
  mkUnit 1002478 90 630 6 false,
  mkUnit 1503717 74 21420 14 false,
  mkUnit 3007434 50 14 4 false,
  mkUnit 2506195 102 2496 11 false,
  mkUnit 5012390 74 638 7 false,
  mkUnit 7518585 152 116 3 false,
  mkUnit 15037170 126 76 7 false,
  mkUnit 3508673 154 36 5 false,
  mkUnit 7017346 238 1728 7 false,
  mkUnit 10526019 132 100 10 false,
  mkUnit 21052038 2 4 3 true,
  mkUnit 17543365 74 132 5 false,
  mkUnit 35086730 56 34 5 false,
  mkUnit 52630095 82 1 4 false,
  mkUnit 105260190 116 638 8 false,
  mkUnit 5513629 646 10584 9 false,
  mkUnit 11027258 110 6 6 false,
  mkUnit 16540887 6 1 3 false,
  mkUnit 33081774 146 2 4 false,
  mkUnit 27568145 154 1276 10 false,
  mkUnit 55136290 104 168 11 false,
  mkUnit 82704435 50 1 3 false,
  mkUnit 165408870 84 34 5 false,
  mkUnit 38595403 176 4095 11 false,
  mkUnit 77190806 38 1080 8 false,
  mkUnit 115786209 6 420 5 false,
  mkUnit 231572418 206 4 5 false,
  mkUnit 192977015 18 120 11 false,
  mkUnit 385954030 134 36 6 false,
  mkUnit 578931045 84 56 4 false,
  mkUnit 1157862090 208 228 8 false,
  mkUnit 6516107 4 3 5 true,
  mkUnit 13032214 244 174 5 false,
  mkUnit 19548321 396 4 5 false,
  mkUnit 39096642 150 246050 13 false,
  mkUnit 32580535 272 3 4 false,
  mkUnit 65161070 158 68 6 false,
  mkUnit 97741605 44 511632 14 false,
  mkUnit 195483210 130 2 5 false,
  mkUnit 45612749 318 150480 17 false,
  mkUnit 91225498 346 38880 12 false,
  mkUnit 136838247 20 2179872 13 false,
  mkUnit 273676494 220 2 3 false,
  mkUnit 228063745 552 480 9 false,
  mkUnit 456127490 4 700 5 true,
  mkUnit 684191235 174 52 4 false,
  mkUnit 1368382470 280 18 6 false,
  mkUnit 71677177 230 228 8 false,
  mkUnit 143354354 242 10 3 false,
  mkUnit 215031531 110 5 4 false,
  mkUnit 430063062 286 46 5 false,
  mkUnit 358385885 226 952 7 false,
  mkUnit 716771770 630 43512 17 false,
  mkUnit 1075157655 218 44 6 false,
  mkUnit 2150315310 152 126 6 false,
  mkUnit 501740239 474 45 9 false,
  mkUnit 1003480478 210 320 6 false,
  mkUnit 1505220717 26 2760 9 false,
  mkUnit 3010441434 212 1160 7 false,
  mkUnit 2508701195 264 33 6 false,
  mkUnit 5017402390 92 144 8 false,
  mkUnit 7526103585 212 4 3 false,
  mkUnit 15052207170 22 4 4 false,
  mkUnit 8521063 74 72 7 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk054_checked : ∀ r ∈ unitChunk054, r.check = true := by decide +kernel

noncomputable def unitChunk055 : List UnitRecord := [
  mkUnit 17042126 42 4356 10 false,
  mkUnit 25563189 42 1848 7 false,
  mkUnit 51126378 12 6 5 false,
  mkUnit 42605315 22 11 7 false,
  mkUnit 85210630 18 714 7 false,
  mkUnit 127815945 124 16 6 false,
  mkUnit 255631890 4 132 5 true,
  mkUnit 59647441 58 12312 12 false,
  mkUnit 119294882 10 182 8 false,
  mkUnit 178942323 68 39 6 false,
  mkUnit 357884646 310 650 9 false,
  mkUnit 298237205 310 8712 12 false,
  mkUnit 596474410 34 66 8 false,
  mkUnit 894711615 84 68 8 false,
  mkUnit 1789423230 130 50 8 false,
  mkUnit 93731693 88 220 8 false,
  mkUnit 187463386 602 131040 12 false,
  mkUnit 281195079 12 7 5 false,
  mkUnit 562390158 142 20 7 false,
  mkUnit 468658465 140 168 8 false,
  mkUnit 937316930 426 6 6 false,
  mkUnit 1405975395 48 7 5 false,
  mkUnit 2811950790 166 152 8 false,
  mkUnit 656121851 294 3 4 false,
  mkUnit 1312243702 708 18 5 false,
  mkUnit 1968365553 476 312 8 false,
  mkUnit 3936731106 238 728 6 false,
  mkUnit 3280609255 28 9 7 false,
  mkUnit 6561218510 348 97014 14 false,
  mkUnit 9841827765 14 11592 9 false,
  mkUnit 19683655530 378 522 7 false,
  mkUnit 110773819 594 84 8 false,
  mkUnit 221547638 124 364 6 false,
  mkUnit 332321457 154 132 8 false,
  mkUnit 664642914 396 1768 8 false,
  mkUnit 553869095 38 3060 11 false,
  mkUnit 1107738190 70 1932 11 false,
  mkUnit 1661607285 60 868 10 false,
  mkUnit 3323214570 488 14 4 false,
  mkUnit 775416733 988 9900 8 false,
  mkUnit 1550833466 500 312 9 false,
  mkUnit 2326250199 222 340340 19 false,
  mkUnit 4652500398 332 950 8 false,
  mkUnit 3877083665 640 20 5 false,
  mkUnit 7754167330 308 6 6 false,
  mkUnit 11631250995 302 55 8 false,
  mkUnit 23262501990 146 8 4 false,
  mkUnit 1218512009 934 400 7 false,
  mkUnit 2437024018 64 114114 12 false,
  mkUnit 3655536027 296 4200 8 false,
  mkUnit 7311072054 560 256036 14 false,
  mkUnit 6092560045 1270 252 9 false,
  mkUnit 12185120090 106 372 9 false,
  mkUnit 18277680135 498 35 5 false,
  mkUnit 36555360270 240 20 8 false,
  mkUnit 8529584063 116 3 5 false,
  mkUnit 17059168126 1582 270 5 false,
  mkUnit 25588752189 154 140 9 false,
  mkUnit 51177504378 578 726 8 false,
  mkUnit 42647920315 992 27 7 false,
  mkUnit 85295840630 702 16 5 false,
  mkUnit 127943760945 610 812 9 false,
  mkUnit 255887521890 776 20 6 false,
  mkUnit 33263 22 3 5 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk055_checked : ∀ r ∈ unitChunk055, r.check = true := by decide +kernel

noncomputable def unitChunk056 : List UnitRecord := [
  mkUnit 66526 22 30 7 false,
  mkUnit 99789 104 762300 14 false,
  mkUnit 199578 38 28 7 false,
  mkUnit 166315 62 63 6 false,
  mkUnit 332630 22 238 7 false,
  mkUnit 498945 8 308 9 true,
  mkUnit 997890 4 18 5 true,
  mkUnit 232841 104 4464 11 false,
  mkUnit 465682 58 6840 12 false,
  mkUnit 698523 40 4 5 false,
  mkUnit 1397046 54 92 6 false,
  mkUnit 1164205 182 27324 11 false,
  mkUnit 2328410 42 7546 11 false,
  mkUnit 3492615 58 4 4 false,
  mkUnit 6985230 12 16 4 false,
  mkUnit 365893 48 84 6 false,
  mkUnit 731786 74 1560 6 false,
  mkUnit 1097679 30 385 9 false,
  mkUnit 2195358 16 2166 10 false,
  mkUnit 1829465 130 3468 14 false,
  mkUnit 3658930 30 360 6 false,
  mkUnit 5488395 28 145 10 false,
  mkUnit 10976790 4 912 5 true,
  mkUnit 2561251 122 600 11 false,
  mkUnit 5122502 72 2 3 false,
  mkUnit 7683753 4 24 5 true,
  mkUnit 15367506 74 26 4 false,
  mkUnit 12806255 34 204 10 false,
  mkUnit 25612510 20 228 9 false,
  mkUnit 38418765 10 4 4 false,
  mkUnit 76837530 128 8 6 false,
  mkUnit 432419 16 7 6 false,
  mkUnit 864838 4 30 5 true,
  mkUnit 1297257 70 228 8 false,
  mkUnit 2594514 30 1330 7 false,
  mkUnit 2162095 8 999 9 true,
  mkUnit 4324190 78 90 6 false,
  mkUnit 6486285 22 924 8 false,
  mkUnit 12972570 114 836 11 false,
  mkUnit 3026933 114 100 9 false,
  mkUnit 6053866 310 30 6 false,
  mkUnit 9080799 102 51 6 false,
  mkUnit 18161598 44 308 8 false,
  mkUnit 15134665 246 408 5 false,
  mkUnit 30269330 94 266 8 false,
  mkUnit 45403995 78 4 4 false,
  mkUnit 90807990 140 25872 9 false,
  mkUnit 4756609 568 684 8 false,
  mkUnit 9513218 12 2 4 false,
  mkUnit 14269827 42 4524 12 false,
  mkUnit 28539654 52 510 8 false,
  mkUnit 23783045 180 1840 10 false,
  mkUnit 47566090 62 12 6 false,
  mkUnit 71349135 52 9 5 false,
  mkUnit 142698270 94 60 8 false,
  mkUnit 33296263 42 171 7 false,
  mkUnit 66592526 92 14256 13 false,
  mkUnit 99888789 294 660 8 false,
  mkUnit 199777578 158 1276 12 false,
  mkUnit 166481315 134 77 8 false,
  mkUnit 332962630 50 1566 10 false,
  mkUnit 499443945 232 3400 10 false,
  mkUnit 998887890 192 14 4 false,
  mkUnit 565471 108 84 6 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk056_checked : ∀ r ∈ unitChunk056, r.check = true := by decide +kernel

noncomputable def unitChunk057 : List UnitRecord := [
  mkUnit 1130942 66 6732 12 false,
  mkUnit 1696413 40 8 4 false,
  mkUnit 3392826 24 130 7 false,
  mkUnit 2827355 18 847 8 false,
  mkUnit 5654710 130 1938 6 false,
  mkUnit 8482065 204 48 6 false,
  mkUnit 16964130 106 434 8 false,
  mkUnit 3958297 22 7500 13 false,
  mkUnit 7916594 12 90 8 false,
  mkUnit 11874891 102 175 4 false,
  mkUnit 23749782 110 2 4 false,
  mkUnit 19791485 166 396 8 false,
  mkUnit 39582970 238 234 4 false,
  mkUnit 59374455 44 56 6 false,
  mkUnit 118748910 120 2 3 false,
  mkUnit 6220181 176 14112 6 false,
  mkUnit 12440362 256 49686 10 false,
  mkUnit 18660543 18 36 8 false,
  mkUnit 37321086 28 96 5 false,
  mkUnit 31100905 318 48 7 false,
  mkUnit 62201810 146 798 7 false,
  mkUnit 93302715 162 408 4 false,
  mkUnit 186605430 208 2254 13 false,
  mkUnit 43541267 100 23 8 false,
  mkUnit 87082534 478 600 8 false,
  mkUnit 130623801 406 20 5 false,
  mkUnit 261247602 66 518 9 false,
  mkUnit 217706335 134 21 6 false,
  mkUnit 435412670 264 124 8 false,
  mkUnit 653119005 44 12 4 false,
  mkUnit 1306238010 244 104 8 false,
  mkUnit 7351123 132 5100 10 false,
  mkUnit 14702246 176 162 8 false,
  mkUnit 22053369 334 40 5 false,
  mkUnit 44106738 204 84 7 false,
  mkUnit 36755615 124 161169723 25 false,
  mkUnit 73511230 16 168 10 false,
  mkUnit 110266845 224 39744 13 false,
  mkUnit 220533690 174 2 4 false,
  mkUnit 51457861 644 2880 10 false,
  mkUnit 102915722 8 88 9 true,
  mkUnit 154373583 128 15 7 false,
  mkUnit 308747166 242 13616 11 false,
  mkUnit 257289305 130 15000 10 false,
  mkUnit 514578610 188 60 5 false,
  mkUnit 771867915 188 1 4 false,
  mkUnit 1543735830 122 13566 11 false,
  mkUnit 80862353 44 2072 8 false,
  mkUnit 161724706 424 12 5 false,
  mkUnit 242587059 260 8 5 false,
  mkUnit 485174118 244 4522 9 false,
  mkUnit 404311765 1086 1680588 17 false,
  mkUnit 808623530 322 4180 12 false,
  mkUnit 1212935295 106 1 3 false,
  mkUnit 2425870590 280 836 9 false,
  mkUnit 566036471 40 225 8 false,
  mkUnit 1132072942 70 12 5 false,
  mkUnit 1698109413 472 17640 12 false,
  mkUnit 3396218826 474 110 6 false,
  mkUnit 2830182355 252 21 5 false,
  mkUnit 5660364710 66 1064 9 false,
  mkUnit 8490547065 214 384 5 false,
  mkUnit 16981094130 200 2 5 false,
  mkUnit 631997 18 12152 11 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk057_checked : ∀ r ∈ unitChunk057, r.check = true := by decide +kernel

noncomputable def unitChunk058 : List UnitRecord := [
  mkUnit 1263994 264 13343616 17 false,
  mkUnit 1895991 64 140 6 false,
  mkUnit 3791982 62 2240 7 false,
  mkUnit 3159985 72 108 9 false,
  mkUnit 6319970 14 96866 9 false,
  mkUnit 9479955 28 572 8 false,
  mkUnit 18959910 12 34 6 false,
  mkUnit 4423979 42 12420 7 false,
  mkUnit 8847958 156 36 7 false,
  mkUnit 13271937 64 20 5 false,
  mkUnit 26543874 46 1118260 20 false,
  mkUnit 22119895 138 4032 10 false,
  mkUnit 44239790 162 52 6 false,
  mkUnit 66359685 20 92 6 false,
  mkUnit 132719370 182 4 5 false,
  mkUnit 6951967 214 216 11 false,
  mkUnit 13903934 20 434 9 false,
  mkUnit 20855901 84 48 7 false,
  mkUnit 41711802 48 986 8 false,
  mkUnit 34759835 106 36 6 false,
  mkUnit 69519670 294 6 5 false,
  mkUnit 104279505 104 7616 10 false,
  mkUnit 208559010 98 2 5 false,
  mkUnit 48663769 598 768 7 false,
  mkUnit 97327538 196 14 4 false,
  mkUnit 145991307 142 13 5 false,
  mkUnit 291982614 388 28 4 false,
  mkUnit 243318845 90 1444 9 false,
  mkUnit 486637690 432 270 8 false,
  mkUnit 729956535 54 1 4 false,
  mkUnit 1459913070 196 42 6 false,
  mkUnit 8215961 176 420 8 false,
  mkUnit 16431922 128 180 10 false,
  mkUnit 24647883 136 23100 12 false,
  mkUnit 49295766 320 374 7 false,
  mkUnit 41079805 168 588 6 false,
  mkUnit 82159610 38 6 4 false,
  mkUnit 123239415 12 352 8 false,
  mkUnit 246478830 174 93670 16 false,
  mkUnit 57511727 36 252 9 false,
  mkUnit 115023454 438 264 9 false,
  mkUnit 172535181 28 8 5 false,
  mkUnit 345070362 162 1102 9 false,
  mkUnit 287558635 308 12 6 false,
  mkUnit 575117270 116 78 9 false,
  mkUnit 862675905 48 20 5 false,
  mkUnit 1725351810 238 116 10 false,
  mkUnit 90375571 92 828 13 false,
  mkUnit 180751142 84 198 7 false,
  mkUnit 271126713 352 68 6 false,
  mkUnit 542253426 368 80 5 false,
  mkUnit 451877855 134 7 6 false,
  mkUnit 903755710 302 1014 8 false,
  mkUnit 1355633565 16 4 4 false,
  mkUnit 2711267130 140 24 6 false,
  mkUnit 632628997 740 12240 11 false,
  mkUnit 1265257994 64 170 7 false,
  mkUnit 1897886991 408 51 7 false,
  mkUnit 3795773982 308 100602 11 false,
  mkUnit 3163144985 550 4 4 false,
  mkUnit 6326289970 858 1404 9 false,
  mkUnit 9489434955 142 9 6 false,
  mkUnit 18978869910 76 114 9 false,
  mkUnit 10743949 142 2208 8 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk058_checked : ∀ r ∈ unitChunk058, r.check = true := by decide +kernel

noncomputable def unitChunk059 : List UnitRecord := [
  mkUnit 21487898 88 980 7 false,
  mkUnit 32231847 48 45 7 false,
  mkUnit 64463694 4 14 5 true,
  mkUnit 53719745 358 320 9 false,
  mkUnit 107439490 90 96 6 false,
  mkUnit 161159235 170 1 4 false,
  mkUnit 322318470 238 368 8 false,
  mkUnit 75207643 346 15 5 false,
  mkUnit 150415286 48 68 8 false,
  mkUnit 225622929 442 140 6 false,
  mkUnit 451245858 214 288 8 false,
  mkUnit 376038215 56 121 11 false,
  mkUnit 752076430 264 744 6 false,
  mkUnit 1128114645 60 36 7 false,
  mkUnit 2256229290 276 114 10 false,
  mkUnit 118183439 260 1035 9 false,
  mkUnit 236366878 34 5712 10 false,
  mkUnit 354550317 32 81900 12 false,
  mkUnit 709100634 514 24 6 false,
  mkUnit 590917195 516 63 10 false,
  mkUnit 1181834390 382 60 7 false,
  mkUnit 1772751585 352 276 7 false,
  mkUnit 3545503170 320 6 3 false,
  mkUnit 827284073 38 48 7 false,
  mkUnit 1654568146 492 12 7 false,
  mkUnit 2481852219 358 32 6 false,
  mkUnit 4963704438 426 18 8 false,
  mkUnit 4136420365 1332 8892 6 false,
  mkUnit 8272840730 142 10 4 false,
  mkUnit 12409261095 130 14157 8 false,
  mkUnit 24818522190 34 32 6 false,
  mkUnit 139671337 292 444 7 false,
  mkUnit 279342674 438 920 8 false,
  mkUnit 419014011 140 5 5 false,
  mkUnit 838028022 260 350 8 false,
  mkUnit 698356685 150 8 5 false,
  mkUnit 1396713370 650 6 6 false,
  mkUnit 2095070055 358 44 6 false,
  mkUnit 4190140110 490 6 4 false,
  mkUnit 977699359 712 45 7 false,
  mkUnit 1955398718 422 6 4 false,
  mkUnit 2933098077 182 36 5 false,
  mkUnit 5866196154 138 18 4 false,
  mkUnit 4888496795 328 8 6 false,
  mkUnit 9776993590 332 6 5 false,
  mkUnit 14665490385 62 1276 10 false,
  mkUnit 29330980770 134 70 6 false,
  mkUnit 1536384707 168 20 6 false,
  mkUnit 3072769414 92 378 10 false,
  mkUnit 4609154121 272 4 5 false,
  mkUnit 9218308242 466 42 3 false,
  mkUnit 7681923535 738 576 9 false,
  mkUnit 15363847070 516 240 6 false,
  mkUnit 23045770605 38 4 5 false,
  mkUnit 46091541210 886 2 4 false,
  mkUnit 10754692949 1442 82800 12 false,
  mkUnit 21509385898 1048 96 8 false,
  mkUnit 32264078847 124 25 5 false,
  mkUnit 64528157694 1008 62 7 false,
  mkUnit 53773464745 2284 3360 8 false,
  mkUnit 107546929490 438 56 5 false,
  mkUnit 161320394235 656 1 3 false,
  mkUnit 322640788470 388 248 9 false,
  mkUnit 765049 328 84 7 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk059_checked : ∀ r ∈ unitChunk059, r.check = true := by decide +kernel

noncomputable def unitChunk060 : List UnitRecord := [
  mkUnit 1530098 68 5060 11 false,
  mkUnit 2295147 70 819 8 false,
  mkUnit 4590294 76 70 4 false,
  mkUnit 3825245 122 308 8 false,
  mkUnit 7650490 306 192 8 false,
  mkUnit 11475735 82 4 5 false,
  mkUnit 22951470 10 312 7 false,
  mkUnit 5355343 106 300 6 false,
  mkUnit 10710686 152 102 9 false,
  mkUnit 16066029 290 420 9 false,
  mkUnit 32132058 72 936 9 false,
  mkUnit 26776715 118 8 8 false,
  mkUnit 53553430 258 756 7 false,
  mkUnit 80330145 256 20 6 false,
  mkUnit 160660290 122 116 6 false,
  mkUnit 8415539 110 15 4 false,
  mkUnit 16831078 216 3457440 14 false,
  mkUnit 25246617 246 2548 10 false,
  mkUnit 50493234 286 10 5 false,
  mkUnit 42077695 316 3168 12 false,
  mkUnit 84155390 250 3510 10 false,
  mkUnit 126233085 244 2926152 14 false,
  mkUnit 252466170 66 32 5 false,
  mkUnit 58908773 252 260 6 false,
  mkUnit 117817546 138 363090 16 false,
  mkUnit 176726319 290 60 6 false,
  mkUnit 353452638 184 10 5 false,
  mkUnit 294543865 444 600 8 false,
  mkUnit 589087730 112 444 9 false,
  mkUnit 883631595 22 403 7 false,
  mkUnit 1767263190 274 3672 11 false,
  mkUnit 9945637 328 52307640 21 false,
  mkUnit 19891274 206 1680 9 false,
  mkUnit 29836911 150 11 4 false,
  mkUnit 59673822 28 2312 9 false,
  mkUnit 49728185 258 144 8 false,
  mkUnit 99456370 264 348 11 false,
  mkUnit 149184555 106 35 5 false,
  mkUnit 298369110 70 8262 12 false,
  mkUnit 69619459 160 15 6 false,
  mkUnit 139238918 154 1840 9 false,
  mkUnit 208858377 54 4 4 false,
  mkUnit 417716754 406 306000 13 false,
  mkUnit 348097295 158 1 3 false,
  mkUnit 696194590 226 1026 4 false,
  mkUnit 1044291885 354 108 6 false,
  mkUnit 2088583770 106 14 3 false,
  mkUnit 109402007 98 75 8 false,
  mkUnit 218804014 104 528 6 false,
  mkUnit 328206021 148 8 4 false,
  mkUnit 656412042 18 304 8 false,
  mkUnit 547010035 142 111 5 false,
  mkUnit 1094020070 94 16 4 false,
  mkUnit 1641030105 516 260 10 false,
  mkUnit 3282060210 178 532 8 false,
  mkUnit 765814049 208 128 7 false,
  mkUnit 1531628098 588 7410 7 false,
  mkUnit 2297442147 226 4 6 false,
  mkUnit 4594884294 234 144522 17 false,
  mkUnit 3829070245 100 108 5 false,
  mkUnit 7658140490 436 2 4 false,
  mkUnit 11487210735 356 345 8 false,
  mkUnit 22974421470 230 54264 14 false,
  mkUnit 13005833 300 28 7 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk060_checked : ∀ r ∈ unitChunk060, r.check = true := by decide +kernel

noncomputable def unitChunk061 : List UnitRecord := [
  mkUnit 26011666 486 2340 7 false,
  mkUnit 39017499 104 4433 8 false,
  mkUnit 78034998 130 104 7 false,
  mkUnit 65029165 254 252 5 false,
  mkUnit 130058330 266 14 5 false,
  mkUnit 195087495 118 88 8 false,
  mkUnit 390174990 28 22 7 false,
  mkUnit 91040831 186 5 5 false,
  mkUnit 182081662 176 390 10 false,
  mkUnit 273122493 292 540000 13 false,
  mkUnit 546244986 486 2484 12 false,
  mkUnit 455204155 170 1311 9 false,
  mkUnit 910408310 178 58 5 false,
  mkUnit 1365612465 470 76 7 false,
  mkUnit 2731224930 98 12870 8 false,
  mkUnit 143064163 498 20580 13 false,
  mkUnit 286128326 506 140448 12 false,
  mkUnit 429192489 202 4 4 false,
  mkUnit 858384978 340 20 5 false,
  mkUnit 715320815 212 11 4 false,
  mkUnit 1430641630 606 1218 7 false,
  mkUnit 2145962445 138 435708 17 false,
  mkUnit 4291924890 442 112 11 false,
  mkUnit 1001449141 114 12 5 false,
  mkUnit 2002898282 172 2 4 false,
  mkUnit 3004347423 36 196 7 false,
  mkUnit 6008694846 502 1840 12 false,
  mkUnit 5007245705 286 511560 12 false,
  mkUnit 10014491410 1120 114 7 false,
  mkUnit 15021737115 360 1953 8 false,
  mkUnit 30043474230 570 6 5 false,
  mkUnit 169075829 46 4 4 false,
  mkUnit 338151658 540 17640 10 false,
  mkUnit 507227487 210 64584 14 false,
  mkUnit 1014454974 150 8 5 false,
  mkUnit 845379145 1006 228 8 false,
  mkUnit 1690758290 42 350 7 false,
  mkUnit 2536137435 58 1 3 false,
  mkUnit 5072274870 146 4 4 false,
  mkUnit 1183530803 342 4 4 false,
  mkUnit 2367061606 600 42 7 false,
  mkUnit 3550592409 508 52 8 false,
  mkUnit 7101184818 10 72 7 false,
  mkUnit 5917654015 34 1872 8 false,
  mkUnit 11835308030 46 4 4 false,
  mkUnit 17752962045 866 6384 8 false,
  mkUnit 35505924090 270 4 3 false,
  mkUnit 1859834119 874 75 7 false,
  mkUnit 3719668238 130 988 8 false,
  mkUnit 5579502357 350 1260 6 false,
  mkUnit 11159004714 996 2 3 false,
  mkUnit 9299170595 102 364 10 false,
  mkUnit 18598341190 230 12 6 false,
  mkUnit 27897511785 906 132 8 false,
  mkUnit 55795023570 798 6 5 false,
  mkUnit 13018838833 1740 144 7 false,
  mkUnit 26037677666 496 640 8 false,
  mkUnit 39056516499 714 55100 14 false,
  mkUnit 78113032998 902 50 5 false,
  mkUnit 65094194165 386 196 9 false,
  mkUnit 130188388330 406 3630 10 false,
  mkUnit 195282582495 640 76 5 false,
  mkUnit 390565164990 368 3162 9 false,
  mkUnit 14535931 220 9 7 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk061_checked : ∀ r ∈ unitChunk061, r.check = true := by decide +kernel

noncomputable def unitChunk062 : List UnitRecord := [
  mkUnit 29071862 252 2 4 false,
  mkUnit 43607793 256 2584 13 false,
  mkUnit 87215586 234 11760 10 false,
  mkUnit 72679655 50 288 6 false,
  mkUnit 145359310 286 24 5 false,
  mkUnit 218038965 470 1764 6 false,
  mkUnit 436077930 318 2800 10 false,
  mkUnit 101751517 590 167040 12 false,
  mkUnit 203503034 104 190 8 false,
  mkUnit 305254551 132 8624 11 false,
  mkUnit 610509102 298 28 5 false,
  mkUnit 508757585 24 88 7 false,
  mkUnit 1017515170 62 66 7 false,
  mkUnit 1526272755 56 49 9 false,
  mkUnit 3052545510 414 4 4 false,
  mkUnit 159895241 338 52 5 false,
  mkUnit 319790482 566 6 5 false,
  mkUnit 479685723 230 847 9 false,
  mkUnit 959371446 32 70 8 false,
  mkUnit 799476205 10 2340 6 false,
  mkUnit 1598952410 380 2 4 false,
  mkUnit 2398428615 338 49 5 false,
  mkUnit 4796857230 528 34 6 false,
  mkUnit 1119266687 278 26136 12 false,
  mkUnit 2238533374 1320 40560 10 false,
  mkUnit 3357800061 304 12936 11 false,
  mkUnit 6715600122 442 962 9 false,
  mkUnit 5596333435 900 3 6 false,
  mkUnit 11192666870 216 252 6 false,
  mkUnit 16789000305 504 60 6 false,
  mkUnit 33578000610 6 2 3 false,
  mkUnit 188967103 374 3 5 false,
  mkUnit 377934206 118 80 7 false,
  mkUnit 566901309 650 335412 14 false,
  mkUnit 1133802618 396 6840 8 false,
  mkUnit 944835515 56 24 7 false,
  mkUnit 1889671030 266 462 10 false,
  mkUnit 2834506545 580 4 3 false,
  mkUnit 5669013090 522 2 4 false,
  mkUnit 1322769721 632 221760 14 false,
  mkUnit 2645539442 94 408 6 false,
  mkUnit 3968309163 400 33 6 false,
  mkUnit 7936618326 322 2 4 false,
  mkUnit 6613848605 854 53856 12 false,
  mkUnit 13227697210 1058 24 8 false,
  mkUnit 19841545815 406 5 3 false,
  mkUnit 39683091630 588 1242 8 false,
  mkUnit 2078638133 88 296 6 false,
  mkUnit 4157276266 520 666 7 false,
  mkUnit 6235914399 774 7 5 false,
  mkUnit 12471828798 258 24 5 false,
  mkUnit 10393190665 596 252 4 false,
  mkUnit 20786381330 416 84 9 false,
  mkUnit 31179571995 440 1 3 false,
  mkUnit 62359143990 688 2 3 false,
  mkUnit 14550466931 746 19 5 false,
  mkUnit 29100933862 1308 450 6 false,
  mkUnit 43651400793 238 36 7 false,
  mkUnit 87302801586 1150 124 6 false,
  mkUnit 72752334655 1150 60 6 false,
  mkUnit 145504669310 396 152 7 false,
  mkUnit 218257003965 516 784 11 false,
  mkUnit 436514007930 368 1176 7 false,
  mkUnit 247110827 150 1295 9 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk062_checked : ∀ r ∈ unitChunk062, r.check = true := by decide +kernel

noncomputable def unitChunk063 : List UnitRecord := [
  mkUnit 494221654 520 30 5 false,
  mkUnit 741332481 306 208 9 false,
  mkUnit 1482664962 574 1120 10 false,
  mkUnit 1235554135 344 3 4 false,
  mkUnit 2471108270 128 14 4 false,
  mkUnit 3706662405 676 1428 11 false,
  mkUnit 7413324810 92 95418 6 false,
  mkUnit 1729775789 1214 140 8 false,
  mkUnit 3459551578 268 36 5 false,
  mkUnit 5189327367 462 195 6 false,
  mkUnit 10378654734 812 26 7 false,
  mkUnit 8648878945 1938 552 9 false,
  mkUnit 17297757890 156 1734 10 false,
  mkUnit 25946636835 480 93 8 false,
  mkUnit 51893273670 58 72 6 false,
  mkUnit 2718219097 1578 240 8 false,
  mkUnit 5436438194 722 36 7 false,
  mkUnit 8154657291 164 140 5 false,
  mkUnit 16309314582 714 72 7 false,
  mkUnit 13591095485 1318 1764 11 false,
  mkUnit 27182190970 896 252 8 false,
  mkUnit 40773286455 532 20 4 false,
  mkUnit 81546572910 938 4 6 false,
  mkUnit 19027533679 1272 4725 9 false,
  mkUnit 38055067358 824 126 6 false,
  mkUnit 57082601037 418 3080 9 false,
  mkUnit 114165202074 716 116 9 false,
  mkUnit 95137668395 28 13 4 false,
  mkUnit 190275336790 346 36 9 false,
  mkUnit 285413005185 218 4 5 false,
  mkUnit 570826010370 532 2 3 false,
  mkUnit 3212440751 196 3080 10 false,
  mkUnit 6424881502 1378 168 9 false,
  mkUnit 9637322253 1086 2520 12 false,
  mkUnit 19274644506 180 1080 10 false,
  mkUnit 16062203755 1208 189 6 false,
  mkUnit 32124407510 120 62 8 false,
  mkUnit 48186611265 588 3432 7 false,
  mkUnit 96373222530 552 14 6 false,
  mkUnit 22487085257 978 660 6 false,
  mkUnit 44974170514 162 18 5 false,
  mkUnit 67461255771 108 1 3 false,
  mkUnit 134922511542 1016 4 4 false,
  mkUnit 112435426285 508 12 5 false,
  mkUnit 224870852570 622 14014 10 false,
  mkUnit 337306278855 868 1500 9 false,
  mkUnit 674612557710 178 72 3 false,
  mkUnit 35336848261 1790 1800 8 false,
  mkUnit 70673696522 1254 14 4 false,
  mkUnit 106010544783 174 84 10 false,
  mkUnit 212021089566 794 32480 11 false,
  mkUnit 176684241305 858 92 6 false,
  mkUnit 353368482610 2366 288 6 false,
  mkUnit 530052723915 1146 528 5 false,
  mkUnit 1060105447830 1976 2184 8 false,
  mkUnit 247357937827 2046 9 4 false,
  mkUnit 494715875654 2358 6 5 false,
  mkUnit 742073813481 3382 920 8 false,
  mkUnit 1484147626962 538 2 4 false,
  mkUnit 1236789689135 72 11 4 false,
  mkUnit 2473579378270 4178 6 5 false,
  mkUnit 3710369067405 140 108 8 false,
  mkUnit 7420738134810 1830 32 6 false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitChunk063_checked : ∀ r ∈ unitChunk063, r.check = true := by decide +kernel

noncomputable def unitChunks : List (List UnitRecord) := [
  unitChunk000, unitChunk001, unitChunk002, unitChunk003, unitChunk004, unitChunk005, unitChunk006, unitChunk007, unitChunk008, unitChunk009, unitChunk010, unitChunk011, unitChunk012, unitChunk013, unitChunk014, unitChunk015, unitChunk016, unitChunk017, unitChunk018, unitChunk019, unitChunk020, unitChunk021, unitChunk022, unitChunk023, unitChunk024, unitChunk025, unitChunk026, unitChunk027, unitChunk028, unitChunk029, unitChunk030, unitChunk031, unitChunk032, unitChunk033, unitChunk034, unitChunk035, unitChunk036, unitChunk037, unitChunk038, unitChunk039, unitChunk040, unitChunk041, unitChunk042, unitChunk043, unitChunk044, unitChunk045, unitChunk046, unitChunk047, unitChunk048, unitChunk049, unitChunk050, unitChunk051, unitChunk052, unitChunk053, unitChunk054, unitChunk055, unitChunk056, unitChunk057, unitChunk058, unitChunk059, unitChunk060, unitChunk061, unitChunk062, unitChunk063]

noncomputable def unitRecords : List UnitRecord := unitChunks.flatten

end S561

/- PellBounds -/

open Finset
namespace S561

theorem exists_y_dvd {d : ℤ} (a : Pell.Solution₁ d) {m : ℕ} (hm : m ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ m*m ∧ (m : ℤ) ∣ (a ^ N).y := by
  let : NeZero m := ⟨hm⟩
  let f (n : ℕ) : ZMod m × ZMod m := (Int.cast (a ^ n).x, Int.cast (a ^ n).y)
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (m*m + 1) => f n) (by simp)
  have hi : (i : ℕ) ≤ m*m := by omega
  have hj : (j : ℕ) ≤ m*m := by omega
  replace hij : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  generalize (i : ℕ) = i' at hi hij heq
  generalize (j : ℕ) = j' at hj hij heq
  clear i j
  rename' i' => i, j' => j
  wlog hlt : i < j generalizing i j
  · exact this (i := j) (j := i) hj hi hij.symm heq.symm (by omega)
  refine ⟨j - i, by omega, by omega, ?_⟩
  have hpow : a ^ (j - i) = a ^ j * (a ^ i)⁻¹ := by
    rw [← mul_inv_eq_iff_eq_mul, inv_inv, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hpow, Pell.Solution₁.y_mul,
    Pell.Solution₁.y_inv, Pell.Solution₁.x_inv]
  push_cast
  have hx : ((a ^ i).x : ZMod m) = ((a ^ j).x : ZMod m) := congrArg Prod.fst heq
  have hy : ((a ^ i).y : ZMod m) = ((a ^ j).y : ZMod m) := congrArg Prod.snd heq
  rw [hx, hy]
  ring

theorem pell_sub_pow_dvd_iff {d : ℤ} {m : ℕ} (a : Pell.Solution₁ d) :
    (m : ℤ√d) ∣ (↑(a ^ 2) : ℤ√d) - 1 ↔ (m : ℤ) ∣ 2 * a.y := by
  have h : (↑(a ^ 2) : ℤ√d) - 1 = (⟨0, 2 * a.y⟩ : ℤ√d) * (a : ℤ√d) := by
    ext
    · change (a ^ 2).x - 1 = _
      rw [pow_two, Pell.Solution₁.x_mul, ← sq a.x, a.prop_x]
      simp only [Zsqrtd.re_mul, zero_mul, zero_add]
      change 1 + d * a.y ^ 2 + d * (a.y * a.y) - 1 = d * (2 * a.y) * a.y
      ring
    · change (a ^ 2).y - 0 = _
      rw [pow_two, Pell.Solution₁.y_mul]
      simp only [Zsqrtd.im_mul, zero_mul, zero_add]
      change a.x * a.y + a.y * a.x - 0 = 2 * a.y * a.x
      ring
  rw [h, (show IsUnit (a : ℤ√d) from Unitary.isUnit_coe).dvd_mul_right,
    ← Int.cast_natCast, Zsqrtd.intCast_dvd]
  simp

theorem geom_dvd_sub {R : Type*} [CommRing R] {m z : R}
    (hz : m ∣ z - 1) (n : ℕ) : m ∣ (∑ i ∈ range n, z^i) - (n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, add_sub_add_comm]
    exact dvd_add ih (dvd_trans hz (by simpa using sub_dvd_pow_sub_pow z 1 n))

theorem scalar_dvd_iff {d : ℤ} (p : ℕ) (w : ℤ√d) :
    (p : ℤ√d) ∣ w ↔ (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im := by
  rw [← Int.cast_natCast, Zsqrtd.intCast_dvd]

theorem dvd_mul_of_scalar_congr {d : ℤ} {p r : ℕ} (hp : p.Prime)
    (hr : ¬p ∣ r) (w g : ℤ√d) (hg : (p : ℤ√d) ∣ g - (r : ℤ√d)) :
    (p : ℤ√d) ∣ w * g ↔ (p : ℤ√d) ∣ w := by
  have hdiff : (p : ℤ√d) ∣ w * g - w * (r : ℤ√d) := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hg w
  rw [dvd_iff_dvd_of_dvd_sub hdiff, scalar_dvd_iff, scalar_dvd_iff]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
    mul_zero, zero_add, add_zero]
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hri : ¬(p : ℤ) ∣ (r : ℤ) := by exact_mod_cast hr
  simp [hpi.dvd_mul, hri]

theorem pow_prime_power_remainder {d : ℤ} {p e : ℕ} (hp : p.Prime) {z w : ℤ√d}
    (hz : (p : ℤ√d)^2 ∣ z - 1)
    (hw : z - 1 = (p : ℤ√d)^e * w) (hnw : ¬(p : ℤ√d) ∣ w) (j : ℕ) :
    ∃ u : ℤ√d, z ^ (p ^ j) - 1 = (p : ℤ√d)^(e+j) * u ∧ ¬(p : ℤ√d) ∣ u := by
  induction j with
  | zero => exact ⟨w, by simpa using hw, hnw⟩
  | succ j ih =>
    obtain ⟨u, hu, hnu⟩ := ih
    let z' := z ^ (p ^ j)
    have hz' : (p : ℤ√d)^2 ∣ z' - 1 :=
      dvd_trans hz (by simpa [z'] using sub_dvd_pow_sub_pow z 1 (p ^ j))
    obtain ⟨c, hc⟩ := geom_dvd_sub hz' p
    let g : ℤ√d := 1 + (p : ℤ√d) * c
    have hg : (p : ℤ√d) ∣ g - (1 : ℤ√d) := ⟨c, by dsimp [g]; ring⟩
    refine ⟨u * g, ?_, ?_⟩
    · have hsum : (∑ i ∈ range p, z'^i) = (p : ℤ√d) * g := by
        dsimp [g]
        linear_combination hc
      rw [pow_succ p j, pow_mul, ← geom_sum_mul, show z ^ (p ^ j) = z' from rfl,
        hsum, show z' - 1 = (p : ℤ√d)^(e+j) * u from hu, show e+j.succ = e+j+1 by omega,
        pow_succ]
      ring
    · exact (dvd_mul_of_scalar_congr (r := 1) hp (by simpa using hp.ne_one) u g
        (by simpa using hg)).not.mpr hnu

theorem pow_remainder {d : ℤ} {p e n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    {z w : ℤ√d} (hz : (p : ℤ√d)^2 ∣ z - 1)
    (hw : z - 1 = (p : ℤ√d)^e * w) (hnw : ¬(p : ℤ√d) ∣ w) :
    ∃ u : ℤ√d, z ^ n - 1 = (p : ℤ√d)^(e + n.factorization p) * u ∧
      ¬(p : ℤ√d) ∣ u := by
  obtain ⟨u, hu, hnu⟩ := pow_prime_power_remainder hp hz hw hnw (n.factorization p)
  let z' := z ^ (p ^ n.factorization p)
  let r := n / p ^ n.factorization p
  have hr : ¬p ∣ r := Nat.not_dvd_ordCompl hp hn
  have hnr : p ^ n.factorization p * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  let g : ℤ√d := ∑ i ∈ range r, z'^i
  have hz' : (p : ℤ√d) ∣ z' - 1 :=
    dvd_trans (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hz)
      (by simpa [z'] using sub_dvd_pow_sub_pow z 1 (p ^ n.factorization p))
  refine ⟨u * g, ?_, (dvd_mul_of_scalar_congr hp hr u g (geom_dvd_sub hz' r)).not.mpr hnu⟩
  conv_lhs => rw [← hnr, pow_mul]
  change z'^r - 1 = _
  rw [← geom_sum_mul, show z' - 1 = _ from hu, show (∑ i ∈ range r, z'^i) = g from rfl]
  ring

theorem y_dvd_y_pow {d : ℤ} (a : Pell.Solution₁ d) (n : ℕ) :
    a.y ∣ (a ^ n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

theorem scalar_pow_cancel {d : ℤ} {p e : ℕ} (hp : p ≠ 0) {a b : ℤ√d}
    (h : (p : ℤ√d)^e * a = (p : ℤ√d)^e * b) : a = b := by
  rw [← Nat.cast_pow, ← Int.cast_natCast] at h
  have hne : (↑(p ^ e) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero e hp
  ext
  · apply mul_left_cancel₀ hne
    simpa only [Zsqrtd.re_smul] using congrArg Zsqrtd.re h
  · apply mul_left_cancel₀ hne
    simpa only [Zsqrtd.im_smul] using congrArg Zsqrtd.im h

theorem double_y_nonneg {d : ℤ} (a : Pell.Solution₁ d)
    (hax : 1 < a.x) (hay : 0 < a.y) (i : ℕ) : 0 ≤ 2 * (a^i).y := by
  cases i with
  | zero => simp
  | succ i =>
    have hi := Pell.Solution₁.y_pow_succ_pos (by omega : 0 < a.x) hay i
    rw [Nat.succ_eq_add_one] at hi
    omega

theorem double_y_ne_zero {d : ℤ} (a : Pell.Solution₁ d)
    (hax : 1 < a.x) (hay : 0 < a.y) {i : ℕ} (hi : 0 < i) :
    (2 * (a^i).y).toNat ≠ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hj := Pell.Solution₁.y_pow_succ_pos (by omega : 0 < a.x) hay j
  omega

/-- A single modular period bounds the extra exponent of one allowed prime. -/
theorem pell_factorization_le {d : ℤ} (a : Pell.Solution₁ d)
    (hax : 1 < a.x) (hay : 0 < a.y) {p N n : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hn : 0 < n) (hdiv : p^2 ∣ (2 * (a ^ N).y).toNat) :
    ((2 * (a ^ n).y).toNat).factorization p ≤
      ((2 * (a ^ N).y).toNat).factorization p + n.factorization p := by
  let v (i : ℕ) := (2 * (a ^ i).y).toNat
  have hv (i : ℕ) : (v i : ℤ) = 2 * (a ^ i).y :=
    Int.toNat_of_nonneg (double_y_nonneg a hax hay i)
  have hdvd (i r : ℕ) :
      (r : ℤ√d) ∣ (↑((a ^ i)^2) : ℤ√d) - 1 ↔ r ∣ v i := by
    rw [pell_sub_pow_dvd_iff, ← hv, Int.natCast_dvd_natCast]
  let z := (↑((a ^ N)^2) : ℤ√d)
  let e := (v N).factorization p
  have hvN := double_y_ne_zero a hax hay hN
  have hvn := double_y_ne_zero a hax hay hn
  have hz : (p : ℤ√d)^2 ∣ z - 1 := by
    rw [← Nat.cast_pow, hdvd]
    exact hdiv
  have hez : (p : ℤ√d)^e ∣ z - 1 := by
    rw [← Nat.cast_pow, hdvd]
    exact (hp.pow_dvd_iff_le_factorization hvN).2 le_rfl
  obtain ⟨w, hw⟩ := hez
  have hnw : ¬(p : ℤ√d) ∣ w := by
    rintro ⟨r, hr⟩
    have hbad : (p : ℤ√d)^(e+1) ∣ z - 1 :=
      ⟨r, by rw [hw, hr, pow_succ, mul_assoc]⟩
    rw [← Nat.cast_pow, hdvd, hp.pow_dvd_iff_le_factorization hvN] at hbad
    exact Nat.not_succ_le_self e hbad
  obtain ⟨u, hu, hnu⟩ := pow_remainder hp hn.ne' hz hw hnw
  have hin : v n ∣ v (N*n) := by
    rw [← Int.natCast_dvd_natCast, hv, hv, mul_comm N, pow_mul]
    exact mul_dvd_mul_left _ (y_dvd_y_pow (a ^ n) N)
  change (v n).factorization p ≤ e + n.factorization p
  by_contra! htoo
  have hpow : p^(e+n.factorization p+1) ∣ v (N*n) :=
    ((hp.pow_dvd_iff_le_factorization hvn).2 htoo).trans hin
  have hcast : (p : ℤ√d)^(e+n.factorization p+1) ∣ z^n - 1 := by
    have h := (hdvd (N*n) _).2 hpow
    rw [Nat.cast_pow] at h
    have coe (i : ℕ) : (↑(a ^ i) : ℤ√d) = (a : ℤ√d)^i :=
      SubmonoidClass.coe_pow a i
    simpa only [z, ← pow_mul, coe, Nat.mul_assoc, Nat.mul_comm 2 n] using h
  obtain ⟨c, hc⟩ := hcast
  rw [hu, pow_succ, mul_assoc] at hc
  exact hnu ⟨c, scalar_pow_cancel hp.ne_zero hc⟩

theorem double_y_step {d : ℤ} (a : Pell.Solution₁ d)
    (hax : 1 < a.x) (hay : 0 < a.y) (i : ℕ) :
    2 * (2 * (a^i).y).toNat ≤ (2 * (a^(i+1)).y).toNat := by
  let v (j : ℕ) := (2 * (a ^ j).y).toNat
  change 2 * v i ≤ v (i+1)
  have hx := Pell.Solution₁.x_pow_pos (by omega : 0 < a.x) i
  have hy : 0 ≤ (a ^ i).y := by have := double_y_nonneg a hax hay i; omega
  have hmul := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ a.x by omega) hy
  have hpos := mul_nonneg hx.le hay.le
  have hv (j : ℕ) : (v j : ℤ) = 2 * (a ^ j).y :=
    Int.toNat_of_nonneg (double_y_nonneg a hax hay j)
  exact_mod_cast (show ((2 * v i : ℕ) : ℤ) ≤ (v (i+1) : ℤ) by
    push_cast
    rw [hv, hv, pow_succ, Pell.Solution₁.y_mul]
    linarith)

/-- A finite certificate for a cutoff on indices with prescribed support. -/
theorem certified_index_bound {d : ℤ} (a : Pell.Solution₁ d)
    (hax : 1 < a.x) (hay : 0 < a.y) (S : Finset ℕ) (hpS : ∀ p ∈ S, p.Prime)
    (E : ℕ → ℕ) (T : ℕ)
    (hE : ∀ p ∈ S, ∃ t ∈ Icc 1 (p^4),
      p^2 ∣ (2 * (a^t).y).toNat ∧ ¬p^(E p+1) ∣ (2 * (a^t).y).toNat)
    (hT : ((∏ p ∈ S, p^(E p)) * (T+1) : ℕ) < (2 * (a^(T+1)).y).toNat)
    {n : ℕ} (hn : 0 < n) (hs : (2 * (a^n).y).toNat.primeFactors ⊆ S) : n ≤ T := by
  let v (i : ℕ) := (2 * (a ^ i).y).toNat
  let C := ∏ p ∈ S, p^(E p)
  have hC : C ≠ 0 := prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hpS p hp).ne_zero
  have hvn := double_y_ne_zero a hax hay hn
  have hVdvd : v n ∣ C * n := by
    rw [← Nat.factorization_prime_le_iff_dvd hvn (mul_ne_zero hC hn.ne')]
    intro p hp
    by_cases hpn : p ∣ v n
    · have hmem := hs (Nat.mem_primeFactors.mpr ⟨hp, hpn, hvn⟩)
      obtain ⟨t, ht, hdiv, hndiv⟩ := hE p hmem
      have htpos : 0 < t := (mem_Icc.mp ht).1
      have hvt := double_y_ne_zero a hax hay htpos
      have hfac := pell_factorization_le a hax hay hp htpos hn hdiv
      have hEt := mt (hp.pow_dvd_iff_le_factorization hvt).mpr hndiv
      have hpC : p^(E p) ∣ C := dvd_prod_of_mem (fun p => p^(E p)) hmem
      have hCp := (hp.pow_dvd_iff_le_factorization hC).1 hpC
      rw [Nat.factorization_mul hC hn.ne', Finsupp.add_apply]
      omega
    · change (v n).factorization p ≤ _
      rw [Nat.factorization_eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  have hstep (i : ℕ) : 2 * v i ≤ v (i+1) := double_y_step a hax hay i
  have hgrow (i : ℕ) (hi : T+1 ≤ i) : C*i < v i := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction j with
    | zero => rw [Nat.add_zero]; exact hT
    | succ j ih =>
      have hpos : 1 ≤ T+1+j := by omega
      have hle : C * (T+1+j+1) ≤ 2 * (C*(T+1+j)) := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left C (by omega)
      rw [Nat.add_succ]
      exact (hle.trans_lt (Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide))).trans_le (hstep _)
  by_contra! h
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hC) hn) hVdvd))
    (hgrow n h)



/-- Nonnegative coordinates in the quadratic order, used by finite certificates. -/
structure PellPair (D : ℕ) where
  re : ℕ
  im : ℕ
  deriving DecidableEq

namespace PellPair

theorem eq_of_coords {D : ℕ} {a b : PellPair D}
    (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a
  cases b
  cases hre
  cases him
  rfl

instance {D : ℕ} : One (PellPair D) := ⟨⟨1, 0⟩⟩
instance {D : ℕ} : Mul (PellPair D) :=
  ⟨fun a b => ⟨a.re * b.re + D * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

@[simp] theorem one_re {D : ℕ} : (1 : PellPair D).re = 1 := rfl
@[simp] theorem one_im {D : ℕ} : (1 : PellPair D).im = 0 := rfl
@[simp] theorem mul_re {D : ℕ} (a b : PellPair D) :
    (a*b).re = a.re*b.re + D*a.im*b.im := rfl
@[simp] theorem mul_im {D : ℕ} (a b : PellPair D) :
    (a*b).im = a.re*b.im + a.im*b.re := rfl

instance {D : ℕ} : CommMonoid (PellPair D) where
  one_mul a := by apply eq_of_coords <;> simp
  mul_one a := by apply eq_of_coords <;> simp
  mul_assoc a b c := by apply eq_of_coords <;> simp only [mul_re, mul_im] <;> ring
  mul_comm a b := by apply eq_of_coords <;> simp only [mul_re, mul_im] <;> ring

/-- The natural-coordinate monoid embeds in the corresponding quadratic order. -/
def toZsqrtd (D : ℕ) : PellPair D →* ℤ√(D : ℤ) where
  toFun a := ⟨a.re, a.im⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp [mul_re, mul_im, Zsqrtd.re_mul, Zsqrtd.im_mul]

@[simp] theorem toZsqrtd_re {D : ℕ} (a : PellPair D) :
    (toZsqrtd D a).re = (a.re : ℤ) := rfl
@[simp] theorem toZsqrtd_im {D : ℕ} (a : PellPair D) :
    (toZsqrtd D a).im = (a.im : ℤ) := rfl

/-- Reduction of both coordinates; its definition is kernel computable. -/
def reduce {D : ℕ} (m : ℕ) (a : PellPair D) : PellPair D :=
  ⟨a.re % m, a.im % m⟩

@[simp] theorem reduce_reduce {D : ℕ} (m : ℕ) (a : PellPair D) :
    reduce m (reduce m a) = reduce m a := by apply eq_of_coords <;> simp [reduce]

theorem reduce_mul {D : ℕ} (m : ℕ) (a b : PellPair D) :
    reduce m (reduce m a * reduce m b) = reduce m (a*b) := by
  apply eq_of_coords <;> simp [reduce, Nat.add_mod, Nat.mul_mod]

end PellPair

/-- Binary powering of natural Pell coordinates. -/
def pairPow (D x y n : ℕ) : PellPair D :=
  npowBinRec n ⟨x, y⟩

theorem pairPow_eq_pow (D x y n : ℕ) :
    pairPow D x y n = (⟨x,y⟩ : PellPair D)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pairPow, npowBinRec_succ, ← pairPow, ih, pow_succ]

theorem pairPow_toZsqrtd (D x y n : ℕ) :
    PellPair.toZsqrtd D (pairPow D x y n) = (⟨x,y⟩ : ℤ√(D : ℤ))^n := by
  rw [pairPow_eq_pow, map_pow]
  rfl

/-- Binary powering with every multiplication performed modulo `m`. -/
def pairModPow (D x y m : ℕ) : ℕ → PellPair D :=
  Nat.binaryRec (PellPair.reduce m 1) fun b _ a =>
    let a2 := PellPair.reduce m (a*a)
    if b then PellPair.reduce m (a2 * PellPair.reduce m ⟨x,y⟩) else a2

theorem pairModPow_eq_reduce (D x y m n : ℕ) :
    pairModPow D x y m n = PellPair.reduce m ((⟨x,y⟩ : PellPair D)^n) := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    rw [pairModPow, Nat.binaryRec_eq b n (Or.inl (by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [PellPair.reduce_mul, one_mul]))]
    change (if b then
      PellPair.reduce m (PellPair.reduce m (pairModPow D x y m n * pairModPow D x y m n) *
        PellPair.reduce m ⟨x,y⟩)
      else PellPair.reduce m (pairModPow D x y m n * pairModPow D x y m n)) = _
    rw [ih]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Nat.bit_false, Nat.bit_true, PellPair.reduce_mul, pow_add, pow_one]
    · congr 1
      rw [mul_comm 2 n, pow_mul, pow_two]
    · congr 1
      rw [mul_comm 2 n, pow_mul, pow_two]


theorem pairModPow_im_eq (D x y m n : ℕ) :
    (pairModPow D x y m n).im = (pairPow D x y n).im % m := by
  rw [pairModPow_eq_reduce, pairPow_eq_pow]
  rfl

theorem pairPow_im_pell {D x y : ℕ} (a : Pell.Solution₁ (D : ℤ))
    (hx : a.x = (x : ℤ)) (hy : a.y = (y : ℤ)) (n : ℕ) :
    ((pairPow D x y n).im : ℤ) = (a^n).y := by
  have ha : (⟨x,y⟩ : ℤ√(D : ℤ)) = (a : ℤ√(D : ℤ)) := by
    ext
    · exact hx.symm
    · exact hy.symm
  have h := pairPow_toZsqrtd D x y n
  rw [ha] at h
  have hpow : (↑(a^n) : ℤ√(D : ℤ)) = (a : ℤ√(D : ℤ))^n :=
    SubmonoidClass.coe_pow a n
  exact congrArg Zsqrtd.im (h.trans hpow.symm)

theorem pairPow_re_pell {D x y : ℕ} (a : Pell.Solution₁ (D : ℤ))
    (hx : a.x = (x : ℤ)) (hy : a.y = (y : ℤ)) (n : ℕ) :
    ((pairPow D x y n).re : ℤ) = (a^n).x := by
  have ha : (⟨x,y⟩ : ℤ√(D : ℤ)) = (a : ℤ√(D : ℤ)) := by
    ext
    · exact hx.symm
    · exact hy.symm
  have h := pairPow_toZsqrtd D x y n
  rw [ha] at h
  have hpow : (↑(a^n) : ℤ√(D : ℤ)) = (a : ℤ√(D : ℤ))^n :=
    SubmonoidClass.coe_pow a n
  exact congrArg Zsqrtd.re (h.trans hpow.symm)

theorem double_y_eq_pairPow {D x y : ℕ} (a : Pell.Solution₁ (D : ℤ))
    (hx : a.x = (x : ℤ)) (hy : a.y = (y : ℤ)) (n : ℕ) :
    (2*(a^n).y).toNat = 2*(pairPow D x y n).im := by
  rw [← pairPow_im_pell a hx hy n]
  norm_cast

theorem double_y_mod_eq {D x y : ℕ} (a : Pell.Solution₁ (D : ℤ))
    (hx : a.x = (x : ℤ)) (hy : a.y = (y : ℤ)) (m n : ℕ) :
    (2*(a^n).y).toNat % m = (2*(pairModPow D x y m n).im) % m := by
  rw [double_y_eq_pairPow a hx hy n, pairModPow_im_eq]
  simp [Nat.mul_mod]

/-- A small modular certificate for one prime's exponent bound. -/
def localCertificateCheck (D x y p t E : ℕ) : Bool :=
  decide (1 ≤ t ∧ t ≤ p^4 ∧
    (2*(pairModPow D x y (p^2) t).im) % (p^2) = 0 ∧
    (2*(pairModPow D x y (p^(E+1)) t).im) % (p^(E+1)) ≠ 0)

theorem localCertificateCheck_sound {D x y p t E : ℕ}
    (a : Pell.Solution₁ (D : ℤ)) (hx : a.x = (x : ℤ)) (hy : a.y = (y : ℤ))
    (h : localCertificateCheck D x y p t E = true) :
    t ∈ Icc 1 (p^4) ∧ p^2 ∣ (2*(a^t).y).toNat ∧
      ¬p^(E+1) ∣ (2*(a^t).y).toNat := by
  simp only [localCertificateCheck, decide_eq_true_eq] at h
  refine ⟨mem_Icc.mpr ⟨h.1,h.2.1⟩, ?_, ?_⟩
  · apply Nat.dvd_of_mod_eq_zero
    rw [double_y_mod_eq a hx hy]
    exact h.2.2.1
  · intro hdiv
    have hzero := Nat.mod_eq_zero_of_dvd hdiv
    rw [double_y_mod_eq a hx hy] at hzero
    exact h.2.2.2 hzero

/-- A whole index-bound certificate, with arbitrary finite prime support. -/
def indexCertificateCheck (D x y : ℕ) (S : Finset ℕ)
    (t E : ℕ → ℕ) (T : ℕ) : Bool :=
  decide ((∀ p ∈ S, localCertificateCheck D x y p (t p) (E p) = true) ∧
    (∏ p ∈ S, p^(E p)) * (T+1) < 2*(pairPow D x y (T+1)).im)

/-- Soundness of the aggregate index-bound checker. -/
theorem indexCertificateCheck_sound {D x y : ℕ}
    (a : Pell.Solution₁ (D : ℤ)) (hx : a.x = (x : ℤ)) (hy : a.y = (y : ℤ))
    (hax : 1 < a.x) (hay : 0 < a.y) (S : Finset ℕ)
    (hpS : ∀ p ∈ S, p.Prime) (t E : ℕ → ℕ) (T : ℕ)
    (h : indexCertificateCheck D x y S t E T = true)
    {n : ℕ} (hn : 0 < n) (hs : (2*(a^n).y).toNat.primeFactors ⊆ S) : n ≤ T := by
  simp only [indexCertificateCheck, decide_eq_true_eq] at h
  apply certified_index_bound a hax hay S hpS E T ?_ ?_ hn hs
  · intro p hp
    exact ⟨t p, localCertificateCheck_sound a hx hy (h.1 p hp)⟩
  · rw [double_y_eq_pairPow a hx hy]
    exact h.2

end S561

/- PellReduction -/

open Finset
namespace S561

theorem exists_pell_candidate (S : Finset ℕ) (h2 : 2 ∈ S)
    (hpS : ∀ p ∈ S, p.Prime) {x : ℕ} (hx : 0 < x)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x * (x+1) → p ∈ S) :
    ∃ D ∈ (∏ p ∈ S, p).divisors,
      ∃ a : Pell.Solution₁ (D : ℤ), Pell.IsFundamental a ∧
        ∃ n : ℕ, 0 < n ∧ (a^n).x = 2 * (x : ℤ) + 1 ∧
          (2 * (a^n).y).toNat.primeFactors ⊆ S := by
  have hpos : 0 < 4 * (x * (x+1)) := by positivity
  obtain ⟨D, y, hD, hy, heq, hsq⟩ := Nat.sq_mul_squarefree_of_pos hpos
  have hsup (p : ℕ) (hp : p.Prime) (h : p ∣ 4 * (x * (x+1))) : p ∈ S := by
    rcases hp.dvd_mul.mp h with h4 | hprod
    · have hpd : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) h4
      obtain rfl := (Nat.dvd_prime Nat.prime_two).mp hpd |>.resolve_left hp.ne_one
      exact h2
    · exact hs p hp hprod
  have hDmember : D ∈ (∏ p ∈ S, p).divisors := by
    rw [Nat.mem_divisors]
    constructor
    · have hsubset : D.primeFactors ⊆ S := by
        intro p hp
        obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        apply hsup p hprime
        exact hpd.trans (heq ▸ dvd_mul_left D (y^2))
      simpa only [Nat.prod_primeFactors_of_squarefree hsq] using
        prod_dvd_prod_of_subset D.primeFactors S (fun p => p) hsubset
    · exact prod_ne_zero_iff.mpr (fun p hp => (hpS p hp).ne_zero)
  have heqZ : (y : ℤ)^2 * D = 4 * ((x : ℤ) * (x+1)) := by exact_mod_cast heq
  let b : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk (2*(x : ℤ)+1) y (by nlinarith)
  have hbx : 1 < b.x := by
    dsimp [b]
    have hxZ : 0 < (x : ℤ) := by exact_mod_cast hx
    omega
  have hby : 0 < b.y := by
    change 0 < (y : ℤ)
    exact_mod_cast hy
  have hgen : ∃ a : Pell.Solution₁ (D : ℤ), Pell.IsFundamental a :=
    Pell.IsFundamental.exists_of_not_isSquare (Pell.Solution₁.d_pos_of_one_lt_x hbx)
      (Pell.Solution₁.d_nonsquare_of_one_lt_x hbx)
  let a := Classical.choose hgen
  have ha : Pell.IsFundamental a := Classical.choose_spec hgen
  obtain ⟨n, hn⟩ := ha.eq_pow_of_nonneg (show 0 < b.x by omega) hby.le
  have hnpos : 0 < n := by
    by_contra! h
    interval_cases n
    simp [hn] at hby
  have hsmooth : (2 * (a^n).y).toNat.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    rw [← hn] at hpd
    change p ∣ (2 * (y : ℤ)).toNat at hpd
    rw [← Int.ofNat_two, ← Int.natCast_mul, Int.toNat_natCast] at hpd
    rcases hp.dvd_mul.mp hpd with hpd | hpd
    · obtain rfl := (Nat.dvd_prime Nat.prime_two).mp hpd |>.resolve_left hp.ne_one
      exact h2
    · apply hsup p hp
      rw [← heq]
      exact (hpd.trans (dvd_pow_self y (by decide : 2 ≠ 0))).trans (dvd_mul_right _ _)
  exact ⟨D, hDmember, a, ha, n, hnpos, (congrArg Pell.Solution₁.x hn).symm, hsmooth⟩


theorem fundamental_y_dvd_unit {D X Y : ℕ} {a : Pell.Solution₁ (D : ℤ)}
    (ha : Pell.IsFundamental a) (hX : 1 < X)
    (hunit : X*X = D*(Y*Y)+1) : a.y.toNat ∣ Y := by
  let b : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk X Y (by
    have hz : (X : ℤ)*(X : ℤ) = (D : ℤ)*((Y : ℤ)*(Y : ℤ))+1 := by
      exact_mod_cast hunit
    nlinarith)
  have hbx : 0 < b.x := by dsimp [b]; exact_mod_cast (by omega : 0 < X)
  have hby : 0 ≤ b.y := by dsimp [b]; positivity
  obtain ⟨e, he⟩ := ha.eq_pow_of_nonneg hbx hby
  have hdiv := y_dvd_y_pow a e
  rw [← he] at hdiv
  have hy : (a.y.toNat : ℤ) = a.y := Int.toNat_of_nonneg ha.2.1.le
  rw [← Int.natCast_dvd_natCast, hy]
  exact hdiv

theorem fundamental_y_dvd_double {D : ℕ} {a : Pell.Solution₁ (D : ℤ)}
    (ha : Pell.IsFundamental a) (e : ℕ) :
    a.y.toNat ∣ (2*(a^e).y).toNat := by
  have hdiv := dvd_mul_of_dvd_right (y_dvd_y_pow a e) 2
  have hy : (a.y.toNat : ℤ) = a.y := Int.toNat_of_nonneg ha.2.1.le
  have he : (((2*(a^e).y).toNat : ℕ) : ℤ) = 2*(a^e).y :=
    Int.toNat_of_nonneg (double_y_nonneg a ha.1 ha.2.1 e)
  rw [← Int.natCast_dvd_natCast, hy, he]
  exact hdiv

theorem smooth_pair_fundamental {m : ℕ} (hm : 0 < m)
    (hs₀ : Smooth37 m) (hs₁ : Smooth37 (m+1)) :
    ∃ D ∈ productDivisors primeList37.reverse,
      ∃ a : Pell.Solution₁ (D : ℤ), Pell.IsFundamental a ∧
        Smooth37 a.y.toNat ∧
        ∃ e : ℕ, 0 < e ∧ (a^e).x = 2*(m : ℤ)+1 ∧
          (2*(a^e).y).toNat.primeFactors ⊆ smallPrimes := by
  obtain ⟨D,hD,a,ha,e,he,hx,hs⟩ :=
    exists_pell_candidate smallPrimes (by decide) smallPrimes_prime hm (by
      intro p hp hpd
      exact prime_mem_smallPrimes hp (smooth37_mul hs₀ hs₁ p hp hpd))
  have hdv : D ∣ primeList37.prod := by
    rw [primeList37_prod, ← smallPrimes_prod]
    exact (Nat.mem_divisors.mp hD).1
  have hrev : ∀ p ∈ primeList37.reverse, p.Prime := by
    simpa only [List.mem_reverse] using primeList37_prime
  have hdv' : D ∣ primeList37.reverse.prod := by simpa using hdv
  refine ⟨D, mem_productDivisors_of_dvd hrev hdv', a, ha, ?_, e,he,hx,hs⟩
  have hnz : (2*(a^e).y).toNat ≠ 0 := double_y_ne_zero a ha.1 ha.2.1 he
  exact smooth37_of_dvd (fundamental_y_dvd_double ha e)
    ((smooth37_iff_primeFactors hnz).mpr hs)

end S561

/- CFRecovery -/

namespace S561

/-! A finite, integer certificate for the small solutions of a Pell equation.
The completeness proof uses Legendre's theorem and unimodular fractional-linear maps. -/

structure CFMatrix where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def CFMatrix.step (M : CFMatrix) (q : ℕ) : CFMatrix :=
  ⟨M.a*q+M.b, M.a, M.c*q+M.d, M.c⟩

def CFMatrix.eval (M : CFMatrix) (x : ℚ) : ℚ :=
  (M.a*x+M.b)/(M.c*x+M.d)

def CFMatrix.Unimodular (M : CFMatrix) : Prop :=
  (M.a : ℤ)*M.d - (M.b : ℤ)*M.c = 1 ∨
  (M.a : ℤ)*M.d - (M.b : ℤ)*M.c = -1

lemma CFMatrix.unimodular_step {M : CFMatrix} (h : M.Unimodular) (q : ℕ) :
    (M.step q).Unimodular := by
  rcases h with h | h
  · right
    dsimp [Unimodular, step]
    linear_combination -h
  · left
    dsimp [Unimodular, step]
    linear_combination -h

lemma cf_convergent_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ x.convergent n := by
  induction n generalizing x with
  | zero =>
      simp only [Real.convergent_zero]
      exact_mod_cast Int.floor_nonneg.mpr hx
  | succ n ih =>
      rw [Real.convergent_succ]
      exact add_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hx)
        (inv_nonneg.mpr (ih (inv_nonneg.mpr (Int.fract_nonneg x))))

lemma cf_convergent_ge_one {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ x.convergent n := by
  have hf : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using hx)
  cases n with
  | zero => simpa only [Real.convergent_zero] using (show (1 : ℚ) ≤ (⌊x⌋ : ℚ) by exact_mod_cast hf)
  | succ n =>
      rw [Real.convergent_succ]
      exact le_add_of_le_of_nonneg (by exact_mod_cast hf)
        (inv_nonneg.mpr (cf_convergent_nonneg (inv_nonneg.mpr (Int.fract_nonneg x)) n))

lemma cf_coprime_linear {M : CFMatrix} (hM : M.Unimodular) {u v : ℤ}
    (h : IsCoprime u v) :
    IsCoprime ((M.a : ℤ)*u+M.b*v) ((M.c : ℤ)*u+M.d*v) := by
  obtain ⟨r,s,hrs⟩ := h
  rcases hM with hM | hM
  · refine ⟨r*M.d-s*M.c, s*M.a-r*M.b, ?_⟩
    calc
      _ = ((M.a : ℤ)*M.d-(M.b : ℤ)*M.c)*(r*u+s*v) := by ring
      _ = 1 := by rw [hM, hrs]; norm_num
  · refine ⟨-(r*M.d-s*M.c), -(s*M.a-r*M.b), ?_⟩
    calc
      _ = -(((M.a : ℤ)*M.d-(M.b : ℤ)*M.c)*(r*u+s*v)) := by ring
      _ = 1 := by rw [hM, hrs]; norm_num

lemma CFMatrix.den_eval {M : CFMatrix} (hM : M.Unimodular) (hpos : 0 < M.c+M.d)
    {x : ℚ} (hx : 1 ≤ x) :
    ((M.eval x).den : ℤ) = (M.c : ℤ)*x.num+M.d*x.den := by
  have hv : (0 : ℤ) < x.den := by exact_mod_cast x.pos
  have hu : (x.den : ℤ) ≤ x.num := by
    have h : (x.den : ℚ) ≤ x.num := by
      have := (le_div_iff₀ (show (0 : ℚ) < x.den by exact_mod_cast x.pos)).mp
        (show (1 : ℚ) ≤ (x.num : ℚ)/x.den by simpa only [Rat.num_div_den] using hx)
      simpa using this
    exact_mod_cast h
  have hu0 : 0 < x.num := hv.trans_le hu
  have hden : 0 < (M.c : ℤ)*x.num+M.d*x.den := by
    have hc : 0 ≤ (M.c : ℤ) := Int.natCast_nonneg _
    have hd : 0 ≤ (M.d : ℤ) := Int.natCast_nonneg _
    have hp : 0 < (M.c : ℤ)+(M.d : ℤ) := by exact_mod_cast hpos
    have hv1 : (1 : ℤ) ≤ x.den := by omega
    have hu1 : (1 : ℤ) ≤ x.num := by omega
    have hc' := le_mul_of_one_le_right hc hu1
    have hd' := le_mul_of_one_le_right hd hv1
    linarith
  have hcop := cf_coprime_linear hM (show IsCoprime x.num (x.den : ℤ) from by
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced))
  have heval : M.eval x =
      (((M.a : ℤ)*x.num+M.b*x.den : ℤ) : ℚ) /
        (((M.c : ℤ)*x.num+M.d*x.den : ℤ) : ℚ) := by
    dsimp [CFMatrix.eval]
    have hvq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast
    field_simp [hvq]
  rw [heval]
  exact Rat.den_div_eq_of_coprime hden (Int.isCoprime_iff_nat_coprime.mp hcop)

lemma CFMatrix.den_eval_ge {M : CFMatrix} (hM : M.Unimodular) (hpos : 0 < M.c+M.d)
    {x : ℚ} (hx : 1 ≤ x) : M.c ≤ (M.eval x).den := by
  have he := CFMatrix.den_eval (M := M) hM hpos hx
  have hv : (0 : ℤ) < x.den := by exact_mod_cast x.pos
  have hu : (0 : ℤ) < x.num := by
    exact Rat.num_pos.mpr (lt_of_lt_of_le (by norm_num) hx)
  have h : (M.c : ℤ) ≤ ((M.eval x).den : ℤ) := by
    rw [he]
    have hc : 0 ≤ (M.c : ℤ) := Int.natCast_nonneg _
    have hd : 0 ≤ (M.d : ℤ) := Int.natCast_nonneg _
    have hu1 : (1 : ℤ) ≤ x.num := by omega
    have hc' := le_mul_of_one_le_right hc hu1
    have hd' := mul_nonneg hd hv.le
    linarith
  exact_mod_cast h

lemma CFMatrix.den_eval_nat {M : CFMatrix} (hM : M.Unimodular)
    (hpos : 0 < M.c+M.d) {q : ℕ} (hq : 1 ≤ q) :
    (M.eval q).den = M.c*q+M.d := by
  have h := CFMatrix.den_eval (M := M) hM hpos (show (1 : ℚ) ≤ q by exact_mod_cast hq)
  have h' : ((M.eval q).den : ℤ) = ((M.c*q+M.d : ℕ) : ℤ) := by simpa using h
  exact_mod_cast h'

lemma CFMatrix.step_pos {M : CFMatrix} (hpos : 0 < M.c+M.d) {q : ℕ} (hq : 1 ≤ q) :
    0 < (M.step q).c + (M.step q).d := by
  dsimp [step]
  have hle : M.c ≤ M.c*q := by simpa using Nat.mul_le_mul_left M.c hq
  omega

lemma CFMatrix.eval_step {M : CFMatrix} (hpos : 0 < M.c+M.d) {a : ℕ} (ha : 1 ≤ a)
    {x : ℚ} (hx : 1 ≤ x) :
    M.eval ((a : ℚ)+x⁻¹) = (M.step a).eval x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hc : (0 : ℚ) ≤ M.c := Nat.cast_nonneg _
  have hd : (0 : ℚ) ≤ M.d := Nat.cast_nonneg _
  have hcd : (0 : ℚ) < M.c+M.d := by exact_mod_cast hpos
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hca : (M.c : ℚ) ≤ M.c*a := le_mul_of_one_le_right hc ha'
  have hinner : 0 < (M.c : ℚ)*a+M.d := by linarith
  have hden : 0 < ((M.c : ℚ)*a+M.d)*x+M.c :=
    add_pos_of_pos_of_nonneg (mul_pos hinner hx0) hc
  have hold : 0 < (M.c : ℚ)*((a : ℚ)+x⁻¹)+M.d := by
    have hi : 0 < x⁻¹ := inv_pos.mpr hx0
    have hmul : 0 ≤ (M.c : ℚ)*x⁻¹ := mul_nonneg hc hi.le
    nlinarith
  dsimp [eval, step]
  push_cast
  field_simp [hx0.ne', hden.ne', hold.ne'] <;> ring

lemma cf_pell_den {D x y : ℕ} (hy : 0 < y) (h : x*x = D*(y*y)+1) :
    ((x : ℚ)/y).den = y := by
  have hz : (x : ℤ)*(x : ℤ)-(D : ℤ)*((y : ℤ)*(y : ℤ)) = 1 := by
    have hh : (x : ℤ)*(x : ℤ) = (D : ℤ)*((y : ℤ)*(y : ℤ))+1 := by exact_mod_cast h
    omega
  have hc : IsCoprime (x : ℤ) (y : ℤ) := by
    refine ⟨x, -(D : ℤ)*y, ?_⟩
    nlinarith [hz]
  have := Rat.den_div_eq_of_coprime (by exact_mod_cast hy : (0 : ℤ) < y)
    (Int.isCoprime_iff_nat_coprime.mp hc)
  have hh : ((((x : ℚ)/y).den : ℕ) : ℤ) = (y : ℤ) := by
    simpa only [Int.cast_natCast] using this
  exact Int.natCast_inj.mp hh

noncomputable def cfSurd (D P Q : ℕ) : ℝ := (Real.sqrt D+P)/Q

lemma cf_sqrt_bounds {D s : ℕ} (hl : s*s < D) (hu : D < (s+1)*(s+1)) :
    (s : ℝ) < Real.sqrt D ∧ Real.sqrt D < s+1 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D by positivity)
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hr := Real.sqrt_nonneg (D : ℝ)
  have hl' : (s : ℝ)*s < D := by exact_mod_cast hl
  have hu' : (D : ℝ) < (s+1)*(s+1) := by exact_mod_cast hu
  constructor <;> nlinarith

lemma cf_surd_floor {D s P Q : ℕ} (hl : s*s < D) (hu : D < (s+1)*(s+1))
    (hQ : 0 < Q) : ⌊cfSurd D P Q⌋ = ((s+P)/Q : ℕ) := by
  obtain ⟨hlo,hhi⟩ := cf_sqrt_bounds hl hu
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let a := (s+P)/Q
  have ha : a*Q ≤ s+P := Nat.div_mul_le_self _ _
  have hb : s+P < (a+1)*Q := by simpa [a, Nat.mul_comm] using Nat.lt_mul_div_succ (s+P) hQ
  have ha' : (a : ℝ)*Q ≤ s+P := by exact_mod_cast ha
  have hb' : (s : ℝ)+P+1 ≤ (a+1)*Q := by exact_mod_cast (show s+P+1 ≤ (a+1)*Q by omega)
  apply Int.floor_eq_iff.mpr
  dsimp [cfSurd]
  constructor
  · rw [le_div_iff₀ hQ']
    change (a : ℝ)*Q ≤ Real.sqrt D+P
    linarith
  · rw [div_lt_iff₀ hQ']
    change Real.sqrt D+(P : ℝ) < ((a : ℝ)+1)*Q
    linarith

lemma cf_surd_ge_one {D s P Q : ℕ} (hl : s*s < D) (hu : D < (s+1)*(s+1))
    (hQ : 0 < Q) (h : Q ≤ s+P) : 1 ≤ cfSurd D P Q := by
  have hsr := (cf_sqrt_bounds hl hu).1
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h' : (Q : ℝ) ≤ s+P := by exact_mod_cast h
  dsimp [cfSurd]
  rw [le_div_iff₀ hQ']
  linarith

lemma cf_surd_step {D s P Q a P' Q' : ℕ}
    (hl : s*s < D) (hu : D < (s+1)*(s+1))
    (hQ : 0 < Q) (hQ' : 0 < Q')
    (ha : a = (s+P)/Q) (hP : P+P' = a*Q) (hP' : P' ≤ s)
    (heq : Q*Q'+P'*P' = D) :
    (Int.fract (cfSurd D P Q))⁻¹ = cfSurd D P' Q' := by
  have hfloor : ⌊cfSurd D P Q⌋ = (a : ℤ) := by rw [cf_surd_floor hl hu hQ, ha]
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hQ'0 : (Q' : ℝ) ≠ 0 := by exact_mod_cast hQ'.ne'
  have hP0 : (P : ℝ)+P' = (a : ℝ)*Q := by exact_mod_cast hP
  have heq0 : (Q : ℝ)*Q'+(P' : ℝ)*P' = D := by exact_mod_cast heq
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D by positivity)
  have hr : (P' : ℝ) < Real.sqrt D := by
    have : (P' : ℝ) ≤ s := by exact_mod_cast hP'
    exact this.trans_lt (cf_sqrt_bounds hl hu).1
  have hfr : Int.fract (cfSurd D P Q) = (Real.sqrt D-P')/Q := by
    rw [Int.fract, hfloor]
    dsimp [cfSurd]
    push_cast
    field_simp
    linarith
  rw [hfr]
  dsimp [cfSurd]
  rw [inv_div]
  have hs0 : Real.sqrt D-(P' : ℝ) ≠ 0 := sub_ne_zero.mpr hr.ne'
  field_simp
  nlinarith

def cfRecoverAux (D s Z : ℕ) (out : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → CFMatrix → Bool
  | 0, _, _, M => decide (Z < M.c)
  | fuel+1, P, Q, M =>
    let a := (s+P)/Q
    let P' := a*Q-P
    let Q' := (D-P'*P')/Q
    let M' := M.step a
    decide ((0 < Q ∧ 0 < Q' ∧ 1 ≤ a ∧ P+P' = a*Q ∧ P' ≤ s ∧
      Q*Q'+P'*P' = D ∧ Q' ≤ s+P') ∧
      (M'.c ≤ Z → M'.a*M'.a = D*(M'.c*M'.c)+1 → (M'.a,M'.c) ∈ out)) &&
      cfRecoverAux D s Z out fuel P' Q' M'

def cfRecoverCheck (D s Z : ℕ) (out : List (ℕ × ℕ)) (fuel : ℕ) : Bool :=
  cfRecoverAux D s Z out fuel 0 1 ⟨1,0,0,1⟩

lemma cf_pell_legendre {D s x y : ℕ} (hl : s*s < D) (hu : D < (s+1)*(s+1))
    (hx : 1 < x) (hy : 0 < y) (hp : x*x = D*(y*y)+1) :
    ∃ n : ℕ, (x : ℚ)/y = (Real.sqrt D).convergent n := by
  apply Real.exists_rat_eq_convergent
  rw [cf_pell_den hy hp]
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hs : 1 ≤ s := by
    by_contra hh
    have : s = 0 := by omega
    subst s
    norm_num at hl hu
    omega
  have hr : (1 : ℝ) < Real.sqrt D :=
    lt_of_le_of_lt (by exact_mod_cast hs) (cf_sqrt_bounds hl hu).1
  have hr0 := Real.sqrt_nonneg (D : ℝ)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D by positivity)
  have hp' : (x : ℝ)*(x : ℝ) = D*((y : ℝ)*y)+1 := by exact_mod_cast hp
  have hmul : Real.sqrt D*(y : ℝ) < x := by
    have hpos : 0 ≤ Real.sqrt D*(y : ℝ) := mul_nonneg hr0 hy'.le
    have he : (Real.sqrt D*(y : ℝ))^2 = (D : ℝ)*(y*y) := by
      rw [mul_pow, hsq]
      ring
    nlinarith
  have hrat : Real.sqrt D < (x : ℝ)/y := (lt_div_iff₀ hy').mpr hmul
  have hi : ((x : ℝ)/y-Real.sqrt D)*(y : ℝ)^2*((x : ℝ)/y+Real.sqrt D) = 1 := by
    calc
      _ = (((x : ℝ)/y)*y)^2-(Real.sqrt D*(y : ℝ))^2 := by ring
      _ = (x : ℝ)^2-(Real.sqrt D*(y : ℝ))^2 := by rw [div_mul_cancel₀ _ hy'.ne']
      _ = 1 := by rw [mul_pow, hsq]; nlinarith [hp']
  have hb : 2 < (x : ℝ)/y+Real.sqrt D := by linarith
  have hpos : 0 < ((x : ℝ)/y-Real.sqrt D)*(y : ℝ)^2 := by positivity
  have hlt := mul_lt_mul_of_pos_left hb hpos
  rw [hi] at hlt
  push_cast
  rw [abs_of_neg (sub_neg.mpr hrat)]
  rw [lt_div_iff₀ (show (0 : ℝ) < 2*(y : ℝ)^2 by positivity)]
  nlinarith

private lemma cfRecoverAux_sound (D s Z : ℕ) (out : List (ℕ × ℕ))
    (hl : s*s < D) (hu : D < (s+1)*(s+1)) :
    ∀ fuel P Q M, M.Unimodular → 0 < M.c+M.d → 1 ≤ cfSurd D P Q →
      cfRecoverAux D s Z out fuel P Q M = true →
      ∀ x y : ℕ, 1 < x → 0 < y → x*x = D*(y*y)+1 → y ≤ Z →
      ∀ n : ℕ, (x : ℚ)/y = M.eval ((cfSurd D P Q).convergent n) →
        (x,y) ∈ out := by
  intro fuel
  induction fuel with
  | zero =>
      intro P Q M hM hpos hξ hcheck x y hx hy hp hyZ n heq
      have hstop : Z < M.c := by simpa [cfRecoverAux] using hcheck
      have hbound := CFMatrix.den_eval_ge (M := M) hM hpos (cf_convergent_ge_one hξ n)
      rw [← heq, cf_pell_den hy hp] at hbound
      omega
  | succ fuel ih =>
      intro P Q M hM hpos hξ hcheck x y hx hy hp hyZ n heq
      let a := (s+P)/Q
      let P' := a*Q-P
      let Q' := (D-P'*P')/Q
      let M' := M.step a
      have hdecoded : ((0 < Q ∧ 0 < Q' ∧ 1 ≤ a ∧ P+P' = a*Q ∧ P' ≤ s ∧
          Q*Q'+P'*P' = D ∧ Q' ≤ s+P') ∧
          (M'.c ≤ Z → M'.a*M'.a = D*(M'.c*M'.c)+1 → (M'.a,M'.c) ∈ out)) ∧
          cfRecoverAux D s Z out fuel P' Q' M' = true := by
        simpa only [cfRecoverAux, Bool.and_eq_true, decide_eq_true_eq] using hcheck
      obtain ⟨⟨⟨hQ,hQ',ha,hP,hP',hD,hnext⟩,hmem⟩,hrec⟩ := hdecoded
      have hfloor : ⌊cfSurd D P Q⌋ = (a : ℤ) := cf_surd_floor hl hu hQ
      have hnextid := cf_surd_step hl hu hQ hQ' rfl hP hP' hD
      have hξ' : 1 ≤ cfSurd D P' Q' := cf_surd_ge_one hl hu hQ' hnext
      cases n with
      | zero =>
          have heq' : (x : ℚ)/y = M.eval (a : ℚ) := by
            simpa only [Real.convergent_zero, hfloor, Int.cast_natCast] using heq
          have hyEq : y = M'.c := by
            have he := congrArg Rat.den heq'
            rw [cf_pell_den hy hp, CFMatrix.den_eval_nat (M := M) hM hpos ha] at he
            exact he
          have hxEq : x = M'.a := by
            have hyy : (M'.c : ℚ) ≠ 0 := by rw [← hyEq]; exact_mod_cast hy.ne'
            have he : (x : ℚ)/M'.c = (M'.a : ℚ)/M'.c := by
              simpa [hyEq, CFMatrix.eval, M', CFMatrix.step] using heq'
            exact_mod_cast (div_left_inj' hyy).mp he
          rw [hxEq,hyEq]
          exact hmem (hyEq ▸ hyZ) (by simpa only [← hxEq, ← hyEq] using hp)
      | succ n =>
          have heq' : (x : ℚ)/y = M'.eval ((cfSurd D P' Q').convergent n) := by
            rw [Real.convergent_succ, hfloor, hnextid] at heq
            simpa only [Int.cast_natCast, CFMatrix.eval_step (M := M) hpos ha
              (cf_convergent_ge_one hξ' n)] using heq
          exact ih P' Q' M' (CFMatrix.unimodular_step (M := M) hM a)
            (CFMatrix.step_pos (M := M) hpos ha)
            hξ' hrec x y hx hy hp hyZ n heq'

theorem cfRecoverCheck_sound (D s Z : ℕ) (out : List (ℕ × ℕ)) (fuel : ℕ)
    (hl : s*s < D) (hu : D < (s+1)*(s+1))
    (hcheck : cfRecoverCheck D s Z out fuel = true)
    (x y : ℕ) (hx : 1 < x) (hy : 0 < y) (hp : x*x = D*(y*y)+1) (hyZ : y ≤ Z) :
    (x,y) ∈ out := by
  have hs : 1 ≤ s := by
    by_contra hh
    have : s = 0 := by omega
    subst s
    norm_num at hl hu
    omega
  obtain ⟨n,hn⟩ := cf_pell_legendre hl hu hx hy hp
  apply cfRecoverAux_sound D s Z out hl hu fuel 0 1 ⟨1,0,0,1⟩
    (by norm_num [CFMatrix.Unimodular]) (by norm_num)
    (cf_surd_ge_one hl hu (by norm_num) (by simpa using hs)) hcheck x y hx hy hp hyZ n
  simpa [CFMatrix.eval, cfSurd] using hn

end S561

/- CFData -/

namespace S561

/-! Exact continued-fraction recovery certificates for the nontrivial divisors
of the product of all primes at most 37. The ordering is the subset-mask ordering. -/

structure CFRecord where
  D : ℕ
  s : ℕ
  Z : ℕ
  out : List (ℕ × ℕ)
  fuel : ℕ
  deriving DecidableEq, Repr

def CFRecord.check (r : CFRecord) : Bool :=
  cfRecoverCheck r.D r.s r.Z r.out r.fuel

noncomputable def cfChunk000 : List CFRecord := [
  ⟨2,1,2,[(3,2)],3⟩,
  ⟨3,1,1,[(2,1)],3⟩,
  ⟨6,2,2,[(5,2)],3⟩,
  ⟨5,2,4,[(9,4)],3⟩,
  ⟨10,3,6,[(19,6)],3⟩,
  ⟨15,3,1,[(4,1)],3⟩,
  ⟨30,5,2,[(11,2)],3⟩,
  ⟨7,2,3,[(8,3)],5⟩,
  ⟨14,3,4,[(15,4)],5⟩,
  ⟨21,4,12,[(55,12)],7⟩,
  ⟨42,6,2,[(13,2)],3⟩,
  ⟨35,5,1,[(6,1)],3⟩,
  ⟨70,8,30,[(251,30)],7⟩,
  ⟨105,10,4,[(41,4)],3⟩,
  ⟨210,14,2,[(29,2)],3⟩,
  ⟨11,3,3,[(10,3)],3⟩,
  ⟨22,4,42,[(197,42)],7⟩,
  ⟨33,5,4,[(23,4)],5⟩,
  ⟨66,8,8,[(65,8)],3⟩,
  ⟨55,7,12,[(89,12)],5⟩,
  ⟨110,10,2,[(21,2)],3⟩,
  ⟨165,12,84,[(1079,84)],7⟩,
  ⟨330,18,6,[(109,6)],3⟩,
  ⟨77,8,40,[(351,40)],7⟩,
  ⟨154,12,1716,[(21295,1716)],11⟩,
  ⟨231,15,5,[(76,5)],3⟩,
  ⟨462,21,2,[(43,2)],3⟩,
  ⟨385,19,4884,[(95831,4884)],17⟩,
  ⟨770,27,4,[(111,4)],5⟩,
  ⟨1155,33,1,[(34,1)],3⟩,
  ⟨2310,48,16,[(769,16)],3⟩,
  ⟨13,3,180,[(649,180)],11⟩,
  ⟨26,5,10,[(51,10)],3⟩,
  ⟨39,6,4,[(25,4)],3⟩,
  ⟨78,8,6,[(53,6)],5⟩,
  ⟨65,8,16,[(129,16)],3⟩,
  ⟨130,11,570,[(6499,570)],7⟩,
  ⟨195,13,1,[(14,1)],3⟩,
  ⟨390,19,4,[(79,4)],5⟩,
  ⟨91,9,165,[(1574,165)],9⟩,
  ⟨182,13,2,[(27,2)],3⟩,
  ⟨273,16,44,[(727,44)],7⟩,
  ⟨546,23,30,[(701,30)],7⟩,
  ⟨455,21,3,[(64,3)],3⟩,
  ⟨910,30,6,[(181,6)],3⟩,
  ⟨1365,36,684,[(25271,684)],7⟩,
  ⟨2730,52,4,[(209,4)],3⟩,
  ⟨143,11,1,[(12,1)],3⟩,
  ⟨286,16,294,[],8⟩,
  ⟨429,20,1008,[],9⟩,
  ⟨858,29,24,[(703,24)],5⟩,
  ⟨715,26,69,[],7⟩,
  ⟨1430,37,352,[(13311,352)],9⟩,
  ⟨2145,46,608,[(28159,608)],7⟩,
  ⟨4290,65,2,[(131,2)],3⟩,
  ⟨1001,31,4,[],6⟩,
  ⟨2002,44,24,[],6⟩,
  ⟨3003,54,5,[(274,5)],5⟩,
  ⟨6006,77,2,[(155,2)],3⟩,
  ⟨5005,70,1512,[],8⟩,
  ⟨10010,100,20,[(2001,20)],3⟩,
  ⟨15015,122,28,[(3431,28)],7⟩,
  ⟨30030,173,24,[(4159,24)],5⟩,
  ⟨17,4,8,[(33,8)],3⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk000_checked : cfChunk000.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk001 : List CFRecord := [
  ⟨34,5,6,[(35,6)],5⟩,
  ⟨51,7,7,[(50,7)],3⟩,
  ⟨102,10,10,[(101,10)],3⟩,
  ⟨85,9,756,[],8⟩,
  ⟨170,13,26,[(339,26)],3⟩,
  ⟨255,15,1,[(16,1)],3⟩,
  ⟨510,22,12,[(271,12)],7⟩,
  ⟨119,10,11,[(120,11)],5⟩,
  ⟨238,15,756,[(11663,756)],9⟩,
  ⟨357,18,180,[(3401,180)],7⟩,
  ⟨714,26,154,[(4115,154)],11⟩,
  ⟨595,24,759,[(18514,759)],11⟩,
  ⟨1190,34,2,[(69,2)],3⟩,
  ⟨1785,42,4,[(169,4)],3⟩,
  ⟨3570,59,4,[(239,4)],5⟩,
  ⟨187,13,3,[],5⟩,
  ⟨374,19,174,[(3365,174)],7⟩,
  ⟨561,23,248,[],10⟩,
  ⟨1122,33,2,[(67,2)],3⟩,
  ⟨935,30,45,[(1376,45)],9⟩,
  ⟨1870,43,36,[],4⟩,
  ⟨2805,52,1404,[(74359,1404)],7⟩,
  ⟨5610,74,10,[(749,10)],5⟩,
  ⟨1309,36,204516,[],14⟩,
  ⟨2618,51,6,[(307,6)],3⟩,
  ⟨3927,62,3,[(188,3)],5⟩,
  ⟨7854,88,2,[],5⟩,
  ⟨6545,80,2024,[],9⟩,
  ⟨13090,114,66,[],6⟩,
  ⟨19635,140,8,[(1121,8)],3⟩,
  ⟨39270,198,6,[(1189,6)],3⟩,
  ⟨221,14,112,[(1665,112)],7⟩,
  ⟨442,21,42,[(883,42)],3⟩,
  ⟨663,25,4,[(103,4)],5⟩,
  ⟨1326,36,70,[(2549,70)],7⟩,
  ⟨1105,33,48,[],5⟩,
  ⟨2210,47,2,[],3⟩,
  ⟨3315,57,217,[(12494,217)],11⟩,
  ⟨6630,81,266,[(21659,266)],9⟩,
  ⟨1547,39,3,[(118,3)],3⟩,
  ⟨3094,55,3978,[],14⟩,
  ⟨4641,68,8,[(545,8)],3⟩,
  ⟨9282,96,102,[(9827,102)],7⟩,
  ⟨7735,87,7644,[(672281,7644)],11⟩,
  ⟨15470,124,222,[],9⟩,
  ⟨23205,152,1368,[],7⟩,
  ⟨46410,215,812,[(174929,812)],7⟩,
  ⟨2431,49,585,[],12⟩,
  ⟨4862,69,22,[],7⟩,
  ⟨7293,85,60,[],6⟩,
  ⟨14586,120,2,[],4⟩,
  ⟨12155,110,4,[(441,4)],3⟩,
  ⟨24310,155,12,[(1871,12)],5⟩,
  ⟨36465,190,294060,[],13⟩,
  ⟨72930,270,18,[(4861,18)],3⟩,
  ⟨17017,130,3348,[],13⟩,
  ⟨34034,184,17298,[],10⟩,
  ⟨51051,225,5,[],4⟩,
  ⟨102102,319,176,[],8⟩,
  ⟨85085,291,900,[],8⟩,
  ⟨170170,412,60,[(24751,60)],7⟩,
  ⟨255255,505,2508,[(1267111,2508)],11⟩,
  ⟨510510,714,2,[(1429,2)],3⟩,
  ⟨19,4,39,[(170,39)],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk001_checked : cfChunk001.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk002 : List CFRecord := [
  ⟨38,6,6,[(37,6)],3⟩,
  ⟨57,7,20,[(151,20)],7⟩,
  ⟨114,10,96,[(1025,96)],7⟩,
  ⟨95,9,4,[(39,4)],5⟩,
  ⟨190,13,3774,[(52021,3774)],15⟩,
  ⟨285,16,144,[(2431,144)],7⟩,
  ⟨570,23,8,[(191,8)],5⟩,
  ⟨133,11,5220,[],14⟩,
  ⟨266,16,42,[(685,42)],5⟩,
  ⟨399,19,1,[(20,1)],3⟩,
  ⟨798,28,4,[(113,4)],3⟩,
  ⟨665,25,532,[(13719,532)],11⟩,
  ⟨1330,36,162,[],9⟩,
  ⟨1995,44,3,[(134,3)],5⟩,
  ⟨3990,63,6,[(379,6)],3⟩,
  ⟨209,14,3220,[(46551,3220)],9⟩,
  ⟨418,20,1656,[(33857,1656)],7⟩,
  ⟨627,25,25,[(626,25)],3⟩,
  ⟨1254,35,238,[],7⟩,
  ⟨1045,32,14112,[(456191,14112)],9⟩,
  ⟨2090,45,448,[(20481,448)],11⟩,
  ⟨3135,55,1,[(56,1)],3⟩,
  ⟨6270,79,60,[(4751,60)],5⟩,
  ⟨1463,38,4,[(153,4)],3⟩,
  ⟨2926,54,1710,[],7⟩,
  ⟨4389,66,4,[(265,4)],3⟩,
  ⟨8778,93,754,[(70643,754)],9⟩,
  ⟨7315,85,36,[(3079,36)],7⟩,
  ⟨14630,120,22,[(2661,22)],5⟩,
  ⟨21945,148,44,[],5⟩,
  ⟨43890,209,2,[(419,2)],3⟩,
  ⟨247,15,81,[],9⟩,
  ⟨494,22,62,[],7⟩,
  ⟨741,27,108,[],6⟩,
  ⟨1482,38,2,[(77,2)],3⟩,
  ⟨1235,35,7,[(246,7)],3⟩,
  ⟨2470,49,432,[],9⟩,
  ⟨3705,60,240,[],11⟩,
  ⟨7410,86,3626,[(312131,3626)],7⟩,
  ⟨1729,41,132,[],11⟩,
  ⟨3458,58,210,[(12349,210)],7⟩,
  ⟨5187,72,48,[(3457,48)],3⟩,
  ⟨10374,101,44,[],8⟩,
  ⟨8645,92,92,[],5⟩,
  ⟨17290,131,4224,[],12⟩,
  ⟨25935,161,23,[(3704,23)],3⟩,
  ⟨51870,227,4,[(911,4)],5⟩,
  ⟨2717,52,8,[(417,8)],3⟩,
  ⟨5434,73,3510,[],11⟩,
  ⟨8151,90,145,[],9⟩,
  ⟨16302,127,1400,[(178751,1400)],9⟩,
  ⟨13585,116,48,[],6⟩,
  ⟨27170,164,6,[(989,6)],5⟩,
  ⟨40755,201,272,[(54911,272)],7⟩,
  ⟨81510,285,2,[(571,2)],3⟩,
  ⟨19019,137,12,[],5⟩,
  ⟨38038,195,30,[(5851,30)],3⟩,
  ⟨57057,238,112,[(26753,112)],7⟩,
  ⟨114114,337,70,[],6⟩,
  ⟨95095,308,33,[],6⟩,
  ⟨190190,436,2,[],3⟩,
  ⟨285285,534,2484,[],8⟩,
  ⟨570570,755,2,[],4⟩,
  ⟨323,17,1,[(18,1)],3⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk002_checked : cfChunk002.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk003 : List CFRecord := [
  ⟨646,25,12,[(305,12)],5⟩,
  ⟨969,31,5980,[],14⟩,
  ⟨1938,44,44,[(1937,44)],3⟩,
  ⟨1615,40,588,[],8⟩,
  ⟨3230,56,6,[(341,6)],5⟩,
  ⟨4845,69,5544,[],12⟩,
  ⟨9690,98,3360,[(330751,3360)],11⟩,
  ⟨2261,47,20,[(951,20)],7⟩,
  ⟨4522,67,2136750,[(143687501,2136750)],15⟩,
  ⟨6783,82,39,[(3212,39)],7⟩,
  ⟨13566,116,30,[],6⟩,
  ⟨11305,106,276,[],6⟩,
  ⟨22610,150,4,[],5⟩,
  ⟨33915,184,156,[(28729,156)],5⟩,
  ⟨67830,260,14,[],6⟩,
  ⟨3553,59,12,[],7⟩,
  ⟨7106,84,312,[],10⟩,
  ⟨10659,103,33,[],5⟩,
  ⟨21318,146,2,[],3⟩,
  ⟨17765,133,28,[],6⟩,
  ⟨35530,188,18,[],4⟩,
  ⟨53295,230,7,[(1616,7)],5⟩,
  ⟨106590,326,8,[],4⟩,
  ⟨24871,157,455700,[],15⟩,
  ⟨49742,223,110,[],5⟩,
  ⟨74613,273,1154400,[],8⟩,
  ⟨149226,386,4,[],4⟩,
  ⟨124355,352,23200,[(8181249,23200)],15⟩,
  ⟨248710,498,24,[(11969,24)],7⟩,
  ⟨373065,610,52,[],8⟩,
  ⟨746130,863,200,[],11⟩,
  ⟨4199,64,5,[(324,5)],5⟩,
  ⟨8398,91,44160,[(4046849,44160)],17⟩,
  ⟨12597,112,679140,[],12⟩,
  ⟨25194,158,2,[],4⟩,
  ⟨20995,144,39,[],8⟩,
  ⟨41990,204,28,[],6⟩,
  ⟨62985,250,12,[],4⟩,
  ⟨125970,354,28,[],6⟩,
  ⟨29393,171,5180,[],11⟩,
  ⟨58786,242,66,[],6⟩,
  ⟨88179,296,185,[],8⟩,
  ⟨176358,419,20,[(8399,20)],5⟩,
  ⟨146965,383,2208,[],10⟩,
  ⟨293930,542,96,[],6⟩,
  ⟨440895,663,1,[(664,1)],3⟩,
  ⟨881790,939,110,[],5⟩,
  ⟨46189,214,288,[],7⟩,
  ⟨92378,303,16,[(4863,16)],5⟩,
  ⟨138567,372,35,[],4⟩,
  ⟨277134,526,20,[],6⟩,
  ⟨230945,480,7392,[],13⟩,
  ⟨461890,679,18,[],8⟩,
  ⟨692835,832,4,[],5⟩,
  ⟨1385670,1177,4116,[],11⟩,
  ⟨323323,568,2496,[(1419263,2496)],13⟩,
  ⟨646646,804,14,[],5⟩,
  ⟨969969,984,92,[],8⟩,
  ⟨1939938,1392,1736,[],9⟩,
  ⟨1616615,1271,9,[],4⟩,
  ⟨3233230,1798,714,[],10⟩,
  ⟨4849845,2202,5940,[],6⟩,
  ⟨9699690,3114,484,[],8⟩,
  ⟨23,4,5,[(24,5)],5⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk003_checked : cfChunk003.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk004 : List CFRecord := [
  ⟨46,6,3588,[(24335,3588)],13⟩,
  ⟨69,8,936,[(7775,936)],9⟩,
  ⟨138,11,4,[(47,4)],5⟩,
  ⟨115,10,105,[(1126,105)],11⟩,
  ⟨230,15,6,[(91,6)],3⟩,
  ⟨345,18,364,[(6761,364)],11⟩,
  ⟨690,26,56,[(1471,56)],7⟩,
  ⟨161,12,928,[(11775,928)],11⟩,
  ⟨322,17,18,[(323,18)],5⟩,
  ⟨483,21,1,[(22,1)],3⟩,
  ⟨966,31,1850,[(57499,1850)],7⟩,
  ⟨805,28,1224,[],9⟩,
  ⟨1610,40,8,[(321,8)],3⟩,
  ⟨2415,49,7,[(344,7)],3⟩,
  ⟨4830,69,2,[(139,2)],3⟩,
  ⟨253,15,202604220,[(3222617399,202604220)],23⟩,
  ⟨506,22,2,[(45,2)],3⟩,
  ⟨759,27,20,[(551,20)],7⟩,
  ⟨1518,38,26,[(1013,26)],5⟩,
  ⟨1265,35,60,[],7⟩,
  ⟨2530,50,234,[],8⟩,
  ⟨3795,61,280,[(17249,280)],11⟩,
  ⟨7590,87,1650,[(143749,1650)],7⟩,
  ⟨1771,42,12,[(505,12)],3⟩,
  ⟨3542,59,68,[(4047,68)],7⟩,
  ⟨5313,72,620,[],7⟩,
  ⟨10626,103,6,[],3⟩,
  ⟨8855,94,99,[(9316,99)],5⟩,
  ⟨17710,133,2730,[],7⟩,
  ⟨26565,162,324,[],6⟩,
  ⟨53130,230,2,[(461,2)],3⟩,
  ⟨299,17,24,[(415,24)],5⟩,
  ⟨598,24,64380,[(1574351,64380)],11⟩,
  ⟨897,29,20,[(599,20)],5⟩,
  ⟨1794,42,8,[],5⟩,
  ⟨1495,38,3,[(116,3)],5⟩,
  ⟨2990,54,2,[],4⟩,
  ⟨4485,66,2244,[(150281,2244)],7⟩,
  ⟨8970,94,238,[(22541,238)],9⟩,
  ⟨2093,45,4,[(183,4)],5⟩,
  ⟨4186,64,6,[],5⟩,
  ⟨6279,79,25,[],5⟩,
  ⟨12558,112,16,[(1793,16)],3⟩,
  ⟨10465,102,15180,[],12⟩,
  ⟨20930,144,186,[(26909,186)],7⟩,
  ⟨31395,177,864,[(153089,864)],9⟩,
  ⟨62790,250,2622,[(657019,2622)],15⟩,
  ⟨3289,57,3648,[],10⟩,
  ⟨6578,81,38,[],6⟩,
  ⟨9867,99,3,[(298,3)],3⟩,
  ⟨19734,140,22,[],5⟩,
  ⟨16445,128,252,[],6⟩,
  ⟨32890,181,6,[],5⟩,
  ⟨49335,222,1820,[(404249,1820)],9⟩,
  ⟨98670,314,68,[],5⟩,
  ⟨23023,151,15,[(2276,15)],7⟩,
  ⟨46046,214,12,[(2575,12)],7⟩,
  ⟨69069,262,60,[],7⟩,
  ⟨138138,371,54560,[],13⟩,
  ⟨115115,339,3325,[(1128126,3325)],7⟩,
  ⟨230230,479,74100,[],13⟩,
  ⟨345345,587,380,[],9⟩,
  ⟨690690,831,320,[],8⟩,
  ⟨391,19,63,[],9⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk004_checked : cfChunk004.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk005 : List CFRecord := [
  ⟨782,27,28,[(783,28)],5⟩,
  ⟨1173,34,4,[(137,4)],3⟩,
  ⟨2346,48,6,[],4⟩,
  ⟨1955,44,65,[(2874,65)],7⟩,
  ⟨3910,62,42,[],7⟩,
  ⟨5865,76,12,[(919,12)],7⟩,
  ⟨11730,108,6,[],4⟩,
  ⟨2737,52,792,[],9⟩,
  ⟨5474,73,74,[(5475,74)],5⟩,
  ⟨8211,90,1,[],4⟩,
  ⟨16422,128,182,[(23323,182)],7⟩,
  ⟨13685,116,116,[],5⟩,
  ⟨27370,165,114,[],9⟩,
  ⟨41055,202,777,[(157436,777)],15⟩,
  ⟨82110,286,558,[],9⟩,
  ⟨4301,65,2268,[],12⟩,
  ⟨8602,92,78,[],6⟩,
  ⟨12903,113,2156,[(244903,2156)],11⟩,
  ⟨25806,160,406,[],9⟩,
  ⟨21505,146,48,[(7039,48)],9⟩,
  ⟨43010,207,592,[],11⟩,
  ⟨64515,253,1,[(254,1)],3⟩,
  ⟨129030,359,8580,[],14⟩,
  ⟨30107,173,28,[],5⟩,
  ⟨60214,245,1080,[],8⟩,
  ⟨90321,300,840,[(252449,840)],11⟩,
  ⟨180642,425,50,[(21251,50)],3⟩,
  ⟨150535,387,135,[],5⟩,
  ⟨301070,548,2046,[],10⟩,
  ⟨451605,672,64,[(43009,64)],3⟩,
  ⟨903210,950,70,[],6⟩,
  ⟨5083,71,36,[],7⟩,
  ⟨10166,100,1120,[],11⟩,
  ⟨15249,123,76,[(9385,76)],5⟩,
  ⟨30498,174,22,[],7⟩,
  ⟨25415,159,19,[],8⟩,
  ⟨50830,225,78,[],5⟩,
  ⟨76245,276,8,[(2209,8)],3⟩,
  ⟨152490,390,2,[(781,2)],3⟩,
  ⟨35581,188,8556,[],11⟩,
  ⟨71162,266,18,[],6⟩,
  ⟨106743,326,5,[],6⟩,
  ⟨213486,462,22,[(10165,22)],3⟩,
  ⟨177905,421,296,[],8⟩,
  ⟨355810,596,24,[],4⟩,
  ⟨533715,730,1,[],4⟩,
  ⟨1067430,1033,56,[],4⟩,
  ⟨55913,236,192,[],10⟩,
  ⟨111826,334,42,[],5⟩,
  ⟨167739,409,40,[],8⟩,
  ⟨335478,579,2254,[],10⟩,
  ⟨279565,528,13320,[],13⟩,
  ⟨559130,747,4,[(2991,4)],5⟩,
  ⟨838695,915,1,[],4⟩,
  ⟨1677390,1295,4,[],3⟩,
  ⟨391391,625,80,[(50049,80)],11⟩,
  ⟨782782,884,12,[],6⟩,
  ⟨1174173,1083,8100,[],10⟩,
  ⟨2348346,1532,2,[],4⟩,
  ⟨1956955,1398,1035,[(1447874,1035)],9⟩,
  ⟨3913910,1978,18,[],6⟩,
  ⟨5870865,2422,8,[],4⟩,
  ⟨11741730,3426,10556,[(36171409,10556)],15⟩,
  ⟨437,20,220,[(4599,220)],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk005_checked : cfChunk005.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk006 : List CFRecord := [
  ⟨874,29,126,[(3725,126)],9⟩,
  ⟨1311,36,1,[],3⟩,
  ⟨2622,51,14,[],5⟩,
  ⟨2185,46,36,[],6⟩,
  ⟨4370,66,434,[],8⟩,
  ⟨6555,80,27,[(2186,27)],5⟩,
  ⟨13110,114,2,[(229,2)],3⟩,
  ⟨3059,55,1700,[],9⟩,
  ⟨6118,78,24,[],7⟩,
  ⟨9177,95,84,[],7⟩,
  ⟨18354,135,81770,[(11077949,81770)],11⟩,
  ⟨15295,123,3,[],5⟩,
  ⟨30590,174,10,[(1749,10)],5⟩,
  ⟨45885,214,758880,[],11⟩,
  ⟨91770,302,1274,[],9⟩,
  ⟨4807,69,3,[(208,3)],3⟩,
  ⟨9614,98,40,[],6⟩,
  ⟨14421,120,2604,[],11⟩,
  ⟨28842,169,2,[],4⟩,
  ⟨24035,155,31,[(4806,31)],3⟩,
  ⟨48070,219,312,[],5⟩,
  ⟨72105,268,368,[],6⟩,
  ⟨144210,379,4,[(1519,4)],5⟩,
  ⟨33649,183,816,[],9⟩,
  ⟨67298,259,10,[],6⟩,
  ⟨100947,317,36,[],8⟩,
  ⟨201894,449,14,[],4⟩,
  ⟨168245,410,68,[],7⟩,
  ⟨336490,580,12,[],4⟩,
  ⟨504735,710,1,[],3⟩,
  ⟨1009470,1004,74,[],10⟩,
  ⟨5681,75,8,[],6⟩,
  ⟨11362,106,3990,[],8⟩,
  ⟨17043,130,31,[],9⟩,
  ⟨34086,184,196,[],9⟩,
  ⟨28405,168,36,[],6⟩,
  ⟨56810,238,66,[(15731,66)],7⟩,
  ⟨85215,291,143,[(41744,143)],7⟩,
  ⟨170430,412,10,[],6⟩,
  ⟨39767,199,12,[(2393,12)],5⟩,
  ⟨79534,282,1680,[],6⟩,
  ⟨119301,345,8640,[],8⟩,
  ⟨238602,488,66,[],7⟩,
  ⟨198835,445,99,[],5⟩,
  ⟨397670,630,4620,[],11⟩,
  ⟨596505,772,4,[],5⟩,
  ⟨1193010,1092,4,[(4369,4)],3⟩,
  ⟨62491,249,4620,[],10⟩,
  ⟨124982,353,72,[],7⟩,
  ⟨187473,432,84,[],5⟩,
  ⟨374946,612,208,[],6⟩,
  ⟨312455,558,1,[],4⟩,
  ⟨624910,790,126,[],8⟩,
  ⟨937365,968,980,[],9⟩,
  ⟨1874730,1369,6,[],5⟩,
  ⟨437437,661,540,[],8⟩,
  ⟨874874,935,2,[],4⟩,
  ⟨1312311,1145,66248,[],15⟩,
  ⟨2624622,1620,5290,[],10⟩,
  ⟨2187185,1478,12,[],6⟩,
  ⟨4374370,2091,24,[],4⟩,
  ⟨6561555,2561,441,[],8⟩,
  ⟨13123110,3622,12,[(43471,12)],7⟩,
  ⟨7429,86,11340,[],11⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk006_checked : cfChunk006.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk007 : List CFRecord := [
  ⟨14858,121,10206,[],13⟩,
  ⟨22287,149,385,[(57476,385)],7⟩,
  ⟨44574,211,70,[],5⟩,
  ⟨37145,192,308,[],11⟩,
  ⟨74290,272,1176,[],11⟩,
  ⟨111435,333,1584,[(528769,1584)],11⟩,
  ⟨222870,472,16,[],5⟩,
  ⟨52003,228,24,[(5473,24)],3⟩,
  ⟨104006,322,2,[(645,2)],3⟩,
  ⟨156009,394,16940,[],10⟩,
  ⟨312018,558,70,[(39101,70)],9⟩,
  ⟨260015,509,12,[(6119,12)],5⟩,
  ⟨520030,721,12,[],5⟩,
  ⟨780045,883,640,[(565249,640)],7⟩,
  ⟨1560090,1249,1628,[],7⟩,
  ⟨81719,285,7220,[],10⟩,
  ⟨163438,404,8214,[],15⟩,
  ⟨245157,495,180,[],6⟩,
  ⟨490314,700,4080,[],12⟩,
  ⟨408595,639,84,[],7⟩,
  ⟨817190,903,222,[],7⟩,
  ⟨1225785,1107,1044,[],9⟩,
  ⟨2451570,1565,186,[],6⟩,
  ⟨572033,756,40,[],4⟩,
  ⟨1144066,1069,750,[],11⟩,
  ⟨1716099,1309,1,[(1310,1)],3⟩,
  ⟨3432198,1852,480,[],10⟩,
  ⟨2860165,1691,4332,[],9⟩,
  ⟨5720330,2391,6510,[],15⟩,
  ⟨8580495,2929,65076,[],11⟩,
  ⟨17160990,4142,2,[],5⟩,
  ⟨96577,310,157464,[],12⟩,
  ⟨193154,439,90,[],6⟩,
  ⟨289731,538,15,[(8074,15)],5⟩,
  ⟨579462,761,558,[(424763,558)],7⟩,
  ⟨482885,694,72,[],6⟩,
  ⟨965770,982,18,[],7⟩,
  ⟨1448655,1203,20,[],7⟩,
  ⟨2897310,1702,84,[],8⟩,
  ⟨676039,822,33,[],7⟩,
  ⟨1352078,1162,90,[(104651,90)],9⟩,
  ⟨2028117,1424,7503600,[],18⟩,
  ⟨4056234,2014,2,[],3⟩,
  ⟨3380195,1838,17,[],7⟩,
  ⟨6760390,2600,18,[],4⟩,
  ⟨10140585,3184,340,[],6⟩,
  ⟨20281170,4503,124,[],5⟩,
  ⟨1062347,1030,15,[],7⟩,
  ⟨2124694,1457,240,[],12⟩,
  ⟨3187041,1785,2900,[],9⟩,
  ⟨6374082,2524,70,[],8⟩,
  ⟨5311735,2304,3,[],5⟩,
  ⟨10623470,3259,9744,[],12⟩,
  ⟨15935205,3991,972,[],9⟩,
  ⟨31870410,5645,4,[],5⟩,
  ⟨7436429,2726,4588,[],11⟩,
  ⟨14872858,3856,12,[],5⟩,
  ⟨22309287,4723,145,[],8⟩,
  ⟨44618574,6679,12,[],6⟩,
  ⟨37182145,6097,756,[],9⟩,
  ⟨74364290,8623,338,[],8⟩,
  ⟨111546435,10561,35,[],6⟩,
  ⟨223092870,14936,114,[],6⟩,
  ⟨29,5,1820,[(9801,1820)],11⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk007_checked : cfChunk007.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk008 : List CFRecord := [
  ⟨58,7,2574,[(19603,2574)],15⟩,
  ⟨87,9,3,[(28,3)],3⟩,
  ⟨174,13,110,[(1451,110)],5⟩,
  ⟨145,12,24,[(289,24)],3⟩,
  ⟨290,17,34,[(579,34)],3⟩,
  ⟨435,20,7,[(146,7)],5⟩,
  ⟨870,29,2,[(59,2)],3⟩,
  ⟨203,14,4,[(57,4)],3⟩,
  ⟨406,20,72,[],6⟩,
  ⟨609,24,416,[],9⟩,
  ⟨1218,34,10,[(349,10)],5⟩,
  ⟨1015,31,156,[],7⟩,
  ⟨2030,45,18,[(811,18)],3⟩,
  ⟨3045,55,20064,[],8⟩,
  ⟨6090,78,26,[(2029,26)],3⟩,
  ⟨319,17,722361,[(12901780,722361)],15⟩,
  ⟨638,25,1674,[(42283,1674)],9⟩,
  ⟨957,30,480,[(14849,480)],7⟩,
  ⟨1914,43,4,[(175,4)],5⟩,
  ⟨1595,39,16,[(639,16)],5⟩,
  ⟨3190,56,18,[],4⟩,
  ⟨4785,69,220,[],7⟩,
  ⟨9570,97,3450,[(337501,3450)],11⟩,
  ⟨2233,47,216,[(10207,216)],7⟩,
  ⟨4466,66,1664,[],11⟩,
  ⟨6699,81,1,[],4⟩,
  ⟨13398,115,4,[(463,4)],5⟩,
  ⟨11165,105,36,[],6⟩,
  ⟨22330,149,7038,[],7⟩,
  ⟨33495,183,1,[],3⟩,
  ⟨66990,258,1360,[(352001,1360)],11⟩,
  ⟨377,19,12,[(233,12)],5⟩,
  ⟨754,27,90,[],9⟩,
  ⟨1131,33,10948,[(368185,10948)],17⟩,
  ⟨2262,47,50,[],9⟩,
  ⟨1885,43,12,[(521,12)],5⟩,
  ⟨3770,61,10,[],5⟩,
  ⟨5655,75,5,[(376,5)],3⟩,
  ⟨11310,106,66,[(7019,66)],7⟩,
  ⟨2639,51,4340,[(222951,4340)],13⟩,
  ⟨5278,72,1650,[],10⟩,
  ⟨7917,88,3960,[(352351,3960)],7⟩,
  ⟨15834,125,6,[(755,6)],5⟩,
  ⟨13195,114,1140,[],10⟩,
  ⟨26390,162,20,[(3249,20)],5⟩,
  ⟨39585,198,68,[],6⟩,
  ⟨79170,281,263120,[],17⟩,
  ⟨4147,64,21,[],6⟩,
  ⟨8294,91,14,[(1275,14)],3⟩,
  ⟨12441,111,1300,[(145001,1300)],11⟩,
  ⟨24882,157,72,[],8⟩,
  ⟨20735,143,1,[(144,1)],3⟩,
  ⟨41470,203,210,[],9⟩,
  ⟨62205,249,3240,[],8⟩,
  ⟨124410,352,4750,[],13⟩,
  ⟨29029,170,1008,[],12⟩,
  ⟨58058,240,9660,[(2327599,9660)],9⟩,
  ⟨87087,295,57,[],6⟩,
  ⟨174174,417,3876,[],11⟩,
  ⟨145145,380,12,[],4⟩,
  ⟨290290,538,270,[],8⟩,
  ⟨435435,659,8,[(5279,8)],5⟩,
  ⟨870870,933,34,[],5⟩,
  ⟨493,22,86580,[],11⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk008_checked : cfChunk008.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk009 : List CFRecord := [
  ⟨986,31,10,[],5⟩,
  ⟨1479,38,225,[],10⟩,
  ⟨2958,54,80,[(4351,80)],9⟩,
  ⟨2465,49,832,[],13⟩,
  ⟨4930,70,4440,[],8⟩,
  ⟨7395,85,1,[(86,1)],3⟩,
  ⟨14790,121,806,[(98021,806)],13⟩,
  ⟨3451,58,2025,[],11⟩,
  ⟨6902,83,230,[],7⟩,
  ⟨10353,101,4,[(407,4)],5⟩,
  ⟨20706,143,44,[],7⟩,
  ⟨17255,131,187,[(24564,187)],9⟩,
  ⟨34510,185,1794,[(333269,1794)],9⟩,
  ⟨51765,227,52,[(11831,52)],7⟩,
  ⟨103530,321,4,[],5⟩,
  ⟨5423,73,39,[(2872,39)],9⟩,
  ⟨10846,104,75480,[(7860799,75480)],9⟩,
  ⟨16269,127,20,[(2551,20)],7⟩,
  ⟨32538,180,112,[],10⟩,
  ⟨27115,164,3,[(494,3)],5⟩,
  ⟨54230,232,728,[],11⟩,
  ⟨81345,285,2784,[],9⟩,
  ⟨162690,403,66,[(26621,66)],7⟩,
  ⟨37961,194,4,[],4⟩,
  ⟨75922,275,330,[],8⟩,
  ⟨113883,337,4,[],4⟩,
  ⟨227766,477,8,[],4⟩,
  ⟨189805,435,36,[],6⟩,
  ⟨379610,616,8,[(4929,8)],3⟩,
  ⟨569415,754,245,[(184876,245)],9⟩,
  ⟨1138830,1067,14,[],4⟩,
  ⟨6409,80,4560,[],13⟩,
  ⟨12818,113,22,[],7⟩,
  ⟨19227,138,192,[(26623,192)],9⟩,
  ⟨38454,196,228,[],6⟩,
  ⟨32045,179,148,[],5⟩,
  ⟨64090,253,18,[],4⟩,
  ⟨96135,310,28,[],5⟩,
  ⟨192270,438,3078,[],9⟩,
  ⟨44863,211,57,[],6⟩,
  ⟨89726,299,2,[],5⟩,
  ⟨134589,366,4062240,[],16⟩,
  ⟨269178,518,7140,[(3704401,7140)],11⟩,
  ⟨224315,473,21,[(9946,21)],9⟩,
  ⟨448630,669,340992,[],12⟩,
  ⟨672945,820,8,[],4⟩,
  ⟨1345890,1160,8,[(9281,8)],3⟩,
  ⟨70499,265,247,[],8⟩,
  ⟨140998,375,294,[],6⟩,
  ⟨211497,459,500,[],8⟩,
  ⟨422994,650,138,[],10⟩,
  ⟨352495,593,3,[],5⟩,
  ⟨704990,839,64,[],7⟩,
  ⟨1057485,1028,61824,[],11⟩,
  ⟨2114970,1454,250,[],8⟩,
  ⟨493493,702,32,[],4⟩,
  ⟨986986,993,30,[],5⟩,
  ⟨1480479,1216,64,[],6⟩,
  ⟨2960958,1720,60,[],8⟩,
  ⟨2467465,1570,60,[(94249,60)],7⟩,
  ⟨4934930,2221,34,[],6⟩,
  ⟨7402395,2720,76,[],8⟩,
  ⟨14804790,3847,10,[],6⟩,
  ⟨551,23,357,[(8380,357)],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk009_checked : cfChunk009.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk010 : List CFRecord := [
  ⟨1102,33,18,[],4⟩,
  ⟨1653,40,5040,[],11⟩,
  ⟨3306,57,2,[(115,2)],3⟩,
  ⟨2755,52,84,[(4409,84)],5⟩,
  ⟨5510,74,558,[],10⟩,
  ⟨8265,90,4,[],4⟩,
  ⟨16530,128,420,[(53999,420)],9⟩,
  ⟨3857,62,24,[],6⟩,
  ⟨7714,87,66,[],7⟩,
  ⟨11571,107,8,[],6⟩,
  ⟨23142,152,8,[(1217,8)],3⟩,
  ⟨19285,138,2232,[],11⟩,
  ⟨38570,196,2,[],4⟩,
  ⟨57855,240,17,[],7⟩,
  ⟨115710,340,2294,[(780331,2294)],7⟩,
  ⟨6061,77,14040,[],11⟩,
  ⟨12122,110,10,[(1101,10)],3⟩,
  ⟨18183,134,5,[],4⟩,
  ⟨36366,190,30,[],6⟩,
  ⟨30305,174,12,[(2089,12)],3⟩,
  ⟨60610,246,42,[],5⟩,
  ⟨90915,301,23,[],6⟩,
  ⟨181830,426,870,[],11⟩,
  ⟨42427,205,12675,[],12⟩,
  ⟨84854,291,1836,[],10⟩,
  ⟨127281,356,46800,[],11⟩,
  ⟨254562,504,170,[],9⟩,
  ⟨212135,460,3,[],5⟩,
  ⟨424270,651,6,[],5⟩,
  ⟨636405,797,4,[(3191,4)],5⟩,
  ⟨1272810,1128,24,[],5⟩,
  ⟨7163,84,539,[(45618,539)],13⟩,
  ⟨14326,119,34865424,[],18⟩,
  ⟨21489,146,2860,[],10⟩,
  ⟨42978,207,1426,[],12⟩,
  ⟨35815,189,153,[],4⟩,
  ⟨71630,267,6,[],6⟩,
  ⟨107445,327,5544,[],11⟩,
  ⟨214890,463,6,[],5⟩,
  ⟨50141,223,3128,[],9⟩,
  ⟨100282,316,150,[(47501,150)],7⟩,
  ⟨150423,387,25,[],6⟩,
  ⟨300846,548,150,[],5⟩,
  ⟨250705,500,324,[],10⟩,
  ⟨501410,708,364,[],7⟩,
  ⟨752115,867,28,[],4⟩,
  ⟨1504230,1226,170,[],6⟩,
  ⟨78793,280,13524,[],10⟩,
  ⟨157586,396,280,[],7⟩,
  ⟨236379,486,85,[(41326,85)],5⟩,
  ⟨472758,687,570,[],9⟩,
  ⟨393965,627,36,[],6⟩,
  ⟨787930,887,1320,[],9⟩,
  ⟨1181895,1087,4,[],3⟩,
  ⟨2363790,1537,14,[],5⟩,
  ⟨551551,742,3,[],6⟩,
  ⟨1103102,1050,10,[],5⟩,
  ⟨1654653,1286,180,[],4⟩,
  ⟨3309306,1819,170,[],6⟩,
  ⟨2757755,1660,69,[],10⟩,
  ⟨5515510,2348,6,[],5⟩,
  ⟨8273265,2876,420,[],5⟩,
  ⟨16546530,4067,2738,[],11⟩,
  ⟨9367,96,3,[],4⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk010_checked : cfChunk010.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk011 : List CFRecord := [
  ⟨18734,136,338,[],10⟩,
  ⟨28101,167,12,[],8⟩,
  ⟨56202,237,14,[],4⟩,
  ⟨46835,216,13685,[],11⟩,
  ⟨93670,306,18,[(5509,18)],3⟩,
  ⟨140505,374,196,[],6⟩,
  ⟨281010,530,198,[],8⟩,
  ⟨65569,256,1452,[],7⟩,
  ⟨131138,362,1184,[],9⟩,
  ⟨196707,443,8547,[],13⟩,
  ⟨393414,627,10584,[],9⟩,
  ⟨327845,572,2812,[],14⟩,
  ⟨655690,809,24960,[],11⟩,
  ⟨983535,991,15,[(14876,15)],7⟩,
  ⟨1967070,1402,44,[(61711,44)],7⟩,
  ⟨103037,320,51520,[(16537599,51520)],7⟩,
  ⟨206074,453,24,[],6⟩,
  ⟨309111,555,9620,[],8⟩,
  ⟨618222,786,2,[],3⟩,
  ⟨515185,717,72,[(51679,72)],7⟩,
  ⟨1030370,1015,14,[(14211,14)],3⟩,
  ⟨1545555,1243,489288,[],16⟩,
  ⟨3091110,1758,2,[],3⟩,
  ⟨721259,849,5,[],5⟩,
  ⟨1442518,1201,18,[],3⟩,
  ⟨2163777,1470,73872,[],11⟩,
  ⟨4327554,2080,2,[],3⟩,
  ⟨3606295,1899,1596,[],6⟩,
  ⟨7212590,2685,24,[],7⟩,
  ⟨10818885,3289,312,[],10⟩,
  ⟨21637770,4651,56,[],9⟩,
  ⟨121771,348,3,[],4⟩,
  ⟨243542,493,2,[(987,2)],3⟩,
  ⟨365313,604,24,[],6⟩,
  ⟨730626,854,250,[],8⟩,
  ⟨608855,780,21,[],5⟩,
  ⟨1217710,1103,48,[],4⟩,
  ⟨1826565,1351,4,[],5⟩,
  ⟨3653130,1911,16,[],4⟩,
  ⟨852397,923,47520,[],12⟩,
  ⟨1704794,1305,42,[],7⟩,
  ⟨2557191,1599,80,[],6⟩,
  ⟨5114382,2261,2,[(4523,2)],3⟩,
  ⟨4261985,2064,8,[],4⟩,
  ⟨8523970,2919,1848,[(5395391,1848)],11⟩,
  ⟨12785955,3575,142709,[],13⟩,
  ⟨25571910,5056,112,[],8⟩,
  ⟨1339481,1157,4,[],5⟩,
  ⟨2678962,1636,2940,[],10⟩,
  ⟨4018443,2004,20,[],7⟩,
  ⟨8036886,2834,54,[],7⟩,
  ⟨6697405,2587,2016,[],10⟩,
  ⟨13394810,3659,630,[],9⟩,
  ⟨20092215,4482,4,[],4⟩,
  ⟨40184430,6339,490,[],6⟩,
  ⟨9376367,3062,7,[],3⟩,
  ⟨18752734,4330,36,[],6⟩,
  ⟨28129101,5303,9000,[],7⟩,
  ⟨56258202,7500,50,[],7⟩,
  ⟨46881835,6847,192,[],4⟩,
  ⟨93763670,9683,26,[],4⟩,
  ⟨140645505,11859,24,[],5⟩,
  ⟨281291010,16771,2,[],4⟩,
  ⟨667,25,252,[],8⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk011_checked : cfChunk011.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk012 : List CFRecord := [
  ⟨1334,36,2112,[],10⟩,
  ⟨2001,44,8,[],6⟩,
  ⟨4002,63,88,[(5567,88)],7⟩,
  ⟨3335,57,4,[(231,4)],5⟩,
  ⟨6670,81,294,[(24011,294)],7⟩,
  ⟨10005,100,40,[(4001,40)],3⟩,
  ⟨20010,141,32,[],5⟩,
  ⟨4669,68,612,[],7⟩,
  ⟨9338,96,30,[(2899,30)],9⟩,
  ⟨14007,118,37,[],8⟩,
  ⟨28014,167,74,[],6⟩,
  ⟨23345,152,36,[],8⟩,
  ⟨46690,216,3876,[(837521,3876)],9⟩,
  ⟨70035,264,407,[],12⟩,
  ⟨140070,374,54,[],7⟩,
  ⟨7337,85,520,[],7⟩,
  ⟨14674,121,102,[],6⟩,
  ⟨22011,148,65,[],8⟩,
  ⟨44022,209,12,[],6⟩,
  ⟨36685,191,360,[],6⟩,
  ⟨73370,270,14,[],6⟩,
  ⟨110055,331,323,[],10⟩,
  ⟨220110,469,9386,[],10⟩,
  ⟨51359,226,4144,[(939135,4144)],11⟩,
  ⟨102718,320,826848,[],16⟩,
  ⟨154077,392,76,[],7⟩,
  ⟨308154,555,310,[],9⟩,
  ⟨256795,506,3,[],5⟩,
  ⟨513590,716,276,[],9⟩,
  ⟨770385,877,544,[],8⟩,
  ⟨1540770,1241,17250,[],13⟩,
  ⟨8671,93,64380,[],13⟩,
  ⟨17342,131,24,[],7⟩,
  ⟨26013,161,840,[],7⟩,
  ⟨52026,228,4,[],3⟩,
  ⟨43355,208,52,[],8⟩,
  ⟨86710,294,42,[],6⟩,
  ⟨130065,360,248,[],9⟩,
  ⟨260130,510,34,[(17341,34)],3⟩,
  ⟨60697,246,2808,[],13⟩,
  ⟨121394,348,2,[],4⟩,
  ⟨182091,426,666333,[],16⟩,
  ⟨364182,603,798,[(481573,798)],7⟩,
  ⟨303485,550,76,[],6⟩,
  ⟨606970,779,18,[],4⟩,
  ⟨910455,954,4,[],3⟩,
  ⟨1820910,1349,4,[],4⟩,
  ⟨95381,308,92,[],8⟩,
  ⟨190762,436,14136,[],11⟩,
  ⟨286143,534,609,[],7⟩,
  ⟨572286,756,7350,[],6⟩,
  ⟨476905,690,12,[],8⟩,
  ⟨953810,976,18,[],8⟩,
  ⟨1430715,1196,8,[(9569,8)],3⟩,
  ⟨2861430,1691,34,[],9⟩,
  ⟨667667,817,1092,[],8⟩,
  ⟨1335334,1155,4440,[],12⟩,
  ⟨2003001,1415,1700,[],10⟩,
  ⟨4006002,2001,2,[(4003,2)],3⟩,
  ⟨3338335,1827,9,[(16444,9)],3⟩,
  ⟨6676670,2583,136,[],8⟩,
  ⟨10015005,3164,7992,[],15⟩,
  ⟨20030010,4475,8,[],4⟩,
  ⟨11339,106,245,[],6⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk012_checked : cfChunk012.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk013 : List CFRecord := [
  ⟨22678,150,30,[],8⟩,
  ⟨34017,184,28,[],6⟩,
  ⟨68034,260,6,[(1565,6)],5⟩,
  ⟨56695,238,3,[],3⟩,
  ⟨113390,336,666,[],10⟩,
  ⟨170085,412,6032,[(2487679,6032)],13⟩,
  ⟨340170,583,5202,[],9⟩,
  ⟨79373,281,56,[(15777,56)],9⟩,
  ⟨158746,398,60,[],5⟩,
  ⟨238119,487,28,[],4⟩,
  ⟨476238,690,10,[(6901,10)],3⟩,
  ⟨396865,629,36,[(22679,36)],5⟩,
  ⟨793730,890,4,[],4⟩,
  ⟨1190595,1091,55,[],5⟩,
  ⟨2381190,1543,170,[],4⟩,
  ⟨124729,353,12,[],5⟩,
  ⟨249458,499,20,[],5⟩,
  ⟨374187,611,21,[],7⟩,
  ⟨748374,865,10,[],3⟩,
  ⟨623645,789,2516,[],11⟩,
  ⟨1247290,1116,36,[],8⟩,
  ⟨1870935,1367,4,[],4⟩,
  ⟨3741870,1934,21294,[],11⟩,
  ⟨873103,934,63,[],6⟩,
  ⟨1746206,1321,170,[],9⟩,
  ⟨2619309,1618,20,[],6⟩,
  ⟨5238618,2288,124062,[],12⟩,
  ⟨4365515,2089,21,[],9⟩,
  ⟨8731030,2954,302760,[],16⟩,
  ⟨13096545,3618,4,[],4⟩,
  ⟨26193090,5117,8,[],4⟩,
  ⟨147407,383,7140,[],10⟩,
  ⟨294814,542,14322,[],7⟩,
  ⟨442221,664,2664,[],6⟩,
  ⟨884442,940,6,[],4⟩,
  ⟨737035,858,21,[],5⟩,
  ⟨1474070,1214,364,[],7⟩,
  ⟨2211105,1486,384,[],6⟩,
  ⟨4422210,2102,9660,[],15⟩,
  ⟨1031849,1015,68,[],6⟩,
  ⟨2063698,1436,8880,[],8⟩,
  ⟨3095547,1759,12,[(21113,12)],5⟩,
  ⟨6191094,2488,110,[(273701,110)],5⟩,
  ⟨5159245,2271,2052,[],12⟩,
  ⟨10318490,3212,12,[],4⟩,
  ⟨15477735,3934,19,[],6⟩,
  ⟨30955470,5563,380,[],9⟩,
  ⟨1621477,1273,2564100,[],13⟩,
  ⟨3242954,1800,10,[],6⟩,
  ⟨4864431,2205,147,[],7⟩,
  ⟨9728862,3119,792,[(2470337,792)],7⟩,
  ⟨8107385,2847,456,[],8⟩,
  ⟨16214770,4026,912,[],7⟩,
  ⟨24322155,4931,1,[],4⟩,
  ⟨48644310,6974,4,[],5⟩,
  ⟨11350339,3369,9,[],3⟩,
  ⟨22700678,4764,3256,[],12⟩,
  ⟨34051017,5835,700,[],9⟩,
  ⟨68102034,8252,230,[(1898051,230)],9⟩,
  ⟨56751695,7533,37,[],7⟩,
  ⟨113503390,10653,102,[],7⟩,
  ⟨170255085,13048,339264,[],9⟩,
  ⟨340510170,18452,18,[],5⟩,
  ⟨12673,112,48,[],8⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk013_checked : cfChunk013.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk014 : List CFRecord := [
  ⟨25346,159,38038,[],14⟩,
  ⟨38019,194,65,[(12674,65)],5⟩,
  ⟨76038,275,4,[(1103,4)],5⟩,
  ⟨63365,251,14582736,[],22⟩,
  ⟨126730,355,150,[],6⟩,
  ⟨190095,435,1,[(436,1)],3⟩,
  ⟨380190,616,84,[],7⟩,
  ⟨88711,297,3,[],4⟩,
  ⟨177422,421,2720,[],11⟩,
  ⟨266133,515,60,[],8⟩,
  ⟨532266,729,26,[],7⟩,
  ⟨443555,665,1,[(666,1)],3⟩,
  ⟨887110,941,570,[],9⟩,
  ⟨1330665,1153,8,[],5⟩,
  ⟨2661330,1631,1276,[],10⟩,
  ⟨139403,373,4,[],5⟩,
  ⟨278806,528,48,[(25345,48)],3⟩,
  ⟨418209,646,544,[],10⟩,
  ⟨836418,914,2,[],5⟩,
  ⟨697015,834,24,[],6⟩,
  ⟨1394030,1180,42,[(49589,42)],7⟩,
  ⟨2091045,1446,24,[],4⟩,
  ⟨4182090,2045,780,[],5⟩,
  ⟨975821,987,4,[],4⟩,
  ⟨1951642,1397,126,[],5⟩,
  ⟨2927463,1710,1,[],4⟩,
  ⟨5854926,2419,3200,[],11⟩,
  ⟨4879105,2208,432,[],7⟩,
  ⟨9758210,3123,1740,[],12⟩,
  ⟨14637315,3825,171,[],6⟩,
  ⟨29274630,5410,130,[],9⟩,
  ⟨164749,405,2772,[],8⟩,
  ⟨329498,574,162,[],4⟩,
  ⟨494247,703,37,[(26012,37)],3⟩,
  ⟨988494,994,2480,[],12⟩,
  ⟨823745,907,12,[],7⟩,
  ⟨1647490,1283,594,[],8⟩,
  ⟨2471235,1572,392,[],7⟩,
  ⟨4942470,2223,6,[(13339,6)],3⟩,
  ⟨1153243,1073,24,[],5⟩,
  ⟨2306486,1518,11856,[],12⟩,
  ⟨3459729,1860,740,[],6⟩,
  ⟨6919458,2630,2618,[],12⟩,
  ⟨5766215,2401,52,[],7⟩,
  ⟨11532430,3395,6,[],4⟩,
  ⟨17298645,4159,372,[(1547209,372)],5⟩,
  ⟨34597290,5881,10,[],4⟩,
  ⟨1812239,1346,1395,[],9⟩,
  ⟨3624478,1903,3720,[],11⟩,
  ⟨5436717,2331,540,[],11⟩,
  ⟨10873434,3297,10,[],4⟩,
  ⟨9061195,3010,33,[],5⟩,
  ⟨18122390,4257,8,[],3⟩,
  ⟨27183585,5213,32,[],8⟩,
  ⟨54367170,7373,38,[],7⟩,
  ⟨12685673,3561,4928,[],11⟩,
  ⟨25371346,5036,6,[],4⟩,
  ⟨38057019,6169,45,[],5⟩,
  ⟨76114038,8724,2,[],4⟩,
  ⟨63428365,7964,6084,[],11⟩,
  ⟨126856730,11263,272,[],6⟩,
  ⟨190285095,13794,2420,[],8⟩,
  ⟨380570190,19508,120,[],6⟩,
  ⟨215441,464,1628,[],8⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk014_checked : cfChunk014.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk015 : List CFRecord := [
  ⟨430882,656,38640,[],12⟩,
  ⟨646323,803,44,[],5⟩,
  ⟨1292646,1136,1568,[],7⟩,
  ⟨1077205,1037,2772,[],10⟩,
  ⟨2154410,1467,40,[],8⟩,
  ⟨3231615,1797,364,[],7⟩,
  ⟨6463230,2542,1104,[],8⟩,
  ⟨1508087,1228,75,[],5⟩,
  ⟨3016174,1736,330,[],8⟩,
  ⟨4524261,2127,100,[],4⟩,
  ⟨9048522,3008,46,[],4⟩,
  ⟨7540435,2745,12,[],4⟩,
  ⟨15080870,3883,918,[],10⟩,
  ⟨22621305,4756,312,[],9⟩,
  ⟨45242610,6726,638,[],8⟩,
  ⟨2369851,1539,15,[],5⟩,
  ⟨4739702,2177,42,[],6⟩,
  ⟨7109553,2666,460,[],7⟩,
  ⟨14219106,3770,1638,[],13⟩,
  ⟨11849255,3442,152,[],10⟩,
  ⟨23698510,4868,18,[],5⟩,
  ⟨35547765,5962,756,[],8⟩,
  ⟨71095530,8431,4,[],4⟩,
  ⟨16588957,4072,140760,[],10⟩,
  ⟨33177914,5760,364,[],6⟩,
  ⟨49766871,7054,312,[],9⟩,
  ⟨99533742,9976,2,[],5⟩,
  ⟨82944785,9107,60,[],5⟩,
  ⟨165889570,12879,5106,[],6⟩,
  ⟨248834355,15774,39,[],5⟩,
  ⟨497668710,22308,116,[],7⟩,
  ⟨2800733,1673,20,[],7⟩,
  ⟨5601466,2366,222,[],10⟩,
  ⟨8402199,2898,1,[],4⟩,
  ⟨16804398,4099,8,[],4⟩,
  ⟨14003665,3742,6624,[],10⟩,
  ⟨28007330,5292,4,[],3⟩,
  ⟨42010995,6481,1612,[],12⟩,
  ⟨84021990,9166,154,[],10⟩,
  ⟨19605131,4427,40365,[],12⟩,
  ⟨39210262,6261,65910,[],13⟩,
  ⟨58815393,7669,12,[],4⟩,
  ⟨117630786,10845,2940,[],8⟩,
  ⟨98025655,9900,1395,[],10⟩,
  ⟨196051310,14001,46,[],6⟩,
  ⟨294076965,17148,4,[],5⟩,
  ⟨588153930,24251,374,[],9⟩,
  ⟨30808063,5550,99,[],5⟩,
  ⟨61616126,7849,3330,[],12⟩,
  ⟨92424189,9613,4,[(38455,4)],5⟩,
  ⟨184848378,13595,444,[],12⟩,
  ⟨154040315,12411,27,[],6⟩,
  ⟨308080630,17552,144,[],6⟩,
  ⟨462120945,21496,204,[],4⟩,
  ⟨924241890,30401,2,[],4⟩,
  ⟨215656441,14685,336,[],7⟩,
  ⟨431312882,20768,14352,[],11⟩,
  ⟨646969323,25435,8556,[],14⟩,
  ⟨1293938646,35971,190,[],10⟩,
  ⟨1078282205,32837,2880,[],11⟩,
  ⟨2156564410,46438,18,[],7⟩,
  ⟨3234846615,56875,5,[],5⟩,
  ⟨6469693230,80434,310,[],8⟩,
  ⟨31,5,273,[(1520,273)],9⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk015_checked : cfChunk015.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk016 : List CFRecord := [
  ⟨62,7,8,[(63,8)],5⟩,
  ⟨93,9,1260,[(12151,1260)],11⟩,
  ⟨186,13,550,[(7501,550)],11⟩,
  ⟨155,12,20,[(249,20)],5⟩,
  ⟨310,17,468,[],12⟩,
  ⟨465,21,736,[(15871,736)],11⟩,
  ⟨930,30,2,[(61,2)],3⟩,
  ⟨217,14,24,[],8⟩,
  ⟨434,20,6,[(125,6)],5⟩,
  ⟨651,25,68,[(1735,68)],7⟩,
  ⟨1302,36,12,[(433,12)],3⟩,
  ⟨1085,32,544,[(17919,544)],7⟩,
  ⟨2170,46,12,[(559,12)],7⟩,
  ⟨3255,57,19,[(1084,19)],3⟩,
  ⟨6510,80,38,[],7⟩,
  ⟨341,18,4140,[],11⟩,
  ⟨682,26,330,[],8⟩,
  ⟨1023,31,1,[(32,1)],3⟩,
  ⟨2046,45,696,[],10⟩,
  ⟨1705,41,24,[(991,24)],5⟩,
  ⟨3410,58,162,[],9⟩,
  ⟨5115,71,52,[(3719,52)],7⟩,
  ⟨10230,101,28,[],5⟩,
  ⟨2387,48,7,[(342,7)],5⟩,
  ⟨4774,69,30,[],6⟩,
  ⟨7161,84,12,[],8⟩,
  ⟨14322,119,2,[],4⟩,
  ⟨11935,109,51,[],4⟩,
  ⟨23870,154,2,[(309,2)],3⟩,
  ⟨35805,189,183816,[],8⟩,
  ⟨71610,267,10,[],7⟩,
  ⟨403,20,147,[],7⟩,
  ⟨806,28,2,[],4⟩,
  ⟨1209,34,532,[],11⟩,
  ⟨2418,49,1334,[(65597,1334)],9⟩,
  ⟨2015,44,9,[(404,9)],5⟩,
  ⟨4030,63,4998,[],12⟩,
  ⟨6045,77,4,[(311,4)],5⟩,
  ⟨12090,109,22,[(2419,22)],5⟩,
  ⟨2821,53,432,[],8⟩,
  ⟨5642,75,468,[(35153,468)],7⟩,
  ⟨8463,91,1,[(92,1)],3⟩,
  ⟨16926,130,10,[(1301,10)],3⟩,
  ⟨14105,118,20,[],6⟩,
  ⟨28210,167,24,[(4031,24)],5⟩,
  ⟨42315,205,17,[],7⟩,
  ⟨84630,290,6960,[],13⟩,
  ⟨4433,66,2380,[],12⟩,
  ⟨8866,94,6,[],4⟩,
  ⟨13299,115,775,[(89374,775)],7⟩,
  ⟨26598,163,506,[(82523,506)],5⟩,
  ⟨22165,148,153900,[],12⟩,
  ⟨44330,210,31360,[(6602751,31360)],15⟩,
  ⟨66495,257,1,[],4⟩,
  ⟨132990,364,4,[],5⟩,
  ⟨31031,176,63,[],6⟩,
  ⟨62062,249,294,[],5⟩,
  ⟨93093,305,1744200,[],10⟩,
  ⟨186186,431,18,[],4⟩,
  ⟨155155,393,27,[],6⟩,
  ⟨310310,557,2,[],3⟩,
  ⟨465465,682,4,[(2729,4)],3⟩,
  ⟨930930,964,130,[],8⟩,
  ⟨527,22,23,[(528,23)],5⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk016_checked : cfChunk016.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk017 : List CFRecord := [
  ⟨1054,32,24,[],6⟩,
  ⟨1581,39,52668,[],12⟩,
  ⟨3162,56,26,[],5⟩,
  ⟨2635,51,3,[(154,3)],3⟩,
  ⟨5270,72,74,[],7⟩,
  ⟨7905,88,276,[],7⟩,
  ⟨15810,125,4,[],6⟩,
  ⟨3689,60,3432,[],10⟩,
  ⟨7378,85,1824,[(156673,1824)],11⟩,
  ⟨11067,105,5,[(526,5)],3⟩,
  ⟨22134,148,40,[(5951,40)],7⟩,
  ⟨18445,135,3168,[],8⟩,
  ⟨36890,192,36,[],5⟩,
  ⟨55335,235,17,[],6⟩,
  ⟨110670,332,2,[],4⟩,
  ⟨5797,76,300,[],5⟩,
  ⟨11594,107,114,[(12275,114)],7⟩,
  ⟨17391,131,8,[(1055,8)],5⟩,
  ⟨34782,186,2,[(373,2)],3⟩,
  ⟨28985,170,4,[(681,4)],3⟩,
  ⟨57970,240,4536,[],12⟩,
  ⟨86955,294,7,[],4⟩,
  ⟨173910,417,650,[],8⟩,
  ⟨40579,201,585,[],8⟩,
  ⟨81158,284,54,[],7⟩,
  ⟨121737,348,200,[],8⟩,
  ⟨243474,493,1794,[],9⟩,
  ⟨202895,450,8,[],5⟩,
  ⟨405790,637,1104,[],6⟩,
  ⟨608685,780,21767616,[],16⟩,
  ⟨1217370,1103,68,[],7⟩,
  ⟨6851,82,105,[],8⟩,
  ⟨13702,117,18,[(2107,18)],3⟩,
  ⟨20553,143,3000,[],10⟩,
  ⟨41106,202,6,[],6⟩,
  ⟨34255,185,128700,[],11⟩,
  ⟨68510,261,54,[],8⟩,
  ⟨102765,320,616,[(197471,616)],9⟩,
  ⟨205530,453,48,[(21761,48)],7⟩,
  ⟨47957,218,220,[],6⟩,
  ⟨95914,309,6,[],5⟩,
  ⟨143871,379,184,[],9⟩,
  ⟨287742,536,2116,[],9⟩,
  ⟨239785,489,1596,[],8⟩,
  ⟨479570,692,36,[],5⟩,
  ⟨719355,848,1,[],3⟩,
  ⟨1438710,1199,136,[],7⟩,
  ⟨75361,274,42180,[],13⟩,
  ⟨150722,388,210,[],9⟩,
  ⟨226083,475,5,[],4⟩,
  ⟨452166,672,70,[],7⟩,
  ⟨376805,613,7560,[],8⟩,
  ⟨753610,868,184800,[],10⟩,
  ⟨1130415,1063,1,[],3⟩,
  ⟨2260830,1503,12,[],7⟩,
  ⟨527527,726,87,[],7⟩,
  ⟨1055054,1027,76,[],5⟩,
  ⟨1582581,1258,148,[(186185,148)],3⟩,
  ⟨3165162,1779,38,[],4⟩,
  ⟨2637635,1624,4,[],3⟩,
  ⟨5275270,2296,3150,[],11⟩,
  ⟨7912905,2812,20,[],4⟩,
  ⟨15825810,3978,6,[(23869,6)],3⟩,
  ⟨589,24,2142000,[],15⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk017_checked : cfChunk017.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk018 : List CFRecord := [
  ⟨1178,34,1736,[(59583,1736)],7⟩,
  ⟨1767,42,28,[(1177,28)],3⟩,
  ⟨3534,59,130,[],7⟩,
  ⟨2945,54,56,[(3039,56)],7⟩,
  ⟨5890,76,2604,[],12⟩,
  ⟨8835,93,1,[(94,1)],3⟩,
  ⟨17670,132,14,[(1861,14)],5⟩,
  ⟨4123,64,12,[],5⟩,
  ⟨8246,90,40,[],6⟩,
  ⟨12369,111,500,[],9⟩,
  ⟨24738,157,2,[],3⟩,
  ⟨20615,143,3344,[(480129,3344)],15⟩,
  ⟨41230,203,12,[],3⟩,
  ⟨61845,248,3868020,[],15⟩,
  ⟨123690,351,684,[],9⟩,
  ⟨6479,80,7,[],4⟩,
  ⟨12958,113,6,[(683,6)],5⟩,
  ⟨19437,139,12,[(1673,12)],5⟩,
  ⟨38874,197,874,[],9⟩,
  ⟨32395,179,72,[(12959,72)],5⟩,
  ⟨64790,254,30,[],7⟩,
  ⟨97185,311,16,[],6⟩,
  ⟨194370,440,58,[],6⟩,
  ⟨45353,212,6900,[],11⟩,
  ⟨90706,301,390,[],9⟩,
  ⟨136059,368,4,[],4⟩,
  ⟨272118,521,46930,[],13⟩,
  ⟨226765,476,264,[],5⟩,
  ⟨453530,673,522,[(351539,522)],7⟩,
  ⟨680295,824,5,[(4124,5)],5⟩,
  ⟨1360590,1166,2,[],4⟩,
  ⟨7657,87,12,[],5⟩,
  ⟨15314,123,4,[(495,4)],5⟩,
  ⟨22971,151,4,[],5⟩,
  ⟨45942,214,222,[],6⟩,
  ⟨38285,195,1764,[],8⟩,
  ⟨76570,276,6,[],5⟩,
  ⟨114855,338,300,[],8⟩,
  ⟨229710,479,3712,[],10⟩,
  ⟨53599,231,6660,[],12⟩,
  ⟨107198,327,34,[],6⟩,
  ⟨160797,400,1200,[],6⟩,
  ⟨321594,567,110,[],6⟩,
  ⟨267995,517,1404,[],10⟩,
  ⟨535990,732,2058,[],9⟩,
  ⟨803985,896,12,[],6⟩,
  ⟨1607970,1268,11934,[],11⟩,
  ⟨84227,290,1,[],3⟩,
  ⟨168454,410,30,[],5⟩,
  ⟨252681,502,20,[],5⟩,
  ⟨505362,710,4,[],4⟩,
  ⟨421135,648,1053,[],8⟩,
  ⟨842270,917,290,[],7⟩,
  ⟨1263405,1124,200928,[],13⟩,
  ⟨2526810,1589,465850,[(740512499,465850)],19⟩,
  ⟨589589,767,1196,[(918345,1196)],11⟩,
  ⟨1179178,1085,690,[],8⟩,
  ⟨1768767,1329,20,[(26599,20)],5⟩,
  ⟨3537534,1880,6,[(11285,6)],5⟩,
  ⟨2947945,1716,43152,[],11⟩,
  ⟨5895890,2428,10,[],5⟩,
  ⟨8843835,2973,1,[],4⟩,
  ⟨17687670,4205,222,[(933659,222)],7⟩,
  ⟨10013,100,720,[],8⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk018_checked : cfChunk018.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk019 : List CFRecord := [
  ⟨20026,141,24,[],5⟩,
  ⟨30039,173,44,[],6⟩,
  ⟨60078,245,6,[],3⟩,
  ⟨50065,223,36,[],5⟩,
  ⟨100130,316,928,[],8⟩,
  ⟨150195,387,20,[(7751,20)],7⟩,
  ⟨300390,548,650,[(356251,650)],7⟩,
  ⟨70091,264,5,[],6⟩,
  ⟨140182,374,6,[],5⟩,
  ⟨210273,458,44,[],6⟩,
  ⟨420546,648,380,[],7⟩,
  ⟨350455,591,15,[],4⟩,
  ⟨700910,837,8,[],5⟩,
  ⟨1051365,1025,2051280,[],14⟩,
  ⟨2102730,1450,2,[],3⟩,
  ⟨110143,331,9,[],5⟩,
  ⟨220286,469,2,[],4⟩,
  ⟨330429,574,1680,[],8⟩,
  ⟨660858,812,100,[],8⟩,
  ⟨550715,742,3381,[(2509046,3381)],9⟩,
  ⟨1101430,1049,342,[],7⟩,
  ⟨1652145,1285,364,[],10⟩,
  ⟨3304290,1817,52,[],8⟩,
  ⟨771001,878,24,[],4⟩,
  ⟨1542002,1241,12,[],6⟩,
  ⟨2313003,1520,84,[],6⟩,
  ⟨4626006,2150,50,[],7⟩,
  ⟨3855005,1963,12,[(23561,12)],5⟩,
  ⟨7710010,2776,42,[(116621,42)],7⟩,
  ⟨11565015,3400,3,[],5⟩,
  ⟨23130030,4809,46,[],7⟩,
  ⟨130169,360,28,[],8⟩,
  ⟨260338,510,120,[],6⟩,
  ⟨390507,624,1,[],4⟩,
  ⟨781014,883,4,[(3535,4)],5⟩,
  ⟨650845,806,828,[],8⟩,
  ⟨1301690,1140,2,[],4⟩,
  ⟨1952535,1397,51,[],4⟩,
  ⟨3905070,1976,8,[(15809,8)],3⟩,
  ⟨911183,954,75,[],9⟩,
  ⟨1822366,1349,6,[],4⟩,
  ⟨2733549,1653,16,[],5⟩,
  ⟨5467098,2338,53856,[],12⟩,
  ⟨4555915,2134,33,[],7⟩,
  ⟨9111830,3018,6,[],6⟩,
  ⟨13667745,3696,6776,[],10⟩,
  ⟨27335490,5228,10,[],5⟩,
  ⟨1431859,1196,16269,[],12⟩,
  ⟨2863718,1692,18,[],5⟩,
  ⟨4295577,2072,168,[(348193,168)],11⟩,
  ⟨8591154,2931,30,[],5⟩,
  ⟨7159295,2675,3,[],5⟩,
  ⟨14318590,3783,42,[],4⟩,
  ⟨21477885,4634,2288,[],10⟩,
  ⟨42955770,6554,58,[],6⟩,
  ⟨10023013,3165,576,[],8⟩,
  ⟨20046026,4477,72,[],8⟩,
  ⟨30069039,5483,580,[],10⟩,
  ⟨60138078,7754,4600,[],10⟩,
  ⟨50115065,7079,1332,[],6⟩,
  ⟨100230130,10011,270,[],4⟩,
  ⟨150345195,12261,15,[],6⟩,
  ⟨300690390,17340,26,[],6⟩,
  ⟨713,26,24,[],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk019_checked : cfChunk019.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk020 : List CFRecord := [
  ⟨1426,37,12,[],5⟩,
  ⟨2139,46,4,[(185,4)],3⟩,
  ⟨4278,65,5824,[(380927,5824)],11⟩,
  ⟨3565,59,252,[],12⟩,
  ⟨7130,84,1302,[],13⟩,
  ⟨10695,103,12,[(1241,12)],5⟩,
  ⟨21390,146,312,[(45631,312)],7⟩,
  ⟨4991,70,17,[],8⟩,
  ⟨9982,99,33048,[],10⟩,
  ⟨14973,122,188100,[],13⟩,
  ⟨29946,173,10,[],3⟩,
  ⟨24955,157,429,[],6⟩,
  ⟨49910,223,22,[],5⟩,
  ⟨74865,273,84,[],8⟩,
  ⟨149730,386,12,[],4⟩,
  ⟨7843,88,384,[],14⟩,
  ⟨15686,125,4,[],4⟩,
  ⟨23529,153,20,[],6⟩,
  ⟨47058,216,14,[(3037,14)],5⟩,
  ⟨39215,198,36,[(7129,36)],3⟩,
  ⟨78430,280,1848,[],6⟩,
  ⟨117645,342,1368,[],6⟩,
  ⟨235290,485,578,[],6⟩,
  ⟨54901,234,36,[],6⟩,
  ⟨109802,331,26,[],7⟩,
  ⟨164703,405,20,[],5⟩,
  ⟨329406,573,390,[],8⟩,
  ⟨274505,523,384,[],8⟩,
  ⟨549010,740,18,[],4⟩,
  ⟨823515,907,44,[(39929,44)],5⟩,
  ⟨1647030,1283,30,[(38501,30)],7⟩,
  ⟨9269,96,312,[],9⟩,
  ⟨18538,136,2268,[],9⟩,
  ⟨27807,166,232,[(38687,232)],7⟩,
  ⟨55614,235,24,[],7⟩,
  ⟨46345,215,900,[(193751,900)],11⟩,
  ⟨92690,304,2958,[],11⟩,
  ⟨139035,372,880,[],9⟩,
  ⟨278070,527,20,[],4⟩,
  ⟨64883,254,481,[],11⟩,
  ⟨129766,360,18,[],6⟩,
  ⟨194649,441,200,[],6⟩,
  ⟨389298,623,16,[(9983,16)],5⟩,
  ⟨324415,569,396,[],10⟩,
  ⟨648830,805,2,[(1611,2)],3⟩,
  ⟨973245,986,300,[],9⟩,
  ⟨1946490,1395,6,[(8371,6)],3⟩,
  ⟨101959,319,3,[],4⟩,
  ⟨203918,451,7830,[],10⟩,
  ⟨305877,553,780,[],7⟩,
  ⟨611754,782,76,[],6⟩,
  ⟨509795,713,1,[(714,1)],3⟩,
  ⟨1019590,1009,1890,[],9⟩,
  ⟨1529385,1236,112,[],7⟩,
  ⟨3058770,1748,50,[],5⟩,
  ⟨713713,844,12,[],6⟩,
  ⟨1427426,1194,3680,[],10⟩,
  ⟨2141139,1463,1,[],3⟩,
  ⟨4282278,2069,20,[],7⟩,
  ⟨3568565,1889,480,[(906751,480)],5⟩,
  ⟨7137130,2671,6,[],5⟩,
  ⟨10705695,3271,85,[],8⟩,
  ⟨21411390,4627,2738,[],9⟩,
  ⟨12121,110,5712,[(628865,5712)],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk020_checked : cfChunk020.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk021 : List CFRecord := [
  ⟨24242,155,126,[],7⟩,
  ⟨36363,190,16720,[(3188351,16720)],13⟩,
  ⟨72726,269,748,[],10⟩,
  ⟨60605,246,2649348,[],16⟩,
  ⟨121210,348,6,[],4⟩,
  ⟨181815,426,8,[],6⟩,
  ⟨363630,603,22620,[],7⟩,
  ⟨84847,291,15,[],6⟩,
  ⟨169694,411,8,[],4⟩,
  ⟨254541,504,248292,[],14⟩,
  ⟨509082,713,2,[(1427,2)],3⟩,
  ⟨424235,651,3,[(1954,3)],3⟩,
  ⟨848470,921,17784,[],12⟩,
  ⟨1272705,1128,192,[],4⟩,
  ⟨2545410,1595,2,[],4⟩,
  ⟨133331,365,275,[],7⟩,
  ⟨266662,516,924,[],9⟩,
  ⟨399993,632,20,[(12649,20)],5⟩,
  ⟨799986,894,434,[],9⟩,
  ⟨666655,816,21,[],4⟩,
  ⟨1333310,1154,6,[],5⟩,
  ⟨1999965,1414,1428,[],9⟩,
  ⟨3999930,1999,78,[],5⟩,
  ⟨933317,966,12,[(11593,12)],3⟩,
  ⟨1866634,1366,114,[],4⟩,
  ⟨2799951,1673,4,[],4⟩,
  ⟨5599902,2366,874,[],8⟩,
  ⟨4666585,2160,36,[],7⟩,
  ⟨9333170,3055,80,[],4⟩,
  ⟨13999755,3741,5,[],7⟩,
  ⟨27999510,5291,4,[],4⟩,
  ⟨157573,396,346500,[],14⟩,
  ⟨315146,561,6,[],6⟩,
  ⟨472719,687,95,[],7⟩,
  ⟨945438,972,130500,[],10⟩,
  ⟨787865,887,168,[],10⟩,
  ⟨1575730,1255,126,[],10⟩,
  ⟨2363595,1537,3256,[],8⟩,
  ⟨4727190,2174,3078,[(6692219,3078)],9⟩,
  ⟨1103011,1050,75,[],5⟩,
  ⟨2206022,1485,2,[],3⟩,
  ⟨3309033,1819,67048,[],12⟩,
  ⟨6618066,2572,38,[],9⟩,
  ⟨5515055,2348,980,[],9⟩,
  ⟨11030110,3321,24,[],4⟩,
  ⟨16545165,4067,20,[],7⟩,
  ⟨33090330,5752,900,[],10⟩,
  ⟨1733303,1316,1,[],4⟩,
  ⟨3466606,1861,10350,[],10⟩,
  ⟨5199909,2280,756,[],7⟩,
  ⟨10399818,3224,42,[],6⟩,
  ⟨8666515,2943,81,[],6⟩,
  ⟨17333030,4163,228,[],11⟩,
  ⟨25999545,5098,1760,[],7⟩,
  ⟨51999090,7211,163800,[],11⟩,
  ⟨12133121,3483,400,[],8⟩,
  ⟨24266242,4926,138,[],6⟩,
  ⟨36399363,6033,361,[],8⟩,
  ⟨72798726,8532,570,[],12⟩,
  ⟨60665605,7788,144,[],7⟩,
  ⟨121331210,11015,10,[],3⟩,
  ⟨181996815,13490,184,[],10⟩,
  ⟨363993630,19078,6,[],7⟩,
  ⟨13547,116,29,[],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk021_checked : cfChunk021.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk022 : List CFRecord := [
  ⟨27094,164,20358,[],12⟩,
  ⟨40641,201,132,[],8⟩,
  ⟨81282,285,10,[(2851,10)],3⟩,
  ⟨67735,260,225,[],8⟩,
  ⟨135470,368,16,[(5889,16)],3⟩,
  ⟨203205,450,1428,[],10⟩,
  ⟨406410,637,340,[(216751,340)],7⟩,
  ⟨94829,307,612,[],8⟩,
  ⟨189658,435,114,[],4⟩,
  ⟨284487,533,748,[],10⟩,
  ⟨568974,754,510,[],10⟩,
  ⟨474145,688,240,[],9⟩,
  ⟨948290,973,108,[],6⟩,
  ⟨1422435,1192,148335,[],16⟩,
  ⟨2844870,1686,132,[(222641,132)],7⟩,
  ⟨149017,386,84,[],5⟩,
  ⟨298034,545,110,[],6⟩,
  ⟨447051,668,10472,[],16⟩,
  ⟨894102,945,22,[],6⟩,
  ⟨745085,863,19760,[],11⟩,
  ⟨1490170,1220,18870,[],14⟩,
  ⟨2235255,1495,13,[(19436,13)],3⟩,
  ⟨4470510,2114,1092,[(2308879,1092)],11⟩,
  ⟨1043119,1021,8436,[],8⟩,
  ⟨2086238,1444,6,[],6⟩,
  ⟨3129357,1768,26520,[],6⟩,
  ⟨6258714,2501,480,[],9⟩,
  ⟨5215595,2283,2205,[],14⟩,
  ⟨10431190,3229,6,[],6⟩,
  ⟨15646785,3955,580,[(2294249,580)],11⟩,
  ⟨31293570,5594,812,[],6⟩,
  ⟨176111,419,225,[],10⟩,
  ⟨352222,593,12,[],4⟩,
  ⟨528333,726,260876,[],16⟩,
  ⟨1056666,1027,28,[],5⟩,
  ⟨880555,938,36,[],8⟩,
  ⟨1761110,1327,22,[],5⟩,
  ⟨2641665,1625,8,[],4⟩,
  ⟨5283330,2298,266,[],10⟩,
  ⟨1232777,1110,100,[],9⟩,
  ⟨2465554,1570,6,[],5⟩,
  ⟨3698331,1923,7,[],3⟩,
  ⟨7396662,2719,320,[],10⟩,
  ⟨6163885,2482,4952304,[],14⟩,
  ⟨12327770,3511,176,[],8⟩,
  ⟨18491655,4300,1,[],3⟩,
  ⟨36983310,6081,5032,[],13⟩,
  ⟨1937221,1391,36978480,[],17⟩,
  ⟨3874442,1968,2,[],4⟩,
  ⟨5811663,2410,23,[],8⟩,
  ⟨11623326,3409,20,[],6⟩,
  ⟨9686105,3112,29988,[],8⟩,
  ⟨19372210,4401,3570,[],11⟩,
  ⟨29058315,5390,1,[],4⟩,
  ⟨58116630,7623,8,[],6⟩,
  ⟨13560547,3682,12528,[],14⟩,
  ⟨27121094,5207,690,[],8⟩,
  ⟨40681641,6378,4,[],4⟩,
  ⟨81363282,9020,10,[],4⟩,
  ⟨67802735,8234,128,[],6⟩,
  ⟨135605470,11644,18,[],4⟩,
  ⟨203408205,14262,1584,[],7⟩,
  ⟨406816410,20169,22,[],6⟩,
  ⟨230299,479,47025,[],12⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk022_checked : cfChunk022.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk023 : List CFRecord := [
  ⟨460598,678,70,[],6⟩,
  ⟨690897,831,72,[],5⟩,
  ⟨1381794,1175,71050,[],13⟩,
  ⟨1151495,1073,2340,[(2511001,2340)],7⟩,
  ⟨2302990,1517,14196,[],14⟩,
  ⟨3454485,1858,1656,[],9⟩,
  ⟨6908970,2628,2,[],4⟩,
  ⟨1612093,1269,5940,[],9⟩,
  ⟨3224186,1795,286,[],8⟩,
  ⟨4836279,2199,96,[],5⟩,
  ⟨9672558,3110,8,[],3⟩,
  ⟨8060465,2839,92,[],6⟩,
  ⟨16120930,4015,864,[],9⟩,
  ⟨24181395,4917,4,[],4⟩,
  ⟨48362790,6954,2,[],4⟩,
  ⟨2533289,1591,2736,[],12⟩,
  ⟨5066578,2250,2220,[],10⟩,
  ⟨7599867,2756,140,[],8⟩,
  ⟨15199734,3898,18,[],5⟩,
  ⟨12666445,3558,648648,[],15⟩,
  ⟨25332890,5033,14,[],6⟩,
  ⟨37999335,6164,32,[],7⟩,
  ⟨75998670,8717,6,[],6⟩,
  ⟨17733023,4211,91,[],6⟩,
  ⟨35466046,5955,690,[],8⟩,
  ⟨53199069,7293,36,[],6⟩,
  ⟨106398138,10314,16,[],4⟩,
  ⟨88665115,9416,108,[],8⟩,
  ⟨177330230,13316,78,[],9⟩,
  ⟨265995345,16309,12,[],7⟩,
  ⟨531990690,23064,114,[],5⟩,
  ⟨2993887,1730,363,[],7⟩,
  ⟨5987774,2446,4,[],4⟩,
  ⟨8981661,2996,20,[],5⟩,
  ⟨17963322,4238,2,[],3⟩,
  ⟨14969435,3869,56,[],4⟩,
  ⟨29938870,5471,53460,[],13⟩,
  ⟨44908305,6701,4,[],5⟩,
  ⟨89816610,9477,170,[],7⟩,
  ⟨20957209,4577,420,[],8⟩,
  ⟨41914418,6474,4,[],3⟩,
  ⟨62871627,7929,841,[],9⟩,
  ⟨125743254,11213,460,[],10⟩,
  ⟨104786045,10236,107892,[],11⟩,
  ⟨209572090,14476,3864,[],14⟩,
  ⟨314358135,17730,75,[],7⟩,
  ⟨628716270,25074,1702,[],12⟩,
  ⟨32932757,5738,9100,[],11⟩,
  ⟨65865514,8115,546,[],8⟩,
  ⟨98798271,9939,4,[],6⟩,
  ⟨197596542,14056,884,[],10⟩,
  ⟨164663785,12832,48,[],6⟩,
  ⟨329327570,18147,4,[],5⟩,
  ⟨493991355,22225,72800,[],12⟩,
  ⟨987982710,31432,189658,[],13⟩,
  ⟨230529299,15183,11,[],4⟩,
  ⟨461058598,21472,234,[],10⟩,
  ⟨691587897,26298,4,[],3⟩,
  ⟨1383175794,37191,14,[(520675,14)],3⟩,
  ⟨1152646495,33950,15,[],6⟩,
  ⟨2305292990,48013,2,[],4⟩,
  ⟨3457939485,58804,912,[],8⟩,
  ⟨6915878970,83161,490,[],8⟩,
  ⟨899,29,1,[(30,1)],3⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk023_checked : cfChunk023.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk024 : List CFRecord := [
  ⟨1798,42,6,[],5⟩,
  ⟨2697,51,92,[],7⟩,
  ⟨5394,73,1334,[],9⟩,
  ⟨4495,67,204,[],6⟩,
  ⟨8990,94,6,[],5⟩,
  ⟨13485,116,8,[(929,8)],3⟩,
  ⟨26970,164,21450,[],10⟩,
  ⟨6293,79,204,[(16183,204)],5⟩,
  ⟨12586,112,1638,[],8⟩,
  ⟨18879,137,5,[],5⟩,
  ⟨37758,194,1044,[],7⟩,
  ⟨31465,177,276,[],11⟩,
  ⟨62930,250,2,[],4⟩,
  ⟨94395,307,143,[],8⟩,
  ⟨188790,434,2,[(869,2)],3⟩,
  ⟨9889,99,19380,[],13⟩,
  ⟨19778,140,186,[],10⟩,
  ⟨29667,172,204,[],8⟩,
  ⟨59334,243,70,[(17051,70)],9⟩,
  ⟨49445,222,23184,[],11⟩,
  ⟨98890,314,126,[],7⟩,
  ⟨148335,385,7,[(2696,7)],3⟩,
  ⟨296670,544,442,[],9⟩,
  ⟨69223,263,39,[],7⟩,
  ⟨138446,372,12,[(4465,12)],3⟩,
  ⟨207669,455,140,[(63799,140)],9⟩,
  ⟨415338,644,38,[],5⟩,
  ⟨346115,588,11,[],4⟩,
  ⟨692230,832,1260,[],6⟩,
  ⟨1038345,1018,148,[],5⟩,
  ⟨2076690,1441,54,[],5⟩,
  ⟨11687,108,15,[],4⟩,
  ⟨23374,152,19734,[],12⟩,
  ⟨35061,187,33086880,[],16⟩,
  ⟨70122,264,30,[],5⟩,
  ⟨58435,241,15,[(3626,15)],7⟩,
  ⟨116870,341,24750,[],13⟩,
  ⟨175305,418,44,[],8⟩,
  ⟨350610,592,1330,[],6⟩,
  ⟨81809,286,44,[(12585,44)],3⟩,
  ⟨163618,404,18,[],4⟩,
  ⟨245427,495,1,[],3⟩,
  ⟨490854,700,462,[],10⟩,
  ⟨409045,639,84,[],10⟩,
  ⟨818090,904,16192,[],12⟩,
  ⟨1227135,1107,644,[],8⟩,
  ⟨2454270,1566,8,[],7⟩,
  ⟨128557,358,17811360,[],17⟩,
  ⟨257114,507,2,[],3⟩,
  ⟨385671,621,13,[],3⟩,
  ⟨771342,878,2,[],3⟩,
  ⟨642785,801,12,[],6⟩,
  ⟨1285570,1133,17664,[],9⟩,
  ⟨1928355,1388,1,[],4⟩,
  ⟨3856710,1963,88,[],9⟩,
  ⟨899899,948,483,[],11⟩,
  ⟨1799798,1341,3496,[(4690113,3496)],11⟩,
  ⟨2699697,1643,200,[],6⟩,
  ⟨5399394,2323,2,[],5⟩,
  ⟨4499495,2121,651,[],9⟩,
  ⟨8998990,2999,54,[],6⟩,
  ⟨13498485,3674,4,[],3⟩,
  ⟨26996970,5195,42,[],6⟩,
  ⟨15283,123,897,[],10⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk024_checked : cfChunk024.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk025 : List CFRecord := [
  ⟨30566,174,10,[],6⟩,
  ⟨45849,214,12,[],4⟩,
  ⟨91698,302,92,[],7⟩,
  ⟨76415,276,1,[],3⟩,
  ⟨152830,390,14430,[],9⟩,
  ⟨229245,478,512820,[],18⟩,
  ⟨458490,677,364,[],8⟩,
  ⟨106981,327,324,[],9⟩,
  ⟨213962,462,2,[],5⟩,
  ⟨320943,566,44,[],6⟩,
  ⟨641886,801,2,[],3⟩,
  ⟨534905,731,88,[],8⟩,
  ⟨1069810,1034,12936,[],11⟩,
  ⟨1604715,1266,1364,[(1727879,1364)],11⟩,
  ⟨3209430,1791,130,[],7⟩,
  ⟨168113,410,12,[],3⟩,
  ⟨336226,579,1378944,[],14⟩,
  ⟨504339,710,15,[],5⟩,
  ⟨1008678,1004,1216,[],8⟩,
  ⟨840565,916,84,[],8⟩,
  ⟨1681130,1296,238,[],8⟩,
  ⟨2521695,1587,13,[],4⟩,
  ⟨5043390,2245,4,[],6⟩,
  ⟨1176791,1084,5,[(5424,5)],5⟩,
  ⟨2353582,1534,546,[],6⟩,
  ⟨3530373,1878,6189300,[],12⟩,
  ⟨7060746,2657,10,[],5⟩,
  ⟨5883955,2425,36,[],6⟩,
  ⟨11767910,3430,138,[],10⟩,
  ⟨17651865,4201,84,[],7⟩,
  ⟨35303730,5941,78,[],8⟩,
  ⟨198679,445,21,[],7⟩,
  ⟨397358,630,14,[],6⟩,
  ⟨596037,772,97440,[],10⟩,
  ⟨1192074,1091,44,[],8⟩,
  ⟨993395,996,57,[],6⟩,
  ⟨1986790,1409,42,[],8⟩,
  ⟨2980185,1726,4,[],4⟩,
  ⟨5960370,2441,24288,[],14⟩,
  ⟨1390753,1179,684,[],7⟩,
  ⟨2781506,1667,22,[],8⟩,
  ⟨4172259,2042,33,[],8⟩,
  ⟨8344518,2888,56,[],7⟩,
  ⟨6953765,2636,4,[],4⟩,
  ⟨13907530,3729,3234,[],9⟩,
  ⟨20861295,4567,12,[(54809,12)],5⟩,
  ⟨41722590,6459,4550,[],9⟩,
  ⟨2185469,1478,36,[],4⟩,
  ⟨4370938,2090,180,[],9⟩,
  ⟨6556407,2560,2025,[],11⟩,
  ⟨13112814,3621,169050,[],12⟩,
  ⟨10927345,3305,108,[],9⟩,
  ⟨21854690,4674,10,[(46749,10)],5⟩,
  ⟨32782035,5725,112,[],8⟩,
  ⟨65564070,8097,1330,[],8⟩,
  ⟨15298283,3911,16,[],5⟩,
  ⟨30596566,5531,1326,[],9⟩,
  ⟨45894849,6774,20,[],7⟩,
  ⟨91789698,9580,4400,[],11⟩,
  ⟨76491415,8745,3105,[],10⟩,
  ⟨152982830,12368,2,[],5⟩,
  ⟨229474245,15148,1140,[],8⟩,
  ⟨458948490,21423,2,[],3⟩,
  ⟨17081,130,60,[],8⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk025_checked : cfChunk025.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk026 : List CFRecord := [
  ⟨34162,184,96,[],8⟩,
  ⟨51243,226,1183200,[(267839999,1183200)],17⟩,
  ⟨102486,320,50,[],5⟩,
  ⟨85405,292,5220,[],9⟩,
  ⟨170810,413,24,[(9919,24)],5⟩,
  ⟨256215,506,91760,[],14⟩,
  ⟨512430,715,266,[],7⟩,
  ⟨119567,345,65,[(22476,65)],9⟩,
  ⟨239134,489,4320,[],6⟩,
  ⟨358701,598,41400,[],8⟩,
  ⟨717402,846,242,[(204973,242)],5⟩,
  ⟨597835,773,1488,[],7⟩,
  ⟨1195670,1093,12,[],4⟩,
  ⟨1793505,1339,8,[],5⟩,
  ⟨3587010,1893,200,[],7⟩,
  ⟨187891,433,3,[],4⟩,
  ⟨375782,613,1530,[],6⟩,
  ⟨563673,750,28,[],8⟩,
  ⟨1127346,1061,210,[],10⟩,
  ⟨939455,969,76,[],6⟩,
  ⟨1878910,1370,30,[],7⟩,
  ⟨2818365,1678,52416,[],15⟩,
  ⟨5636730,2374,2,[],3⟩,
  ⟨1315237,1146,217620,[],13⟩,
  ⟨2630474,1621,20,[],6⟩,
  ⟨3945711,1986,4,[],5⟩,
  ⟨7891422,2809,54,[],5⟩,
  ⟨6576185,2564,648,[],8⟩,
  ⟨13152370,3626,1650,[],13⟩,
  ⟨19728555,4441,1,[],4⟩,
  ⟨39457110,6281,34,[],4⟩,
  ⟨222053,471,40,[(18849,40)],5⟩,
  ⟨444106,666,12,[],6⟩,
  ⟨666159,816,140,[],8⟩,
  ⟨1332318,1154,1218,[],8⟩,
  ⟨1110265,1053,5304,[],10⟩,
  ⟨2220530,1490,18,[],5⟩,
  ⟨3330795,1825,784,[],6⟩,
  ⟨6661590,2581,2,[],3⟩,
  ⟨1554371,1246,400,[],8⟩,
  ⟨3108742,1763,306,[],6⟩,
  ⟨4663113,2159,36,[],8⟩,
  ⟨9326226,3053,15300,[],12⟩,
  ⟨7771855,2787,13200,[],11⟩,
  ⟨15543710,3942,6422,[],12⟩,
  ⟨23315565,4828,44,[],9⟩,
  ⟨46631130,6828,22,[],6⟩,
  ⟨2442583,1562,39,[],5⟩,
  ⟨4885166,2210,30,[],6⟩,
  ⟨7327749,2706,9660,[],9⟩,
  ⟨14655498,3828,4,[(15313,4)],3⟩,
  ⟨12212915,3494,21,[],6⟩,
  ⟨24425830,4942,6,[],4⟩,
  ⟨36638745,6052,4,[],4⟩,
  ⟨73277490,8560,17820,[(152543249,17820)],9⟩,
  ⟨17098081,4134,204,[],6⟩,
  ⟨34196162,5847,41070,[],13⟩,
  ⟨51294243,7161,1,[(7162,1)],3⟩,
  ⟨102588486,10128,42,[],6⟩,
  ⟨85490405,9246,144,[],8⟩,
  ⟨170980810,13075,150,[],5⟩,
  ⟨256471215,16014,13260,[],11⟩,
  ⟨512942430,22648,20,[],5⟩,
  ⟨290377,538,12,[],5⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk026_checked : cfChunk026.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk027 : List CFRecord := [
  ⟨580754,762,100,[],7⟩,
  ⟨871131,933,112,[],7⟩,
  ⟨1742262,1319,166656,[],14⟩,
  ⟨1451885,1204,25760,[],10⟩,
  ⟨2903770,1704,378,[],6⟩,
  ⟨4355655,2087,21,[],3⟩,
  ⟨8711310,2951,238,[],6⟩,
  ⟨2032639,1425,363,[],9⟩,
  ⟨4065278,2016,8,[],5⟩,
  ⟨6097917,2469,780,[],11⟩,
  ⟨12195834,3492,150,[],7⟩,
  ⟨10163195,3187,5,[],4⟩,
  ⟨20326390,4508,546,[],9⟩,
  ⟨30489585,5521,4,[],6⟩,
  ⟨60979170,7808,46,[],6⟩,
  ⟨3194147,1787,3588,[(6412537,3588)],11⟩,
  ⟨6388294,2527,18,[],5⟩,
  ⟨9582441,3095,4,[],5⟩,
  ⟨19164882,4377,148,[],8⟩,
  ⟨15970735,3996,69,[],7⟩,
  ⟨31941470,5651,2730,[],9⟩,
  ⟨47912205,6921,3108,[],11⟩,
  ⟨95824410,9788,90,[],4⟩,
  ⟨22359029,4728,6240,[(29506049,6240)],11⟩,
  ⟨44718058,6687,1458,[],8⟩,
  ⟨67077087,8190,12,[],3⟩,
  ⟨134154174,11582,170,[],5⟩,
  ⟨111795145,10573,660,[],8⟩,
  ⟨223590290,14952,10,[],4⟩,
  ⟨335385435,18313,184,[],9⟩,
  ⟨670770870,25899,4,[],4⟩,
  ⟨3774901,1942,144,[],6⟩,
  ⟨7549802,2747,62,[],8⟩,
  ⟨11324703,3365,319,[],8⟩,
  ⟨22649406,4759,4,[],3⟩,
  ⟨18874505,4344,4,[],4⟩,
  ⟨37749010,6144,6,[],3⟩,
  ⟨56623515,7524,16,[],5⟩,
  ⟨113247030,10641,56,[],7⟩,
  ⟨26424307,5140,165,[],7⟩,
  ⟨52848614,7269,30,[],8⟩,
  ⟨79272921,8903,440,[],10⟩,
  ⟨158545842,12591,6,[],4⟩,
  ⟨132121535,11494,4,[],4⟩,
  ⟨264243070,16255,1980,[(32185999,1980)],9⟩,
  ⟨396364605,19908,6048,[],10⟩,
  ⟨792729210,28155,22,[],5⟩,
  ⟨41523911,6443,2800,[],11⟩,
  ⟨83047822,9113,114,[],5⟩,
  ⟨124571733,11161,10421208000,[],18⟩,
  ⟨249143466,15784,90,[],9⟩,
  ⟨207619555,14409,152880,[],12⟩,
  ⟨415239110,20377,12,[(244529,12)],5⟩,
  ⟨622858665,24957,92,[],5⟩,
  ⟨1245717330,35294,2,[],4⟩,
  ⟨290667377,17048,2200,[],8⟩,
  ⟨581334754,24110,18,[],7⟩,
  ⟨872002131,29529,15,[],5⟩,
  ⟨1744004262,41761,2,[],3⟩,
  ⟨1453336885,38122,276,[],10⟩,
  ⟨2906673770,53913,72,[],8⟩,
  ⟨4360010655,66030,44,[],7⟩,
  ⟨8720021310,93381,2,[],3⟩,
  ⟨20677,143,293760,[],15⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk027_checked : cfChunk027.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk028 : List CFRecord := [
  ⟨41354,203,72,[],6⟩,
  ⟨62031,249,8,[],3⟩,
  ⟨124062,352,312,[],7⟩,
  ⟨103385,321,76,[],8⟩,
  ⟨206770,454,66,[],8⟩,
  ⟨310155,556,1,[],4⟩,
  ⟨620310,787,14,[],6⟩,
  ⟨144739,380,255,[],7⟩,
  ⟨289478,538,18,[],3⟩,
  ⟨434217,658,2376,[],10⟩,
  ⟨868434,931,41470,[],13⟩,
  ⟨723695,850,253,[],8⟩,
  ⟨1447390,1203,6,[],3⟩,
  ⟨2171085,1473,1628,[],14⟩,
  ⟨4342170,2083,2,[],4⟩,
  ⟨227447,476,13,[],6⟩,
  ⟨454894,674,1470,[],7⟩,
  ⟨682341,826,4284,[],9⟩,
  ⟨1364682,1168,8,[],4⟩,
  ⟨1137235,1066,663,[],8⟩,
  ⟨2274470,1508,234,[],6⟩,
  ⟨3411705,1847,312,[(576289,312)],5⟩,
  ⟨6823410,2612,4,[],3⟩,
  ⟨1592129,1261,180,[],7⟩,
  ⟨3184258,1784,216,[],8⟩,
  ⟨4776387,2185,4,[],4⟩,
  ⟨9552774,3090,242,[],8⟩,
  ⟨7960645,2821,15531588,[],13⟩,
  ⟨15921290,3990,4186,[],9⟩,
  ⟨23881935,4886,34408,[],13⟩,
  ⟨47763870,6911,208,[],6⟩,
  ⟨268801,518,264,[],10⟩,
  ⟨537602,733,4417500,[],15⟩,
  ⟨806403,897,1,[(898,1)],3⟩,
  ⟨1612806,1269,8,[],4⟩,
  ⟨1344005,1159,400,[],7⟩,
  ⟨2688010,1639,2850,[],8⟩,
  ⟨4032015,2007,143,[],6⟩,
  ⟨8064030,2839,20,[],9⟩,
  ⟨1881607,1371,3663,[],11⟩,
  ⟨3763214,1939,66,[],5⟩,
  ⟨5644821,2375,16,[],6⟩,
  ⟨11289642,3360,160,[(537601,160)],3⟩,
  ⟨9408035,3067,21,[],5⟩,
  ⟨18816070,4337,30,[],6⟩,
  ⟨28224105,5312,136,[],8⟩,
  ⟨56448210,7513,30,[],5⟩,
  ⟨2956811,1719,4,[],5⟩,
  ⟨5913622,2431,888,[],10⟩,
  ⟨8870433,2978,7068,[],11⟩,
  ⟨17740866,4211,108,[(454895,108)],5⟩,
  ⟨14784055,3845,525,[],5⟩,
  ⟨29568110,5437,98,[],8⟩,
  ⟨44352165,6659,8568,[],12⟩,
  ⟨88704330,9418,238,[],8⟩,
  ⟨20697677,4549,740,[],10⟩,
  ⟨41395354,6433,90,[],7⟩,
  ⟨62093031,7879,25,[],7⟩,
  ⟨124186062,11143,950,[],7⟩,
  ⟨103488385,10172,144,[],7⟩,
  ⟨206976770,14386,216,[],6⟩,
  ⟨310465155,17620,8,[],3⟩,
  ⟨620930310,24918,38,[],6⟩,
  ⟨351509,592,144,[(85375,144)],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk028_checked : cfChunk028.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk029 : List CFRecord := [
  ⟨703018,838,132,[],5⟩,
  ⟨1054527,1026,64220,[],9⟩,
  ⟨2109054,1452,638,[],8⟩,
  ⟨1757545,1325,53856,[],14⟩,
  ⟨3515090,1874,28,[],5⟩,
  ⟨5272635,2296,1,[],3⟩,
  ⟨10545270,3247,74,[],7⟩,
  ⟨2460563,1568,55,[(86274,55)],11⟩,
  ⟨4921126,2218,210,[],8⟩,
  ⟨7381689,2716,12,[],4⟩,
  ⟨14763378,3842,4,[],4⟩,
  ⟨12302815,3507,252,[],10⟩,
  ⟨24605630,4960,2,[],4⟩,
  ⟨36908445,6075,1452,[],9⟩,
  ⟨73816890,8591,444,[],6⟩,
  ⟨3866599,1966,15,[],7⟩,
  ⟨7733198,2780,6,[],4⟩,
  ⟨11599797,3405,328025880,[],22⟩,
  ⟨23199594,4816,4,[],5⟩,
  ⟨19332995,4396,7,[],4⟩,
  ⟨38665990,6218,12420,[],10⟩,
  ⟨57998985,7615,12,[],6⟩,
  ⟨115997970,10770,62,[],5⟩,
  ⟨27066193,5202,240,[],8⟩,
  ⟨54132386,7357,30,[],5⟩,
  ⟨81198579,9011,276,[],6⟩,
  ⟨162397158,12743,2,[],5⟩,
  ⟨135330965,11633,69920,[],11⟩,
  ⟨270661930,16451,6,[],5⟩,
  ⟨405992895,20149,5,[],5⟩,
  ⟨811985790,28495,3600,[],12⟩,
  ⟨4569617,2137,84,[],6⟩,
  ⟨9139234,3023,1710,[],11⟩,
  ⟨13708851,3702,1140,[],10⟩,
  ⟨27417702,5236,15246,[],12⟩,
  ⟨22848085,4779,27216,[],14⟩,
  ⟨45696170,6759,102,[],7⟩,
  ⟨68544255,8279,2277,[],9⟩,
  ⟨137088510,11708,16,[],4⟩,
  ⟨31987319,5655,40,[],8⟩,
  ⟨63974638,7998,3168,[],10⟩,
  ⟨95961957,9796,3960,[],6⟩,
  ⟨191923914,13853,68,[],8⟩,
  ⟨159936595,12646,168,[],8⟩,
  ⟨319873190,17884,14,[],4⟩,
  ⟨479809785,21904,4,[],5⟩,
  ⟨959619570,30977,10,[],7⟩,
  ⟨50265787,7089,63,[],7⟩,
  ⟨100531574,10026,350,[],8⟩,
  ⟨150797361,12279,144,[],8⟩,
  ⟨301594722,17366,5750,[],8⟩,
  ⟨251328935,15853,21,[],7⟩,
  ⟨502657870,22420,42,[],5⟩,
  ⟨753986805,27458,8,[],6⟩,
  ⟨1507973610,38832,28,[],8⟩,
  ⟨351860509,18757,36,[],5⟩,
  ⟨703721018,26527,144,[],8⟩,
  ⟨1055581527,32489,1,[],4⟩,
  ⟨2111163054,45947,74,[],9⟩,
  ⟨1759302545,41944,36,[],5⟩,
  ⟨3518605090,59317,144,[],8⟩,
  ⟨5277907635,72649,3,[],3⟩,
  ⟨10555815270,102741,10,[],4⟩,
  ⟨392863,626,21,[],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk029_checked : cfChunk029.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk030 : List CFRecord := [
  ⟨785726,886,1870,[],10⟩,
  ⟨1178589,1085,4524,[],11⟩,
  ⟨2357178,1535,2,[],3⟩,
  ⟨1964315,1401,15,[],7⟩,
  ⟨3928630,1982,384,[],7⟩,
  ⟨5892945,2427,136,[],7⟩,
  ⟨11785890,3433,686,[],5⟩,
  ⟨2750041,1658,12,[],4⟩,
  ⟨5500082,2345,12,[],5⟩,
  ⟨8250123,2872,17408,[],10⟩,
  ⟨16500246,4062,66,[],4⟩,
  ⟨13750205,3708,44,[],5⟩,
  ⟨27500410,5244,12,[(62929,12)],3⟩,
  ⟨41250615,6422,24,[],6⟩,
  ⟨82501230,9083,682,[],8⟩,
  ⟨4321493,2078,302400,[],14⟩,
  ⟨8642986,2939,6,[],4⟩,
  ⟨12964479,3600,3332,[],15⟩,
  ⟨25928958,5092,100320,[],14⟩,
  ⟨21607465,4648,1260,[],11⟩,
  ⟨43214930,6573,143374,[],10⟩,
  ⟨64822395,8051,135036,[],10⟩,
  ⟨129644790,11386,2,[],3⟩,
  ⟨30250451,5500,5,[],3⟩,
  ⟨60500902,7778,6,[],4⟩,
  ⟨90751353,9526,4,[],5⟩,
  ⟨181502706,13472,76,[],6⟩,
  ⟨151252255,12298,3,[],4⟩,
  ⟨302504510,17392,58,[],8⟩,
  ⟨453756765,21301,27040,[],13⟩,
  ⟨907513530,30124,2108,[],9⟩,
  ⟨5107219,2259,9,[],4⟩,
  ⟨10214438,3196,2,[],3⟩,
  ⟨15321657,3914,48,[],6⟩,
  ⟨30643314,5535,13090,[],15⟩,
  ⟨25536095,5053,221,[],6⟩,
  ⟨51072190,7146,2508,[],10⟩,
  ⟨76608285,8752,6732,[],11⟩,
  ⟨153216570,12378,12936,[(160122689,12936)],9⟩,
  ⟨35750533,5979,22500,[],12⟩,
  ⟨71501066,8455,2,[],4⟩,
  ⟨107251599,10356,1,[],3⟩,
  ⟨214503198,14645,4,[],4⟩,
  ⟨178752665,13369,4,[],4⟩,
  ⟨357505330,18907,90,[],7⟩,
  ⟨536257995,23157,12397,[(287080366,12397)],7⟩,
  ⟨1072515990,32749,238,[(7794331,238)],7⟩,
  ⟨56179409,7495,20,[],6⟩,
  ⟨112358818,10599,12,[],4⟩,
  ⟨168538227,12982,60,[],7⟩,
  ⟨337076454,18359,3910,[],11⟩,
  ⟨280897045,16759,11188800,[],17⟩,
  ⟨561794090,23702,42,[],4⟩,
  ⟨842691135,29029,7,[(203204,7)],3⟩,
  ⟨1685382270,41053,496,[],8⟩,
  ⟨393255863,19830,20,[],5⟩,
  ⟨786511726,28044,10608,[],10⟩,
  ⟨1179767589,34347,4320,[],10⟩,
  ⟨2359535178,48575,168,[],6⟩,
  ⟨1966279315,44342,15984,[],13⟩,
  ⟨3932558630,62710,36,[],7⟩,
  ⟨5898837945,76803,300,[],6⟩,
  ⟨11797675890,108617,18,[],4⟩,
  ⟨6678671,2584,20088,[],8⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk030_checked : cfChunk030.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk031 : List CFRecord := [
  ⟨13357342,3654,1920,[],9⟩,
  ⟨20036013,4476,4615380,[],16⟩,
  ⟨40072026,6330,2,[],3⟩,
  ⟨33393355,5778,3,[],5⟩,
  ⟨66786710,8172,22,[],5⟩,
  ⟨100180065,10008,28,[],4⟩,
  ⟨200360130,14154,342,[],10⟩,
  ⟨46750697,6837,1116,[],7⟩,
  ⟨93501394,9669,420,[],12⟩,
  ⟨140252091,11842,4,[],4⟩,
  ⟨280504182,16748,110,[],6⟩,
  ⟨233753485,15288,24336,[],10⟩,
  ⟨467506970,21621,2,[],4⟩,
  ⟨701260455,26481,22015,[],11⟩,
  ⟨1402520910,37450,80,[],6⟩,
  ⟨73465381,8571,1140,[],8⟩,
  ⟨146930762,12121,2,[(24243,2)],3⟩,
  ⟨220396143,14845,372,[],11⟩,
  ⟨440792286,20995,990,[],8⟩,
  ⟨367326905,19165,28,[],6⟩,
  ⟨734653810,27104,2400,[],8⟩,
  ⟨1101980715,33196,7,[],3⟩,
  ⟨2203961430,46946,6,[],5⟩,
  ⟨514257667,22677,408,[],4⟩,
  ⟨1028515334,32070,16,[],4⟩,
  ⟨1542773001,39278,2340,[],12⟩,
  ⟨3085546002,55547,2,[],4⟩,
  ⟨2571288335,50707,99,[],7⟩,
  ⟨5142576670,71711,22134,[],12⟩,
  ⟨7713865005,87828,4292,[],12⟩,
  ⟨15427730010,124208,754,[],11⟩,
  ⟨86822723,9317,13,[],6⟩,
  ⟨173645446,13177,702,[],9⟩,
  ⟨260468169,16139,35640,[],9⟩,
  ⟨520936338,22824,4,[],3⟩,
  ⟨434113615,20835,3,[],5⟩,
  ⟨868227230,29465,15540,[],8⟩,
  ⟨1302340845,36087,2940,[],10⟩,
  ⟨2604681690,51036,10,[],3⟩,
  ⟨607759061,24652,8100,[],12⟩,
  ⟨1215518122,34864,2400,[],10⟩,
  ⟨1823277183,42699,60,[],8⟩,
  ⟨3646554366,60386,10,[],6⟩,
  ⟨3038795305,55125,1452,[],8⟩,
  ⟨6077590610,77958,4,[],4⟩,
  ⟨9116385915,95479,525,[],10⟩,
  ⟨18232771830,135028,242,[],10⟩,
  ⟨955049953,30903,2436,[],11⟩,
  ⟨1910099906,43704,1950,[],9⟩,
  ⟨2865149859,53527,1,[],3⟩,
  ⟨5730299718,75698,2,[],4⟩,
  ⟨4775249765,69103,1944,[],7⟩,
  ⟨9550499530,97726,24,[],6⟩,
  ⟨14325749295,119690,60,[],6⟩,
  ⟨28651498590,169267,14,[],6⟩,
  ⟨6685349671,81763,15,[],4⟩,
  ⟨13370699342,115631,24,[],7⟩,
  ⟨20056049013,141619,580,[],10⟩,
  ⟨40112098026,200280,50,[],5⟩,
  ⟨33426748355,182829,9,[],5⟩,
  ⟨66853496710,258560,18,[],5⟩,
  ⟨100280245065,316670,148,[],8⟩,
  ⟨200560490130,447839,920,[],10⟩,
  ⟨37,6,12,[(73,12)],3⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk031_checked : cfChunk031.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk032 : List CFRecord := [
  ⟨74,8,10,[],7⟩,
  ⟨111,10,28,[(295,28)],7⟩,
  ⟨222,14,10,[(149,10)],5⟩,
  ⟨185,13,680,[(9249,680)],11⟩,
  ⟨370,19,102,[],5⟩,
  ⟨555,23,77,[(1814,77)],9⟩,
  ⟨1110,33,60,[(1999,60)],5⟩,
  ⟨259,16,12,[],5⟩,
  ⟨518,22,104,[(2367,104)],7⟩,
  ⟨777,27,8,[(223,8)],5⟩,
  ⟨1554,39,38,[],8⟩,
  ⟨1295,35,1,[(36,1)],3⟩,
  ⟨2590,50,6,[],4⟩,
  ⟨3885,62,1116,[],8⟩,
  ⟨7770,88,1836,[(161839,1836)],9⟩,
  ⟨407,20,132,[(2663,132)],7⟩,
  ⟨814,28,30,[],7⟩,
  ⟨1221,34,612,[(21385,612)],7⟩,
  ⟨2442,49,12,[(593,12)],5⟩,
  ⟨2035,45,9,[(406,9)],3⟩,
  ⟨4070,63,290,[(18501,290)],9⟩,
  ⟨6105,78,4,[],3⟩,
  ⟨12210,110,2,[(221,2)],3⟩,
  ⟨2849,53,16,[],7⟩,
  ⟨5698,75,288,[],8⟩,
  ⟨8547,92,20,[(1849,20)],5⟩,
  ⟨17094,130,16150,[],12⟩,
  ⟨14245,119,72,[],6⟩,
  ⟨28490,168,100,[],7⟩,
  ⟨42735,206,29,[],9⟩,
  ⟨85470,292,34,[],6⟩,
  ⟨481,21,120,[],8⟩,
  ⟨962,31,62,[(1923,62)],3⟩,
  ⟨1443,37,1,[(38,1)],3⟩,
  ⟨2886,53,83398,[],14⟩,
  ⟨2405,49,196,[],6⟩,
  ⟨4810,69,48,[(3329,48)],7⟩,
  ⟨7215,84,17,[(1444,17)],5⟩,
  ⟨14430,120,8,[(961,8)],3⟩,
  ⟨3367,58,3,[],3⟩,
  ⟨6734,82,1050,[],7⟩,
  ⟨10101,100,4,[],5⟩,
  ⟨20202,142,60,[],5⟩,
  ⟨16835,129,4,[(519,4)],5⟩,
  ⟨33670,183,228,[],5⟩,
  ⟨50505,224,52,[],8⟩,
  ⟨101010,317,78,[],9⟩,
  ⟨5291,72,675,[],9⟩,
  ⟨10582,102,396,[],10⟩,
  ⟨15873,125,84,[(10583,84)],5⟩,
  ⟨31746,178,12,[],5⟩,
  ⟨26455,162,21,[],8⟩,
  ⟨52910,230,46,[(10581,46)],3⟩,
  ⟨79365,281,468,[],8⟩,
  ⟨158730,398,8,[],5⟩,
  ⟨37037,192,20,[(3849,20)],5⟩,
  ⟨74074,272,522,[],8⟩,
  ⟨111111,333,3,[(1000,3)],3⟩,
  ⟨222222,471,18,[],5⟩,
  ⟨185185,430,60,[],4⟩,
  ⟨370370,608,370,[],13⟩,
  ⟨555555,745,703,[],9⟩,
  ⟨1111110,1054,108,[],6⟩,
  ⟨629,25,100,[],6⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk032_checked : cfChunk032.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk033 : List CFRecord := [
  ⟨1258,35,1674,[],10⟩,
  ⟨1887,43,207,[(8992,207)],9⟩,
  ⟨3774,61,180,[],7⟩,
  ⟨3145,56,53040,[],10⟩,
  ⟨6290,79,42,[(3331,42)],5⟩,
  ⟨9435,97,112,[(10879,112)],5⟩,
  ⟨18870,137,3306,[(454139,3306)],13⟩,
  ⟨4403,66,3751,[(248898,3751)],11⟩,
  ⟨8806,93,3450,[(323749,3450)],11⟩,
  ⟨13209,114,580,[],9⟩,
  ⟨26418,162,56,[],7⟩,
  ⟨22015,148,132,[],6⟩,
  ⟨44030,209,6,[(1259,6)],5⟩,
  ⟨66045,256,768,[],6⟩,
  ⟨132090,363,2,[],4⟩,
  ⟨6919,83,15,[],6⟩,
  ⟨13838,117,12,[],8⟩,
  ⟨20757,144,79800,[],12⟩,
  ⟨41514,203,4,[(815,4)],5⟩,
  ⟨34595,185,1,[(186,1)],3⟩,
  ⟨69190,263,143412,[],9⟩,
  ⟨103785,322,8,[],4⟩,
  ⟨207570,455,10,[],6⟩,
  ⟨48433,220,3588,[],7⟩,
  ⟨96866,311,442,[(137565,442)],7⟩,
  ⟨145299,381,5,[],4⟩,
  ⟨290598,539,14,[(7547,14)],3⟩,
  ⟨242165,492,380,[(186999,380)],7⟩,
  ⟨484330,695,396,[],8⟩,
  ⟨726495,852,7,[],5⟩,
  ⟨1452990,1205,70,[],5⟩,
  ⟨8177,90,8,[],6⟩,
  ⟨16354,127,6090,[],9⟩,
  ⟨24531,156,35,[],8⟩,
  ⟨49062,221,2,[(443,2)],3⟩,
  ⟨40885,202,3420,[],7⟩,
  ⟨81770,285,22,[(6291,22)],5⟩,
  ⟨122655,350,33,[],6⟩,
  ⟨245310,495,62,[],5⟩,
  ⟨57239,239,20,[],4⟩,
  ⟨114478,338,6,[],5⟩,
  ⟨171717,414,80,[(33151,80)],9⟩,
  ⟨343434,586,180,[],5⟩,
  ⟨286195,534,483,[],8⟩,
  ⟨572390,756,18,[],7⟩,
  ⟨858585,926,16,[],6⟩,
  ⟨1717170,1310,120,[(157249,120)],7⟩,
  ⟨89947,299,4320,[],10⟩,
  ⟨179894,424,6440,[],7⟩,
  ⟨269841,519,114608,[],11⟩,
  ⟨539682,734,2,[],5⟩,
  ⟨449735,670,464,[(311169,464)],13⟩,
  ⟨899470,948,6,[],5⟩,
  ⟨1349205,1161,252,[],8⟩,
  ⟨2698410,1642,28,[],6⟩,
  ⟨629629,793,204,[],6⟩,
  ⟨1259258,1122,6,[(6733,6)],3⟩,
  ⟨1888887,1374,5,[],5⟩,
  ⟨3777774,1943,192,[],9⟩,
  ⟨3148145,1774,108,[],7⟩,
  ⟨6296290,2509,36366,[],16⟩,
  ⟨9444435,3073,29,[],6⟩,
  ⟨18888870,4346,4,[],3⟩,
  ⟨703,26,741,[],8⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk033_checked : cfChunk033.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk034 : List CFRecord := [
  ⟨1406,37,2,[(75,2)],3⟩,
  ⟨2109,45,1092,[],10⟩,
  ⟨4218,64,10,[],4⟩,
  ⟨3515,59,7,[],5⟩,
  ⟨7030,83,24,[],6⟩,
  ⟨10545,102,8,[],5⟩,
  ⟨21090,145,38,[],5⟩,
  ⟨4921,70,48,[],6⟩,
  ⟨9842,99,174,[],6⟩,
  ⟨14763,121,324,[(39367,324)],7⟩,
  ⟨29526,171,28,[],6⟩,
  ⟨24605,156,52,[],6⟩,
  ⟨49210,221,6,[(1331,6)],5⟩,
  ⟨73815,271,15,[],6⟩,
  ⟨147630,384,234,[(89909,234)],7⟩,
  ⟨7733,87,16,[(1407,16)],5⟩,
  ⟨15466,124,792,[(98495,792)],9⟩,
  ⟨23199,152,1,[],3⟩,
  ⟨46398,215,416,[],6⟩,
  ⟨38665,196,1836,[],11⟩,
  ⟨77330,278,84,[],4⟩,
  ⟨115995,340,4,[],5⟩,
  ⟨231990,481,434,[],10⟩,
  ⟨54131,232,1,[],4⟩,
  ⟨108262,329,42,[],4⟩,
  ⟨162393,402,1496,[],8⟩,
  ⟨324786,569,10,[(5699,10)],5⟩,
  ⟨270655,520,13260,[],12⟩,
  ⟨541310,735,816,[],10⟩,
  ⟨811965,901,176,[],5⟩,
  ⟨1623930,1274,1480,[],7⟩,
  ⟨9139,95,4263,[],11⟩,
  ⟨18278,135,260,[(35151,260)],5⟩,
  ⟨27417,165,36,[],9⟩,
  ⟨54834,234,6,[(1405,6)],3⟩,
  ⟨45695,213,72,[(15391,72)],7⟩,
  ⟨91390,302,78,[],5⟩,
  ⟨137085,370,4,[(1481,4)],3⟩,
  ⟨274170,523,1444,[],16⟩,
  ⟨63973,252,36,[],5⟩,
  ⟨127946,357,32,[],8⟩,
  ⟨191919,438,35,[],6⟩,
  ⟨383838,619,8,[],5⟩,
  ⟨319865,565,816,[],12⟩,
  ⟨639730,799,6,[],6⟩,
  ⟨959595,979,17,[],7⟩,
  ⟨1919190,1385,46,[],7⟩,
  ⟨100529,317,168,[],7⟩,
  ⟨201058,448,83700,[],11⟩,
  ⟨301587,549,704,[],8⟩,
  ⟨603174,776,30,[],8⟩,
  ⟨502645,708,432,[],8⟩,
  ⟨1005290,1002,4,[],6⟩,
  ⟨1507935,1227,21,[],4⟩,
  ⟨3015870,1736,2880,[],11⟩,
  ⟨703703,838,196,[],9⟩,
  ⟨1407406,1186,348,[],6⟩,
  ⟨2111109,1452,720,[],7⟩,
  ⟨4222218,2054,11774,[],14⟩,
  ⟨3518515,1875,405,[],9⟩,
  ⟨7037030,2652,78,[],9⟩,
  ⟨10555545,3248,500,[],6⟩,
  ⟨21111090,4594,16,[],5⟩,
  ⟨11951,109,5859,[],12⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk034_checked : cfChunk034.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk035 : List CFRecord := [
  ⟨23902,154,594,[],9⟩,
  ⟨35853,189,443700,[],12⟩,
  ⟨71706,267,5474,[],11⟩,
  ⟨59755,244,87,[],7⟩,
  ⟨119510,345,50,[],9⟩,
  ⟨179265,423,140,[],9⟩,
  ⟨358530,598,6,[],5⟩,
  ⟨83657,289,124,[],6⟩,
  ⟨167314,409,180,[],7⟩,
  ⟨250971,500,49,[],5⟩,
  ⟨501942,708,10,[],4⟩,
  ⟨418285,646,149688,[],10⟩,
  ⟨836570,914,10,[],6⟩,
  ⟨1254855,1120,8,[],5⟩,
  ⟨2509710,1584,2,[],3⟩,
  ⟨131461,362,1848,[],10⟩,
  ⟨262922,512,1612,[],11⟩,
  ⟨394383,627,1,[(628,1)],3⟩,
  ⟨788766,888,8,[(7105,8)],3⟩,
  ⟨657305,810,924,[],10⟩,
  ⟨1314610,1146,1890,[],13⟩,
  ⟨1971915,1404,867,[],5⟩,
  ⟨3943830,1985,80,[],8⟩,
  ⟨920227,959,524880,[],10⟩,
  ⟨1840454,1356,30,[(40699,30)],9⟩,
  ⟨2760681,1661,768740,[],18⟩,
  ⟨5521362,2349,1104,[],10⟩,
  ⟨4601135,2145,39,[(83656,39)],3⟩,
  ⟨9202270,3033,234,[],8⟩,
  ⟨13803405,3715,3600,[],13⟩,
  ⟨27606810,5254,26,[],7⟩,
  ⟨155363,394,34375,[],11⟩,
  ⟨310726,557,312,[],7⟩,
  ⟨466089,682,20,[],7⟩,
  ⟨932178,965,1734,[],8⟩,
  ⟨776815,881,5103,[],14⟩,
  ⟨1553630,1246,895050,[],17⟩,
  ⟨2330445,1526,24,[],9⟩,
  ⟨4660890,2158,6118,[],7⟩,
  ⟨1087541,1042,20196,[],15⟩,
  ⟨2175082,1474,174,[],8⟩,
  ⟨3262623,1806,11,[],7⟩,
  ⟨6525246,2554,10,[],4⟩,
  ⟨5437705,2331,132,[],6⟩,
  ⟨10875410,3297,18,[],7⟩,
  ⟨16313115,4038,1,[],4⟩,
  ⟨32626230,5711,16,[(91391,16)],5⟩,
  ⟨1708993,1307,7560,[],12⟩,
  ⟨3417986,1848,36,[],7⟩,
  ⟨5126979,2264,552,[],8⟩,
  ⟨10253958,3202,616,[(1972543,616)],9⟩,
  ⟨8544965,2923,1364,[],8⟩,
  ⟨17089930,4133,6,[],4⟩,
  ⟨25634895,5063,1147,[],7⟩,
  ⟨51269790,7160,2,[],3⟩,
  ⟨11962951,3458,135,[],6⟩,
  ⟨23925902,4891,100,[],8⟩,
  ⟨35888853,5990,300,[],10⟩,
  ⟨71777706,8472,2,[],3⟩,
  ⟨59814755,7733,1,[(7734,1)],3⟩,
  ⟨119629510,10937,72,[],8⟩,
  ⟨179444265,13395,28,[],7⟩,
  ⟨358888530,18944,56,[],7⟩,
  ⟨851,29,5445,[],10⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk035_checked : cfChunk035.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk036 : List CFRecord := [
  ⟨1702,41,2850,[],8⟩,
  ⟨2553,50,4,[],5⟩,
  ⟨5106,71,320,[],9⟩,
  ⟨4255,65,34485,[],13⟩,
  ⟨8510,92,4,[(369,4)],3⟩,
  ⟨12765,112,6384,[(721279,6384)],7⟩,
  ⟨25530,159,2604,[],10⟩,
  ⟨5957,77,74800,[],8⟩,
  ⟨11914,109,3564,[],12⟩,
  ⟨17871,133,1463,[],12⟩,
  ⟨35742,189,18,[(3403,18)],3⟩,
  ⟨29785,172,12,[(2071,12)],7⟩,
  ⟨59570,244,16560,[],11⟩,
  ⟨89355,298,13,[(3886,13)],5⟩,
  ⟨178710,422,14,[],6⟩,
  ⟨9361,96,4620,[],10⟩,
  ⟨18722,136,2,[],4⟩,
  ⟨28083,167,119,[(19942,119)],11⟩,
  ⟨56166,236,2,[],4⟩,
  ⟨46805,216,36,[],6⟩,
  ⟨93610,305,105792,[],11⟩,
  ⟨140415,374,52052,[],10⟩,
  ⟨280830,529,54,[],5⟩,
  ⟨65527,255,24,[],4⟩,
  ⟨131054,362,44,[],3⟩,
  ⟨196581,443,600,[],7⟩,
  ⟨393162,627,38,[(23827,38)],3⟩,
  ⟨327635,572,19,[],6⟩,
  ⟨655270,809,78,[],5⟩,
  ⟨982905,991,4200,[],10⟩,
  ⟨1965810,1402,980,[],12⟩,
  ⟨11063,105,11,[],6⟩,
  ⟨22126,148,242730,[],13⟩,
  ⟨33189,182,94248,[],13⟩,
  ⟨66378,257,728,[],12⟩,
  ⟨55315,235,456,[],7⟩,
  ⟨110630,332,952,[],10⟩,
  ⟨165945,407,28,[],6⟩,
  ⟨331890,576,2,[],3⟩,
  ⟨77441,278,1140,[],9⟩,
  ⟨154882,393,198,[(77923,198)],9⟩,
  ⟨232323,481,1,[(482,1)],3⟩,
  ⟨464646,681,2,[],5⟩,
  ⟨387205,622,5220,[],8⟩,
  ⟨774410,880,176,[(154881,176)],3⟩,
  ⟨1161615,1077,9,[],7⟩,
  ⟨2323230,1524,874,[],10⟩,
  ⟨121693,348,84,[(29303,84)],7⟩,
  ⟨243386,493,120,[(59201,120)],7⟩,
  ⟨365079,604,2700,[],9⟩,
  ⟨730158,854,20,[],4⟩,
  ⟨608465,780,24,[(18721,24)],3⟩,
  ⟨1216930,1103,378,[(416989,378)],7⟩,
  ⟨1825395,1351,28,[],5⟩,
  ⟨3650790,1910,54,[],9⟩,
  ⟨851851,922,12,[],4⟩,
  ⟨1703702,1305,12,[],5⟩,
  ⟨2555553,1598,35640,[],14⟩,
  ⟨5111106,2260,98,[],7⟩,
  ⟨4259255,2063,899,[],9⟩,
  ⟨8518510,2918,6,[],6⟩,
  ⟨12777765,3574,2160,[],6⟩,
  ⟨25555530,5055,2,[],3⟩,
  ⟨14467,120,105,[],10⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk036_checked : cfChunk036.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk037 : List CFRecord := [
  ⟨28934,170,10,[(1701,10)],3⟩,
  ⟨43401,208,233240,[],13⟩,
  ⟨86802,294,49742,[],16⟩,
  ⟨72335,268,17980,[(4835751,17980)],11⟩,
  ⟨144670,380,1056,[],12⟩,
  ⟨217005,465,36,[],6⟩,
  ⟨434010,658,44,[],7⟩,
  ⟨101269,318,42120,[],12⟩,
  ⟨202538,450,220,[],6⟩,
  ⟨303807,551,784,[],9⟩,
  ⟨607614,779,4,[],4⟩,
  ⟨506345,711,4,[],5⟩,
  ⟨1012690,1006,60,[],6⟩,
  ⟨1519035,1232,116,[(142969,116)],5⟩,
  ⟨3038070,1743,2,[],3⟩,
  ⟨159137,398,56,[],6⟩,
  ⟨318274,564,840,[],7⟩,
  ⟨477411,690,5,[],4⟩,
  ⟨954822,977,2,[],3⟩,
  ⟨795685,892,467712,[],8⟩,
  ⟨1591370,1261,70,[],4⟩,
  ⟨2387055,1545,1,[],3⟩,
  ⟨4774110,2184,38,[(83029,38)],5⟩,
  ⟨1113959,1055,9,[],6⟩,
  ⟨2227918,1492,30,[],9⟩,
  ⟨3341877,1828,180,[],5⟩,
  ⟨6683754,2585,336,[],12⟩,
  ⟨5569795,2360,27,[],4⟩,
  ⟨11139590,3337,532,[],10⟩,
  ⟨16709385,4087,44,[],6⟩,
  ⟨33418770,5780,8,[],4⟩,
  ⟨188071,433,315,[],7⟩,
  ⟨376142,613,42,[],6⟩,
  ⟨564213,751,900,[],7⟩,
  ⟨1128426,1062,414,[],9⟩,
  ⟨940355,969,1064,[],12⟩,
  ⟨1880710,1371,16500,[],12⟩,
  ⟨2821065,1679,380,[(638249,380)],11⟩,
  ⟨5642130,2375,4774,[],11⟩,
  ⟨1316497,1147,312,[],8⟩,
  ⟨2632994,1622,40,[],7⟩,
  ⟨3949491,1987,4,[],4⟩,
  ⟨7898982,2810,42,[],6⟩,
  ⟨6582485,2565,48,[],8⟩,
  ⟨13164970,3628,162,[],7⟩,
  ⟨19747455,4443,4,[],4⟩,
  ⟨39494910,6284,76,[],4⟩,
  ⟨2068781,1438,69160,[],12⟩,
  ⟨4137562,2034,228,[],4⟩,
  ⟨6206343,2491,231,[],6⟩,
  ⟨12412686,3523,6,[],4⟩,
  ⟨10343905,3216,312,[],7⟩,
  ⟨20687810,4548,192,[],9⟩,
  ⟨31031715,5570,60,[],9⟩,
  ⟨62063430,7878,34,[],5⟩,
  ⟨14481467,3805,440,[(1674399,440)],9⟩,
  ⟨28962934,5381,102300,[],11⟩,
  ⟨43444401,6591,3600,[],10⟩,
  ⟨86888802,9321,190,[],6⟩,
  ⟨72407335,8509,240,[],4⟩,
  ⟨144814670,12033,224,[],8⟩,
  ⟨217222005,14738,24,[],6⟩,
  ⟨434444010,20843,78,[(1625779,78)],5⟩,
  ⟨16169,127,4,[],3⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk037_checked : cfChunk037.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk038 : List CFRecord := [
  ⟨32338,179,522,[],9⟩,
  ⟨48507,220,9,[],4⟩,
  ⟨97014,311,36,[],5⟩,
  ⟨80845,284,252,[],4⟩,
  ⟨161690,402,52,[],6⟩,
  ⟨242535,492,4,[],4⟩,
  ⟨485070,696,1088,[(757759,1088)],9⟩,
  ⟨113183,336,585,[],8⟩,
  ⟨226366,475,66,[],7⟩,
  ⟨339549,582,24,[(13985,24)],7⟩,
  ⟨679098,824,26,[],5⟩,
  ⟨565915,752,10647,[],11⟩,
  ⟨1131830,1063,8,[(8511,8)],5⟩,
  ⟨1697745,1302,884,[],9⟩,
  ⟨3395490,1842,26,[],7⟩,
  ⟨177859,421,15,[(6326,15)],7⟩,
  ⟨355718,596,966,[],9⟩,
  ⟨533577,730,532,[],10⟩,
  ⟨1067154,1033,2,[],3⟩,
  ⟨889295,943,1,[],3⟩,
  ⟨1778590,1333,72,[],8⟩,
  ⟨2667885,1633,88,[],10⟩,
  ⟨5335770,2309,14,[(32339,14)],5⟩,
  ⟨1245013,1115,7020,[],12⟩,
  ⟨2490026,1577,1972,[],10⟩,
  ⟨3735039,1932,1,[],4⟩,
  ⟨7470078,2733,14,[],5⟩,
  ⟨6225065,2495,20,[],3⟩,
  ⟨12450130,3528,1122,[],8⟩,
  ⟨18675195,4321,63,[],6⟩,
  ⟨37350390,6111,8,[],4⟩,
  ⟨210197,458,202860,[],12⟩,
  ⟨420394,648,336,[(217855,336)],11⟩,
  ⟨630591,794,17,[],4⟩,
  ⟨1261182,1123,58,[],4⟩,
  ⟨1050985,1025,72,[],7⟩,
  ⟨2101970,1449,58,[],6⟩,
  ⟨3152955,1775,21,[],6⟩,
  ⟨6305910,2511,42,[],6⟩,
  ⟨1471379,1213,527,[],6⟩,
  ⟨2942758,1715,12144,[],12⟩,
  ⟨4414137,2100,4,[],4⟩,
  ⟨8828274,2971,120,[],6⟩,
  ⟨7356895,2712,12,[],6⟩,
  ⟨14713790,3835,14,[],6⟩,
  ⟨22070685,4697,6732,[],12⟩,
  ⟨44141370,6643,3072,[],10⟩,
  ⟨2312167,1520,135,[],11⟩,
  ⟨4624334,2150,6090,[],8⟩,
  ⟨6936501,2633,12,[],8⟩,
  ⟨13873002,3724,3996,[],10⟩,
  ⟨11560835,3400,11,[],4⟩,
  ⟨23121670,4808,864,[],4⟩,
  ⟨34682505,5889,116,[],7⟩,
  ⟨69365010,8328,34,[],7⟩,
  ⟨16185169,4023,21924,[],9⟩,
  ⟨32370338,5689,6,[],4⟩,
  ⟨48555507,6968,72,[],8⟩,
  ⟨97111014,9854,14,[],4⟩,
  ⟨80925845,8995,73780,[],10⟩,
  ⟨161851690,12722,48,[],6⟩,
  ⟨242777535,15581,68,[],5⟩,
  ⟨485555070,22035,390,[],8⟩,
  ⟨274873,524,12,[],6⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk038_checked : cfChunk038.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk039 : List CFRecord := [
  ⟨549746,741,260,[],8⟩,
  ⟨824619,908,1280,[],10⟩,
  ⟨1649238,1284,52,[],6⟩,
  ⟨1374365,1172,36,[],4⟩,
  ⟨2748730,1657,30,[],5⟩,
  ⟨4123095,2030,5,[],5⟩,
  ⟨8246190,2871,6,[],7⟩,
  ⟨1924111,1387,69,[],5⟩,
  ⟨3848222,1961,66,[],9⟩,
  ⟨5772333,2402,33264000,[],16⟩,
  ⟨11544666,3397,1050,[],8⟩,
  ⟨9620555,3101,1,[],4⟩,
  ⟨19241110,4386,6,[],4⟩,
  ⟨28861665,5372,4,[],4⟩,
  ⟨57723330,7597,1386,[],14⟩,
  ⟨3023603,1738,18375,[],11⟩,
  ⟨6047206,2459,624,[],9⟩,
  ⟨9070809,3011,8,[],6⟩,
  ⟨18141618,4259,10,[],6⟩,
  ⟨15118015,3888,12,[],4⟩,
  ⟨30236030,5498,30,[],8⟩,
  ⟨45354045,6734,3480,[],11⟩,
  ⟨90708090,9524,1428,[],11⟩,
  ⟨21165221,4600,623968,[],14⟩,
  ⟨42330442,6506,12,[],5⟩,
  ⟨63495663,7968,5,[],5⟩,
  ⟨126991326,11269,10,[],3⟩,
  ⟨105826105,10287,1848,[],7⟩,
  ⟨211652210,14548,204,[],8⟩,
  ⟨317478315,17817,2380,[],9⟩,
  ⟨634956630,25198,10,[],5⟩,
  ⟨3573349,1890,360,[],6⟩,
  ⟨7146698,2673,2560,[],6⟩,
  ⟨10720047,3274,1369,[],9⟩,
  ⟨21440094,4630,112,[],7⟩,
  ⟨17866745,4226,120,[],9⟩,
  ⟨35733490,5977,6,[],6⟩,
  ⟨53600235,7321,28,[],7⟩,
  ⟨107200470,10353,2,[],4⟩,
  ⟨25013443,5001,1492260,[],15⟩,
  ⟨50026886,7072,36,[],6⟩,
  ⟨75040329,8662,586960,[],15⟩,
  ⟨150080658,12250,450,[],9⟩,
  ⟨125067215,11183,341,[],8⟩,
  ⟨250134430,15815,21978,[],13⟩,
  ⟨375201645,19370,36,[],4⟩,
  ⟨750403290,27393,58,[],5⟩,
  ⟨39306839,6269,5,[],5⟩,
  ⟨78613678,8866,6,[],4⟩,
  ⟨117920517,10859,116,[],5⟩,
  ⟨235841034,15357,28,[],6⟩,
  ⟨196534195,14019,9,[],3⟩,
  ⟨393068390,19825,4,[],4⟩,
  ⟨589602585,24281,1520,[],11⟩,
  ⟨1179205170,34339,90,[],8⟩,
  ⟨275147873,16587,20,[],8⟩,
  ⟨550295746,23458,30,[],8⟩,
  ⟨825443619,28730,63365,[],18⟩,
  ⟨1650887238,40631,38,[],5⟩,
  ⟨1375739365,37090,2592,[],11⟩,
  ⟨2751478730,52454,441090,[],16⟩,
  ⟨4127218095,64243,1,[],3⟩,
  ⟨8254436190,90853,36,[],6⟩,
  ⟨1073,32,80,[],6⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk039_checked : cfChunk039.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk040 : List CFRecord := [
  ⟨2146,46,1170,[],8⟩,
  ⟨3219,56,345,[(19574,345)],11⟩,
  ⟨6438,80,177100,[(14209999,177100)],17⟩,
  ⟨5365,73,3713580,[],14⟩,
  ⟨10730,103,70,[(7251,70)],9⟩,
  ⟨16095,126,112,[(14209,112)],7⟩,
  ⟨32190,179,10,[],5⟩,
  ⟨7511,86,3,[(260,3)],5⟩,
  ⟨15022,122,36,[],8⟩,
  ⟨22533,150,540,[],9⟩,
  ⟨45066,212,24480,[(5196799,24480)],11⟩,
  ⟨37555,193,135,[],9⟩,
  ⟨75110,274,8,[],3⟩,
  ⟨112665,335,288,[],10⟩,
  ⟨225330,474,96,[],8⟩,
  ⟨11803,108,45,[],8⟩,
  ⟨23606,153,336,[],10⟩,
  ⟨35409,188,17952,[],13⟩,
  ⟨70818,266,884,[(235247,884)],9⟩,
  ⟨59015,242,5145,[],12⟩,
  ⟨118030,343,5106,[],8⟩,
  ⟨177045,420,756,[],10⟩,
  ⟨354090,595,20020,[],9⟩,
  ⟨82621,287,4968,[],14⟩,
  ⟨165242,406,2,[(813,2)],3⟩,
  ⟨247863,497,19,[],5⟩,
  ⟨495726,704,3240,[],6⟩,
  ⟨413105,642,33728,[],14⟩,
  ⟨826210,908,6,[],4⟩,
  ⟨1239315,1113,2793,[(3109294,2793)],7⟩,
  ⟨2478630,1574,1690,[],11⟩,
  ⟨13949,118,340,[],7⟩,
  ⟨27898,167,24,[],3⟩,
  ⟨41847,204,1547,[],9⟩,
  ⟨83694,289,90,[],6⟩,
  ⟨69745,264,4704,[],9⟩,
  ⟨139490,373,4,[],4⟩,
  ⟨209235,457,9,[],6⟩,
  ⟨418470,646,2,[],4⟩,
  ⟨97643,312,9,[],4⟩,
  ⟨195286,441,900,[],6⟩,
  ⟨292929,541,8,[],4⟩,
  ⟨585858,765,460,[],9⟩,
  ⟨488215,698,9,[],7⟩,
  ⟨976430,988,360,[],6⟩,
  ⟨1464645,1210,10032,[],13⟩,
  ⟨2929290,1711,4,[],5⟩,
  ⟨153439,391,33,[],6⟩,
  ⟨306878,553,234,[],6⟩,
  ⟨460317,678,20160,[],9⟩,
  ⟨920634,959,4840,[],9⟩,
  ⟨767195,875,207,[],7⟩,
  ⟨1534390,1238,909090,[],11⟩,
  ⟨2301585,1517,16,[],4⟩,
  ⟨4603170,2145,2,[(4291,2)],3⟩,
  ⟨1074073,1036,1872,[],8⟩,
  ⟨2148146,1465,10,[],6⟩,
  ⟨3222219,1795,481,[],6⟩,
  ⟨6444438,2538,2,[],5⟩,
  ⟨5370365,2317,364140,[],17⟩,
  ⟨10740730,3277,6,[],4⟩,
  ⟨16111095,4013,1276,[(5121689,1276)],9⟩,
  ⟨32222190,5676,18088,[],12⟩,
  ⟨18241,135,10200,[],9⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk040_checked : cfChunk040.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk041 : List CFRecord := [
  ⟨36482,191,2,[],3⟩,
  ⟨54723,233,16,[],5⟩,
  ⟨109446,330,30,[],7⟩,
  ⟨91205,302,4,[],3⟩,
  ⟨182410,427,6,[],3⟩,
  ⟨273615,523,33,[],4⟩,
  ⟨547230,739,4,[(2959,4)],5⟩,
  ⟨127687,357,3,[(1072,3)],3⟩,
  ⟨255374,505,150,[],8⟩,
  ⟨383061,618,2800,[],10⟩,
  ⟨766122,875,6,[],5⟩,
  ⟨638435,799,1,[],3⟩,
  ⟨1276870,1129,1428,[],6⟩,
  ⟨1915305,1383,17556,[],8⟩,
  ⟨3830610,1957,418,[],6⟩,
  ⟨200651,447,62868,[(28161145,62868)],11⟩,
  ⟨401302,633,35910,[],9⟩,
  ⟨601953,775,40,[],6⟩,
  ⟨1203906,1097,128,[],7⟩,
  ⟨1003255,1001,87,[],7⟩,
  ⟨2006510,1416,672,[],8⟩,
  ⟨3009765,1734,400,[],9⟩,
  ⟨6019530,2453,46,[],6⟩,
  ⟨1404557,1185,20,[],4⟩,
  ⟨2809114,1676,6156,[],9⟩,
  ⟨4213671,2052,2635,[],12⟩,
  ⟨8427342,2902,14,[],4⟩,
  ⟨7022785,2650,204,[],7⟩,
  ⟨14045570,3747,124,[],7⟩,
  ⟨21068355,4590,36,[(165241,36)],3⟩,
  ⟨42136710,6491,50,[],8⟩,
  ⟨237133,486,39060,[],9⟩,
  ⟨474266,688,1250,[],8⟩,
  ⟨711399,843,4,[],4⟩,
  ⟨1422798,1192,700,[],10⟩,
  ⟨1185665,1088,128,[],7⟩,
  ⟨2371330,1539,6,[],4⟩,
  ⟨3556995,1885,1,[(1886,1)],3⟩,
  ⟨7113990,2667,124,[],7⟩,
  ⟨1659931,1288,69,[],9⟩,
  ⟨3319862,1822,368,[],6⟩,
  ⟨4979793,2231,44,[],6⟩,
  ⟨9959586,3155,850,[(2682499,850)],9⟩,
  ⟨8299655,2880,33,[],6⟩,
  ⟨16599310,4074,8370,[],10⟩,
  ⟨24898965,4989,264,[],10⟩,
  ⟨49797930,7056,8064,[],11⟩,
  ⟨2608463,1615,60,[],6⟩,
  ⟨5216926,2284,240,[],6⟩,
  ⟨7825389,2797,20,[],7⟩,
  ⟨15650778,3956,16,[],4⟩,
  ⟨13042315,3611,624,[],10⟩,
  ⟨26084630,5107,1450,[],11⟩,
  ⟨39126945,6255,408,[],7⟩,
  ⟨78253890,8846,392,[],6⟩,
  ⟨18259241,4273,4,[],3⟩,
  ⟨36518482,6043,12,[],3⟩,
  ⟨54777723,7401,272,[],5⟩,
  ⟨109555446,10466,110,[],8⟩,
  ⟨91296205,9554,5796,[],6⟩,
  ⟨182592410,13512,6,[],5⟩,
  ⟨273888615,16549,16,[],8⟩,
  ⟨547777230,23404,6,[],6⟩,
  ⟨20387,142,115,[],11⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk041_checked : cfChunk041.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk042 : List CFRecord := [
  ⟨40774,201,108,[],6⟩,
  ⟨61161,247,123200,[],10⟩,
  ⟨122322,349,130,[],9⟩,
  ⟨101935,319,15,[],6⟩,
  ⟨203870,451,204,[],8⟩,
  ⟨305805,552,552,[],5⟩,
  ⟨611610,782,62,[],4⟩,
  ⟨142709,377,612,[],8⟩,
  ⟨285418,534,1794,[],7⟩,
  ⟨428127,654,608,[(397823,608)],7⟩,
  ⟨856254,925,300,[],6⟩,
  ⟨713545,844,4488,[],13⟩,
  ⟨1427090,1194,2496,[],10⟩,
  ⟨2140635,1463,11,[(16094,11)],3⟩,
  ⟨4281270,2069,138,[],6⟩,
  ⟨224257,473,144,[],9⟩,
  ⟨448514,669,28,[],6⟩,
  ⟨672771,820,241604,[],10⟩,
  ⟨1345542,1159,40,[(46399,40)],5⟩,
  ⟨1121285,1058,980,[],9⟩,
  ⟨2242570,1497,3570,[],9⟩,
  ⟨3363855,1834,196,[],8⟩,
  ⟨6727710,2593,20,[],8⟩,
  ⟨1569799,1252,3,[],4⟩,
  ⟨3139598,1771,416,[],8⟩,
  ⟨4709397,2170,60,[],7⟩,
  ⟨9418794,3069,186,[(570835,186)],3⟩,
  ⟨7848995,2801,228,[],9⟩,
  ⟨15697990,3962,78,[],6⟩,
  ⟨23546985,4852,8,[],5⟩,
  ⟨47093970,6862,260,[],6⟩,
  ⟨265031,514,152,[],7⟩,
  ⟨530062,728,3906,[],6⟩,
  ⟨795093,891,3060,[],10⟩,
  ⟨1590186,1261,238,[],6⟩,
  ⟨1325155,1151,3,[],3⟩,
  ⟨2650310,1627,44,[(71631,44)],5⟩,
  ⟨3975465,1993,84,[],6⟩,
  ⟨7950930,2819,364,[],8⟩,
  ⟨1855217,1362,992,[(1351167,992)],7⟩,
  ⟨3710434,1926,348,[],5⟩,
  ⟨5565651,2359,3315,[],9⟩,
  ⟨11131302,3336,1610,[],11⟩,
  ⟨9276085,3045,144,[],6⟩,
  ⟨18552170,4307,2,[],3⟩,
  ⟨27828255,5275,8,[],4⟩,
  ⟨55656510,7460,66,[],4⟩,
  ⟨2915341,1707,437472,[],14⟩,
  ⟨5830682,2414,32,[],7⟩,
  ⟨8746023,2957,20,[],8⟩,
  ⟨17492046,4182,6,[],5⟩,
  ⟨14576705,3817,9396,[],10⟩,
  ⟨29153410,5399,6,[],6⟩,
  ⟨43730115,6612,21,[],6⟩,
  ⟨87460230,9352,6,[],3⟩,
  ⟨20407387,4517,12288,[],11⟩,
  ⟨40814774,6388,58,[],8⟩,
  ⟨61222161,7824,36,[],7⟩,
  ⟨122444322,11065,1470,[],8⟩,
  ⟨102036935,10101,3,[(30304,3)],3⟩,
  ⟨204073870,14285,6,[],4⟩,
  ⟨306110805,17496,180,[],6⟩,
  ⟨612221610,24743,2,[],3⟩,
  ⟨346579,588,1344,[],10⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk042_checked : cfChunk042.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk043 : List CFRecord := [
  ⟨693158,832,2,[],5⟩,
  ⟨1039737,1019,4,[],5⟩,
  ⟨2079474,1442,110,[],5⟩,
  ⟨1732895,1316,15,[],6⟩,
  ⟨3465790,1861,42,[],6⟩,
  ⟨5198685,2280,16,[(36481,16)],3⟩,
  ⟨10397370,3224,128,[],6⟩,
  ⟨2426053,1557,33480,[],12⟩,
  ⟨4852106,2202,138,[],6⟩,
  ⟨7278159,2697,715,[],8⟩,
  ⟨14556318,3815,6,[],5⟩,
  ⟨12130265,3482,76,[],7⟩,
  ⟨24260530,4925,7938,[],8⟩,
  ⟨36390795,6032,2145,[],6⟩,
  ⟨72781590,8531,120042,[],13⟩,
  ⟨3812369,1952,5002500,[],15⟩,
  ⟨7624738,2761,252,[],8⟩,
  ⟨11437107,3381,399,[],10⟩,
  ⟨22874214,4782,120,[],6⟩,
  ⟨19061845,4365,1345500,[],11⟩,
  ⟨38123690,6174,2,[],4⟩,
  ⟨57185535,7562,4,[],3⟩,
  ⟨114371070,10694,6,[],4⟩,
  ⟨26686583,5165,26136,[],16⟩,
  ⟨53373166,7305,7038,[],12⟩,
  ⟨80059749,8947,1276,[],12⟩,
  ⟨160119498,12653,6,[(75923,6)],5⟩,
  ⟨133432915,11551,39,[],5⟩,
  ⟨266865830,16336,630,[],5⟩,
  ⟨400298745,20007,4,[],4⟩,
  ⟨800597490,28294,16,[],6⟩,
  ⟨4505527,2122,483,[],9⟩,
  ⟨9011054,3001,62,[],6⟩,
  ⟨13516581,3676,108,[],5⟩,
  ⟨27033162,5199,10,[],5⟩,
  ⟨22527635,4746,11,[],4⟩,
  ⟨45055270,6712,1890,[],9⟩,
  ⟨67582905,8220,48,[],6⟩,
  ⟨135165810,11626,2,[],3⟩,
  ⟨31538689,5615,12,[],4⟩,
  ⟨63077378,7942,22,[],5⟩,
  ⟨94616067,9727,92,[],7⟩,
  ⟨189232134,13756,150,[],5⟩,
  ⟨157693445,12557,109440,[],18⟩,
  ⟨315386890,17759,6,[],3⟩,
  ⟨473080335,21750,11,[],5⟩,
  ⟨946160670,30759,550,[],12⟩,
  ⟨49560797,7039,56,[],7⟩,
  ⟨99121594,9955,312,[],7⟩,
  ⟨148682391,12193,896,[],10⟩,
  ⟨297364782,17244,12,[],6⟩,
  ⟨247803985,15741,2220,[],12⟩,
  ⟨495607970,22262,14,[],5⟩,
  ⟨743411955,27265,3,[],5⟩,
  ⟨1486823910,38559,8,[],5⟩,
  ⟨346925579,18625,1,[],4⟩,
  ⟨693851158,26341,6,[],3⟩,
  ⟨1040776737,32261,380,[],5⟩,
  ⟨2081553474,45624,22,[],4⟩,
  ⟨1734627895,41648,84,[],9⟩,
  ⟨3469255790,58900,16,[],7⟩,
  ⟨5203883685,72137,3318084,[],19⟩,
  ⟨10407767370,102018,238,[],8⟩,
  ⟨24679,157,9,[],3⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk043_checked : cfChunk043.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk044 : List CFRecord := [
  ⟨49358,222,6,[(1333,6)],3⟩,
  ⟨74037,272,120,[],6⟩,
  ⟨148074,384,260,[(100049,260)],7⟩,
  ⟨123395,351,195,[],11⟩,
  ⟨246790,496,6,[],6⟩,
  ⟨370185,608,6468,[],9⟩,
  ⟨740370,860,22,[],5⟩,
  ⟨172753,415,48,[],8⟩,
  ⟨345506,587,4,[],5⟩,
  ⟨518259,719,33,[],5⟩,
  ⟨1036518,1018,77748,[],10⟩,
  ⟨863765,929,181412,[],15⟩,
  ⟨1727530,1314,6,[],5⟩,
  ⟨2591295,1609,4,[(6439,4)],5⟩,
  ⟨5182590,2276,152,[],8⟩,
  ⟨271469,521,4,[],3⟩,
  ⟨542938,736,30,[],7⟩,
  ⟨814407,902,7,[],4⟩,
  ⟨1628814,1276,4,[(5105,4)],3⟩,
  ⟨1357345,1165,288,[],8⟩,
  ⟨2714690,1647,20,[],9⟩,
  ⟨4072035,2017,12,[],4⟩,
  ⟨8144070,2853,198,[],11⟩,
  ⟨1900283,1378,92,[],7⟩,
  ⟨3800566,1949,48,[],5⟩,
  ⟨5700849,2387,7752,[],10⟩,
  ⟨11401698,3376,14520,[],12⟩,
  ⟨9501415,3082,189,[],9⟩,
  ⟨19002830,4359,2,[],3⟩,
  ⟨28504245,5338,312,[],8⟩,
  ⟨57008490,7550,4,[],5⟩,
  ⟨320827,566,5445,[],10⟩,
  ⟨641654,801,10,[],3⟩,
  ⟨962481,981,68,[],6⟩,
  ⟨1924962,1387,28,[],5⟩,
  ⟨1604135,1266,5460,[],12⟩,
  ⟨3208270,1791,2046,[],8⟩,
  ⟨4812405,2193,3423420,[],17⟩,
  ⟨9624810,3102,14,[],7⟩,
  ⟨2245789,1498,9900,[],13⟩,
  ⟨4491578,2119,204,[],5⟩,
  ⟨6737367,2595,4,[],6⟩,
  ⟨13474734,3670,190,[(697451,190)],9⟩,
  ⟨11228945,3350,12,[],4⟩,
  ⟨22457890,4738,186,[],5⟩,
  ⟨33686835,5804,4,[],3⟩,
  ⟨67373670,8208,594,[],9⟩,
  ⟨3529097,1878,304,[],11⟩,
  ⟨7058194,2656,294,[],10⟩,
  ⟨10587291,3253,85,[(276574,85)],7⟩,
  ⟨21174582,4601,30,[],7⟩,
  ⟨17645485,4200,252,[],10⟩,
  ⟨35290970,5940,12,[],8⟩,
  ⟨52936455,7275,18241,[],9⟩,
  ⟨105872910,10289,114,[],8⟩,
  ⟨24703679,4970,38280,[],12⟩,
  ⟨49407358,7029,2004504,[],14⟩,
  ⟨74111037,8608,224,[],8⟩,
  ⟨148222074,12174,10,[],6⟩,
  ⟨123518395,11113,312,[],9⟩,
  ⟨247036790,15717,580,[],7⟩,
  ⟨370555185,19249,36,[],7⟩,
  ⟨741110370,27223,28,[],5⟩,
  ⟨419543,647,20,[],8⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk044_checked : cfChunk044.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk045 : List CFRecord := [
  ⟨839086,916,80262,[],9⟩,
  ⟨1258629,1121,252,[],8⟩,
  ⟨2517258,1586,8,[],6⟩,
  ⟨2097715,1448,60,[],7⟩,
  ⟨4195430,2048,1178,[],9⟩,
  ⟨6293145,2508,42504,[],12⟩,
  ⟨12586290,3547,832,[],11⟩,
  ⟨2936801,1713,1092,[],9⟩,
  ⟨5873602,2423,22572,[],13⟩,
  ⟨8810403,2968,5,[],4⟩,
  ⟨17620806,4197,2,[],4⟩,
  ⟨14684005,3831,1980,[],6⟩,
  ⟨29368010,5419,1250,[],8⟩,
  ⟨44052015,6637,104,[],6⟩,
  ⟨88104030,9386,22344,[],11⟩,
  ⟨4614973,2148,12,[],4⟩,
  ⟨9229946,3038,1560,[],9⟩,
  ⟨13844919,3720,7,[],4⟩,
  ⟨27689838,5262,238,[],9⟩,
  ⟨23074865,4803,108,[],10⟩,
  ⟨46149730,6793,294,[],12⟩,
  ⟨69224595,8320,3,[],3⟩,
  ⟨138449190,11766,46,[],6⟩,
  ⟨32304811,5683,9,[],6⟩,
  ⟨64609622,8038,4,[],3⟩,
  ⟨96914433,9844,12,[],5⟩,
  ⟨193828866,13922,6,[],4⟩,
  ⟨161524055,12709,31,[],7⟩,
  ⟨323048110,17973,4278,[],12⟩,
  ⟨484572165,22012,36,[],4⟩,
  ⟨969144330,31131,38,[],4⟩,
  ⟨5454059,2335,3,[],5⟩,
  ⟨10908118,3302,18,[],6⟩,
  ⟨16362177,4045,140,[],4⟩,
  ⟨32724354,5720,20,[],5⟩,
  ⟨27270295,5222,3,[],3⟩,
  ⟨54540590,7385,1302,[],6⟩,
  ⟨81810885,9044,8,[],4⟩,
  ⟨163621770,12791,10,[],4⟩,
  ⟨38178413,6178,3456000,[],17⟩,
  ⟨76356826,8738,30,[],6⟩,
  ⟨114535239,10702,2048,[],12⟩,
  ⟨229070478,15135,90,[],5⟩,
  ⟨190892065,13816,96,[],8⟩,
  ⟨381784130,19539,22,[],6⟩,
  ⟨572676195,23930,7436,[],9⟩,
  ⟨1145352390,33843,42,[],4⟩,
  ⟨59994649,7745,24,[],8⟩,
  ⟨119989298,10953,54,[],6⟩,
  ⟨179983947,13415,5,[],5⟩,
  ⟨359967894,18972,300,[],10⟩,
  ⟨299973245,17319,588,[],12⟩,
  ⟨599946490,24493,378,[],9⟩,
  ⟨899919735,29998,65,[],6⟩,
  ⟨1799839470,42424,2,[],5⟩,
  ⟨419962543,20492,81,[(1659932,81)],5⟩,
  ⟨839925086,28981,26,[],6⟩,
  ⟨1259887629,35494,161280,[],13⟩,
  ⟨2519775258,50197,120,[],6⟩,
  ⟨2099812715,45823,3,[],5⟩,
  ⟨4199625430,64804,144,[],6⟩,
  ⟨6299438145,79368,124,[],4⟩,
  ⟨12598876290,112244,98,[],9⟩,
  ⟨468901,684,12,[],5⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk045_checked : cfChunk045.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk046 : List CFRecord := [
  ⟨937802,968,168,[],6⟩,
  ⟨1406703,1186,176,[],6⟩,
  ⟨2813406,1677,238,[],8⟩,
  ⟨2344505,1531,6160,[],12⟩,
  ⟨4689010,2165,744,[],9⟩,
  ⟨7033515,2652,136,[],6⟩,
  ⟨14067030,3750,374,[],10⟩,
  ⟨3282307,1811,567,[],7⟩,
  ⟨6564614,2562,3720,[(9531199,3720)],11⟩,
  ⟨9846921,3137,238280,[],11⟩,
  ⟨19693842,4437,1040,[],9⟩,
  ⟨16411535,4051,25,[],5⟩,
  ⟨32823070,5729,72,[],4⟩,
  ⟨49234605,7016,118404,[],10⟩,
  ⟨98469210,9923,1058,[],6⟩,
  ⟨5157911,2271,609,[],7⟩,
  ⟨10315822,3211,702,[],13⟩,
  ⟨15473733,3933,12600,[],7⟩,
  ⟨30947466,5563,186354,[],12⟩,
  ⟨25789555,5078,21,[],5⟩,
  ⟨51579110,7181,6,[],4⟩,
  ⟨77368665,8795,740,[],6⟩,
  ⟨154737330,12439,1856,[],9⟩,
  ⟨36105377,6008,40,[(240351,40)],7⟩,
  ⟨72210754,8497,30,[],6⟩,
  ⟨108316131,10407,6200,[],10⟩,
  ⟨216632262,14718,16224,[],14⟩,
  ⟨180526885,13436,3420,[],5⟩,
  ⟨361053770,19001,2,[],4⟩,
  ⟨541580655,23271,26877,[],15⟩,
  ⟨1083161310,32911,640,[],8⟩,
  ⟨6095713,2468,30420,[],10⟩,
  ⟨12191426,3491,6,[],7⟩,
  ⟨18287139,4276,280,[],8⟩,
  ⟨36574278,6047,418880,[],13⟩,
  ⟨30478565,5520,396,[],10⟩,
  ⟨60957130,7807,1044,[],8⟩,
  ⟨91435695,9562,128,[],5⟩,
  ⟨182871390,13522,42,[],4⟩,
  ⟨42669991,6532,3,[],3⟩,
  ⟨85339982,9237,640,[],7⟩,
  ⟨128009973,11314,4080,[],10⟩,
  ⟨256019946,16000,2,[],5⟩,
  ⟨213349955,14606,12,[],5⟩,
  ⟨426699910,20656,6,[],6⟩,
  ⟨640049865,25299,1932,[],8⟩,
  ⟨1280099730,35778,6,[],4⟩,
  ⟨67052843,8188,825,[],13⟩,
  ⟨134105686,11580,18,[],5⟩,
  ⟨201158529,14183,2340,[],10⟩,
  ⟨402317058,20057,2,[],4⟩,
  ⟨335264215,18310,1609356,[],8⟩,
  ⟨670528430,25894,2,[],5⟩,
  ⟨1005792645,31714,252,[],7⟩,
  ⟨2011585290,44850,50,[],6⟩,
  ⟨469369901,21664,180,[],8⟩,
  ⟨938739802,30638,96,[],6⟩,
  ⟨1408109703,37524,20,[],7⟩,
  ⟨2816219406,53068,116,[],7⟩,
  ⟨2346849505,48444,33480,[],15⟩,
  ⟨4693699010,68510,24,[],7⟩,
  ⟨7040548515,83907,3885,[],6⟩,
  ⟨14081097030,118663,10,[],6⟩,
  ⟨7971317,2823,1288,[],11⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk046_checked : cfChunk046.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk047 : List CFRecord := [
  ⟨15942634,3992,9702,[],12⟩,
  ⟨23913951,4890,1,[],3⟩,
  ⟨47827902,6915,10,[],6⟩,
  ⟨39856585,6313,36,[],7⟩,
  ⟨79713170,8928,736,[],8⟩,
  ⟨119569755,10934,1,[],4⟩,
  ⟨239139510,15464,16422,[],11⟩,
  ⟨55799219,7469,9,[],6⟩,
  ⟨111598438,10564,150,[],5⟩,
  ⟨167397657,12938,12936,[],13⟩,
  ⟨334795314,18297,150,[],9⟩,
  ⟨278996095,16703,57,[],6⟩,
  ⟨557992190,23621,62,[],5⟩,
  ⟨836988285,28930,4,[],6⟩,
  ⟨1673976570,40914,1566,[],11⟩,
  ⟨87684487,9363,2772,[],6⟩,
  ⟨175368974,13242,14,[],7⟩,
  ⟨263053461,16218,420,[],6⟩,
  ⟨526106922,22937,2,[],3⟩,
  ⟨438422435,20938,9,[],5⟩,
  ⟨876844870,29611,990,[],11⟩,
  ⟨1315267305,36266,8,[],7⟩,
  ⟨2630534610,51288,648,[],10⟩,
  ⟨613791409,24774,1260,[],11⟩,
  ⟨1227582818,35036,4,[],4⟩,
  ⟨1841374227,42911,80,[],6⟩,
  ⟨3682748454,60685,170,[],9⟩,
  ⟨3068957045,55398,28,[],5⟩,
  ⟨6137914090,78344,306,[],8⟩,
  ⟨9206871135,95952,1080,[],10⟩,
  ⟨18413742270,135697,6,[],4⟩,
  ⟨103627121,10179,8932,[],9⟩,
  ⟨207254242,14396,888,[],6⟩,
  ⟨310881363,17631,805,[],8⟩,
  ⟨621762726,24935,4,[],3⟩,
  ⟨518135605,22762,38808,[],12⟩,
  ⟨1036271210,32191,2,[],3⟩,
  ⟨1554406815,39425,4,[],4⟩,
  ⟨3108813630,55756,110,[],9⟩,
  ⟨725389847,26933,60,[],4⟩,
  ⟨1450779694,38089,2178,[],6⟩,
  ⟨2176169541,46649,280,[],6⟩,
  ⟨4352339082,65972,210,[],8⟩,
  ⟨3626949235,60224,3,[],3⟩,
  ⟨7253898470,85169,264,[],8⟩,
  ⟨10880847705,104311,24,[],5⟩,
  ⟨21761695410,147518,2,[],4⟩,
  ⟨1139898331,33762,324,[],10⟩,
  ⟨2279796662,47747,8,[],5⟩,
  ⟨3419694993,58478,644,[],8⟩,
  ⟨6839389986,82700,10,[],7⟩,
  ⟨5699491655,75494,308,[],7⟩,
  ⟨11398983310,106766,168,[],5⟩,
  ⟨17098474965,130761,1044,[],9⟩,
  ⟨34196949930,184924,2,[],3⟩,
  ⟨7979288317,89326,39060,[],14⟩,
  ⟨15958576634,126327,96,[],7⟩,
  ⟨23937864951,154718,29,[],6⟩,
  ⟨47875729902,218805,1280,[],10⟩,
  ⟨39896441585,199740,552,[],7⟩,
  ⟨79792883170,282476,1920,[],6⟩,
  ⟨119689324755,345961,32,[],6⟩,
  ⟨239378649510,489263,12,[],6⟩,
  ⟨1147,33,278945403,[(9447152318,278945403)],25⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk047_checked : cfChunk047.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk048 : List CFRecord := [
  ⟨2294,47,2,[],4⟩,
  ⟨3441,58,12,[],6⟩,
  ⟨6882,82,190,[],8⟩,
  ⟨5735,75,3549,[],10⟩,
  ⟨11470,107,6,[],3⟩,
  ⟨17205,131,5148,[],6⟩,
  ⟨34410,185,2,[(371,2)],3⟩,
  ⟨8029,89,108,[],9⟩,
  ⟨16058,126,486,[],10⟩,
  ⟨24087,155,5,[(776,5)],3⟩,
  ⟨48174,219,8,[],4⟩,
  ⟨40145,200,1292,[],10⟩,
  ⟨80290,283,1218,[],8⟩,
  ⟨120435,347,21,[],3⟩,
  ⟨240870,490,242,[],10⟩,
  ⟨12617,112,2052,[],10⟩,
  ⟨25234,158,42,[],7⟩,
  ⟨37851,194,2100,[],9⟩,
  ⟨75702,275,216108,[],14⟩,
  ⟨63085,251,12,[],5⟩,
  ⟨126170,355,240,[(85249,240)],7⟩,
  ⟨189255,435,29,[(12616,29)],3⟩,
  ⟨378510,615,26,[],5⟩,
  ⟨88319,297,57,[],6⟩,
  ⟨176638,420,7128,[],11⟩,
  ⟨264957,514,16,[],6⟩,
  ⟨529914,727,6630,[],9⟩,
  ⟨441595,664,1500,[],8⟩,
  ⟨883190,939,6,[],6⟩,
  ⟨1324785,1150,36,[],4⟩,
  ⟨2649570,1627,4,[(6511,4)],5⟩,
  ⟨14911,122,9,[],4⟩,
  ⟨29822,172,42,[(7253,42)],7⟩,
  ⟨44733,211,12,[],5⟩,
  ⟨89466,299,60,[],6⟩,
  ⟨74555,273,21,[(5734,21)],3⟩,
  ⟨149110,386,204,[],8⟩,
  ⟨223665,472,90440,[(42772001,90440)],15⟩,
  ⟨447330,668,11662,[],16⟩,
  ⟨104377,323,26220,[],14⟩,
  ⟨208754,456,462,[],11⟩,
  ⟨313131,559,77,[],11⟩,
  ⟨626262,791,48,[],9⟩,
  ⟨521885,722,25500,[],13⟩,
  ⟨1043770,1021,816,[],11⟩,
  ⟨1565655,1251,88,[(110111,88)],7⟩,
  ⟨3131310,1769,18,[],6⟩,
  ⟨164021,404,812,[],6⟩,
  ⟨328042,572,48720,[],12⟩,
  ⟨492063,701,5,[],4⟩,
  ⟨984126,992,32,[(31745,32)],3⟩,
  ⟨820105,905,45084,[],10⟩,
  ⟨1640210,1280,18,[],7⟩,
  ⟨2460315,1568,13,[],7⟩,
  ⟨4920630,2218,70,[],4⟩,
  ⟨1148147,1071,56576,[],14⟩,
  ⟨2296294,1515,2046,[],10⟩,
  ⟨3444441,1855,1900,[(3526249,1900)],11⟩,
  ⟨6888882,2624,6,[],5⟩,
  ⟨5740735,2395,3,[],4⟩,
  ⟨11481470,3388,38,[],5⟩,
  ⟨17222205,4149,1176,[],9⟩,
  ⟨34444410,5868,36,[],7⟩,
  ⟨19499,139,5,[],6⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk048_checked : cfChunk048.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk049 : List CFRecord := [
  ⟨38998,197,54,[],6⟩,
  ⟨58497,241,1760,[],8⟩,
  ⟨116994,342,4,[],3⟩,
  ⟨97495,312,276,[],6⟩,
  ⟨194990,441,22,[],7⟩,
  ⟨292485,540,84,[],7⟩,
  ⟨584970,764,6,[(4589,6)],5⟩,
  ⟨136493,369,2420,[],10⟩,
  ⟨272986,522,174,[],7⟩,
  ⟨409479,639,95,[],9⟩,
  ⟨818958,904,2,[],4⟩,
  ⟨682465,826,8112,[],10⟩,
  ⟨1364930,1168,232,[],8⟩,
  ⟨2047395,1430,363,[],9⟩,
  ⟨4094790,2023,5016,[],10⟩,
  ⟨214489,463,2184,[],10⟩,
  ⟨428978,654,276,[],8⟩,
  ⟨643467,802,832,[],5⟩,
  ⟨1286934,1134,64,[],7⟩,
  ⟨1072445,1035,11771032,[],23⟩,
  ⟨2144890,1464,114,[],8⟩,
  ⟨3217335,1793,51,[],7⟩,
  ⟨6434670,2536,4,[],6⟩,
  ⟨1501423,1225,3,[],4⟩,
  ⟨3002846,1732,4840,[],10⟩,
  ⟨4504269,2122,66120,[],8⟩,
  ⟨9008538,3001,256,[],10⟩,
  ⟨7507115,2739,21,[],5⟩,
  ⟨15014230,3874,546,[],8⟩,
  ⟨22521345,4745,700,[],8⟩,
  ⟨45042690,6711,10,[],6⟩,
  ⟨253487,503,1540,[],8⟩,
  ⟨506974,712,5130,[],7⟩,
  ⟨760461,872,8,[],3⟩,
  ⟨1520922,1233,1472,[],11⟩,
  ⟨1267435,1125,21,[],5⟩,
  ⟨2534870,1592,418,[],8⟩,
  ⟨3802305,1949,20,[(38999,20)],5⟩,
  ⟨7604610,2757,98,[],10⟩,
  ⟨1774409,1332,4,[],3⟩,
  ⟨3548818,1883,90,[],8⟩,
  ⟨5323227,2307,185,[],10⟩,
  ⟨10646454,3262,800,[],8⟩,
  ⟨8872045,2978,9072,[],10⟩,
  ⟨17744090,4212,864,[],10⟩,
  ⟨26616135,5159,9,[],3⟩,
  ⟨53232270,7296,2,[],3⟩,
  ⟨2788357,1669,190080,[],17⟩,
  ⟨5576714,2361,26,[],5⟩,
  ⟨8365071,2892,196,[],5⟩,
  ⟨16730142,4090,2,[],3⟩,
  ⟨13941785,3733,2584,[],10⟩,
  ⟨27883570,5280,10920,[],9⟩,
  ⟨41825355,6467,19,[],5⟩,
  ⟨83650710,9146,56,[],4⟩,
  ⟨19518499,4417,960,[],8⟩,
  ⟨39036998,6247,8,[],4⟩,
  ⟨58555497,7652,80,[],7⟩,
  ⟨117110994,10821,2,[],4⟩,
  ⟨97592495,9878,6460,[],9⟩,
  ⟨195184990,13970,18,[],5⟩,
  ⟨292777485,17110,23940,[],12⟩,
  ⟨585554970,24198,10,[],4⟩,
  ⟨21793,147,276,[],9⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk049_checked : cfChunk049.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk050 : List CFRecord := [
  ⟨43586,208,5152,[],10⟩,
  ⟨65379,255,56,[],7⟩,
  ⟨130758,361,41990,[],13⟩,
  ⟨108965,330,55692,[],10⟩,
  ⟨217930,466,6,[],6⟩,
  ⟨326895,571,84,[],6⟩,
  ⟨653790,808,32,[],7⟩,
  ⟨152551,390,45,[(17576,45)],9⟩,
  ⟨305102,552,308,[(170127,308)],9⟩,
  ⟨457653,676,44,[],5⟩,
  ⟨915306,956,234,[],9⟩,
  ⟨762755,873,2096640,[],15⟩,
  ⟨1525510,1235,2376,[],6⟩,
  ⟨2288265,1512,748,[],9⟩,
  ⟨4576530,2139,98,[],8⟩,
  ⟨239723,489,65,[],8⟩,
  ⟨479446,692,30,[],8⟩,
  ⟨719169,848,320,[],6⟩,
  ⟨1438338,1199,704,[],8⟩,
  ⟨1198615,1094,153,[],7⟩,
  ⟨2397230,1548,2,[],3⟩,
  ⟨3595845,1896,5096,[],10⟩,
  ⟨7191690,2681,10,[],6⟩,
  ⟨1678061,1295,20,[],6⟩,
  ⟨3356122,1831,5616,[],11⟩,
  ⟨5034183,2243,11,[],6⟩,
  ⟨10068366,3173,10,[],3⟩,
  ⟨8390305,2896,48,[],7⟩,
  ⟨16780610,4096,70,[(286749,70)],7⟩,
  ⟨25170915,5017,1,[],3⟩,
  ⟨50341830,7095,4,[],3⟩,
  ⟨283309,532,3672,[],11⟩,
  ⟨566618,752,68,[],8⟩,
  ⟨849927,921,552,[(508897,552)],9⟩,
  ⟨1699854,1303,3990,[],12⟩,
  ⟨1416545,1190,92,[],6⟩,
  ⟨2833090,1683,12,[],6⟩,
  ⟨4249635,2061,28,[(57721,28)],5⟩,
  ⟨8499270,2915,42,[],7⟩,
  ⟨1983163,1408,396,[],7⟩,
  ⟨3966326,1991,6,[],5⟩,
  ⟨5949489,2439,112,[],7⟩,
  ⟨11898978,3449,2208,[],10⟩,
  ⟨9915815,3148,620,[],7⟩,
  ⟨19831630,4453,38148,[],11⟩,
  ⟨29747445,5454,60,[],6⟩,
  ⟨59494890,7713,2,[],3⟩,
  ⟨3116399,1765,5488,[],7⟩,
  ⟨6232798,2496,78,[],9⟩,
  ⟨9349197,3057,37800,[],17⟩,
  ⟨18698394,4324,1870,[],8⟩,
  ⟨15581995,3947,9,[],5⟩,
  ⟨31163990,5582,90,[],6⟩,
  ⟨46745985,6837,232,[],7⟩,
  ⟨93491970,9669,72,[],4⟩,
  ⟨21814793,4670,8,[],7⟩,
  ⟨43629586,6605,1836,[],8⟩,
  ⟨65444379,8089,115,[],9⟩,
  ⟨130888758,11440,1122,[],9⟩,
  ⟨109073965,10443,33581664,[],16⟩,
  ⟨218147930,14769,14,[],6⟩,
  ⟨327221895,18089,884,[],11⟩,
  ⟨654443790,25582,41990,[],8⟩,
  ⟨370481,608,348,[],9⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk050_checked : cfChunk050.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk051 : List CFRecord := [
  ⟨740962,860,4116,[],12⟩,
  ⟨1111443,1054,4,[(4217,4)],3⟩,
  ⟨2222886,1490,2000,[],10⟩,
  ⟨1852405,1361,22932,[],10⟩,
  ⟨3704810,1924,54,[],10⟩,
  ⟨5557215,2357,3179,[],10⟩,
  ⟨11114430,3333,2,[],4⟩,
  ⟨2593367,1610,13,[],6⟩,
  ⟨5186734,2277,4111296,[],15⟩,
  ⟨7780101,2789,5768100,[],16⟩,
  ⟨15560202,3944,10,[],6⟩,
  ⟨12966835,3600,660,[],9⟩,
  ⟨25933670,5092,290,[],7⟩,
  ⟨38900505,6237,140,[],4⟩,
  ⟨77801010,8820,2,[],4⟩,
  ⟨4075291,2018,15,[],7⟩,
  ⟨8150582,2854,756,[],7⟩,
  ⟨12225873,3496,52,[],8⟩,
  ⟨24451746,4944,168070,[],18⟩,
  ⟨20376455,4514,69,[],5⟩,
  ⟨40752910,6383,72,[],5⟩,
  ⟨61129365,7818,24012,[],14⟩,
  ⟨122258730,11057,32,[],5⟩,
  ⟨28527037,5341,5400,[],9⟩,
  ⟨57054074,7553,270,[],8⟩,
  ⟨85581111,9251,208,[],4⟩,
  ⟨171162222,13082,2,[],4⟩,
  ⟨142635185,11942,12,[],4⟩,
  ⟨285270370,16889,11220,[],9⟩,
  ⟨427905555,20685,29,[],5⟩,
  ⟨855811110,29254,1334,[],7⟩,
  ⟨4816253,2194,19040,[],11⟩,
  ⟨9632506,3103,1176,[],10⟩,
  ⟨14448759,3801,5049,[],11⟩,
  ⟨28897518,5375,10,[],6⟩,
  ⟨24081265,4907,168,[],6⟩,
  ⟨48162530,6939,238,[],6⟩,
  ⟨72243795,8499,8232,[],14⟩,
  ⟨144487590,12020,10,[],6⟩,
  ⟨33713771,5806,2500,[],12⟩,
  ⟨67427542,8211,6,[],5⟩,
  ⟨101141313,10056,884,[],9⟩,
  ⟨202282626,14222,1050,[],12⟩,
  ⟨168568855,12983,9,[],5⟩,
  ⟨337137710,18361,620194,[],11⟩,
  ⟨505706565,22487,4620,[],10⟩,
  ⟨1011413130,31802,20,[],8⟩,
  ⟨52978783,7278,21,[],6⟩,
  ⟨105957566,10293,154,[],8⟩,
  ⟨158936349,12606,125736,[],9⟩,
  ⟨317872698,17828,72,[],6⟩,
  ⟨264893915,16275,4060,[],13⟩,
  ⟨529787830,23017,12,[],4⟩,
  ⟨794681745,28190,28,[],5⟩,
  ⟨1589363490,39866,2,[],4⟩,
  ⟨370851481,19257,60,[],5⟩,
  ⟨741702962,27234,966,[],9⟩,
  ⟨1112554443,33354,5,[],4⟩,
  ⟨2225108886,47171,8,[],3⟩,
  ⟨1854257405,43061,36,[],4⟩,
  ⟨3708514810,60897,6,[],6⟩,
  ⟨5562772215,74583,8,[],4⟩,
  ⟨11125544430,105477,14,[],6⟩,
  ⟨26381,162,16,[],6⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk051_checked : cfChunk051.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk052 : List CFRecord := [
  ⟨52762,229,264,[],6⟩,
  ⟨79143,281,55,[],5⟩,
  ⟨158286,397,10,[],6⟩,
  ⟨131905,363,108,[],6⟩,
  ⟨263810,513,2,[],5⟩,
  ⟨395715,629,17,[(10694,17)],3⟩,
  ⟨791430,889,9548,[],12⟩,
  ⟨184667,429,255,[],9⟩,
  ⟨369334,607,270,[],8⟩,
  ⟨554001,744,216,[],6⟩,
  ⟨1108002,1052,10,[],8⟩,
  ⟨923335,960,36,[],6⟩,
  ⟨1846670,1358,6,[],4⟩,
  ⟨2770005,1664,164736,[],8⟩,
  ⟨5540010,2353,2,[],4⟩,
  ⟨290191,538,15,[],7⟩,
  ⟨580382,761,6,[],6⟩,
  ⟨870573,933,1749300,[],13⟩,
  ⟨1741146,1319,140,[],8⟩,
  ⟨1450955,1204,9,[],7⟩,
  ⟨2901910,1703,468,[],4⟩,
  ⟨4352865,2086,45012,[],13⟩,
  ⟨8705730,2950,190,[],9⟩,
  ⟨2031337,1425,720,[],4⟩,
  ⟨4062674,2015,240,[],11⟩,
  ⟨6094011,2468,5,[],7⟩,
  ⟨12188022,3491,34,[],5⟩,
  ⟨10156685,3186,1856,[],8⟩,
  ⟨20313370,4507,6,[],3⟩,
  ⟨30470055,5519,32,[(176639,32)],5⟩,
  ⟨60940110,7806,42,[],7⟩,
  ⟨342953,585,4,[],6⟩,
  ⟨685906,828,168,[],6⟩,
  ⟨1028859,1014,5,[],4⟩,
  ⟨2057718,1434,32,[],5⟩,
  ⟨1714765,1309,4356,[],9⟩,
  ⟨3429530,1851,1044,[],9⟩,
  ⟨5144295,2268,1044,[],10⟩,
  ⟨10288590,3207,2,[],5⟩,
  ⟨2400671,1549,68,[],9⟩,
  ⟨4801342,2191,6,[],4⟩,
  ⟨7202013,2683,464,[],10⟩,
  ⟨14404026,3795,22,[],7⟩,
  ⟨12003355,3464,1999200,[(6926399999,1999200)],21⟩,
  ⟨24006710,4899,168,[],8⟩,
  ⟨36010065,6000,20,[],5⟩,
  ⟨72020130,8486,92,[],6⟩,
  ⟨3772483,1942,555,[],7⟩,
  ⟨7544966,2746,40,[],7⟩,
  ⟨11317449,3364,1508,[],7⟩,
  ⟨22634898,4757,1210,[],12⟩,
  ⟨18862415,4343,152,[],6⟩,
  ⟨37724830,6142,114,[],5⟩,
  ⟨56587245,7522,43092,[],14⟩,
  ⟨113174490,10638,38,[],6⟩,
  ⟨26407381,5138,19836,[],14⟩,
  ⟨52814762,7267,34,[],7⟩,
  ⟨79222143,8900,9,[],5⟩,
  ⟨158444286,12587,4,[],4⟩,
  ⟨132036905,11490,4,[],6⟩,
  ⟨264073810,16250,684,[],8⟩,
  ⟨396110715,19902,7,[],5⟩,
  ⟨792221430,28146,70,[],6⟩,
  ⟨448477,669,548100,[],12⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk052_checked : cfChunk052.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk053 : List CFRecord := [
  ⟨896954,947,90,[],4⟩,
  ⟨1345431,1159,65,[],8⟩,
  ⟨2690862,1640,162,[],7⟩,
  ⟨2242385,1497,4,[],4⟩,
  ⟨4484770,2117,7392,[],12⟩,
  ⟨6727155,2593,8,[],5⟩,
  ⟨13454310,3668,4312,[],8⟩,
  ⟨3139339,1771,12,[],6⟩,
  ⟨6278678,2505,10032,[],10⟩,
  ⟨9418017,3068,22724,[],7⟩,
  ⟨18836034,4340,20,[(86801,20)],3⟩,
  ⟨15696695,3961,10989,[],13⟩,
  ⟨31393390,5602,702,[],7⟩,
  ⟨47090085,6862,216,[],8⟩,
  ⟨94180170,9704,78,[],8⟩,
  ⟨4933247,2221,56,[],5⟩,
  ⟨9866494,3141,12,[],4⟩,
  ⟨14799741,3847,432,[],7⟩,
  ⟨29599482,5440,4,[],5⟩,
  ⟨24666235,4966,3,[],5⟩,
  ⟨49332470,7023,30,[],8⟩,
  ⟨73998705,8602,4,[(34409,4)],3⟩,
  ⟨147997410,12165,16,[],7⟩,
  ⟨34532729,5876,1900,[],8⟩,
  ⟨69065458,8310,6,[],5⟩,
  ⟨103598187,10178,1,[],3⟩,
  ⟨207196374,14394,130,[],8⟩,
  ⟨172663645,13140,354312,[],11⟩,
  ⟨345327290,18582,2088,[],6⟩,
  ⟨517990935,22759,10212,[],12⟩,
  ⟨1035981870,32186,2,[],4⟩,
  ⟨5830201,2414,86640,[],14⟩,
  ⟨11660402,3414,30,[],8⟩,
  ⟨17490603,4182,493,[],8⟩,
  ⟨34981206,5914,20,[],4⟩,
  ⟨29151005,5399,2508,[(13541111,2508)],7⟩,
  ⟨58302010,7635,216,[],11⟩,
  ⟨87453015,9351,429,[],9⟩,
  ⟨174906030,13225,4,[],4⟩,
  ⟨40811407,6388,42240,[],14⟩,
  ⟨81622814,9034,2420,[],10⟩,
  ⟨122434221,11064,264,[],4⟩,
  ⟨244868442,15648,2,[],3⟩,
  ⟨204057035,14284,7,[],6⟩,
  ⟨408114070,20201,6,[(121211,6)],5⟩,
  ⟨612171105,24742,3136,[],11⟩,
  ⟨1224342210,34990,228,[],8⟩,
  ⟨64132211,8008,24,[],5⟩,
  ⟨128264422,11325,4200,[],13⟩,
  ⟨192396633,13870,32,[],6⟩,
  ⟨384793266,19616,14,[],5⟩,
  ⟨320661055,17907,3,[],3⟩,
  ⟨641322110,25324,290,[],9⟩,
  ⟨961983165,31015,3360,[],10⟩,
  ⟨1923966330,43863,8,[],3⟩,
  ⟨448925477,21187,20,[],5⟩,
  ⟨897850954,29964,279450,[],13⟩,
  ⟨1346776431,36698,120,[],8⟩,
  ⟨2693552862,51899,2000,[],10⟩,
  ⟨2244627385,47377,65664,[],9⟩,
  ⟨4489254770,67001,6,[],4⟩,
  ⟨6733882155,82060,16,[],5⟩,
  ⟨13467764310,116050,14,[],6⟩,
  ⟨501239,707,65,[],6⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk053_checked : cfChunk053.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk054 : List CFRecord := [
  ⟨1002478,1001,630,[],6⟩,
  ⟨1503717,1226,21420,[],14⟩,
  ⟨3007434,1734,14,[],4⟩,
  ⟨2506195,1583,2496,[],11⟩,
  ⟨5012390,2238,638,[],7⟩,
  ⟨7518585,2742,116,[],3⟩,
  ⟨15037170,3877,76,[],7⟩,
  ⟨3508673,1873,36,[],5⟩,
  ⟨7017346,2649,1728,[],7⟩,
  ⟨10526019,3244,100,[],10⟩,
  ⟨21052038,4588,4,[(18353,4)],3⟩,
  ⟨17543365,4188,132,[],5⟩,
  ⟨35086730,5923,34,[],5⟩,
  ⟨52630095,7254,1,[],4⟩,
  ⟨105260190,10259,638,[],8⟩,
  ⟨5513629,2348,10584,[],9⟩,
  ⟨11027258,3320,6,[],6⟩,
  ⟨16540887,4067,1,[],3⟩,
  ⟨33081774,5751,2,[],4⟩,
  ⟨27568145,5250,1276,[],10⟩,
  ⟨55136290,7425,168,[],11⟩,
  ⟨82704435,9094,1,[],3⟩,
  ⟨165408870,12861,34,[],5⟩,
  ⟨38595403,6212,4095,[],11⟩,
  ⟨77190806,8785,1080,[],8⟩,
  ⟨115786209,10760,420,[],5⟩,
  ⟨231572418,15217,4,[],5⟩,
  ⟨192977015,13891,120,[],11⟩,
  ⟨385954030,19645,36,[],6⟩,
  ⟨578931045,24060,56,[],4⟩,
  ⟨1157862090,34027,228,[],8⟩,
  ⟨6516107,2552,3,[(7658,3)],5⟩,
  ⟨13032214,3610,174,[],5⟩,
  ⟨19548321,4421,4,[],5⟩,
  ⟨39096642,6252,246050,[],13⟩,
  ⟨32580535,5707,3,[],4⟩,
  ⟨65161070,8072,68,[],6⟩,
  ⟨97741605,9886,511632,[],14⟩,
  ⟨195483210,13981,2,[],5⟩,
  ⟨45612749,6753,150480,[],17⟩,
  ⟨91225498,9551,38880,[],12⟩,
  ⟨136838247,11697,2179872,[],13⟩,
  ⟨273676494,16543,2,[],3⟩,
  ⟨228063745,15101,480,[],9⟩,
  ⟨456127490,21357,700,[(14949999,700)],5⟩,
  ⟨684191235,26157,52,[],4⟩,
  ⟨1368382470,36991,18,[],6⟩,
  ⟨71677177,8466,228,[],8⟩,
  ⟨143354354,11973,10,[],3⟩,
  ⟨215031531,14663,5,[],4⟩,
  ⟨430063062,20737,46,[],5⟩,
  ⟨358385885,18931,952,[],7⟩,
  ⟨716771770,26772,43512,[],17⟩,
  ⟨1075157655,32789,44,[],6⟩,
  ⟨2150315310,46371,126,[],6⟩,
  ⟨501740239,22399,45,[],9⟩,
  ⟨1003480478,31677,320,[],6⟩,
  ⟨1505220717,38797,2760,[],9⟩,
  ⟨3010441434,54867,1160,[],7⟩,
  ⟨2508701195,50086,33,[],6⟩,
  ⟨5017402390,70833,144,[],8⟩,
  ⟨7526103585,86753,4,[],3⟩,
  ⟨15052207170,122687,4,[],4⟩,
  ⟨8521063,2919,72,[],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk054_checked : cfChunk054.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk055 : List CFRecord := [
  ⟨17042126,4128,4356,[],10⟩,
  ⟨25563189,5056,1848,[],7⟩,
  ⟨51126378,7150,6,[],5⟩,
  ⟨42605315,6527,11,[],7⟩,
  ⟨85210630,9230,714,[],7⟩,
  ⟨127815945,11305,16,[],6⟩,
  ⟨255631890,15988,132,[(2110481,132)],5⟩,
  ⟨59647441,7723,12312,[],12⟩,
  ⟨119294882,10922,182,[],8⟩,
  ⟨178942323,13376,39,[],6⟩,
  ⟨357884646,18917,650,[],9⟩,
  ⟨298237205,17269,8712,[],12⟩,
  ⟨596474410,24422,66,[],8⟩,
  ⟨894711615,29911,68,[],8⟩,
  ⟨1789423230,42301,50,[],8⟩,
  ⟨93731693,9681,220,[],8⟩,
  ⟨187463386,13691,131040,[],12⟩,
  ⟨281195079,16768,7,[],5⟩,
  ⟨562390158,23714,20,[],7⟩,
  ⟨468658465,21648,168,[],8⟩,
  ⟨937316930,30615,6,[],6⟩,
  ⟨1405975395,37496,7,[],5⟩,
  ⟨2811950790,53027,152,[],8⟩,
  ⟨656121851,25614,3,[],4⟩,
  ⟨1312243702,36224,18,[],5⟩,
  ⟨1968365553,44366,312,[],8⟩,
  ⟨3936731106,62743,728,[],6⟩,
  ⟨3280609255,57276,9,[],7⟩,
  ⟨6561218510,81001,97014,[],14⟩,
  ⟨9841827765,99205,11592,[],9⟩,
  ⟨19683655530,140298,522,[],7⟩,
  ⟨110773819,10524,84,[],8⟩,
  ⟨221547638,14884,364,[],6⟩,
  ⟨332321457,18229,132,[],8⟩,
  ⟨664642914,25780,1768,[],8⟩,
  ⟨553869095,23534,3060,[],11⟩,
  ⟨1107738190,33282,1932,[],11⟩,
  ⟨1661607285,40762,868,[],10⟩,
  ⟨3323214570,57647,14,[],4⟩,
  ⟨775416733,27846,9900,[],8⟩,
  ⟨1550833466,39380,312,[],9⟩,
  ⟨2326250199,48231,340340,[],19⟩,
  ⟨4652500398,68209,950,[],8⟩,
  ⟨3877083665,62266,20,[],5⟩,
  ⟨7754167330,88057,6,[],6⟩,
  ⟨11631250995,107848,55,[],8⟩,
  ⟨23262501990,152520,8,[],4⟩,
  ⟨1218512009,34907,400,[],7⟩,
  ⟨2437024018,49366,114114,[],12⟩,
  ⟨3655536027,60461,4200,[],8⟩,
  ⟨7311072054,85504,256036,[],14⟩,
  ⟨6092560045,78054,252,[],9⟩,
  ⟨12185120090,110386,372,[],9⟩,
  ⟨18277680135,135194,35,[],5⟩,
  ⟨36555360270,191194,20,[],8⟩,
  ⟨8529584063,92355,3,[],5⟩,
  ⟨17059168126,130610,270,[],5⟩,
  ⟨25588752189,159964,140,[],9⟩,
  ⟨51177504378,226224,726,[],8⟩,
  ⟨42647920315,206513,27,[],7⟩,
  ⟨85295840630,292054,16,[],5⟩,
  ⟨127943760945,357692,812,[],9⟩,
  ⟨255887521890,505853,20,[],6⟩,
  ⟨33263,182,3,[],5⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk055_checked : cfChunk055.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk056 : List CFRecord := [
  ⟨66526,257,30,[],7⟩,
  ⟨99789,315,762300,[],14⟩,
  ⟨199578,446,28,[],7⟩,
  ⟨166315,407,63,[],6⟩,
  ⟨332630,576,238,[],7⟩,
  ⟨498945,706,308,[(217559,308)],9⟩,
  ⟨997890,998,18,[(17981,18)],5⟩,
  ⟨232841,482,4464,[],11⟩,
  ⟨465682,682,6840,[],12⟩,
  ⟨698523,835,4,[],5⟩,
  ⟨1397046,1181,92,[],6⟩,
  ⟨1164205,1078,27324,[],11⟩,
  ⟨2328410,1525,7546,[],11⟩,
  ⟨3492615,1868,4,[],4⟩,
  ⟨6985230,2642,16,[],4⟩,
  ⟨365893,604,84,[],6⟩,
  ⟨731786,855,1560,[],6⟩,
  ⟨1097679,1047,385,[],9⟩,
  ⟨2195358,1481,2166,[],10⟩,
  ⟨1829465,1352,3468,[],14⟩,
  ⟨3658930,1912,360,[],6⟩,
  ⟨5488395,2342,145,[],10⟩,
  ⟨10976790,3313,912,[(3021569,912)],5⟩,
  ⟨2561251,1600,600,[],11⟩,
  ⟨5122502,2263,2,[],3⟩,
  ⟨7683753,2771,24,[(66527,24)],5⟩,
  ⟨15367506,3920,26,[],4⟩,
  ⟨12806255,3578,204,[],10⟩,
  ⟨25612510,5060,228,[],9⟩,
  ⟨38418765,6198,4,[],4⟩,
  ⟨76837530,8765,8,[],6⟩,
  ⟨432419,657,7,[],6⟩,
  ⟨864838,929,30,[(27899,30)],5⟩,
  ⟨1297257,1138,228,[],8⟩,
  ⟨2594514,1610,1330,[],7⟩,
  ⟨2162095,1470,999,[(1468936,999)],9⟩,
  ⟨4324190,2079,90,[],6⟩,
  ⟨6486285,2546,924,[],8⟩,
  ⟨12972570,3601,836,[],11⟩,
  ⟨3026933,1739,100,[],9⟩,
  ⟨6053866,2460,30,[],6⟩,
  ⟨9080799,3013,51,[],6⟩,
  ⟨18161598,4261,308,[],8⟩,
  ⟨15134665,3890,408,[],5⟩,
  ⟨30269330,5501,266,[],8⟩,
  ⟨45403995,6738,4,[],4⟩,
  ⟨90807990,9529,25872,[],9⟩,
  ⟨4756609,2180,684,[],8⟩,
  ⟨9513218,3084,2,[],4⟩,
  ⟨14269827,3777,4524,[],12⟩,
  ⟨28539654,5342,510,[],8⟩,
  ⟨23783045,4876,1840,[],10⟩,
  ⟨47566090,6896,12,[],6⟩,
  ⟨71349135,8446,9,[],5⟩,
  ⟨142698270,11945,60,[],8⟩,
  ⟨33296263,5770,171,[],7⟩,
  ⟨66592526,8160,14256,[],13⟩,
  ⟨99888789,9994,660,[],8⟩,
  ⟨199777578,14134,1276,[],12⟩,
  ⟨166481315,12902,77,[],8⟩,
  ⟨332962630,18247,1566,[],10⟩,
  ⟨499443945,22348,3400,[],10⟩,
  ⟨998887890,31605,14,[],4⟩,
  ⟨565471,751,84,[],6⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk056_checked : cfChunk056.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk057 : List CFRecord := [
  ⟨1130942,1063,6732,[],12⟩,
  ⟨1696413,1302,8,[],4⟩,
  ⟨3392826,1841,130,[],7⟩,
  ⟨2827355,1681,847,[],8⟩,
  ⟨5654710,2377,1938,[],6⟩,
  ⟨8482065,2912,48,[],6⟩,
  ⟨16964130,4118,434,[],8⟩,
  ⟨3958297,1989,7500,[],13⟩,
  ⟨7916594,2813,90,[],8⟩,
  ⟨11874891,3445,175,[],4⟩,
  ⟨23749782,4873,2,[],4⟩,
  ⟨19791485,4448,396,[],8⟩,
  ⟨39582970,6291,234,[],4⟩,
  ⟨59374455,7705,56,[],6⟩,
  ⟨118748910,10897,2,[],3⟩,
  ⟨6220181,2494,14112,[],6⟩,
  ⟨12440362,3527,49686,[],10⟩,
  ⟨18660543,4319,36,[],8⟩,
  ⟨37321086,6109,96,[],5⟩,
  ⟨31100905,5576,48,[],7⟩,
  ⟨62201810,7886,798,[],7⟩,
  ⟨93302715,9659,408,[],4⟩,
  ⟨186605430,13660,2254,[],13⟩,
  ⟨43541267,6598,23,[],8⟩,
  ⟨87082534,9331,600,[],8⟩,
  ⟨130623801,11429,20,[],5⟩,
  ⟨261247602,16163,518,[],9⟩,
  ⟨217706335,14754,21,[],6⟩,
  ⟨435412670,20866,124,[],8⟩,
  ⟨653119005,25556,12,[],4⟩,
  ⟨1306238010,36141,104,[],8⟩,
  ⟨7351123,2711,5100,[],10⟩,
  ⟨14702246,3834,162,[],8⟩,
  ⟨22053369,4696,40,[],5⟩,
  ⟨44106738,6641,84,[],7⟩,
  ⟨36755615,6062,161169723,[],25⟩,
  ⟨73511230,8573,168,[],10⟩,
  ⟨110266845,10500,39744,[],13⟩,
  ⟨220533690,14850,2,[],4⟩,
  ⟨51457861,7173,2880,[],10⟩,
  ⟨102915722,10144,88,[(892737,88)],9⟩,
  ⟨154373583,12424,15,[],7⟩,
  ⟨308747166,17571,13616,[],11⟩,
  ⟨257289305,16040,15000,[],10⟩,
  ⟨514578610,22684,60,[],5⟩,
  ⟨771867915,27782,1,[],4⟩,
  ⟨1543735830,39290,13566,[],11⟩,
  ⟨80862353,8992,2072,[],8⟩,
  ⟨161724706,12717,12,[],5⟩,
  ⟨242587059,15575,8,[],5⟩,
  ⟨485174118,22026,4522,[],9⟩,
  ⟨404311765,20107,1680588,[],17⟩,
  ⟨808623530,28436,4180,[],12⟩,
  ⟨1212935295,34827,1,[],3⟩,
  ⟨2425870590,49253,836,[],9⟩,
  ⟨566036471,23791,225,[],8⟩,
  ⟨1132072942,33646,12,[],5⟩,
  ⟨1698109413,41208,17640,[],12⟩,
  ⟨3396218826,58277,110,[],6⟩,
  ⟨2830182355,53199,21,[],5⟩,
  ⟨5660364710,75235,1064,[],9⟩,
  ⟨8490547065,92144,384,[],5⟩,
  ⟨16981094130,130311,2,[],5⟩,
  ⟨631997,794,12152,[],11⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk057_checked : cfChunk057.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk058 : List CFRecord := [
  ⟨1263994,1124,13343616,[],17⟩,
  ⟨1895991,1376,140,[],6⟩,
  ⟨3791982,1947,2240,[],7⟩,
  ⟨3159985,1777,108,[],9⟩,
  ⟨6319970,2513,96866,[],9⟩,
  ⟨9479955,3078,572,[],8⟩,
  ⟨18959910,4354,34,[],6⟩,
  ⟨4423979,2103,12420,[],7⟩,
  ⟨8847958,2974,36,[],7⟩,
  ⟨13271937,3643,20,[],5⟩,
  ⟨26543874,5152,1118260,[],20⟩,
  ⟨22119895,4703,4032,[],10⟩,
  ⟨44239790,6651,52,[],6⟩,
  ⟨66359685,8146,92,[],6⟩,
  ⟨132719370,11520,4,[],5⟩,
  ⟨6951967,2636,216,[],11⟩,
  ⟨13903934,3728,434,[],9⟩,
  ⟨20855901,4566,48,[],7⟩,
  ⟨41711802,6458,986,[],8⟩,
  ⟨34759835,5895,36,[],6⟩,
  ⟨69519670,8337,6,[],5⟩,
  ⟨104279505,10211,7616,[],10⟩,
  ⟨208559010,14441,2,[],5⟩,
  ⟨48663769,6975,768,[],7⟩,
  ⟨97327538,9865,14,[],4⟩,
  ⟨145991307,12082,13,[],5⟩,
  ⟨291982614,17087,28,[],4⟩,
  ⟨243318845,15598,1444,[],9⟩,
  ⟨486637690,22059,270,[],8⟩,
  ⟨729956535,27017,1,[],4⟩,
  ⟨1459913070,38208,42,[],6⟩,
  ⟨8215961,2866,420,[],8⟩,
  ⟨16431922,4053,180,[],10⟩,
  ⟨24647883,4964,23100,[],12⟩,
  ⟨49295766,7021,374,[],7⟩,
  ⟨41079805,6409,588,[],6⟩,
  ⟨82159610,9064,6,[],4⟩,
  ⟨123239415,11101,352,[],8⟩,
  ⟨246478830,15699,93670,[],16⟩,
  ⟨57511727,7583,252,[],9⟩,
  ⟨115023454,10724,264,[],9⟩,
  ⟨172535181,13135,8,[],5⟩,
  ⟨345070362,18576,1102,[],9⟩,
  ⟨287558635,16957,12,[],6⟩,
  ⟨575117270,23981,78,[],9⟩,
  ⟨862675905,29371,20,[],5⟩,
  ⟨1725351810,41537,116,[],10⟩,
  ⟨90375571,9506,828,[],13⟩,
  ⟨180751142,13444,198,[],7⟩,
  ⟨271126713,16465,68,[],6⟩,
  ⟨542253426,23286,80,[],5⟩,
  ⟨451877855,21257,7,[],6⟩,
  ⟨903755710,30062,1014,[],8⟩,
  ⟨1355633565,36818,4,[],4⟩,
  ⟨2711267130,52069,24,[],6⟩,
  ⟨632628997,25152,12240,[],11⟩,
  ⟨1265257994,35570,170,[],7⟩,
  ⟨1897886991,43564,51,[],7⟩,
  ⟨3795773982,61609,100602,[],11⟩,
  ⟨3163144985,56241,4,[],4⟩,
  ⟨6326289970,79537,1404,[],9⟩,
  ⟨9489434955,97413,9,[],6⟩,
  ⟨18978869910,137763,114,[],9⟩,
  ⟨10743949,3277,2208,[],8⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk058_checked : cfChunk058.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk059 : List CFRecord := [
  ⟨21487898,4635,980,[],7⟩,
  ⟨32231847,5677,45,[],7⟩,
  ⟨64463694,8028,14,[(112405,14)],5⟩,
  ⟨53719745,7329,320,[],9⟩,
  ⟨107439490,10365,96,[],6⟩,
  ⟨161159235,12694,1,[],4⟩,
  ⟨322318470,17953,368,[],8⟩,
  ⟨75207643,8672,15,[],5⟩,
  ⟨150415286,12264,68,[],8⟩,
  ⟨225622929,15020,140,[],6⟩,
  ⟨451245858,21242,288,[],8⟩,
  ⟨376038215,19391,121,[],11⟩,
  ⟨752076430,27424,744,[],6⟩,
  ⟨1128114645,33587,36,[],7⟩,
  ⟨2256229290,47499,114,[],10⟩,
  ⟨118183439,10871,1035,[],9⟩,
  ⟨236366878,15374,5712,[],10⟩,
  ⟨354550317,18829,81900,[],12⟩,
  ⟨709100634,26628,24,[],6⟩,
  ⟨590917195,24308,63,[],10⟩,
  ⟨1181834390,34377,60,[],7⟩,
  ⟨1772751585,42104,276,[],7⟩,
  ⟨3545503170,59544,6,[],3⟩,
  ⟨827284073,28762,48,[],7⟩,
  ⟨1654568146,40676,12,[],7⟩,
  ⟨2481852219,49818,32,[],6⟩,
  ⟨4963704438,70453,18,[],8⟩,
  ⟨4136420365,64315,8892,[],6⟩,
  ⟨8272840730,90955,10,[],4⟩,
  ⟨12409261095,111396,14157,[],8⟩,
  ⟨24818522190,157538,32,[],6⟩,
  ⟨139671337,11818,444,[],7⟩,
  ⟨279342674,16713,920,[],8⟩,
  ⟨419014011,20469,5,[],5⟩,
  ⟨838028022,28948,350,[],8⟩,
  ⟨698356685,26426,8,[],5⟩,
  ⟨1396713370,37372,6,[],6⟩,
  ⟨2095070055,45771,44,[],6⟩,
  ⟨4190140110,64731,6,[],4⟩,
  ⟨977699359,31268,45,[],7⟩,
  ⟨1955398718,44219,6,[],4⟩,
  ⟨2933098077,54158,36,[],5⟩,
  ⟨5866196154,76591,18,[],4⟩,
  ⟨4888496795,69917,8,[],6⟩,
  ⟨9776993590,98878,6,[],5⟩,
  ⟨14665490385,121101,1276,[],10⟩,
  ⟨29330980770,171262,70,[],6⟩,
  ⟨1536384707,39196,20,[],6⟩,
  ⟨3072769414,55432,378,[],10⟩,
  ⟨4609154121,67890,4,[],5⟩,
  ⟨9218308242,96012,42,[],3⟩,
  ⟨7681923535,87646,576,[],9⟩,
  ⟨15363847070,123950,240,[],6⟩,
  ⟨23045770605,151808,4,[],5⟩,
  ⟨46091541210,214689,2,[],4⟩,
  ⟨10754692949,103704,82800,[],12⟩,
  ⟨21509385898,146660,96,[],8⟩,
  ⟨32264078847,179622,25,[],5⟩,
  ⟨64528157694,254023,62,[],7⟩,
  ⟨53773464745,231891,3360,[],8⟩,
  ⟨107546929490,327943,56,[],5⟩,
  ⟨161320394235,401647,1,[],3⟩,
  ⟨322640788470,568014,248,[],9⟩,
  ⟨765049,874,84,[],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk059_checked : cfChunk059.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk060 : List CFRecord := [
  ⟨1530098,1236,5060,[],11⟩,
  ⟨2295147,1514,819,[],8⟩,
  ⟨4590294,2142,70,[],4⟩,
  ⟨3825245,1955,308,[],8⟩,
  ⟨7650490,2765,192,[],8⟩,
  ⟨11475735,3387,4,[],5⟩,
  ⟨22951470,4790,312,[],7⟩,
  ⟨5355343,2314,300,[],6⟩,
  ⟨10710686,3272,102,[],9⟩,
  ⟨16066029,4008,420,[],9⟩,
  ⟨32132058,5668,936,[],9⟩,
  ⟨26776715,5174,8,[],8⟩,
  ⟨53553430,7318,756,[],7⟩,
  ⟨80330145,8962,20,[],6⟩,
  ⟨160660290,12675,116,[],6⟩,
  ⟨8415539,2900,15,[],4⟩,
  ⟨16831078,4102,3457440,[],14⟩,
  ⟨25246617,5024,2548,[],10⟩,
  ⟨50493234,7105,10,[],5⟩,
  ⟨42077695,6486,3168,[],12⟩,
  ⟨84155390,9173,3510,[],10⟩,
  ⟨126233085,11235,2926152,[],14⟩,
  ⟨252466170,15889,32,[],5⟩,
  ⟨58908773,7675,260,[],6⟩,
  ⟨117817546,10854,363090,[],16⟩,
  ⟨176726319,13293,60,[],6⟩,
  ⟨353452638,18800,10,[],5⟩,
  ⟨294543865,17162,600,[],8⟩,
  ⟨589087730,24271,444,[],9⟩,
  ⟨883631595,29725,403,[],7⟩,
  ⟨1767263190,42038,3672,[],11⟩,
  ⟨9945637,3153,52307640,[],21⟩,
  ⟨19891274,4459,1680,[],9⟩,
  ⟨29836911,5462,11,[],4⟩,
  ⟨59673822,7724,2312,[],9⟩,
  ⟨49728185,7051,144,[],8⟩,
  ⟨99456370,9972,348,[],11⟩,
  ⟨149184555,12214,35,[],5⟩,
  ⟨298369110,17273,8262,[],12⟩,
  ⟨69619459,8343,15,[],6⟩,
  ⟨139238918,11799,1840,[],9⟩,
  ⟨208858377,14451,4,[],4⟩,
  ⟨417716754,20438,306000,[],13⟩,
  ⟨348097295,18657,1,[],3⟩,
  ⟨696194590,26385,1026,[],4⟩,
  ⟨1044291885,32315,108,[],6⟩,
  ⟨2088583770,45701,14,[],3⟩,
  ⟨109402007,10459,75,[],8⟩,
  ⟨218804014,14792,528,[],6⟩,
  ⟨328206021,18116,8,[],4⟩,
  ⟨656412042,25620,304,[],8⟩,
  ⟨547010035,23388,111,[],5⟩,
  ⟨1094020070,33075,16,[],4⟩,
  ⟨1641030105,40509,260,[],10⟩,
  ⟨3282060210,57289,532,[],8⟩,
  ⟨765814049,27673,128,[],7⟩,
  ⟨1531628098,39136,7410,[],7⟩,
  ⟨2297442147,47931,4,[],6⟩,
  ⟨4594884294,67785,144522,[],17⟩,
  ⟨3829070245,61879,108,[],5⟩,
  ⟨7658140490,87510,2,[],4⟩,
  ⟨11487210735,107178,345,[],8⟩,
  ⟨22974421470,151573,54264,[],14⟩,
  ⟨13005833,3606,28,[],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk060_checked : cfChunk060.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk061 : List CFRecord := [
  ⟨26011666,5100,2340,[],7⟩,
  ⟨39017499,6246,4433,[],8⟩,
  ⟨78034998,8833,104,[],7⟩,
  ⟨65029165,8064,252,[],5⟩,
  ⟨130058330,11404,14,[],5⟩,
  ⟨195087495,13967,88,[],8⟩,
  ⟨390174990,19752,22,[],7⟩,
  ⟨91040831,9541,5,[],5⟩,
  ⟨182081662,13493,390,[],10⟩,
  ⟨273122493,16526,540000,[],13⟩,
  ⟨546244986,23371,2484,[],12⟩,
  ⟨455204155,21335,1311,[],9⟩,
  ⟨910408310,30172,58,[],5⟩,
  ⟨1365612465,36954,76,[],7⟩,
  ⟨2731224930,52261,12870,[],8⟩,
  ⟨143064163,11960,20580,[],13⟩,
  ⟨286128326,16915,140448,[],12⟩,
  ⟨429192489,20716,4,[],4⟩,
  ⟨858384978,29298,20,[],5⟩,
  ⟨715320815,26745,11,[],4⟩,
  ⟨1430641630,37823,1218,[],7⟩,
  ⟨2145962445,46324,435708,[],17⟩,
  ⟨4291924890,65512,112,[],11⟩,
  ⟨1001449141,31645,12,[],5⟩,
  ⟨2002898282,44753,2,[],4⟩,
  ⟨3004347423,54811,196,[],7⟩,
  ⟨6008694846,77515,1840,[],12⟩,
  ⟨5007245705,70761,511560,[],12⟩,
  ⟨10014491410,100072,114,[],7⟩,
  ⟨15021737115,122563,1953,[],8⟩,
  ⟨30043474230,173330,6,[],5⟩,
  ⟨169075829,13002,4,[],4⟩,
  ⟨338151658,18388,17640,[],10⟩,
  ⟨507227487,22521,64584,[],14⟩,
  ⟨1014454974,31850,8,[],5⟩,
  ⟨845379145,29075,228,[],8⟩,
  ⟨1690758290,41118,350,[],7⟩,
  ⟨2536137435,50360,1,[],3⟩,
  ⟨5072274870,71219,4,[],4⟩,
  ⟨1183530803,34402,4,[],4⟩,
  ⟨2367061606,48652,42,[],7⟩,
  ⟨3550592409,59586,52,[],8⟩,
  ⟨7101184818,84268,72,[],7⟩,
  ⟨5917654015,76926,1872,[],8⟩,
  ⟨11835308030,108790,4,[],4⟩,
  ⟨17752962045,133240,6384,[],8⟩,
  ⟨35505924090,188430,4,[],3⟩,
  ⟨1859834119,43125,75,[],7⟩,
  ⟨3719668238,60989,988,[],8⟩,
  ⟨5579502357,74696,1260,[],6⟩,
  ⟨11159004714,105636,2,[],3⟩,
  ⟨9299170595,96432,364,[],10⟩,
  ⟨18598341190,136375,12,[],6⟩,
  ⟨27897511785,167025,132,[],8⟩,
  ⟨55795023570,236209,6,[],5⟩,
  ⟨13018838833,114100,144,[],7⟩,
  ⟨26037677666,161361,640,[],8⟩,
  ⟨39056516499,197627,55100,[],14⟩,
  ⟨78113032998,279487,50,[],5⟩,
  ⟨65094194165,255135,196,[],9⟩,
  ⟨130188388330,360816,3630,[],10⟩,
  ⟨195282582495,441907,76,[],5⟩,
  ⟨390565164990,624952,3162,[],9⟩,
  ⟨14535931,3812,9,[],7⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk061_checked : cfChunk061.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk062 : List CFRecord := [
  ⟨29071862,5391,2,[],4⟩,
  ⟨43607793,6603,2584,[],13⟩,
  ⟨87215586,9338,11760,[],10⟩,
  ⟨72679655,8525,288,[],6⟩,
  ⟨145359310,12056,24,[],5⟩,
  ⟨218038965,14766,1764,[],6⟩,
  ⟨436077930,20882,2800,[],10⟩,
  ⟨101751517,10087,167040,[],12⟩,
  ⟨203503034,14265,190,[],8⟩,
  ⟨305254551,17471,8624,[],11⟩,
  ⟨610509102,24708,28,[],5⟩,
  ⟨508757585,22555,88,[],7⟩,
  ⟨1017515170,31898,66,[],7⟩,
  ⟨1526272755,39067,49,[],9⟩,
  ⟨3052545510,55249,4,[],4⟩,
  ⟨159895241,12644,52,[],5⟩,
  ⟨319790482,17882,6,[],5⟩,
  ⟨479685723,21901,847,[],9⟩,
  ⟨959371446,30973,70,[],8⟩,
  ⟨799476205,28275,2340,[],6⟩,
  ⟨1598952410,39986,2,[],4⟩,
  ⟨2398428615,48973,49,[],5⟩,
  ⟨4796857230,69259,34,[],6⟩,
  ⟨1119266687,33455,26136,[],12⟩,
  ⟨2238533374,47313,40560,[],10⟩,
  ⟨3357800061,57946,12936,[],11⟩,
  ⟨6715600122,81948,962,[],9⟩,
  ⟨5596333435,74808,3,[],6⟩,
  ⟨11192666870,105795,252,[],6⟩,
  ⟨16789000305,129572,60,[],6⟩,
  ⟨33578000610,183243,2,[],3⟩,
  ⟨188967103,13746,3,[],5⟩,
  ⟨377934206,19440,80,[],7⟩,
  ⟨566901309,23809,335412,[],14⟩,
  ⟨1133802618,33671,6840,[],8⟩,
  ⟨944835515,30738,24,[],7⟩,
  ⟨1889671030,43470,462,[],10⟩,
  ⟨2834506545,53240,4,[],3⟩,
  ⟨5669013090,75292,2,[],4⟩,
  ⟨1322769721,36369,221760,[],14⟩,
  ⟨2645539442,51434,408,[],6⟩,
  ⟨3968309163,62994,33,[],6⟩,
  ⟨7936618326,89087,2,[],4⟩,
  ⟨6613848605,81325,53856,[],12⟩,
  ⟨13227697210,115011,24,[],8⟩,
  ⟨19841545815,140860,5,[],3⟩,
  ⟨39683091630,199206,1242,[],8⟩,
  ⟨2078638133,45592,296,[],6⟩,
  ⟨4157276266,64476,666,[],7⟩,
  ⟨6235914399,78967,7,[],5⟩,
  ⟨12471828798,111677,24,[],5⟩,
  ⟨10393190665,101946,252,[],4⟩,
  ⟨20786381330,144174,84,[],9⟩,
  ⟨31179571995,176577,1,[],3⟩,
  ⟨62359143990,249718,2,[],3⟩,
  ⟨14550466931,120625,19,[],5⟩,
  ⟨29100933862,170589,450,[],6⟩,
  ⟨43651400793,208929,36,[],7⟩,
  ⟨87302801586,295470,124,[],6⟩,
  ⟨72752334655,269726,60,[],6⟩,
  ⟨145504669310,381450,152,[],7⟩,
  ⟨218257003965,467179,784,[],11⟩,
  ⟨436514007930,660692,1176,[],7⟩,
  ⟨247110827,15719,1295,[],9⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk062_checked : cfChunk062.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunk063 : List CFRecord := [
  ⟨494221654,22231,30,[],5⟩,
  ⟨741332481,27227,208,[],9⟩,
  ⟨1482664962,38505,1120,[],10⟩,
  ⟨1235554135,35150,3,[],4⟩,
  ⟨2471108270,49710,14,[],4⟩,
  ⟨3706662405,60882,1428,[],11⟩,
  ⟨7413324810,86100,95418,[],6⟩,
  ⟨1729775789,41590,140,[],8⟩,
  ⟨3459551578,58817,36,[],5⟩,
  ⟨5189327367,72036,195,[],6⟩,
  ⟨10378654734,101875,26,[],7⟩,
  ⟨8648878945,92999,552,[],9⟩,
  ⟨17297757890,131520,1734,[],10⟩,
  ⟨25946636835,161079,93,[],8⟩,
  ⟨51893273670,227800,72,[],6⟩,
  ⟨2718219097,52136,240,[],8⟩,
  ⟨5436438194,73732,36,[],7⟩,
  ⟨8154657291,90303,140,[],5⟩,
  ⟨16309314582,127707,72,[],7⟩,
  ⟨13591095485,116580,1764,[],11⟩,
  ⟨27182190970,164870,252,[],8⟩,
  ⟨40773286455,201923,20,[],4⟩,
  ⟨81546572910,285563,4,[],6⟩,
  ⟨19027533679,137940,4725,[],9⟩,
  ⟨38055067358,195077,126,[],6⟩,
  ⟨57082601037,238919,3080,[],9⟩,
  ⟨114165202074,337883,116,[],9⟩,
  ⟨95137668395,308443,13,[],4⟩,
  ⟨190275336790,436205,36,[],9⟩,
  ⟨285413005185,534240,4,[],5⟩,
  ⟨570826010370,755530,2,[],3⟩,
  ⟨3212440751,56678,3080,[],10⟩,
  ⟨6424881502,80155,168,[],9⟩,
  ⟨9637322253,98169,2520,[],12⟩,
  ⟨19274644506,138833,1080,[],10⟩,
  ⟨16062203755,126736,189,[],6⟩,
  ⟨32124407510,179232,62,[],8⟩,
  ⟨48186611265,219514,3432,[],7⟩,
  ⟨96373222530,310440,14,[],6⟩,
  ⟨22487085257,149956,660,[],6⟩,
  ⟨44974170514,212071,18,[],5⟩,
  ⟨67461255771,259733,1,[],3⟩,
  ⟨134922511542,367317,4,[],4⟩,
  ⟨112435426285,335313,12,[],5⟩,
  ⟨224870852570,474205,14014,[],10⟩,
  ⟨337306278855,580780,1500,[],9⟩,
  ⟨674612557710,821348,72,[],3⟩,
  ⟨35336848261,187980,1800,[],8⟩,
  ⟨70673696522,265845,14,[],4⟩,
  ⟨106010544783,325592,84,[],10⟩,
  ⟨212021089566,460457,32480,[],11⟩,
  ⟨176684241305,420338,92,[],6⟩,
  ⟨353368482610,594448,288,[],6⟩,
  ⟨530052723915,728047,528,[],5⟩,
  ⟨1060105447830,1029614,2184,[],8⟩,
  ⟨247357937827,497350,9,[],4⟩,
  ⟨494715875654,703360,6,[],5⟩,
  ⟨742073813481,861437,920,[],8⟩,
  ⟨1484147626962,1218255,2,[],4⟩,
  ⟨1236789689135,1112110,11,[],4⟩,
  ⟨2473579378270,1572761,6,[],5⟩,
  ⟨3710369067405,1926231,108,[],8⟩,
  ⟨7420738134810,2724103,32,[],6⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfChunk063_checked : cfChunk063.all CFRecord.check = true := by
  decide +kernel

noncomputable def cfChunks : List (List CFRecord) := [cfChunk000, cfChunk001, cfChunk002, cfChunk003, cfChunk004, cfChunk005, cfChunk006, cfChunk007, cfChunk008, cfChunk009, cfChunk010, cfChunk011, cfChunk012, cfChunk013, cfChunk014, cfChunk015, cfChunk016, cfChunk017, cfChunk018, cfChunk019, cfChunk020, cfChunk021, cfChunk022, cfChunk023, cfChunk024, cfChunk025, cfChunk026, cfChunk027, cfChunk028, cfChunk029, cfChunk030, cfChunk031, cfChunk032, cfChunk033, cfChunk034, cfChunk035, cfChunk036, cfChunk037, cfChunk038, cfChunk039, cfChunk040, cfChunk041, cfChunk042, cfChunk043, cfChunk044, cfChunk045, cfChunk046, cfChunk047, cfChunk048, cfChunk049, cfChunk050, cfChunk051, cfChunk052, cfChunk053, cfChunk054, cfChunk055, cfChunk056, cfChunk057, cfChunk058, cfChunk059, cfChunk060, cfChunk061, cfChunk062, cfChunk063]

noncomputable def cfRecords : List CFRecord := cfChunks.flatten

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cfRecords_all : cfRecords.all CFRecord.check = true := by
  change cfChunks.flatten.all CFRecord.check = true
  rw [List.all_flatten]
  change ([cfChunk000, cfChunk001, cfChunk002, cfChunk003, cfChunk004, cfChunk005, cfChunk006, cfChunk007, cfChunk008, cfChunk009, cfChunk010, cfChunk011, cfChunk012, cfChunk013, cfChunk014, cfChunk015, cfChunk016, cfChunk017, cfChunk018, cfChunk019, cfChunk020, cfChunk021, cfChunk022, cfChunk023, cfChunk024, cfChunk025, cfChunk026, cfChunk027, cfChunk028, cfChunk029, cfChunk030, cfChunk031, cfChunk032, cfChunk033, cfChunk034, cfChunk035, cfChunk036, cfChunk037, cfChunk038, cfChunk039, cfChunk040, cfChunk041, cfChunk042, cfChunk043, cfChunk044, cfChunk045, cfChunk046, cfChunk047, cfChunk048, cfChunk049, cfChunk050, cfChunk051, cfChunk052, cfChunk053, cfChunk054, cfChunk055, cfChunk056, cfChunk057, cfChunk058, cfChunk059, cfChunk060, cfChunk061, cfChunk062, cfChunk063] : List (List CFRecord)).all
    (fun xs => xs.all CFRecord.check) = true
  simp only [List.all_cons, List.all_nil,
    cfChunk000_checked, cfChunk001_checked, cfChunk002_checked, cfChunk003_checked, cfChunk004_checked, cfChunk005_checked, cfChunk006_checked, cfChunk007_checked, cfChunk008_checked, cfChunk009_checked, cfChunk010_checked, cfChunk011_checked, cfChunk012_checked, cfChunk013_checked, cfChunk014_checked, cfChunk015_checked, cfChunk016_checked, cfChunk017_checked, cfChunk018_checked, cfChunk019_checked, cfChunk020_checked, cfChunk021_checked, cfChunk022_checked, cfChunk023_checked, cfChunk024_checked, cfChunk025_checked, cfChunk026_checked, cfChunk027_checked, cfChunk028_checked, cfChunk029_checked, cfChunk030_checked, cfChunk031_checked, cfChunk032_checked, cfChunk033_checked, cfChunk034_checked, cfChunk035_checked, cfChunk036_checked, cfChunk037_checked, cfChunk038_checked, cfChunk039_checked, cfChunk040_checked, cfChunk041_checked, cfChunk042_checked, cfChunk043_checked, cfChunk044_checked, cfChunk045_checked, cfChunk046_checked, cfChunk047_checked, cfChunk048_checked, cfChunk049_checked, cfChunk050_checked, cfChunk051_checked, cfChunk052_checked, cfChunk053_checked, cfChunk054_checked, cfChunk055_checked, cfChunk056_checked, cfChunk057_checked, cfChunk058_checked, cfChunk059_checked, cfChunk060_checked, cfChunk061_checked, cfChunk062_checked, cfChunk063_checked, Bool.and_true]

theorem cfRecords_checked (r : CFRecord) (hr : r ∈ cfRecords) :
    cfRecoverCheck r.D r.s r.Z r.out r.fuel = true :=
  List.all_eq_true.mp cfRecords_all r hr

end S561

/- UnitData -/

namespace S561

def UnitRecord.toCFRecord (r : UnitRecord) : CFRecord :=
  ⟨r.D, Nat.sqrt r.D, r.Z, if r.smooth then [(r.X,r.Y)] else [], r.fuel⟩

theorem unitRecords_checked : ∀ r ∈ unitRecords, r.check = true := by
  intro r hr
  obtain ⟨xs,hxs,hr⟩ := List.mem_flatten.mp hr
  change xs ∈ [unitChunk000, unitChunk001, unitChunk002, unitChunk003, unitChunk004, unitChunk005, unitChunk006, unitChunk007, unitChunk008, unitChunk009, unitChunk010, unitChunk011, unitChunk012, unitChunk013, unitChunk014, unitChunk015, unitChunk016, unitChunk017, unitChunk018, unitChunk019, unitChunk020, unitChunk021, unitChunk022, unitChunk023, unitChunk024, unitChunk025, unitChunk026, unitChunk027, unitChunk028, unitChunk029, unitChunk030, unitChunk031, unitChunk032, unitChunk033, unitChunk034, unitChunk035, unitChunk036, unitChunk037, unitChunk038, unitChunk039, unitChunk040, unitChunk041, unitChunk042, unitChunk043, unitChunk044, unitChunk045, unitChunk046, unitChunk047, unitChunk048, unitChunk049, unitChunk050, unitChunk051, unitChunk052, unitChunk053, unitChunk054, unitChunk055, unitChunk056, unitChunk057, unitChunk058, unitChunk059, unitChunk060, unitChunk061, unitChunk062, unitChunk063] at hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51 | h52 | h53 | h54 | h55 | h56 | h57 | h58 | h59 | h60 | h61 | h62 | h63
  · subst xs
    exact unitChunk000_checked r hr
  · subst xs
    exact unitChunk001_checked r hr
  · subst xs
    exact unitChunk002_checked r hr
  · subst xs
    exact unitChunk003_checked r hr
  · subst xs
    exact unitChunk004_checked r hr
  · subst xs
    exact unitChunk005_checked r hr
  · subst xs
    exact unitChunk006_checked r hr
  · subst xs
    exact unitChunk007_checked r hr
  · subst xs
    exact unitChunk008_checked r hr
  · subst xs
    exact unitChunk009_checked r hr
  · subst xs
    exact unitChunk010_checked r hr
  · subst xs
    exact unitChunk011_checked r hr
  · subst xs
    exact unitChunk012_checked r hr
  · subst xs
    exact unitChunk013_checked r hr
  · subst xs
    exact unitChunk014_checked r hr
  · subst xs
    exact unitChunk015_checked r hr
  · subst xs
    exact unitChunk016_checked r hr
  · subst xs
    exact unitChunk017_checked r hr
  · subst xs
    exact unitChunk018_checked r hr
  · subst xs
    exact unitChunk019_checked r hr
  · subst xs
    exact unitChunk020_checked r hr
  · subst xs
    exact unitChunk021_checked r hr
  · subst xs
    exact unitChunk022_checked r hr
  · subst xs
    exact unitChunk023_checked r hr
  · subst xs
    exact unitChunk024_checked r hr
  · subst xs
    exact unitChunk025_checked r hr
  · subst xs
    exact unitChunk026_checked r hr
  · subst xs
    exact unitChunk027_checked r hr
  · subst xs
    exact unitChunk028_checked r hr
  · subst xs
    exact unitChunk029_checked r hr
  · subst xs
    exact unitChunk030_checked r hr
  · subst xs
    exact unitChunk031_checked r hr
  · subst xs
    exact unitChunk032_checked r hr
  · subst xs
    exact unitChunk033_checked r hr
  · subst xs
    exact unitChunk034_checked r hr
  · subst xs
    exact unitChunk035_checked r hr
  · subst xs
    exact unitChunk036_checked r hr
  · subst xs
    exact unitChunk037_checked r hr
  · subst xs
    exact unitChunk038_checked r hr
  · subst xs
    exact unitChunk039_checked r hr
  · subst xs
    exact unitChunk040_checked r hr
  · subst xs
    exact unitChunk041_checked r hr
  · subst xs
    exact unitChunk042_checked r hr
  · subst xs
    exact unitChunk043_checked r hr
  · subst xs
    exact unitChunk044_checked r hr
  · subst xs
    exact unitChunk045_checked r hr
  · subst xs
    exact unitChunk046_checked r hr
  · subst xs
    exact unitChunk047_checked r hr
  · subst xs
    exact unitChunk048_checked r hr
  · subst xs
    exact unitChunk049_checked r hr
  · subst xs
    exact unitChunk050_checked r hr
  · subst xs
    exact unitChunk051_checked r hr
  · subst xs
    exact unitChunk052_checked r hr
  · subst xs
    exact unitChunk053_checked r hr
  · subst xs
    exact unitChunk054_checked r hr
  · subst xs
    exact unitChunk055_checked r hr
  · subst xs
    exact unitChunk056_checked r hr
  · subst xs
    exact unitChunk057_checked r hr
  · subst xs
    exact unitChunk058_checked r hr
  · subst xs
    exact unitChunk059_checked r hr
  · subst xs
    exact unitChunk060_checked r hr
  · subst xs
    exact unitChunk061_checked r hr
  · subst xs
    exact unitChunk062_checked r hr
  · subst xs
    exact unitChunk063_checked r hr

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem unitRecords_cover :
    1 :: unitRecords.map (·.D) = productDivisors primeList37.reverse := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem unitRecords_cf : unitRecords.map UnitRecord.toCFRecord = cfRecords := by
  decide +kernel

end S561

/- CutoffCheck -/

open Finset
namespace S561

/-- A finite certificate for all smooth powers of one positive Pell solution. -/
structure CutoffRecord where
  D : ℕ
  x : ℕ
  y : ℕ
  T : ℕ
  tCode : ℕ
  eCode : ℕ
  hits : List ℕ
  deriving DecidableEq

namespace CutoffRecord

/-- The twelve witness indices, packed in base 2048 in prime-list order. -/
def localT (c : CutoffRecord) (p : ℕ) : ℕ :=
  c.tCode / 2048 ^ (primeList37.idxOf p) % 2048

/-- The twelve exponent bounds, packed in base 16 in prime-list order. -/
def localE (c : CutoffRecord) (p : ℕ) : ℕ :=
  c.eCode / 16 ^ (primeList37.idxOf p) % 16

/-- Check the modular certificates, growth cutoff, and every remaining power. -/
def check (c : CutoffRecord) : Bool :=
  indexCertificateCheck c.D c.x c.y smallPrimes c.localT c.localE c.T &&
    (List.range c.T).all (fun i =>
      let a := pairPow c.D c.x c.y (i+1)
      !smooth37Check (2*a.im) || decide (a.re ∈ c.hits))

/-- The kernel-computable certificate classifies all positive smooth powers. -/
theorem check_sound (c : CutoffRecord) (hc : c.check = true)
    (a : Pell.Solution₁ (c.D : ℤ)) (hx : a.x = (c.x : ℤ)) (hy : a.y = (c.y : ℤ))
    (hax : 1 < a.x) (hay : 0 < a.y)
    {e : ℕ} (he : 0 < e) (hs : Smooth37 (2*(a^e).y).toNat) :
    (a^e).x.toNat ∈ c.hits := by
  have hc := Bool.and_eq_true_iff.mp hc
  have hnz := double_y_ne_zero a hax hay he
  have hbound : e ≤ c.T := indexCertificateCheck_sound a hx hy hax hay
    smallPrimes smallPrimes_prime c.localT c.localE c.T hc.1 he
    ((smooth37_iff_primeFactors hnz).mp hs)
  have hmem : e-1 ∈ List.range c.T := List.mem_range.mpr (by omega)
  have hf := List.all_eq_true.mp hc.2 (e-1) hmem
  have hpred : e-1+1 = e := by omega
  simp only [hpred] at hf
  have hscheck : smooth37Check (2*(pairPow c.D c.x c.y e).im) = true := by
    have hnpos : 0 < 2*(pairPow c.D c.x c.y e).im := by
      rw [← double_y_eq_pairPow a hx hy e]
      exact Nat.pos_of_ne_zero hnz
    apply (smooth37Check_iff hnpos).mpr
    rwa [← double_y_eq_pairPow a hx hy e]
  simp only [hscheck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hf
  have hre : (a^e).x.toNat = (pairPow c.D c.x c.y e).re := by
    rw [← pairPow_re_pell a hx hy e, Int.toNat_natCast]
  rwa [hre]

end CutoffRecord
end S561

/- CutoffDataBase -/

namespace S561

noncomputable def cutoffBlock00 : List CutoffRecord := [
  ⟨2, 3, 2, 35, 1868914125169808163943775225349511589889, 37529996894754, [3, 17, 99, 577, 19601]⟩,
  ⟨3, 2, 1, 48, 1771175810988285885744830424568547002370, 37529996894755, [2, 7, 26, 97, 362, 1351]⟩,
  ⟨6, 5, 2, 27, 1869538664295447441826140151431229872129, 37529996894754, [5, 49, 485, 4801]⟩,
  ⟨5, 9, 4, 22, 1869095892271877103305086415334176460801, 37529996894755, [9, 161, 2889, 51841]⟩,
  ⟨10, 19, 6, 17, 295692495373485163535504729088962074625, 37529996894754, [19, 721, 27379]⟩,
  ⟨15, 4, 1, 31, 1869055799075658431336347448461704042498, 37529996894756, [4, 31, 244, 1921]⟩,
  ⟨30, 11, 2, 20, 590821203626877205865418850139352614913, 37529996894754, [11, 241, 5291, 55989361]⟩,
  ⟨7, 8, 3, 23, 1771135552271119238661411633575793530882, 37529996894757, [8, 127, 2024, 8193151]⟩,
  ⟨14, 15, 4, 18, 1869015338161091416608875080096233304065, 37529996894755, [15, 449, 13455, 362074049]⟩,
  ⟨21, 55, 12, 13, 295410629402635986580225120785523546113, 37529996894755, [55, 6049]⟩,
  ⟨42, 13, 2, 20, 1869216613230800513317057863920241350657, 37529996894770, [13, 337, 8749]⟩,
  ⟨35, 6, 1, 26, 1869096020913361974137790325917141184514, 37529996894755, [6, 71, 846]⟩,
  ⟨70, 251, 30, 10, 1771135570687646595570907014472788875265, 37529996894754, [251]⟩,
  ⟨105, 41, 4, 15, 1869538498867046972615232460966552672257, 37529996894787, [41]⟩,
  ⟨210, 29, 2, 15, 48496089498891029043079497369763465217, 37529996894754, [29, 1681]⟩,
  ⟨11, 10, 3, 21, 1771175810995398298573547727046012049410, 37529996894755, [10, 199, 3970]⟩,
  ⟨22, 197, 42, 10, 1869538664302554112256277922811656280065, 37529996894754, [197]⟩,
  ⟨33, 23, 4, 16, 24529717321752393499998253886293940225, 37529996894755, [23, 1057]⟩,
  ⟨66, 65, 8, 13, 1869498442382845649173002989818595002369, 37529996894756, [65, 8449]⟩,
  ⟨55, 89, 12, 12, 1869055799068537404911167713919906093057, 37529996894755, [89]⟩,
  ⟨110, 21, 2, 17, 885909698955066964679226181100656144385, 37529996894754, [21, 881]⟩,
  ⟨165, 1079, 84, 8, 1869096020988260211441017605621928695809, 37529996894755, [1079]⟩,
  ⟨330, 109, 6, 12, 1770652687079799986657011851425975638017, 37529996894754, [109]⟩,
  ⟨77, 351, 40, 10, 295732551857686490074447267954209853441, 37529996894772, [351, 246401]⟩,
  ⟨154, 21295, 1716, 6, 1869538535628914388602488254438869833729, 37529996894755, [21295]⟩,
  ⟨231, 76, 5, 13, 1771135423640153993233363564562682484738, 37529996894756, [76, 11551]⟩,
  ⟨462, 43, 2, 14, 1869498221729627680606393961154563033089, 37529996894754, [43, 317899]⟩,
  ⟨385, 95831, 4884, 5, 99006771726786917941570158352836597761, 37529996894755, [95831]⟩,
  ⟨770, 111, 4, 12, 197047923199915133296750969131603341313, 37529996894755, [111, 24641]⟩,
  ⟨1155, 34, 1, 15, 1869498423937851417523064501596843952130, 37529996894755, [34, 2311]⟩,
  ⟨2310, 769, 16, 9, 1770732947117003763551452670674673342465, 37529996894789, [769]⟩,
  ⟨13, 649, 180, 8, 1869538535628914383590594552058467059713, 37529996894755, [649]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock00_checked : cutoffBlock00.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock01 : List CutoffRecord := [
  ⟨26, 51, 10, 13, 885909965795543390408809702841934426113, 37529996894754, [51, 5201]⟩,
  ⟨39, 25, 4, 16, 50712141135426129424265434485347076097, 37529996894755, [25, 1249, 62425]⟩,
  ⟨78, 53, 6, 13, 885467304107395272192681590941189937153, 37529996894754, [53]⟩,
  ⟨65, 129, 16, 11, 295732588569746909763144195679237189633, 37529996894757, [129]⟩,
  ⟨130, 6499, 570, 6, 1869538498874139297680332148079392200705, 37529996894754, [6499]⟩,
  ⟨195, 14, 1, 20, 885869504873858221710293562422705788930, 37529996894771, [14, 391, 10934, 305761]⟩,
  ⟨390, 79, 4, 12, 1869498424001914822085162718189880100865, 37529996894755, [79]⟩,
  ⟨91, 1574, 165, 7, 1869216741897339308940693641509690415106, 37529996894755, [1574]⟩,
  ⟨182, 27, 2, 16, 1770692927387571786799832597648780562433, 37529996894770, [27, 1457]⟩,
  ⟨273, 727, 44, 8, 1869498442325900412388540068235889887233, 37529996894755, [727]⟩,
  ⟨546, 701, 30, 8, 1771135552249739694047685051507093280769, 37529996894754, [701]⟩,
  ⟨455, 64, 3, 14, 48496310070101209901070176439930722306, 37529996894760, [64, 8191]⟩,
  ⟨910, 181, 6, 11, 1869538682676355756441685687697015838721, 37529996894754, [181, 23718421]⟩,
  ⟨1365, 25271, 684, 6, 196927036862406872759847243411785517057, 37529996960291, [25271]⟩,
  ⟨2730, 209, 4, 10, 1869498423994773698523077999914691610625, 37529996894755, [209, 87361]⟩,
  ⟨143, 12, 1, 20, 1869498258509433740528480107628370866178, 37529996894756, [12, 287, 6876]⟩,
  ⟨858, 703, 24, 9, 197369863986055032605050232085044795393, 37529996894756, [703, 988417]⟩,
  ⟨1430, 13311, 352, 6, 1869498203423589348422262859858052124673, 37529996894774, [13311, 354365441]⟩,
  ⟨2145, 28159, 608, 6, 1771175572036136257931581685075879675905, 37529996894758, [28159]⟩,
  ⟨4290, 131, 2, 11, 1869216539699936061318107177443569702913, 37529996894754, [131]⟩,
  ⟨3003, 274, 5, 10, 1869538535628911518663667694182231709698, 37529996894755, [274]⟩,
  ⟨6006, 155, 2, 11, 885346601586395241590587069084939077633, 37529996894754, [155, 48049]⟩,
  ⟨10010, 2001, 20, 8, 1869498203359525960169896545098668191745, 37529996894755, [2001, 8008001]⟩,
  ⟨15015, 3431, 28, 7, 1771175663866241850429948824736873072641, 37529996894755, [3431]⟩,
  ⟨30030, 4159, 24, 7, 1869538498874150781221241051369183385601, 37529996894756, [4159]⟩,
  ⟨17, 33, 8, 15, 1869538682683499310394512495059239186433, 37529996894756, [33, 2177]⟩,
  ⟨34, 35, 6, 15, 48013426405326596405194397999458949121, 37529996894754, [35, 2449]⟩,
  ⟨51, 50, 7, 14, 51114525768135563244775980987163088898, 37529996894755, [50, 4999]⟩,
  ⟨102, 101, 10, 12, 1771135350066612209368340386107178895361, 37529996894754, [101]⟩,
  ⟨170, 339, 26, 9, 1869538535628914399891896401364846129153, 37529996894754, [339]⟩,
  ⟨255, 16, 1, 19, 885386694839579270062314588451737978882, 37529996894758, [16, 511, 16336]⟩,
  ⟨510, 271, 12, 10, 1869498442375727510255906150757938763777, 37529996894755, [271]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock01_checked : cutoffBlock01.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock02 : List CutoffRecord := [
  ⟨119, 120, 11, 12, 50671900834772502068633467967747665922, 37529996894757, [120, 28799]⟩,
  ⟨238, 11663, 756, 6, 1770853870202137389151671049715829442561, 37529996894771, [11663]⟩,
  ⟨357, 3401, 180, 7, 1869096020988237259414085996921749506049, 37529996894755, [3401]⟩,
  ⟨714, 4115, 154, 7, 1771135386878282221818508117714063607809, 37529996894754, [4115]⟩,
  ⟨595, 18514, 759, 6, 885587859509795664556067790020161837058, 37529996894755, [18514]⟩,
  ⟨1190, 69, 2, 13, 1869216613159607487554611597566999015425, 37529996894754, [69, 9521]⟩,
  ⟨1785, 169, 4, 11, 885869707078353800070283394174725146625, 37529996894755, [169, 57121]⟩,
  ⟨3570, 239, 4, 10, 1869096039319363974530900630333823129601, 37529996894755, [239]⟩,
  ⟨374, 3365, 174, 7, 1771135313354560404535170746573498882049, 37529996894754, [3365]⟩,
  ⟨1122, 67, 2, 13, 885909818748056555553671116437831292929, 37529996894770, [67, 1202851]⟩,
  ⟨935, 1376, 45, 8, 885869578454538293058370450137647417346, 37529996894759, [1376]⟩,
  ⟨2805, 74359, 1404, 5, 590821166857880170512656174167690840065, 37529996894771, [74359]⟩,
  ⟨5610, 749, 10, 8, 1869538664302565607087061412308146210817, 37529996894754, [749]⟩,
  ⟨2618, 307, 6, 10, 590780837850171486522958874443870377985, 37529996894754, [307]⟩,
  ⟨3927, 188, 3, 11, 1869538462112283385887312037462478428162, 37529996895012, [188, 26578124]⟩,
  ⟨19635, 1121, 8, 8, 590821350731271987045283312530683336705, 37529996894772, [1121]⟩,
  ⟨39270, 1189, 6, 8, 1869538443724243012147381118156863969281, 37529996894754, [1189]⟩,
  ⟨221, 1665, 112, 8, 196927036785356607670919897696429936641, 37529996894757, [1665, 5544449]⟩,
  ⟨442, 883, 42, 8, 1869015411670569831040954990313661798401, 37529996894754, [883]⟩,
  ⟨663, 103, 4, 12, 1771175663883882512296685214094036310017, 37529996894755, [103]⟩,
  ⟨1326, 2549, 70, 7, 1869216576468935989191786489497373394945, 37529996894754, [2549]⟩,
  ⟨3315, 12494, 217, 6, 1868935059785642778152162890552359012354, 37529996894755, [12494]⟩,
  ⟨6630, 21659, 266, 6, 885909965720625067257149540873795540993, 37529996894754, [21659]⟩,
  ⟨1547, 118, 3, 12, 885467322488356186367978211652378040322, 37529996894755, [118]⟩,
  ⟨4641, 545, 8, 9, 1770853870202134517956128033084513720321, 37529996894756, [545]⟩,
  ⟨9282, 9827, 102, 6, 1868975318467232977504374356510140012545, 37529996894754, [9827]⟩,
  ⟨7735, 672281, 7644, 4, 1869015374881487841944154001142922090497, 37529996894755, [672281]⟩,
  ⟨46410, 174929, 812, 5, 885426824804803608542051846535604344833, 37529996894755, [174929]⟩,
  ⟨12155, 441, 4, 9, 50832843663574404843316293880996958209, 37529996894755, [441, 388961]⟩,
  ⟨24310, 1871, 12, 8, 885909745188730966190189767314592765953, 37529996894755, [1871]⟩,
  ⟨72930, 4861, 18, 7, 885467175405295783763913922461212608513, 37529996894754, [4861]⟩,
  ⟨170170, 24751, 60, 6, 1770853668011863781553540570238284732417, 37529996894755, [24751]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock02_checked : cutoffBlock02.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock03 : List CutoffRecord := [
  ⟨255255, 1267111, 2508, 4, 1869498221804500100956695459030190004225, 37529996894755, [1267111]⟩,
  ⟨510510, 1429, 2, 8, 885869707113958932199863970985970518017, 37529996894754, [1429]⟩,
  ⟨19, 170, 39, 10, 1869015558718085377875410891959399618562, 37529996894755, [170, 57799]⟩,
  ⟨38, 37, 6, 14, 196927202241034798792436963976427870209, 37529996894754, [37, 2737, 14982337]⟩,
  ⟨57, 151, 20, 11, 1869055780694750570070794179984329033729, 37529996894755, [151]⟩,
  ⟨114, 1025, 96, 8, 590821350738438942615642877980145883137, 37529996894758, [1025]⟩,
  ⟨95, 39, 4, 14, 1771135570687672437612337615108887818241, 37529996894755, [39, 3041]⟩,
  ⟨190, 52021, 3774, 5, 98966733609314556157335494310347413505, 37529996894754, [52021]⟩,
  ⟨285, 2431, 144, 7, 590499409945157915984932471912221640705, 37529996894757, [2431, 11819521]⟩,
  ⟨570, 191, 8, 11, 1869538498867072822776040893570267236353, 37529996894756, [191]⟩,
  ⟨266, 685, 42, 8, 8579101229404353044296745330927474689, 37529996894754, [685]⟩,
  ⟨399, 20, 1, 18, 1869538535628940224375305651867160168450, 37529996894756, [20, 799]⟩,
  ⟨798, 113, 4, 12, 1771175538443447032205101260240798619649, 37529996894755, [113]⟩,
  ⟨665, 13719, 532, 6, 48456088093424534164779726571302825985, 37529996894755, [13719]⟩,
  ⟨1995, 134, 3, 11, 885909818755220639926145846346671724546, 37529996894755, [134]⟩,
  ⟨3990, 379, 6, 9, 1868905222402723366345405733404164495361, 37529996894754, [379]⟩,
  ⟨209, 46551, 3220, 5, 1869538664224294601554979806844303716353, 37529996894755, [46551]⟩,
  ⟨418, 33857, 1656, 5, 1771175590345940090557976920201074051073, 37529996894756, [33857]⟩,
  ⟨627, 626, 25, 9, 1869095855559882723702727067578163795970, 37529996894755, [626]⟩,
  ⟨1045, 456191, 14112, 4, 295109641613284493145211174952420509697, 37529996894758, [456191]⟩,
  ⟨2090, 20481, 448, 6, 1869538682619464614060304281611934904321, 37529996894759, [20481]⟩,
  ⟨3135, 56, 1, 14, 295290092366997524776135021171335776258, 37529996894757, [56, 6271]⟩,
  ⟨6270, 4751, 60, 7, 1869498424001940656597982292908273833985, 37529996894755, [4751]⟩,
  ⟨1463, 153, 4, 11, 1869538664219033347607835136312301588481, 37529996894755, [153, 46817]⟩,
  ⟨4389, 265, 4, 10, 1869498442298384959754226490547497867265, 37529996894755, [265]⟩,
  ⟨8778, 70643, 754, 5, 1770732910355182289839710526311397083137, 37529996894754, [70643]⟩,
  ⟨7315, 3079, 36, 7, 1771175792607392379219007450551118989313, 37529996894755, [3079]⟩,
  ⟨14630, 2661, 22, 7, 1869538682676409849597410351861345562625, 37529996894754, [2661]⟩,
  ⟨43890, 419, 2, 10, 1869015411720442845511120250940317243393, 37529996894770, [419]⟩,
  ⟨1482, 77, 2, 13, 1869015558732321689587191660833662834689, 37529996894754, [77, 11857, 1825901]⟩,
  ⟨1235, 246, 7, 10, 1869538462105205409888305511297875718146, 37529996894755, [246]⟩,
  ⟨7410, 312131, 3626, 4, 98966751990248268250121854065877993473, 37529996894754, [312131]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock03_checked : cutoffBlock03.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock04 : List CutoffRecord := [
  ⟨3458, 12349, 210, 6, 1869538664295476153817166632095450142721, 37529996894754, [12349]⟩,
  ⟨5187, 3457, 48, 7, 885386823506141022730396556845442406401, 37529996894757, [3457]⟩,
  ⟨25935, 3704, 23, 7, 1869015540315797217674681957127326537730, 37529996960293, [3704]⟩,
  ⟨51870, 911, 4, 9, 885869541635754346589054845117846800385, 37529996894755, [911]⟩,
  ⟨2717, 417, 8, 9, 1771135423640202803616609125349241925633, 37529996894756, [417]⟩,
  ⟨16302, 178751, 1400, 5, 1869538664295476152562789196167462799361, 37529996894756, [178751]⟩,
  ⟨27170, 989, 6, 8, 1771135386814271996496950167076213889025, 37529996894754, [989]⟩,
  ⟨40755, 54911, 272, 5, 1869538462112323562605440415058584684545, 37529996894757, [54911]⟩,
  ⟨81510, 571, 2, 9, 885587896349991480615988362585500030977, 37529996894754, [571]⟩,
  ⟨38038, 5851, 30, 7, 1869498442325929119359243462770214049793, 37529996894754, [5851]⟩,
  ⟨57057, 26753, 112, 6, 1770612226215088769247891909723813844993, 37529996894757, [26753]⟩,
  ⟨323, 18, 1, 19, 295410666214370687853023580477250867202, 37529996960291, [18, 647, 23274]⟩,
  ⟨646, 305, 12, 10, 1869538462105205427444922319491146192897, 37529996894755, [305]⟩,
  ⟨1938, 1937, 44, 8, 1869015540386978779963468068838759745537, 37529996895011, [1937]⟩,
  ⟨3230, 341, 6, 10, 1770612446786293218988998139685107668993, 37529997943330, [341, 232561]⟩,
  ⟨9690, 330751, 3360, 5, 1771135552249793502533255029087356852225, 37529996894758, [330751]⟩,
  ⟨2261, 951, 20, 8, 590821332314796317985999326104363479041, 37529996894755, [951]⟩,
  ⟨4522, 143687501, 2136750, 3, 99006808445974115225095386503634229249, 37529996895010, [143687501]⟩,
  ⟨6783, 3212, 39, 7, 885869725459327700163507638521957455874, 37529996894756, [3212]⟩,
  ⟨33915, 28729, 156, 6, 1869498442375756222241780320089040492545, 37529996894755, [28729]⟩,
  ⟨53295, 1616, 7, 8, 1869055780687632424879932986951712380930, 37529996894758, [1616]⟩,
  ⟨124355, 8181249, 23200, 4, 1869498184965313123458218388453458980865, 37529996894758, [8181249]⟩,
  ⟨248710, 11969, 24, 6, 295692476935655038835921096687937918977, 37529996894756, [11969]⟩,
  ⟨4199, 324, 5, 10, 1869498423994822518938073909999190413314, 37529996894788, [324, 209951]⟩,
  ⟨8398, 4046849, 44160, 4, 590298006180437421573659664348113541121, 37529996894760, [4046849]⟩,
  ⟨176358, 8399, 20, 6, 197369716938634227799812424358751651841, 37529996894755, [8399]⟩,
  ⟨440895, 664, 1, 9, 1770853704773759900160407900001381926914, 37529996894757, [664]⟩,
  ⟨92378, 4863, 16, 7, 885271166241620866165676778467450957825, 37529996894757, [4863]⟩,
  ⟨323323, 1419263, 2496, 4, 1869538498867072834062639181983767336961, 37529996894759, [1419263]⟩,
  ⟨23, 24, 5, 16, 1869216741975636145223394512285093343234, 37529996894757, [24, 1151]⟩,
  ⟨46, 24335, 3588, 5, 590257986450962358015139493676796876801, 37529996894755, [24335]⟩,
  ⟨69, 7775, 936, 6, 1869095855645274741194462433326923778049, 37530013671972, [7775]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock04_checked : cutoffBlock04.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock05 : List CutoffRecord := [
  ⟨138, 47, 4, 14, 1770652540117730994445782388257146816513, 37529996894755, [47, 415151]⟩,
  ⟨115, 1126, 105, 8, 885909947500027557333635955833406756866, 37529996894755, [1126]⟩,
  ⟨230, 91, 6, 12, 1869538682761801877788259408655375407105, 37529996894754, [91, 16561]⟩,
  ⟨345, 6761, 364, 6, 1771135570773064459533166603924905412609, 37529996894755, [6761]⟩,
  ⟨690, 1471, 56, 8, 1869498424080211652095970903185946580993, 37529996894772, [1471]⟩,
  ⟨161, 11775, 928, 6, 1869538425428727160261210611644979228673, 37529996894758, [11775]⟩,
  ⟨322, 323, 18, 9, 1770853888668465966765437839625947187201, 37529996894754, [323, 208657]⟩,
  ⟨483, 22, 1, 17, 1869096039454611784989646878906211375106, 37529996894755, [22, 967]⟩,
  ⟨966, 57499, 1850, 5, 98564330688142787023439480661366294529, 37529996894754, [57499]⟩,
  ⟨1610, 321, 8, 10, 1869538682761787523047844461980113973249, 37529997943332, [321]⟩,
  ⟨2415, 344, 7, 10, 590781110516044807147036355898799835138, 37529996894757, [344]⟩,
  ⟨4830, 139, 2, 11, 1869015540472367914381363465638253697025, 37529996894754, [139]⟩,
  ⟨253, 3222617399, 202604220, 2, 1868934894442634330193317851833762318337, 37529996894771, [3222617399]⟩,
  ⟨506, 45, 2, 14, 1771135423725580475811007419500602593281, 37529996894754, [45, 4049]⟩,
  ⟨759, 551, 20, 9, 1869216521404411607120197094308979951617, 37529996894755, [551, 607201]⟩,
  ⟨1518, 1013, 26, 8, 885909965880961261894531789645032724481, 37529996894786, [1013]⟩,
  ⟨3795, 17249, 280, 6, 885588025094801269219021436528317437953, 37529996894756, [17249]⟩,
  ⟨7590, 143749, 1650, 5, 1869538682761799001571237921208523560961, 37529996894754, [143749]⟩,
  ⟨1771, 505, 12, 9, 1869095855645247399949248248164319762433, 37529996894755, [505]⟩,
  ⟨3542, 4047, 68, 7, 885869578532817882081830481720802029569, 37529996894755, [4047]⟩,
  ⟨8855, 9316, 99, 6, 1770652687165217840587050976408321918978, 37529996894756, [9316]⟩,
  ⟨53130, 461, 2, 9, 1869055615344593755033722013734091638785, 37529996894754, [461]⟩,
  ⟨299, 415, 24, 9, 1771135423725594833064176716336664156161, 37529996894756, [415]⟩,
  ⟨598, 1574351, 64380, 4, 98483611134721834926954389873836955649, 37529996894755, [1574351]⟩,
  ⟨897, 599, 20, 9, 885909965880944033452842628329508968449, 37529996894755, [599]⟩,
  ⟨1495, 116, 3, 12, 1868914070112410560738215660064486725634, 37529996894756, [116, 26911]⟩,
  ⟨4485, 150281, 2244, 5, 1869216576547215578214777179088961411073, 37529996894755, [150281]⟩,
  ⟨8970, 22541, 238, 6, 1770692909084912695729521185347940128769, 37529996894754, [22541]⟩,
  ⟨2093, 183, 4, 11, 1771135423725580475815690002269328125953, 37529996894755, [183]⟩,
  ⟨12558, 1793, 16, 8, 1869538664380853812218083522388613416961, 37529996894757, [1793]⟩,
  ⟨20930, 26909, 186, 6, 1770572022754573526449005873985549768705, 37529996960290, [26909]⟩,
  ⟨31395, 153089, 864, 5, 1869538682761799006594589748671398545409, 37529996894774, [153089]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock05_checked : cutoffBlock05.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock06 : List CutoffRecord := [
  ⟨62790, 657019, 2622, 4, 1771175792536159134390326970318615222273, 37529996894754, [657019]⟩,
  ⟨9867, 298, 3, 10, 1771135552392127877504368768944376387586, 37529996894755, [298]⟩,
  ⟨49335, 404249, 1820, 4, 1869095892407139286059027618630220126209, 37529996894755, [404249]⟩,
  ⟨23023, 2276, 15, 8, 295410592776027886504798780941435672578, 37529996894756, [2276]⟩,
  ⟨46046, 2575, 12, 7, 1869538664380848069820442094526397421569, 37529996894755, [2575]⟩,
  ⟨115115, 1128126, 3325, 4, 1869538498952439003910755014418515374082, 37529996894755, [1128126]⟩,
  ⟨782, 783, 28, 9, 1869498203509010101144645166522530009089, 37529996894771, [783, 1226177]⟩,
  ⟨1173, 137, 4, 11, 590187872219037867064665141400712529921, 37529996894755, [137, 10285001]⟩,
  ⟨1955, 2874, 65, 7, 1869095855645271890729781380886099406850, 37529996894755, [2874]⟩,
  ⟨5865, 919, 12, 8, 1869538535714317906611289575810951813121, 37529996894755, [919]⟩,
  ⟨5474, 5475, 74, 7, 98966733694679397317280513012560572417, 37529996894754, [5475]⟩,
  ⟨16422, 23323, 182, 6, 50531708904992697237615596111155697665, 37529996894754, [23323]⟩,
  ⟨41055, 157436, 777, 5, 98685051590116727753860822063214761986, 37529996894756, [157436]⟩,
  ⟨12903, 244903, 2156, 5, 197329623763709720058789368989235550209, 37529996894787, [244903]⟩,
  ⟨21505, 7039, 48, 7, 1869538664380839927127776310098074277889, 37529996894757, [7039]⟩,
  ⟨64515, 254, 1, 10, 1869096039454597439027398938591160715266, 37529996894755, [254]⟩,
  ⟨90321, 252449, 840, 5, 1770652687165220730601085076754711713793, 37529996894756, [252449]⟩,
  ⟨180642, 21251, 50, 6, 1869015540472350703495357759025238263809, 37529996894754, [21251]⟩,
  ⟨451605, 43009, 64, 6, 1869498442461133888171780586374732728321, 37529996894759, [43009]⟩,
  ⟨15249, 9385, 76, 6, 1869498295413652776904692758682749913089, 37529996894755, [9385]⟩,
  ⟨76245, 2209, 8, 8, 590781092135122599927087296502686554113, 37529996894756, [2209]⟩,
  ⟨152490, 781, 2, 9, 1869095773247971391105203662902087665665, 37529996894754, [781]⟩,
  ⟨213486, 10165, 22, 7, 1771135350201837060271326560281711089665, 37529996894786, [10165]⟩,
  ⟨559130, 2991, 4, 7, 1869015558853301634000423835180365524993, 37529996894755, [2991]⟩,
  ⟨391391, 50049, 80, 6, 1869015540472370801889919098402763706369, 37529996894757, [50049]⟩,
  ⟨1956955, 1447874, 1035, 4, 1771135423568981072135497931689071478786, 37529996894755, [1447874]⟩,
  ⟨11741730, 36171409, 10556, 3, 1869538425428715686752522947362277038081, 37529996894755, [36171409]⟩,
  ⟨437, 4599, 220, 7, 590821167007401609481375981516997267457, 37529996894755, [4599]⟩,
  ⟨874, 3725, 126, 7, 1869538535714358093357889875535636465665, 37529996894754, [3725]⟩,
  ⟨6555, 2186, 27, 8, 1869015411805860709475720744808738719746, 37529996894771, [2186]⟩,
  ⟨13110, 229, 2, 11, 885869541770999288351900811729211234305, 37529996894770, [229]⟩,
  ⟨18354, 11077949, 81770, 3, 98564349069129673033331889102070499329, 37529996894754, [11077949]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock06_checked : cutoffBlock06.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock07 : List CutoffRecord := [
  ⟨30590, 1749, 10, 8, 1770853741621045159450038682121129701377, 37529996894754, [1749]⟩,
  ⟨4807, 208, 3, 11, 885467304192866175264178867922716858370, 37529996894758, [208, 86527]⟩,
  ⟨24035, 4806, 31, 7, 1868935059871089332187907529445658857474, 37529996894771, [4806]⟩,
  ⟨144210, 1519, 4, 8, 1770612299817123288712340281336086415361, 37529996894755, [1519, 4614721]⟩,
  ⟨56810, 15731, 66, 6, 1869498295413704447194073136913599961089, 37529996894754, [15731]⟩,
  ⟨85215, 41744, 143, 6, 1770853741621045151922830157570658813954, 37529996894758, [41744]⟩,
  ⟨39767, 2393, 12, 7, 1869095818883433184815557123847739152385, 37529996894755, [2393]⟩,
  ⟨1193010, 4369, 4, 7, 1869538682761827711056534014040800761857, 37529996894755, [4369]⟩,
  ⟨13123110, 43471, 12, 6, 1869095800502499482760610947270206035969, 37529996894755, [43471]⟩,
  ⟨22287, 57476, 385, 5, 1869538682761827729869401948640017139714, 37529996894756, [57476]⟩,
  ⟨111435, 528769, 1584, 4, 1771175627264406922179383511832663689217, 37529996894757, [528769]⟩,
  ⟨52003, 5473, 24, 7, 1869498424080240381643613031173948708865, 37529996894756, [5473]⟩,
  ⟨104006, 645, 2, 9, 885467322573799889865253273637480312833, 37529996894754, [645]⟩,
  ⟨312018, 39101, 70, 5, 1771175664026274328799909547008583538689, 37529996894754, [39101]⟩,
  ⟨260015, 6119, 12, 7, 885869486628198195985222398488550053889, 37529996894755, [6119]⟩,
  ⟨780045, 565249, 640, 5, 197369864064403561756413634738353346561, 37529996894760, [565249]⟩,
  ⟨1716099, 1310, 1, 8, 1869498424080240381645956451092532303874, 37529996894771, [1310]⟩,
  ⟨289731, 8074, 15, 7, 1771135386963753277269946337612540155906, 37529996894755, [8074]⟩,
  ⟨579462, 424763, 558, 4, 1868934839299884913139154116657106913281, 37529996894754, [424763]⟩,
  ⟨1352078, 104651, 90, 5, 1869538416555201681944038848430832879617, 37529996894754, [104651]⟩,
  ⟨29, 9801, 1820, 6, 1869538940009455855135774188135472173057, 37529996894787, [9801, 192119201]⟩,
  ⟨58, 19603, 2574, 5, 885910223053719873137641612675802728449, 37529996894754, [19603]⟩,
  ⟨87, 28, 3, 16, 1869498699708782108659404420125019871234, 37529996894756, [28, 1567, 87724]⟩,
  ⟨174, 1451, 110, 8, 1770733425014167636763129287930407831553, 37529996894754, [1451]⟩,
  ⟨145, 289, 24, 10, 24570481867110775158429403110489200641, 37529996964388, [289, 167041]⟩,
  ⟨290, 579, 34, 9, 1869538940016553909462094518770439565313, 37529996894754, [579]⟩,
  ⟨435, 146, 7, 11, 1770733424978588346686366927355987904514, 37529996894755, [146]⟩,
  ⟨870, 59, 2, 13, 1869498699715906009454373770876837435393, 37529996894754, [59, 821339]⟩,
  ⟨203, 57, 4, 13, 1869538939952487650012778181511199338497, 37529996894755, [57, 6497]⟩,
  ⟨1218, 349, 10, 9, 885869982835068263506961863107602827265, 37529996894754, [349]⟩,
  ⟨2030, 811, 18, 8, 1869538940009452991466035557892926474241, 37529996894754, [811]⟩,
  ⟨6090, 2029, 26, 7, 1869498699708802216493546607568796784641, 37529996894754, [2029]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock07_checked : cutoffBlock07.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock08 : List CutoffRecord := [
  ⟨319, 12901780, 722361, 3, 1869498184971448410703823632525613340674, 37529996894756, [12901780]⟩,
  ⟨638, 42283, 1674, 5, 1770572463761737455321849482041656084481, 37529996894770, [42283]⟩,
  ⟨957, 14849, 480, 6, 1868975575750457641367903319827039655937, 37529996894758, [14849]⟩,
  ⟨1914, 175, 4, 11, 1771176068271545001486866333936283293697, 37529996894771, [175, 61249]⟩,
  ⟨1595, 639, 16, 9, 1771135828020704087161278978137067098113, 37529996894757, [639]⟩,
  ⟨9570, 337501, 3450, 4, 1869056056330430562655845228915766335489, 37529996894754, [337501]⟩,
  ⟨2233, 10207, 216, 6, 1869498699708802217750268624499608913921, 37529996894772, [10207]⟩,
  ⟨13398, 463, 4, 9, 295732993000101111898264030101729449985, 37529996894755, [463]⟩,
  ⟨66990, 352001, 1360, 5, 1869056056351770671082689646358379382785, 37529996894757, [352001]⟩,
  ⟨377, 233, 12, 10, 590298484155866537851808770871068203009, 37529996894755, [233]⟩,
  ⟨1131, 368185, 10948, 4, 1771176068250190525778846450955065497601, 37529996894787, [368185]⟩,
  ⟨1885, 521, 12, 9, 1869096296666672120029680105578175666177, 37529996894755, [521]⟩,
  ⟨5655, 376, 5, 10, 1869056056325169326272341626976538216450, 37529996894757, [376]⟩,
  ⟨11310, 7019, 66, 6, 590499685666252917648304490128351434753, 37529996894754, [7019]⟩,
  ⟨2639, 222951, 4340, 5, 590218003497613995517327686114681565185, 37529996894755, [222951]⟩,
  ⟨7917, 352351, 3960, 4, 197370121262204600447169001263518976001, 37529996894756, [352351]⟩,
  ⟨15834, 755, 6, 9, 1869538940016571146694736547126966228993, 37529996894754, [755]⟩,
  ⟨26390, 3249, 20, 7, 885467579821399612906755922476136402945, 37529996894755, [3249, 21112001]⟩,
  ⟨8294, 1275, 14, 8, 1869056056408715914149347853628910612481, 37529996894754, [1275, 3251249]⟩,
  ⟨12441, 145001, 1300, 5, 1771135827970876993051428968132417439745, 37529996894755, [145001]⟩,
  ⟨20735, 144, 1, 12, 1869538940009428499652953130923601170434, 37529996894758, [144, 41471]⟩,
  ⟨58058, 2327599, 9660, 4, 1869538939938274310408758990207367256065, 37529996894755, [2327599]⟩,
  ⟨435435, 5279, 8, 7, 1869096296645320519278937056844005251073, 37529996894772, [5279]⟩,
  ⟨2958, 4351, 80, 7, 1869538940016551058335203596578821511169, 37529996894757, [4351]⟩,
  ⟨7395, 86, 1, 13, 1869217017604206614995165741058336233474, 37529996894755, [86]⟩,
  ⟨14790, 98021, 806, 5, 1770572463811544454799803827597562890241, 37529996894754, [98021]⟩,
  ⟨10353, 407, 4, 9, 196887237704185094418620941943403726849, 37529996894755, [407, 331297]⟩,
  ⟨17255, 24564, 187, 6, 1869498699644738810680814360951420628994, 37529996894756, [24564]⟩,
  ⟨34510, 333269, 1794, 4, 1771135827949516802537412186229660719105, 37529996894754, [333269]⟩,
  ⟨51765, 11831, 52, 6, 1869538939959625914917016951216614152193, 37529996894755, [11831]⟩,
  ⟨5423, 2872, 39, 7, 885910223128618126748259415350080182274, 37529996894757, [2872]⟩,
  ⟨10846, 7860799, 75480, 4, 99007249623945038722668370530024822785, 37529996894756, [7860799]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock08_checked : cutoffBlock08.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock09 : List CutoffRecord := [
  ⟨16269, 2551, 20, 8, 1770733425014179132850851354047741433857, 37529996894819, [2551]⟩,
  ⟨27115, 494, 3, 9, 1869538939952487661299844843659014969346, 37529996894755, [494, 488071]⟩,
  ⟨162690, 26621, 66, 6, 295692752706565633499439293005073225729, 37529996894754, [26621]⟩,
  ⟨379610, 4929, 8, 7, 1770612704112218198108019645887442595841, 37529996894756, [4929]⟩,
  ⟨569415, 184876, 245, 5, 1869498699708774875839096993561415010306, 37529996894756, [184876]⟩,
  ⟨19227, 26623, 192, 6, 1869096296645320536840236447264835377153, 37529996894759, [26623]⟩,
  ⟨269178, 3704401, 7140, 4, 1770733425014153725341391173116068108289, 37529996894755, [3704401]⟩,
  ⟨224315, 9946, 21, 6, 885910223135716183588018589791053420546, 37529996894755, [9946]⟩,
  ⟨1345890, 9281, 8, 7, 1869498699651836887589696467700751026177, 37529996894756, [9281]⟩,
  ⟨2467465, 94249, 60, 5, 1770733425014161905660732091989999228929, 37529996894755, [94249]⟩,
  ⟨551, 8380, 357, 6, 295732992964550523768633774138072242178, 37529996894756, [8380]⟩,
  ⟨3306, 115, 2, 12, 1869096296638228211108459125756148074497, 37529996894754, [115, 26449]⟩,
  ⟨2755, 4409, 84, 7, 1869217017604252542886435349315094321153, 37529996894755, [4409]⟩,
  ⟨16530, 53999, 420, 5, 885869982827990312591312294964772214785, 37529996894755, [53999]⟩,
  ⟨23142, 1217, 8, 8, 1869498699708828058540130100475185874945, 37529996894756, [1217]⟩,
  ⟨115710, 780331, 2294, 4, 98403645121287235986687991404524738561, 37529996894754, [780331]⟩,
  ⟨12122, 1101, 10, 9, 1869015816026088945939533821576770236417, 37534291862050, [1101]⟩,
  ⟨30305, 2089, 12, 8, 1869498699715946203140697611442956802049, 37529996894755, [2089]⟩,
  ⟨636405, 3191, 4, 7, 1869538940009481703452378875461072066561, 37529996894755, [3191]⟩,
  ⟨7163, 45618, 539, 5, 51114801425236057829294957645961113602, 37529996894755, [45618]⟩,
  ⟨100282, 47501, 150, 5, 885467579821453857181019217022435727361, 37529996894754, [47501]⟩,
  ⟨236379, 41326, 85, 6, 1868914566312242880399703050611480086530, 37529996894755, [41326]⟩,
  ⟨93670, 5509, 18, 7, 1869096296645346377626820270161701898241, 37529996894754, [5509]⟩,
  ⟨983535, 14876, 15, 6, 1770693184713554199924944929300328486914, 37529996894756, [14876]⟩,
  ⟨1967070, 61711, 44, 5, 1869538940009481713486937342057356740609, 37529996894755, [61711]⟩,
  ⟨103037, 16537599, 51520, 4, 1869538939938300161228029911030260830209, 37529996894759, [16537599]⟩,
  ⟨515185, 51679, 72, 5, 1771176068321397938894399426362920142849, 37529996894756, [51679]⟩,
  ⟨1030370, 14211, 14, 6, 1869217017604252554175843883509618839553, 37529996894754, [14211]⟩,
  ⟨243542, 987, 2, 8, 1869538939934586341115324920669164023809, 37529996894754, [987]⟩,
  ⟨5114382, 4523, 2, 7, 1869498699673237292448514439837311309825, 37529996894770, [4523]⟩,
  ⟨8523970, 5395391, 1848, 4, 885427339520800228573818898904218867713, 37529996894756, [5395391]⟩,
  ⟨4002, 5567, 88, 7, 1869217017689621588945734263054364841985, 37529996894756, [5567]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock09_checked : cutoffBlock09.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock10 : List CutoffRecord := [
  ⟨3335, 231, 4, 10, 1869498699794220080461426495901870862337, 37529996894755, [231, 106721]⟩,
  ⟨6670, 24011, 294, 6, 1771135828106133434665381897321073088513, 37529996894754, [24011]⟩,
  ⟨10005, 4001, 40, 7, 1869538940094870852922348199608114485249, 37529996894756, [4001]⟩,
  ⟨9338, 2899, 30, 7, 1869015816186373462764538314933844056065, 37529996894754, [2899]⟩,
  ⟨46690, 837521, 3876, 4, 590378964842568710762330726006893058049, 37529996894755, [837521]⟩,
  ⟨51359, 939135, 4144, 4, 99007249709365781412831373147733241857, 37529996894757, [939135]⟩,
  ⟨260130, 17341, 34, 6, 1869498699794217199230386574655211194369, 37529996894754, [17341]⟩,
  ⟨364182, 481573, 798, 4, 295692752784853839884842515419533154305, 37529996894754, [481573]⟩,
  ⟨1430715, 9569, 8, 7, 885910223214021623435434446713415288833, 37529996894756, [9569]⟩,
  ⟨4006002, 4003, 2, 7, 885427339606189361734995867759066236929, 37529996894754, [4003]⟩,
  ⟨3338335, 16444, 9, 6, 885869982913362236123670166178931673090, 37529996894756, [16444]⟩,
  ⟨68034, 1565, 6, 8, 590298484241272925799432394246360930305, 37529996894754, [1565]⟩,
  ⟨170085, 2487679, 6032, 4, 885467065240682104350729167550285891585, 37529996894757, [2487679]⟩,
  ⟨79373, 15777, 56, 6, 1869538940094859379416468178089820557313, 37529996894756, [15777]⟩,
  ⟨476238, 6901, 10, 7, 295692752784879696977879919109395728385, 37529996894754, [6901]⟩,
  ⟨396865, 22679, 36, 6, 1770854146001546445506745123303659145217, 37529996894755, [22679]⟩,
  ⟨3095547, 21113, 12, 6, 885910223214035989464569985749137496065, 37529996894755, [21113]⟩,
  ⟨6191094, 273701, 110, 5, 1869538940094870864214564851556125001729, 37529996894754, [273701]⟩,
  ⟨9728862, 2470337, 792, 4, 1869096296787680770159232626563661957121, 37529996894756, [2470337]⟩,
  ⟨68102034, 1898051, 230, 4, 1869498699637617804330845070575299205121, 37529996894754, [1898051]⟩,
  ⟨38019, 12674, 65, 6, 1869538940094899558635860622308240541698, 37529996894755, [12674]⟩,
  ⟨76038, 1103, 4, 8, 885588300808832660902688154167573223425, 37529996894755, [1103]⟩,
  ⟨190095, 436, 1, 10, 1771176068406815790313808633485290641410, 37529996894756, [436]⟩,
  ⟨443555, 666, 1, 9, 196846997488978007896484821597054570498, 37529996960291, [666, 887111]⟩,
  ⟨278806, 25345, 48, 6, 197048198992246238738985439088561100801, 37529996894757, [25345]⟩,
  ⟨1394030, 49589, 42, 5, 1869538940094899557382419934982587815937, 37529996894754, [49589]⟩,
  ⟨494247, 26012, 37, 6, 98967009408737978545760774530634106882, 37529996894756, [26012]⟩,
  ⟨4942470, 13339, 6, 6, 295290349778369077339934315520536352769, 37529996894754, [13339]⟩,
  ⟨17298645, 1547209, 372, 4, 1868935335585094892455935147149723965441, 37529996894755, [1547209]⟩,
  ⟨92424189, 38455, 4, 6, 1869015816186402192319208186393823037441, 37529996894755, [38455]⟩,
  ⟨31, 1520, 273, 8, 1870142103376828687359458973986087507970, 37529996894758, [1520, 4620799]⟩,
  ⟨62, 63, 8, 13, 591424936860163045804026635906573144065, 37529996895012, [63, 7937]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock10_checked : cutoffBlock10.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock11 : List CutoffRecord := [
  ⟨93, 12151, 1260, 6, 1870142048234030447375706823829403731969, 37529996894755, [12151]⟩,
  ⟨186, 7501, 550, 6, 1771779415498104914194502149914658609153, 37529996894754, [7501]⟩,
  ⟨155, 249, 20, 10, 1771779231695871680334896217253103022081, 37529996894755, [249]⟩,
  ⟨465, 15871, 736, 6, 1771779397045986788683697746028965926913, 37529996894758, [15871]⟩,
  ⟨930, 61, 2, 13, 1870142103341260880823386300591313537025, 37529996894754, [61]⟩,
  ⟨434, 125, 6, 12, 886513423264996600395368072089698310145, 37529996895010, [125, 31249]⟩,
  ⟨651, 1735, 68, 8, 1870142268812370260726946065595876001793, 37529996894755, [1735]⟩,
  ⟨1302, 433, 12, 9, 591424955248217764470487215855896631297, 37529996894755, [433]⟩,
  ⟨1085, 17919, 544, 6, 591424771431748221190242226117449617409, 37529996894758, [17919]⟩,
  ⟨2170, 559, 12, 9, 1870142268730356743158849830606574983169, 37529996894755, [559]⟩,
  ⟨3255, 1084, 19, 8, 591424808193604151791232484194882951170, 37529996894756, [1084]⟩,
  ⟨1023, 32, 1, 16, 1870142103327021699170911421058479298562, 37529996894759, [32, 2047, 130976]⟩,
  ⟨1705, 991, 24, 8, 1771779397117171212141898232171509848065, 37529996894756, [991]⟩,
  ⟨5115, 3719, 52, 7, 296336340176845424071988288892476344321, 37529996902947, [3719]⟩,
  ⟨2387, 342, 7, 10, 1870142268805232017146207276557634899970, 37529996894755, [342, 233927]⟩,
  ⟨23870, 309, 2, 10, 1870142287193303967801282643350102487041, 37529996894754, [309]⟩,
  ⟨2418, 65597, 1334, 5, 1870142029781915191813307801497751263233, 37529996894770, [65597]⟩,
  ⟨2015, 404, 9, 9, 1870142287193303972821606309815958636546, 37529996894756, [404]⟩,
  ⟨6045, 311, 4, 10, 51758370514530474805945758399181363201, 37529996894771, [311]⟩,
  ⟨12090, 2419, 22, 7, 886513386503129184408578911111724681217, 37529996894754, [2419]⟩,
  ⟨5642, 35153, 468, 5, 51758370521662979748431141545571256321, 37529996894755, [35153]⟩,
  ⟨8463, 92, 1, 12, 296336321731851196188463051357974185986, 37529996894756, [92, 16927]⟩,
  ⟨16926, 1301, 10, 8, 1870142287193286735815008954317042358273, 37529996894754, [1301]⟩,
  ⟨28210, 4031, 24, 7, 1771779176545939571601849740884346673153, 37529996894756, [4031]⟩,
  ⟨13299, 89374, 775, 5, 295129131164342748338958635652708571138, 37529996894755, [89374]⟩,
  ⟨26598, 82523, 506, 5, 1870142140067534640116573063132733261825, 37529996894754, [82523]⟩,
  ⟨44330, 6602751, 31360, 4, 49099666754227896242526535438303236097, 37529996894760, [6602751]⟩,
  ⟨465465, 2729, 4, 7, 1870142103341232916890348452443972454401, 37529996894755, [2729]⟩,
  ⟨527, 528, 23, 9, 1771779397045989669918015900836345950210, 37529996894758, [528, 557567]⟩,
  ⟨2635, 154, 3, 11, 1870142140138704717611946439045631973378, 37529996894755, [154, 47431]⟩,
  ⟨7378, 156673, 1824, 5, 1870142066614958419579823187921538652161, 37529996894758, [156673]⟩,
  ⟨11067, 526, 5, 9, 1771779415498102054285556207329279481858, 37529996894787, [526]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock11_checked : cutoffBlock11.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock12 : List CutoffRecord := [
  ⟨22134, 5951, 40, 7, 1870142268805254996771806989344267323393, 37529996894756, [5951]⟩,
  ⟨11594, 12275, 114, 6, 1870142268805229155982414467876926789633, 37529996894754, [12275]⟩,
  ⟨17391, 1055, 8, 8, 296336193129358581696197451931738720257, 37529996894756, [1055]⟩,
  ⟨34782, 373, 2, 10, 1870142287186174344087027128771085867009, 37529996894754, [373]⟩,
  ⟨28985, 681, 4, 9, 1870142066565157173787982635795371536385, 37529996894755, [681]⟩,
  ⟨13702, 2107, 18, 7, 1771779415448263482913717548077419595777, 37529996894754, [2107]⟩,
  ⟨102765, 197471, 616, 5, 1771779415498104925489061640878457636865, 37529996894756, [197471]⟩,
  ⟨205530, 21761, 48, 6, 1870142140138716202410512172521804011521, 37529996894757, [21761]⟩,
  ⟨1582581, 186185, 148, 5, 99610578355683657033729543618737227777, 37529996894755, [186185]⟩,
  ⟨15825810, 23869, 6, 6, 1870142287186185828885123714096155334657, 37529996894754, [23869]⟩,
  ⟨1178, 59583, 1736, 5, 1868934894282682262951658658847300530177, 37529996894756, [59583]⟩,
  ⟨1767, 1177, 28, 8, 886513386503157905763057197780356319233, 37529996894755, [1177]⟩,
  ⟨2945, 3039, 56, 7, 1870142268805280826268768233678530686977, 37529996894756, [3039]⟩,
  ⟨8835, 94, 1, 13, 1870142287186214523309227408847192201218, 37529996894771, [94, 3322054]⟩,
  ⟨17670, 1861, 14, 8, 591424688400674105533008014348063361025, 37598716371490, [1861]⟩,
  ⟨20615, 480129, 3344, 4, 1870142268812347301170068130679681462273, 37529996894757, [480129]⟩,
  ⟨12958, 683, 6, 9, 1870142140138744898087123482909213726721, 37529996894754, [683]⟩,
  ⟨19437, 1673, 12, 8, 1771779268450661129762981823944979388417, 37529996894755, [1673]⟩,
  ⟨32395, 12959, 72, 6, 1870142287193332686058329027927248734209, 37529996894756, [12959]⟩,
  ⟨453530, 351539, 522, 5, 1771779158165058908653798218524847507457, 37529996894754, [351539]⟩,
  ⟨680295, 4124, 5, 7, 1870142268805280827526174217571298985986, 37529996894756, [4124]⟩,
  ⟨15314, 495, 4, 9, 886513570248431543082364326175215456257, 37529996894755, [495, 490049]⟩,
  ⟨2526810, 740512499, 465850, 3, 1870142287136387443002693520940916021249, 37529996960290, [740512499]⟩,
  ⟨589589, 918345, 1196, 4, 1870142287115032978573780927299337596929, 37529996894755, [918345]⟩,
  ⟨1768767, 26599, 20, 6, 1870142268748335584467478374081168939009, 37529996894755, [26599]⟩,
  ⟨3537534, 11285, 6, 6, 197973468453199580323973835643724765185, 37529996894754, [11285]⟩,
  ⟨17687670, 933659, 222, 4, 99610596800706588130439781147639552001, 37529996894754, [933659]⟩,
  ⟨150195, 7751, 20, 7, 296336321731877047010075843806669850625, 37529996894755, [7751]⟩,
  ⟨300390, 356251, 650, 5, 51758168388363342249284538481776793601, 37529996894770, [356251]⟩,
  ⟨550715, 2509046, 3381, 4, 1771779397046015510705538407544630810626, 37529996894755, [2509046]⟩,
  ⟨3855005, 23561, 12, 6, 1771779268400834053216774044278975371265, 37529996894755, [23561]⟩,
  ⟨7710010, 116621, 42, 5, 1870142103319932265969670230982227138561, 37529996894754, [116621]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock12_checked : cutoffBlock12.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock13 : List CutoffRecord := [
  ⟨781014, 3535, 4, 7, 1870142103376877507780075183132100282369, 37529996894755, [3535]⟩,
  ⟨3905070, 15809, 8, 6, 1771779415462539990149001115240859965441, 37529996894772, [15809]⟩,
  ⟨4295577, 348193, 168, 5, 886513570312494950150413273151450388481, 37529996894756, [348193]⟩,
  ⟨2139, 185, 4, 11, 197973321526709886970374914023614322689, 37529996894755, [185, 68449]⟩,
  ⟨4278, 380927, 5824, 5, 1870142103462269512134451502349016909825, 37529996894759, [380927]⟩,
  ⟨10695, 1241, 12, 8, 1870142268890669969466124771301122906113, 37529996894755, [1241]⟩,
  ⟨21390, 45631, 312, 5, 1771779195012303976181187809955108886529, 37529996894756, [45631]⟩,
  ⟨47058, 3037, 14, 8, 1870142268890672848193092596467694049281, 37529996894802, [3037]⟩,
  ⟨39215, 7129, 36, 7, 1870142268890672848193092596433426581505, 37529996894755, [7129]⟩,
  ⟨823515, 39929, 44, 6, 1870142287271586453108792392735279552513, 37529996894755, [39929]⟩,
  ⟨1647030, 38501, 30, 6, 886513423343284823084883196584199723009, 37529996894754, [38501]⟩,
  ⟨27807, 38687, 232, 6, 1870142029938507505598096186916407875585, 37529996895012, [38687]⟩,
  ⟨46345, 193751, 900, 5, 296336340262263288042677649637390682113, 37529996894755, [193751]⟩,
  ⟨389298, 9983, 16, 7, 886513570390765924912855313729208731649, 37529996960293, [9983]⟩,
  ⟨648830, 1611, 2, 8, 1870142140224136925030617042968295510017, 37529996894754, [1611]⟩,
  ⟨1946490, 8371, 6, 7, 1870142287271603681560784435339780429825, 37529996894754, [8371]⟩,
  ⟨509795, 714, 1, 9, 591424808279044976572063031972541247490, 37529996894755, [714, 1019591]⟩,
  ⟨3568565, 906751, 480, 4, 1771779397202586203656578132803172964353, 37529996894758, [906751]⟩,
  ⟨12121, 628865, 5712, 4, 1870142048319468399700525008843247196161, 37529996894757, [628865]⟩,
  ⟨36363, 3188351, 16720, 4, 51758389037815807866995616208354560001, 37529996894757, [3188351]⟩,
  ⟨509082, 1427, 2, 8, 886513552009820757539573854039630157825, 37529996894754, [1427]⟩,
  ⟨424235, 1954, 3, 8, 886513423343299190368396452722397681666, 37529996894755, [1954]⟩,
  ⟨399993, 12649, 20, 6, 1870142268890669988281336513087554983937, 37529996894771, [12649]⟩,
  ⟨933317, 11593, 12, 6, 1870142287271606562791826291640963700737, 37529996894755, [11593]⟩,
  ⟨4727190, 6692219, 3078, 4, 1771779397202563244101032682448014542849, 37529996898882, [6692219]⟩,
  ⟨81282, 2851, 10, 7, 1771779268536078992476698320898550155265, 37529996894754, [2851]⟩,
  ⟨135470, 5889, 16, 7, 1870142287271632393543848745170718699521, 37529996894757, [5889]⟩,
  ⟨406410, 216751, 340, 5, 1870142268890698680201367144600680011777, 37529996894755, [216751]⟩,
  ⟨2844870, 222641, 132, 5, 1870142268890698682710591939325460486145, 37529996894755, [222641]⟩,
  ⟨2235255, 19436, 13, 6, 17198442766525963406148168100624734210, 37529996894756, [19436]⟩,
  ⟨4470510, 2308879, 1092, 4, 1870142066700427953831465671287004731393, 37529996894755, [2308879]⟩,
  ⟨15646785, 2294249, 580, 4, 1771779158250476761626482084019146070017, 37529996894755, [2294249]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock13_checked : cutoffBlock13.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock14 : List CutoffRecord := [
  ⟨1151495, 2511001, 2340, 4, 1870142287271632403578409146847254808577, 37529996894755, [2511001]⟩,
  ⟨1383175794, 520675, 14, 5, 591424808279073707375957834538957162497, 37529996894754, [520675]⟩,
  ⟨899, 30, 1, 16, 886513827563524545597890899659645267970, 37529996894755, [30, 1799]⟩,
  ⟨13485, 929, 8, 8, 1870142544469419092543779621176902436865, 37529996894756, [929]⟩,
  ⟨6293, 16183, 204, 6, 886513827588592822612301103445722535937, 37529996894755, [16183]⟩,
  ⟨188790, 869, 2, 9, 296336597509917271659275520301837850625, 37529996894754, [869]⟩,
  ⟨59334, 17051, 70, 6, 1870142544483666877906565091876650620929, 37529996894786, [17051]⟩,
  ⟨148335, 2696, 7, 8, 1870142544519246180382566856323493795842, 37529996894757, [2696]⟩,
  ⟨138446, 4465, 12, 7, 1870142544519237565529850007994102716417, 37529996894755, [4465]⟩,
  ⟨207669, 63799, 140, 5, 591425212574171466643212388055168075777, 37529996894755, [63799]⟩,
  ⟨58435, 3626, 15, 7, 197973725786245592137039900349086832642, 37529996894755, [3626, 26295751]⟩,
  ⟨81809, 12585, 44, 6, 1870142544526364335611266104291892408321, 37529996894755, [12585]⟩,
  ⟨1799798, 4690113, 3496, 4, 886513827567215388601713994374597062657, 37529996894756, [4690113]⟩,
  ⟨1604715, 1727879, 1364, 4, 885306618625908638674569314985603766273, 37529996894771, [1727879]⟩,
  ⟨1176791, 5424, 5, 7, 1870142544526358603245843399874273357826, 37529996894758, [5424]⟩,
  ⟨20861295, 54809, 12, 6, 1870142544455194278182672627616597415937, 37529996894755, [54809]⟩,
  ⟨21854690, 46749, 10, 6, 296336597517010049481263687682377134081, 37529996894754, [46749]⟩,
  ⟨51243, 267839999, 1183200, 3, 1870142029817551898339979040695208908801, 37529996894758, [267839999]⟩,
  ⟨170810, 9919, 24, 6, 1870142544519286369637454621353720158209, 37529996894756, [9919]⟩,
  ⟨119567, 22476, 65, 6, 1870142544519286366537933242909832785922, 37529996894756, [22476]⟩,
  ⟨717402, 204973, 242, 5, 886513827638448629962402736061011740673, 37529996894754, [204973]⟩,
  ⟨222053, 18849, 40, 6, 886513827581503388158554426713900593153, 37529996894756, [18849]⟩,
  ⟨14655498, 15313, 4, 7, 1870142544519286375914500691864330442753, 37529996895267, [15313]⟩,
  ⟨73277490, 152543249, 17820, 3, 296336597517064138876660731159613802497, 37529996894787, [152543249]⟩,
  ⟨51294243, 7162, 1, 7, 886513827588621544638825508599572219906, 37529996894755, [7162]⟩,
  ⟨3194147, 6412537, 3588, 4, 886513827567267088990560982234052958209, 37529996894755, [6412537]⟩,
  ⟨22359029, 29506049, 6240, 4, 1771779672831202612603405850574017533953, 37529996894758, [29506049]⟩,
  ⟨264243070, 32185999, 1980, 3, 1870142544519286387203906130229256521729, 37529996894755, [32185999]⟩,
  ⟨415239110, 244529, 12, 5, 1870142544519286387203908065189416671233, 37529996894755, [244529]⟩,
  ⟨3411705, 576289, 312, 5, 886513827723817682290787273228530227201, 37529996894756, [576289]⟩,
  ⟨806403, 898, 1, 9, 1771779672916591747024578812010246981634, 37529996894755, [898]⟩,
  ⟨11289642, 537601, 160, 5, 1870142544604678399090175104456876627969, 37529996894758, [537601]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock14_checked : cutoffBlock14.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock15 : List CutoffRecord := [
  ⟨17740866, 454895, 108, 5, 1870142544604678391563904683167031756801, 37529996894771, [454895]⟩,
  ⟨351509, 85375, 144, 5, 886513827723837791974754824795117848577, 37529996895013, [85375]⟩,
  ⟨2460563, 86274, 55, 5, 1771779672916591763325519018988503306242, 37529996894755, [86274]⟩,
  ⟨27500410, 62929, 12, 5, 1771779672916620465281877398527345170433, 37529996894755, [62929]⟩,
  ⟨153216570, 160122689, 12936, 3, 1870142544604704239879568592687067043841, 37529996894756, [160122689]⟩,
  ⟨536257995, 287080366, 12397, 3, 886513827567267077706772166292623333378, 37529996894755, [287080366]⟩,
  ⟨1072515990, 7794331, 238, 4, 1870142544604704229844540203668703561729, 37529996894754, [7794331]⟩,
  ⟨842691135, 203204, 7, 5, 197973725907280065494688260985150523394, 37529996894756, [203204]⟩,
  ⟨146930762, 24243, 2, 6, 1771779672916620475316438961167943086081, 37529996894754, [24243]⟩,
  ⟨37, 73, 12, 12, 3640070152497805674556134525344971495425, 37529996894755, [73, 1555849]⟩,
  ⟨111, 295, 28, 10, 3639547230779558927429019926376023607297, 37529996894755, [295]⟩,
  ⟨222, 149, 10, 11, 3639627729697756621923447250462611347457, 37529996894770, [149, 13231349]⟩,
  ⟨185, 9249, 680, 6, 3640070373061891949005257175862383489025, 37529996894756, [9249]⟩,
  ⟨555, 1814, 77, 7, 3639547102105904850290349063391118628866, 37529996894755, [1814]⟩,
  ⟨1110, 1999, 60, 7, 3639547249153394575158585195354113710081, 37529996894755, [1999]⟩,
  ⟨518, 2367, 104, 7, 3640070226014419460111538448044205805569, 37529996894756, [2367]⟩,
  ⟨777, 223, 8, 10, 3639627582707229356685008225722601326593, 37529996894756, [223]⟩,
  ⟨1295, 36, 1, 15, 3640070373068995758273942655959105015810, 37529996894756, [36, 2591]⟩,
  ⟨7770, 161839, 1836, 5, 3640029866497667014357239380827011287041, 37529996894771, [161839]⟩,
  ⟨407, 2663, 132, 7, 3640030114380304609563864270866797828097, 37529996894755, [2663]⟩,
  ⟨1221, 21385, 612, 6, 3640070189252534817519775652233183496193, 37529996894755, [21385]⟩,
  ⟨2442, 593, 12, 9, 3639587342406578593598096700507338840065, 37529996894755, [593]⟩,
  ⟨2035, 406, 9, 9, 3640029893773495038983234710269564291074, 37529996894755, [406, 329671]⟩,
  ⟨4070, 18501, 290, 6, 3639627472371800060875733366556342628353, 37529996894754, [18501]⟩,
  ⟨12210, 221, 2, 10, 3639587342356737142239760169820672235521, 37529996894754, [221, 97681]⟩,
  ⟨8547, 1849, 20, 8, 3640070373012037519259876676608016259073, 37529996894771, [1849]⟩,
  ⟨962, 1923, 62, 7, 3639466621454790572277305895692353417217, 37529996894754, [1923]⟩,
  ⟨1443, 38, 1, 15, 3639748303573579426282983886224711763970, 37529996894755, [38, 2887, 219374]⟩,
  ⟨4810, 3329, 48, 7, 3640030114380304604549629277402803738625, 37529996894757, [3329]⟩,
  ⟨7215, 1444, 17, 8, 3639748432275700676630884956728765454338, 37529996894772, [1444, 4170271]⟩,
  ⟨14430, 961, 8, 8, 3639429124399860029107753012458483107841, 37529996894756, [961, 1847041]⟩,
  ⟨16835, 519, 4, 9, 3640029948959016557538383137147684139009, 37529996894755, [519]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock15_checked : cutoffBlock15.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock16 : List CutoffRecord := [
  ⟨15873, 10583, 84, 6, 3640030132761215337014005485102409193473, 37529996894755, [10583]⟩,
  ⟨52910, 10581, 46, 6, 3640070372990696050791953567068928880641, 37529996894754, [10581]⟩,
  ⟨37037, 3849, 20, 7, 3640070354645364608407368267487676215297, 37529996894755, [3849]⟩,
  ⟨111111, 1000, 3, 9, 3640029912133074270345805483636533762050, 37529996895013, [1000, 1999999]⟩,
  ⟨1887, 8992, 207, 6, 3640070372990707545619456887709572794370, 37529996894759, [8992]⟩,
  ⟨6290, 3331, 42, 7, 3640030132768353608190136465812885608449, 37529996894754, [3331]⟩,
  ⟨9435, 10879, 112, 6, 3640070372997825700844879256449351436289, 37529996894757, [10879]⟩,
  ⟨18870, 454139, 3306, 5, 3640070115654208394590281297291154298881, 37534291862050, [454139]⟩,
  ⟨4403, 248898, 3751, 5, 3639466621469012536764855553458870169602, 37529996894755, [248898]⟩,
  ⟨8806, 323749, 3450, 4, 3639547249082210161735881965610458945537, 37529996894754, [323749]⟩,
  ⟨44030, 1259, 6, 8, 3640029948951898419870513551181688608769, 37529996894754, [1259]⟩,
  ⟨41514, 815, 4, 9, 3639627545952468641160376957552721664001, 37529996894755, [815]⟩,
  ⟨34595, 186, 1, 11, 3639506825043403907183204191704316915714, 37529996894755, [186, 69191]⟩,
  ⟨96866, 137565, 442, 5, 3639748303609190292017920539270305550337, 37529996894770, [137565]⟩,
  ⟨290598, 7547, 14, 7, 3640030132761238324161194777615756433409, 37529996894770, [7547]⟩,
  ⟨242165, 186999, 380, 5, 3639748450606809882390419143094649761793, 37529996894755, [186999]⟩,
  ⟨49062, 443, 2, 9, 3639627711373765300516518533926376982529, 37529996894754, [443]⟩,
  ⟨81770, 6291, 22, 7, 3640070373004932371278762281247929536513, 37529996894770, [6291]⟩,
  ⟨171717, 33151, 80, 6, 3640030132725647548036422871115374794753, 37529996894757, [33151]⟩,
  ⟨1717170, 157249, 120, 5, 3640029985713765826492445202142816376833, 37529996894756, [157249]⟩,
  ⟨449735, 311169, 464, 5, 3639627472421627157495277319368097148929, 37529996894757, [311169]⟩,
  ⟨1259258, 6733, 6, 7, 3639627711373753815721233162699838330881, 37529996894754, [6733]⟩,
  ⟨1406, 75, 2, 13, 3639748266847351607425321604309586030593, 37529996894754, [75, 11249]⟩,
  ⟨14763, 39367, 324, 6, 3640029912140232628624279304837504436225, 37529996894787, [39367]⟩,
  ⟨49210, 1331, 6, 8, 3640070189252580766738289562876622411777, 37529996960290, [1331, 3543121]⟩,
  ⟨147630, 89909, 234, 5, 3639627582707258078044421683646988027905, 37529996894754, [89909]⟩,
  ⟨7733, 1407, 16, 8, 3640029912197177869177030240863548092417, 37529996894757, [1407]⟩,
  ⟨15466, 98495, 792, 5, 3640029985663967435587818214306604910593, 37529996898852, [98495]⟩,
  ⟨324786, 5699, 10, 7, 3640070152490713358865260415930035357697, 37529996894754, [5699]⟩,
  ⟨18278, 35151, 260, 5, 3640029948951927111196033636257474031617, 37529996894755, [35151]⟩,
  ⟨54834, 1405, 6, 8, 3640070226014448172105373925624537683969, 37529996894754, [1405]⟩,
  ⟨45695, 15391, 72, 6, 3639547230779604866612975528426434725889, 37529996894756, [15391]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock16_checked : cutoffBlock16.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock17 : List CutoffRecord := [
  ⟨137085, 1481, 4, 8, 3639748450606861553940158511374307170305, 37529996894755, [1481]⟩,
  ⟨394383, 628, 1, 9, 3640030132761264164952462537939740542978, 37529996894756, [628]⟩,
  ⟨788766, 7105, 8, 7, 3639627490802589572788135744677326362625, 37529996894756, [7105, 100962049]⟩,
  ⟨1840454, 40699, 30, 6, 3639587305587791795996739603640696707073, 37529996894754, [40699]⟩,
  ⟨4601135, 83656, 39, 5, 3639748303609219024076193938909259896834, 37529996894757, [83656]⟩,
  ⟨32626230, 91391, 16, 5, 3640029948894981890054881107050093352961, 37529996894757, [91391]⟩,
  ⟨10253958, 1972543, 616, 4, 3639748432275754947247096747658309539841, 37529996894756, [1972543]⟩,
  ⟨59814755, 7734, 1, 7, 3639546977876191977144727527834546876418, 37529996894755, [7734]⟩,
  ⟨8510, 369, 4, 10, 3640030114465719602330581283552358305793, 37529996894755, [369]⟩,
  ⟨12765, 721279, 6384, 4, 3639447150476790168899187335449932732417, 37529996894757, [721279]⟩,
  ⟨35742, 3403, 18, 7, 3639748450742066300173880888998726993921, 37529996894754, [3403]⟩,
  ⟨29785, 2071, 12, 8, 3639627546030759718741789777218326501377, 37529996894755, [2071]⟩,
  ⟨89355, 3886, 13, 7, 3640070134195151580337047360561861380098, 37529996894755, [3886]⟩,
  ⟨28083, 19942, 119, 6, 3639627729840116846460462700688297707522, 37529996894755, [19942]⟩,
  ⟨393162, 23827, 38, 6, 3640029985799160709574257527614135605249, 37529996894770, [23827]⟩,
  ⟨154882, 77923, 198, 5, 3640070134195144467278152062923442227201, 37529996894754, [77923]⟩,
  ⟨232323, 482, 1, 9, 3640029985799172193118442729023492593666, 37529996894755, [482]⟩,
  ⟨774410, 154881, 176, 5, 3640070354766361761197847318229275381761, 37529996894757, [154881]⟩,
  ⟨121693, 29303, 84, 6, 3640029985799183679168108825736403490817, 37529996894755, [29303]⟩,
  ⟨243386, 59201, 120, 5, 3639432834898587638570996760178786834433, 37529996894756, [59201]⟩,
  ⟨608465, 18721, 24, 6, 3640029985799183677913730228844455008257, 37529996894756, [18721]⟩,
  ⟨1216930, 416989, 378, 5, 3640030132846656175587162387086057670657, 37529996894770, [416989]⟩,
  ⟨28934, 1701, 10, 8, 3639587489539445994426206660621248761857, 37529996894802, [1701, 5786801]⟩,
  ⟨72335, 4835751, 17980, 4, 3639466511304433311745026109535049232385, 37529996894755, [4835751]⟩,
  ⟨1519035, 142969, 116, 5, 3640029875513581469344368264730281777153, 37529996894755, [142969]⟩,
  ⟨4774110, 83029, 38, 5, 3640070373147283990998017988495908280321, 37529996894754, [83029]⟩,
  ⟨2821065, 638249, 380, 4, 3640070189337946957908032230703558039553, 37529996894755, [638249]⟩,
  ⟨14481467, 1674399, 440, 4, 3639587305730126188529150798838211031041, 37529996894756, [1674399]⟩,
  ⟨434444010, 1625779, 78, 4, 3639547249238809576702674347319214741505, 37529996894754, [1625779]⟩,
  ⟨485070, 757759, 1088, 4, 3640070226099866026032137226995284056065, 37529996894759, [757759]⟩,
  ⟨339549, 13985, 24, 6, 3639587489539491922318413018081557223425, 37529996894756, [13985]⟩,
  ⟨1131830, 8511, 8, 7, 3640029912275477576661829575981374910465, 37529996894756, [8511]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock17_checked : cutoffBlock17.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock18 : List CutoffRecord := [
  ⟨177859, 6326, 15, 7, 3640070373147335662542246111950135105538, 37529996894755, [6326]⟩,
  ⟨5335770, 32339, 14, 6, 3639627729840145568486913887163922794497, 37529996894754, [32339]⟩,
  ⟨420394, 217855, 336, 5, 3639748450742106494451435546658828457985, 37529996894757, [217855]⟩,
  ⟨3219, 19574, 345, 6, 3639748707918553093800849309628912113666, 37529996894755, [19574]⟩,
  ⟨6438, 14209999, 177100, 3, 3640070630323754901166680657846501132289, 37529996894755, [14209999]⟩,
  ⟨10730, 7251, 70, 6, 3640030390094295796938227335914229608449, 37529996894754, [7251]⟩,
  ⟨16095, 14209, 112, 6, 3640070630394963799098493289702377932801, 37529996894757, [14209]⟩,
  ⟨7511, 260, 3, 10, 3640030390094307289257442505910149715970, 37529996894756, [260, 135199]⟩,
  ⟨45066, 5196799, 24480, 4, 3640070630394960924138877786088265484289, 37529996894758, [5196799]⟩,
  ⟨70818, 235247, 884, 5, 3640030390094307279221947395964120602625, 37529996894755, [235247]⟩,
  ⟨165242, 813, 2, 9, 3639748707954143863656539058318780411905, 37529996895010, [813]⟩,
  ⟨1239315, 3109294, 2793, 4, 3639627987087747869271750532120639969282, 37529996894755, [3109294]⟩,
  ⟨4603170, 4291, 2, 7, 3639748707996852801288461406175957633025, 37529996894754, [4291]⟩,
  ⟨16111095, 5121689, 1276, 4, 3639748193323588075930716957288431622145, 37529996894755, [5121689]⟩,
  ⟨547230, 2959, 4, 7, 3640030390058716523165358769797865687041, 37529996894755, [2959]⟩,
  ⟨127687, 1072, 3, 9, 3639748707939904698312855813460072601602, 37529996894758, [1072]⟩,
  ⟨200651, 28161145, 62868, 3, 3639467025835311956719710979213714528257, 37529996894755, [28161145]⟩,
  ⟨21068355, 165241, 36, 5, 3640070630345122372831945036451477981185, 37529996894755, [165241]⟩,
  ⟨3556995, 1886, 1, 8, 3640070630330897547178726574288514586626, 37529996898851, [1886]⟩,
  ⟨9959586, 2682499, 850, 4, 3639748707939907549446303589620776966145, 37529996894754, [2682499]⟩,
  ⟨428127, 397823, 608, 5, 3639507266150196158398778626515071408129, 37529996894758, [397823]⟩,
  ⟨2140635, 16094, 11, 6, 3640070630394989646159779570252779636738, 37529996894755, [16094]⟩,
  ⟨1345542, 46399, 40, 6, 3640030390017893202567283062263806695425, 37529996894772, [46399]⟩,
  ⟨9418794, 570835, 186, 4, 3639467025885184964924035124927645358081, 37529996894754, [570835]⟩,
  ⟨2650310, 71631, 44, 5, 3640070630345162548958370545404452278273, 37529996894771, [71631]⟩,
  ⟨1855217, 1351167, 992, 4, 3639467025835357885871879236019673903105, 37529996894758, [1351167]⟩,
  ⟨102036935, 30304, 3, 6, 3640030390101454145851378862144373135362, 37529996894759, [30304]⟩,
  ⟨5198685, 36481, 16, 6, 3639627987087799562141817852212317001729, 37529996894757, [36481]⟩,
  ⟨160119498, 75923, 6, 5, 3639587746723082520194680387912784156673, 37529996894754, [75923]⟩,
  ⟨49358, 1333, 6, 8, 3639507266271230639283850135847361845249, 37529996894754, [1333]⟩,
  ⟨148074, 100049, 260, 5, 3640030390179725150713286773324283648001, 37529996894771, [100049]⟩,
  ⟨2591295, 6439, 4, 7, 3639627987173177216776574027889270331393, 37529996894803, [6439]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock18_checked : cutoffBlock18.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock19 : List CutoffRecord := [
  ⟨1628814, 5105, 4, 7, 3640070630480378796884598768544165939201, 37529996894755, [5105]⟩,
  ⟨13474734, 697451, 190, 5, 3639748708075126660457594703007505717249, 37529996894786, [697451]⟩,
  ⟨10587291, 276574, 85, 5, 3640030390179707914745329618741207504898, 37529996894787, [276574]⟩,
  ⟨419962543, 1659932, 81, 4, 3639627987173191584065927150922274703362, 37529996894788, [1659932]⟩,
  ⟨6564614, 9531199, 3720, 4, 3639467025970602833906149813511386044417, 37529996894756, [9531199]⟩,
  ⟨36105377, 240351, 40, 5, 3640030390179753863956820007375895277569, 37529996894756, [240351]⟩,
  ⟨1147, 9447152318, 278945403, 2, 3640673702413500318707569906082249709570, 37529996894755, [9447152318]⟩,
  ⟨34410, 371, 2, 10, 3640673959190742824779132415579049183233, 37529996894754, [371]⟩,
  ⟨24087, 776, 5, 9, 3640673977571696631499597135743683676162, 37529996894757, [776]⟩,
  ⟨126170, 85249, 240, 5, 3640673830467254562386919288196174977025, 37529996894757, [85249]⟩,
  ⟨189255, 12616, 29, 6, 3640673720181656575023835108812584404994, 37529996894757, [12616]⟩,
  ⟨2649570, 6511, 4, 7, 3640673757000489313062121282250748205057, 37529996894755, [6511]⟩,
  ⟨29822, 7253, 42, 6, 3640673793685913920339717769097954465793, 37529996894754, [7253]⟩,
  ⟨74555, 5734, 21, 7, 3640673959190762929447459181871499319298, 37529996894755, [5734]⟩,
  ⟨223665, 42772001, 90440, 3, 3640673793762333748839099247755041708033, 37529996894756, [42772001]⟩,
  ⟨1565655, 110111, 88, 5, 3640673711372185868855680629424110180353, 37529996894756, [110111]⟩,
  ⟨984126, 31745, 32, 6, 3640673977571696631502408929722908035073, 37529996894758, [31745]⟩,
  ⟨3444441, 3526249, 1900, 4, 3640673959197855243883957879215631636481, 37529996894755, [3526249]⟩,
  ⟨584970, 4589, 6, 7, 3640673977514731302587784437979966085121, 37529996894754, [4589]⟩,
  ⟨3802305, 38999, 20, 6, 3640673959140932981702430679151778220033, 37529996894755, [38999]⟩,
  ⟨152551, 17576, 45, 6, 3640673977578840628766054756128617662466, 37529997943333, [17576, 617831551]⟩,
  ⟨305102, 170127, 308, 5, 3640673830531370994768378388955315310593, 37529996894771, [170127]⟩,
  ⟨16780610, 286749, 70, 5, 3640673793726794664320653643280822571009, 37529996894754, [286749]⟩,
  ⟨849927, 508897, 552, 4, 3640673959119607217977944940900742338561, 37529996894756, [508897]⟩,
  ⟨4249635, 57721, 28, 5, 3640673830474425759235954901594910234625, 37529996894755, [57721]⟩,
  ⟨1111443, 4217, 4, 7, 3640673793726794674355680378805538527233, 37529996894755, [4217]⟩,
  ⟨395715, 10694, 17, 6, 3640673977657114485429638582473764915202, 37529996894755, [10694]⟩,
  ⟨30470055, 176639, 32, 5, 3640673738704976344917154755634377267201, 37529996894758, [176639]⟩,
  ⟨12003355, 6926399999, 1999200, 3, 3640673959276166426129014582985569081345, 37529996894758, [6926399999]⟩,
  ⟨18836034, 86801, 20, 5, 3640673977657094407105602589291660187649, 37529996894755, [86801]⟩,
  ⟨73998705, 34409, 4, 6, 3640673757085887096196740382951982778369, 37529996894755, [34409]⟩,
  ⟨29151005, 13541111, 2508, 4, 3640673977657088664713111344022311409665, 37529996894755, [13541111]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock19_checked : cutoffBlock19.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffBlock20 : List CutoffRecord := [
  ⟨408114070, 121211, 6, 5, 3640673830609624780636144714190023563265, 37529996894754, [121211]⟩,
  ⟨21052038, 18353, 4, 6, 3640673977657140336254061234422624045057, 37529996894755, [18353]⟩,
  ⟨6516107, 7658, 3, 7, 3640673977657140325188825423091817519106, 37529996894755, [7658]⟩,
  ⟨456127490, 14949999, 700, 4, 3640673959276206632947545545555163746305, 37529996894755, [14949999]⟩,
  ⟨255631890, 2110481, 132, 4, 3640673959276206642979763301609983973377, 37529996894755, [2110481]⟩,
  ⟨498945, 217559, 308, 5, 3640674234904748380692792755987868043265, 37529996894755, [217559]⟩,
  ⟨997890, 17981, 18, 6, 3640674234904754123089968325351775930369, 37529996894754, [17981]⟩,
  ⟨10976790, 3021569, 912, 4, 3640674234911860792266663861388562143233, 37529996894757, [3021569]⟩,
  ⟨7683753, 66527, 24, 5, 3640674234847820364822344612852212439041, 37529996894756, [66527]⟩,
  ⟨864838, 27899, 30, 6, 3640674234840690726060228710108305037313, 37529996894754, [27899]⟩,
  ⟨2162095, 1468936, 999, 4, 99610854133749713692141097064817756162, 37529996894773, [1468936]⟩,
  ⟨102915722, 892737, 88, 4, 3640674234869177712992928188920707944449, 37529996894756, [892737]⟩,
  ⟨64463694, 112405, 14, 5, 3640674234830208442540150003042967623681, 37529996894754, [112405]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffBlock20_checked : cutoffBlock20.all CutoffRecord.check = true := by decide +kernel

noncomputable def cutoffRecords : List CutoffRecord :=
  cutoffBlock00 ++ cutoffBlock01 ++ cutoffBlock02 ++ cutoffBlock03 ++ cutoffBlock04 ++ cutoffBlock05 ++ cutoffBlock06 ++ cutoffBlock07 ++ cutoffBlock08 ++ cutoffBlock09 ++ cutoffBlock10 ++ cutoffBlock11 ++ cutoffBlock12 ++ cutoffBlock13 ++ cutoffBlock14 ++ cutoffBlock15 ++ cutoffBlock16 ++ cutoffBlock17 ++ cutoffBlock18 ++ cutoffBlock19 ++ cutoffBlock20

end S561

/- CutoffData -/

namespace S561

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoffRecords_checked {c : CutoffRecord} (hc : c ∈ cutoffRecords) : c.check = true := by
  change c ∈ (cutoffBlock00 ++ cutoffBlock01 ++ cutoffBlock02 ++ cutoffBlock03 ++ cutoffBlock04 ++ cutoffBlock05 ++ cutoffBlock06 ++ cutoffBlock07 ++ cutoffBlock08 ++ cutoffBlock09 ++ cutoffBlock10 ++ cutoffBlock11 ++ cutoffBlock12 ++ cutoffBlock13 ++ cutoffBlock14 ++ cutoffBlock15 ++ cutoffBlock16 ++ cutoffBlock17 ++ cutoffBlock18 ++ cutoffBlock19 ++ cutoffBlock20) at hc
  simp only [List.mem_append, or_assoc] at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20
  · exact (List.all_eq_true (l := cutoffBlock00) (p := CutoffRecord.check)).mp cutoffBlock00_checked c h0
  · exact (List.all_eq_true (l := cutoffBlock01) (p := CutoffRecord.check)).mp cutoffBlock01_checked c h1
  · exact (List.all_eq_true (l := cutoffBlock02) (p := CutoffRecord.check)).mp cutoffBlock02_checked c h2
  · exact (List.all_eq_true (l := cutoffBlock03) (p := CutoffRecord.check)).mp cutoffBlock03_checked c h3
  · exact (List.all_eq_true (l := cutoffBlock04) (p := CutoffRecord.check)).mp cutoffBlock04_checked c h4
  · exact (List.all_eq_true (l := cutoffBlock05) (p := CutoffRecord.check)).mp cutoffBlock05_checked c h5
  · exact (List.all_eq_true (l := cutoffBlock06) (p := CutoffRecord.check)).mp cutoffBlock06_checked c h6
  · exact (List.all_eq_true (l := cutoffBlock07) (p := CutoffRecord.check)).mp cutoffBlock07_checked c h7
  · exact (List.all_eq_true (l := cutoffBlock08) (p := CutoffRecord.check)).mp cutoffBlock08_checked c h8
  · exact (List.all_eq_true (l := cutoffBlock09) (p := CutoffRecord.check)).mp cutoffBlock09_checked c h9
  · exact (List.all_eq_true (l := cutoffBlock10) (p := CutoffRecord.check)).mp cutoffBlock10_checked c h10
  · exact (List.all_eq_true (l := cutoffBlock11) (p := CutoffRecord.check)).mp cutoffBlock11_checked c h11
  · exact (List.all_eq_true (l := cutoffBlock12) (p := CutoffRecord.check)).mp cutoffBlock12_checked c h12
  · exact (List.all_eq_true (l := cutoffBlock13) (p := CutoffRecord.check)).mp cutoffBlock13_checked c h13
  · exact (List.all_eq_true (l := cutoffBlock14) (p := CutoffRecord.check)).mp cutoffBlock14_checked c h14
  · exact (List.all_eq_true (l := cutoffBlock15) (p := CutoffRecord.check)).mp cutoffBlock15_checked c h15
  · exact (List.all_eq_true (l := cutoffBlock16) (p := CutoffRecord.check)).mp cutoffBlock16_checked c h16
  · exact (List.all_eq_true (l := cutoffBlock17) (p := CutoffRecord.check)).mp cutoffBlock17_checked c h17
  · exact (List.all_eq_true (l := cutoffBlock18) (p := CutoffRecord.check)).mp cutoffBlock18_checked c h18
  · exact (List.all_eq_true (l := cutoffBlock19) (p := CutoffRecord.check)).mp cutoffBlock19_checked c h19
  · exact (List.all_eq_true (l := cutoffBlock20) (p := CutoffRecord.check)).mp cutoffBlock20_checked c h20

/-- All x-coordinates surviving the finite cutoff checks. -/
noncomputable def pellXs : List ℕ := cutoffRecords.flatMap (·.hits)

theorem pell_power_mem_hits {c : CutoffRecord} (hc : c ∈ cutoffRecords)
    (a : Pell.Solution₁ (c.D : ℤ)) (hx : a.x = (c.x : ℤ)) (hy : a.y = (c.y : ℤ))
    (hax : 1 < a.x) (hay : 0 < a.y)
    {e : ℕ} (he : 0 < e) (hs : Smooth37 (2*(a^e).y).toNat) :
    (a^e).x.toNat ∈ c.hits :=
  c.check_sound (cutoffRecords_checked hc) a hx hy hax hay he hs

theorem pell_power_mem_pellXs {c : CutoffRecord} (hc : c ∈ cutoffRecords)
    (a : Pell.Solution₁ (c.D : ℤ)) (hx : a.x = (c.x : ℤ)) (hy : a.y = (c.y : ℤ))
    (hax : 1 < a.x) (hay : 0 < a.y)
    {e : ℕ} (he : 0 < e) (hs : Smooth37 (2*(a^e).y).toNat) :
    (a^e).x.toNat ∈ pellXs := by
  exact List.mem_flatMap.mpr ⟨c, hc, pell_power_mem_hits hc a hx hy hax hay he hs⟩

end S561

/- FundamentalCore -/

namespace S561

/-- Recover a smooth fundamental solution from a norm-one unit, its smooth part,
and a finite continued-fraction certificate. -/
theorem fundamental_eq_of_cert {D X Y Z s fuel : ℕ}
    (a : Pell.Solution₁ (D : ℤ)) (ha : Pell.IsFundamental a)
    (hs : Smooth37 a.y.toNat)
    (hdiv : a.y.toNat ∣ Y)
    (hl : s*s < D) (hu : D < (s+1)*(s+1))
    (hpart : smoothPartCheck Y Z = true)
    (hcf : cfRecoverCheck D s Z (if Y = Z then [(X,Y)] else []) fuel = true) :
    Y = Z ∧ a.x = (X : ℤ) ∧ a.y = (Y : ℤ) := by
  have hxn : (a.x.toNat : ℤ) = a.x := Int.toNat_of_nonneg ha.x_pos.le
  have hyn : (a.y.toNat : ℤ) = a.y := Int.toNat_of_nonneg ha.2.1.le
  have hx : 1 < a.x.toNat := by have := ha.1; omega
  have hy : 0 < a.y.toNat := by have := ha.2.1; omega
  have hn : a.x.toNat*a.x.toNat = D*(a.y.toNat*a.y.toNat)+1 := by
    have hprop := a.prop
    have hz : (a.x.toNat : ℤ)*(a.x.toNat : ℤ) =
        (D : ℤ)*((a.y.toNat : ℤ)*(a.y.toNat : ℤ))+1 := by
      rw [hxn, hyn]
      nlinarith
    exact_mod_cast hz
  have hyZ : a.y.toNat ≤ Z := le_of_smoothPartCheck hy hs hdiv hpart
  have hmem := cfRecoverCheck_sound D s Z (if Y = Z then [(X,Y)] else [])
    fuel hl hu hcf a.x.toNat a.y.toNat hx hy hn hyZ
  have hYZ : Y = Z := by
    by_contra hne
    simp [hne] at hmem
  rw [if_pos hYZ] at hmem
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  refine ⟨hYZ, ?_, ?_⟩ <;> omega

end S561

/- Fundamental -/

namespace S561

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem unitRecords_cutoff :
    (unitRecords.filter (fun r => r.smooth)).map (fun r => (r.D,r.X,r.Y)) =
      cutoffRecords.map (fun c => (c.D,c.x,c.y)) := by
  decide +kernel

/-- Every fundamental solution with a 37-smooth y-coordinate occurs in the
finite table for which the power cutoff certificates were checked. -/
theorem fundamental_mem_cutoff {D : ℕ}
    (hD : D ∈ productDivisors primeList37.reverse)
    (a : Pell.Solution₁ (D : ℤ)) (ha : Pell.IsFundamental a)
    (hs : Smooth37 a.y.toNat) :
    ∃ c ∈ cutoffRecords, D = c.D ∧ a.x = (c.x : ℤ) ∧ a.y = (c.y : ℤ) := by
  have hDne : D ≠ 1 := by
    intro h
    apply ha.d_nonsquare
    rw [h]
    exact ⟨1, by norm_num⟩
  rw [← unitRecords_cover] at hD
  have hmap : D ∈ unitRecords.map (·.D) := by simpa only [List.mem_cons, hDne,
    false_or] using hD
  obtain ⟨r, hr, hrD⟩ := List.mem_map.mp hmap
  subst D
  have hdata : 1 < r.X ∧ 0 < r.Y ∧ r.X*r.X = r.D*(r.Y*r.Y)+1 ∧
      (Nat.sqrt r.D)^2 < r.D ∧ r.D < (Nat.sqrt r.D+1)^2 ∧
      smoothPartCheck r.Y r.Z = true ∧ r.smooth = decide (r.Y = r.Z) := by
    simpa only [UnitRecord.check, decide_eq_true_eq] using unitRecords_checked r hr
  obtain ⟨hX, _, hunit, hl, hu, hpart, hflag⟩ := hdata
  have hcfmem : r.toCFRecord ∈ cfRecords := by
    rw [← unitRecords_cf]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  have hcf := cfRecords_checked r.toCFRecord hcfmem
  change cfRecoverCheck r.D (Nat.sqrt r.D) r.Z
    (if r.smooth then [(r.X,r.Y)] else []) r.fuel = true at hcf
  have hcf' : cfRecoverCheck r.D (Nat.sqrt r.D) r.Z
      (if r.Y = r.Z then [(r.X,r.Y)] else []) r.fuel = true := by
    simpa only [hflag, decide_eq_true_eq] using hcf
  obtain ⟨hYZ, hax, hay⟩ := fundamental_eq_of_cert a ha hs
    (fundamental_y_dvd_unit ha hX hunit)
    (by simpa only [pow_two] using hl) (by simpa only [pow_two] using hu) hpart hcf'
  have hrow : (r.D,r.X,r.Y) ∈
      (unitRecords.filter (fun r => r.smooth)).map (fun r => (r.D,r.X,r.Y)) := by
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hflag, hYZ]⟩, rfl⟩
  rw [unitRecords_cutoff] at hrow
  obtain ⟨c, hc, hceq⟩ := List.mem_map.mp hrow
  simp only [Prod.mk.injEq] at hceq
  obtain ⟨hcD, hcx, hcy⟩ := hceq
  exact ⟨c, hc, hcD.symm, by simpa only [hcx] using hax,
    by simpa only [hcy] using hay⟩

end S561

/- Classification -/

namespace S561

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pellXs_triples_checked :
    pellXs.all (fun x => decide (x % 2 = 1 →
      smooth37Check ((x-1)/2+2) = true → (x-1)/2 ∈ tripleStarts)) = true := by
  decide +kernel

theorem mem_tripleStarts_of_pellX {x : ℕ} (hx : x ∈ pellXs)
    (hodd : x % 2 = 1) (hs : Smooth37 ((x-1)/2+2)) :
    (x-1)/2 ∈ tripleStarts := by
  have hcheck := List.all_eq_true.mp pellXs_triples_checked x hx
  have h : x % 2 = 1 → smooth37Check ((x-1)/2+2) = true →
      (x-1)/2 ∈ tripleStarts := of_decide_eq_true hcheck
  exact h hodd ((smooth37Check_iff (by omega)).mpr hs)

/-- Complete classification of three consecutive positive 37-smooth integers. -/
theorem tripleClassification : TripleClassification := by
  intro t ht hs₀ hs₁ hs₂
  obtain ⟨D, hD, a, ha, has, e, he, hxe, hye⟩ :=
    smooth_pair_fundamental ht hs₀ hs₁
  obtain ⟨c, hc, rfl, hax, hay⟩ := fundamental_mem_cutoff hD a ha has
  have hs : Smooth37 (2*(a^e).y).toNat :=
    (smooth37_iff_primeFactors (double_y_ne_zero a ha.1 ha.2.1 he)).mpr hye
  have hmem := pell_power_mem_pellXs hc a hax hay ha.1 ha.2.1 he hs
  have hxt : (a^e).x.toNat = 2*t+1 := by rw [hxe]; omega
  rw [hxt] at hmem
  have hback : (2*t+1-1)/2 = t := by omega
  have htmem := mem_tripleStarts_of_pellX hmem (by omega) (by simpa only [hback] using hs₂)
  simpa only [hback] using htmem

end S561

/- Wrapper -/

namespace S561

theorem target_of_boundedSeparation (blocks : BoundedSeparation) :
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R2.H1 := by
  apply boundedPellStep_of_blocks _ blocks
  intro D a hax hay S hS
  exact OMA.R_Erdos931_erdos_931_variants_exists_prime_R2.exists_index_certificate a hax hay S hS

end S561


theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_exists_prime_R2.H1 :=
  S561.target_of_boundedSeparation
    (S561.boundedSeparation_of_tripleClassification S561.tripleClassification)
