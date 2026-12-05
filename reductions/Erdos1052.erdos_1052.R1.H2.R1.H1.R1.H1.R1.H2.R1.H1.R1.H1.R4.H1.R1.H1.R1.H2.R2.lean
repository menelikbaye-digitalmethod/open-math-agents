import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1
import Mathlib

/-!
# Mersenne counts and ordinary prime chains at exponent eleven

Cancel the six forced primes and write the remaining Euler product as a rational
number strictly below 6561/4096. If the exponent of two is unbounded, membership
of every fixed prime stabilizes along a subsequence. The relative error through
2^T is at most (2M+17)/2^T, where M counts the eligible Mersenne primes
of exponent at most T+1. Each nonterminal uses a different smaller child.
A charged terminal consumes one of seven remaining factors of three.

If the persistent Mersenne primes are finite, the limiting support contains
an infinite chain of primes whose successors have the form 2^s times the
preceding prime minus one. Eventually the primes are one modulo three.
Reduction modulo five leaves two possible tails. In residue one modulo fifteen,
the exponent s is one modulo four and exceeds one arbitrarily late. In residue
thirteen it is three modulo four, and every five edges include an exponent
congruent to seven or eleven modulo twelve, hence a multiplier at least 128. The three hypotheses address these two
chains and the case of infinitely many Mersenne primes. Each finite prime
pattern must be attainable in the reduced integer balance.

The six-prime cancellation comes from project PRs 35627 and 42323 and the
seven-unit budget from commit 72c0a0deb1. The prefix compactness and forest
arguments adapt Sean Trantalis's exponent-four proof in commit c5fbf09cb1.
The orbit argument adapts the three-free forest proof in branch H3.R1.H4.R4.H2.R3.
The constant-jump argument follows the project reduction for ordinary
multipliers two and eight in branch R2.H2.R1.H3.R1.H2.R1.H2.R1.
-/
-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.H1.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.H1.R1.H1.R1.H2
-- Credit: @davidiach

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1_H2_R2

open Finset
open scoped Classical

/-- Exclude infinitely many persistent Mersenne primes in the normalized abundance window. -/
def H1 : Prop :=
  ¬ ∃ U : Set ℕ, U.Infinite ∧
    (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) ∧
    (∀ T : ℕ,
      let W := (range (2^T + 1)).filter (· ∈ U)
      let M := ((Icc 2 (T + 1)).filter fun k : ℕ => (2^k - 1).Prime ∧ 3 < 2^k - 1 ∧ 2^k - 1 ≠ 7).card
      let g : ℚ := 1 - (∏ p ∈ W, (1 + 1 / (p : ℚ))) / (6561 / 4096)
      0 < g ∧ g ≤ (2 * (M : ℚ) + 17) / 2^T) ∧
    (∀ B : ℕ, ∃ a : ℕ, ∃ P : Finset ℕ, B < a ∧ a % 8 = 1 ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) ∧
      (2^a + 1) * 8192 * (∏ p ∈ P, (p + 1)) = 2^(a+1) * 6561 * (∏ p ∈ P, p) ∧
      ∀ p ≤ B, (p ∈ P ↔ p ∈ U)) ∧
    ({p | p ∈ U ∧ ∃ k : ℕ, p + 1 = 2^k} : Set ℕ).Infinite

/-- Exclude a prime chain in residue one modulo fifteen with arbitrarily late multipliers at least thirty-two. -/
def H2 : Prop :=
  ¬ ∃ U : Set ℕ, U.Infinite ∧
    (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) ∧
    (∀ T : ℕ,
      let W := (range (2^T + 1)).filter (· ∈ U)
      let M := ((Icc 2 (T + 1)).filter fun k : ℕ => (2^k - 1).Prime ∧ 3 < 2^k - 1 ∧ 2^k - 1 ≠ 7).card
      let g : ℚ := 1 - (∏ p ∈ W, (1 + 1 / (p : ℚ))) / (6561 / 4096)
      0 < g ∧ g ≤ (2 * (M : ℚ) + 17) / 2^T) ∧
    (∀ B : ℕ, ∃ a : ℕ, ∃ P : Finset ℕ, B < a ∧ a % 8 = 1 ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) ∧
      (2^a + 1) * 8192 * (∏ p ∈ P, (p + 1)) = 2^(a+1) * 6561 * (∏ p ∈ P, p) ∧
      ∀ p ≤ B, (p ∈ P ↔ p ∈ U)) ∧
    (∃ (f s : ℕ → ℕ), StrictMono f ∧ (∀ i, f i ∈ U) ∧
      (∀ i, f (i+1) + 1 = 2^(s i) * f i) ∧
      (∀ i, f i % 15 = 1 ∧ s i % 4 = 1) ∧ ∀ N, ∃ i ≥ N, 5 ≤ s i)

/-- Exclude a prime chain in residue thirteen modulo fifteen with a multiplier at least 128 every five steps. -/
def H3 : Prop :=
  ¬ ∃ U : Set ℕ, U.Infinite ∧
    (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) ∧
    (∀ T : ℕ,
      let W := (range (2^T + 1)).filter (· ∈ U)
      let M := ((Icc 2 (T + 1)).filter fun k : ℕ => (2^k - 1).Prime ∧ 3 < 2^k - 1 ∧ 2^k - 1 ≠ 7).card
      let g : ℚ := 1 - (∏ p ∈ W, (1 + 1 / (p : ℚ))) / (6561 / 4096)
      0 < g ∧ g ≤ (2 * (M : ℚ) + 17) / 2^T) ∧
    (∀ B : ℕ, ∃ a : ℕ, ∃ P : Finset ℕ, B < a ∧ a % 8 = 1 ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) ∧
      (2^a + 1) * 8192 * (∏ p ∈ P, (p + 1)) = 2^(a+1) * 6561 * (∏ p ∈ P, p) ∧
      ∀ p ≤ B, (p ∈ P ↔ p ∈ U)) ∧
    (∃ (f s : ℕ → ℕ), StrictMono f ∧ (∀ i, f i ∈ U) ∧
      (∀ i, f (i+1) + 1 = 2^(s i) * f i) ∧
      (∀ i, f i % 15 = 13 ∧ s i % 4 = 3) ∧ ∀ N : ℕ, ∃ i : ℕ, (N ≤ i) ∧ (i < N + 5) ∧ (s i % 12 = 7 ∨ s i % 12 = 11))

open Finset Filter
open scoped Classical Topology
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_of_no_odd_prime two_mul_le kernel_balance_one prime_dvd_prime_pow three_dvd_two_pow_add_one)
/-- Prime divisors of the kernel and their successors force six fixed primes. -/
theorem forced_fixed {P : Finset ℕ}
    (step : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (seed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      c ∣ 1+3^11 → c ∈ P) :
    ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  have h67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := step 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := step 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := step 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  have h17 := step 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  simp [Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]

/-- Strip the arithmetic contribution of the six forced primes from the balance. -/
theorem strip_eleven {a : ℕ} {P : Finset ℕ}
    (hF : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P)
    (hbal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P,p)) :
    (2^a+1)*8192*(∏ p ∈ P \ {7,17,67,83,331,661}, (p+1)) =
      2^(a+1)*6561*(∏ p ∈ P \ {7,17,67,83,331,661},p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at hbal
  have hnum : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), (p+1)) = 180778493952 := by decide
  have hden : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), p) = 144786913369 := by decide
  rw [hnum,hden] at hbal
  nlinarith only [hbal]

theorem budget {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 3) (ha : a % 2 = 1)
    (E : (2^a+1)*8192*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^8*(∏ p ∈ P, p)) :
    (∑ p ∈ P,(p+1).factorization 3) ≤ 7 := by
  have hp0 (p : ℕ) (h : p ∈ P) : p ≠ 0 := (hP p h).1.ne_zero
  have hq0 (p : ℕ) (_ : p ∈ P) : p+1 ≠ 0 := by omega
  have hz : ∑ p ∈ P, p.factorization 3 = 0 := sum_eq_zero (fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (hP p hp).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd).symm))
  have h2 : (2^(a+1) : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (by decide : ¬ 3 ∣ 2)
      (Nat.prime_three.dvd_of_dvd_pow hd))
  have h8192 : (8192 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hv := congrArg (fun m : ℕ => m.factorization 3) E
  change ((2^a+1)*8192*(∏ p ∈ P,(p+1)) : ℕ).factorization 3 =
    (2^(a+1)*3^8*(∏ p ∈ P,p) : ℕ).factorization 3 at hv
  rw [Nat.factorization_mul (by positivity : (2^a+1)*8192 ≠ (0 : ℕ))
      (prod_ne_zero_iff.mpr hq0),
    Nat.factorization_mul (by positivity : 2^(a+1)*3^8 ≠ (0 : ℕ))
      (prod_ne_zero_iff.mpr hp0),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_mul (by positivity : (2^a+1 : ℕ) ≠ 0) (by decide : (8192 : ℕ) ≠ 0),
    Nat.factorization_mul (by positivity : (2^(a+1) : ℕ) ≠ 0) (by decide : (3^8 : ℕ) ≠ 0),
    Finsupp.add_apply, Finsupp.add_apply, h8192, h2, Nat.factorization_pow_self Nat.prime_three,
    Nat.factorization_prod_apply hp0, Nat.factorization_prod_apply hq0, hz] at hv
  have hv3 := Nat.prime_three.factorization_pos_of_dvd
    (by positivity : (2^a+1 : ℕ) ≠ 0) (three_dvd_two_pow_add_one ha)
  omega


theorem normalized {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) :
    ∃ R : Finset ℕ, (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7,17,67,83,331,661}:Finset ℕ)) ∧
    (2^(padicValNat 2 n)+1)*8192*(∏ p ∈ R,(p+1)) = 2^(padicValNat 2 n+1)*3^8*(∏ p ∈ R,p) := by
  let a := padicValNat 2 n
  let F : Finset ℕ := {7,17,67,83,331,661}
  let P : Finset ℕ := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ F
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((uniq r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP, bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*(1+3^11)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^11*(∏ p ∈ P,p) at bal
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) bal
  have hf : F ⊆ P := forced_fixed child seed
  have E : (2^a+1)*8192*(∏ p ∈ R,(p+1)) = 2^(a+1)*3^8*(∏ p ∈ R,p) :=
    strip_eleven hf bal
  have np (p : ℕ) (hp : p ∈ R) : p ∈ n.primeFactors :=
    mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp hp).1).1
  have nr (p : ℕ) (hp : p ∈ R) : p ≠ 3 :=
    fun h => (mem_filter.mp (mem_sdiff.mp hp).1).2 (mem_singleton.mpr h)
  have pr (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 := hP p (mem_sdiff.mp hp).1
  exact ⟨R, fun p hp => ⟨(pr p hp).1,(pr p hp).2,nr p hp,(mem_sdiff.mp hp).2⟩, E⟩

theorem diagonal (P : ℕ → Finset ℕ) :
    ∃ (U : Set ℕ) (f : ℕ → ℕ), StrictMono f ∧
      ∀ B : ℕ, ∀ᶠ i in atTop, ∀p≤B, (p∈P (f i) ↔ p∈U) := by
  classical
  let chars : ℕ → (ℕ → Bool) := fun i p => decide (p∈P i)
  obtain ⟨v,f,mono,lim⟩ := SeqCompactSpace.tendsto_subseq chars
  let U : Set ℕ := {p | v p=true}
  refine ⟨U,f,mono,?_⟩
  have point (p : ℕ) : ∀ᶠ i in atTop, (p∈P (f i) ↔ p∈U) := by
    have coord := tendsto_pi_nhds.mp lim p
    have eq : ∀ᶠ i in atTop, (chars (f i) p) ∈ ({v p}:Set Bool) := coord ((isOpen_discrete ({v p}:Set Bool)).mem_nhds (by simp))
    filter_upwards [eq] with i h
    change decide (p∈P (f i))=v p at h
    change p∈P (f i) ↔ v p=true
    rw [←h]; simp
  intro B
  have h := (eventually_all_finset (range (B+1))).mpr (fun p _ => point p)
  filter_upwards [h] with i hi p hp
  exact hi p (mem_range.mpr (by omega))

open Finset Filter
open scoped Classical Topology
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_of_no_odd_prime two_mul_le prime_dvd_prime_pow)
/-- Uniform relative error in the partial product through size 2^T. -/
theorem window {P : Finset ℕ} {a T : ℕ} (hP:∀p∈P,p.Prime ∧ p≠2) (h3:3∉P) (h7:7∉P) (ho:a%2=1)
    (bal:(2^a+1)*8192*(∏t∈P,(t+1))=2^(a+1)*6561*(∏t∈P,t)) (large:T≤a) :
    let A:ℚ := ∏p∈P.filter (·≤2^T),(1+1/(p:ℚ))
    0<1-A/(6561/4096) ∧ 1-A/(6561/4096)≤(2*((((Icc 2 (T+1)).filter fun k : ℕ => (2^k-1).Prime ∧ 3<2^k-1 ∧ 2^k-1≠7).card:ℚ))+17)/2^T := by
  classical
  let Balance (a : ℕ) (P : Finset ℕ) :=
    (2^a+1)*8192*(∏ t∈P,(t+1)) = 2^(a+1)*6561*(∏ t∈P,t)
  let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))
  have full_abundance {a : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (bal : Balance a P) :
      ((2:ℚ)^a+1)*4096*abundance P=(2:ℚ)^a*6561 := by
    have pos : 0<∏p∈P,(p:ℚ) := prod_pos (fun p m => by exact_mod_cast (hP p m).1.pos)
    have h := congrArg (Nat.cast : ℕ → ℚ) bal
    change (↑((2^a+1)*8192*(∏p∈P,(p+1))) : ℚ) = ↑(2^(a+1)*6561*(∏p∈P,p)) at h
    push_cast at h
    have e : abundance P = (∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
      rw [←prod_div_distrib]
      apply prod_congr rfl; intro p m
      have pn : (p:ℚ)≠0 := by exact_mod_cast (hP p m).1.ne_zero
      field_simp
    rw [e]; field_simp
    rw [pow_succ] at h
    linarith
  let census (t : ℕ) := ((Icc 2 (t+1)).filter fun k => (2^k-1).Prime ∧ 3<2^k-1 ∧ 2^k-1≠7).card
  let shell (P : Finset ℕ) (t : ℕ) := P.filter fun p => 2^t<p ∧ p≤2^(t+1)

  have shell_count {a : ℕ} {P : Finset ℕ} (hP:∀p∈P,p.Prime ∧ p≠2) (h3:3∉P) (h7:7∉P) (ho:a%2=1)
      (bal:Balance a P) (t : ℕ) :
      (shell P t).card ≤ census t+7 := by
    classical
    let S:=P.filter fun p => p≤2^(t+1)
    let A:=P.filter fun p => p≤2^t
    let L:=S.filter fun p => ¬∃c∈P,c∣p+1
    let C:=L.filter fun p => 3∣p+1
    -- Each nonleaf injects into the preceding prefix through a smaller prime child.
    let M:=L\C
    let I:=S\L
    have sP:S⊆P:=filter_subset _ _
    have lS:L⊆S:=filter_subset _ _
    have cL:C⊆L:=filter_subset _ _
    have mL:M⊆L:=sdiff_subset
    have iS:I⊆S:=sdiff_subset
    have aS:A⊆S := by
      intro p m; obtain ⟨h,b⟩:=mem_filter.mp m
      exact mem_filter.mpr ⟨h,b.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))⟩
    have f:=facts (m:=a) (K':=8192) hP (prime_dvd_prime_pow (e:=8) Nat.prime_three) bal
    have sel (p : ℕ) (m:p∈I) : ∃c∈P,c∣p+1 := by
      by_contra ne; exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨iS m,ne⟩)
    choose child mem hit using sel
    let g:=fun p => if m:p∈I then child p m else 0
    have prop {p} (m:p∈I) : g p∈P ∧ g p∣p+1 := by simpa [g,m] using And.intro (mem p m) (hit p m)
    have parents:I.card≤A.card := by
      apply card_le_card_of_injOn g
      · intro p m
        have pr:=hP p (sP (iS m))
        have ch:=prop m
        have cp:=hP _ ch.1
        have le:=two_mul_le cp.1 cp.2 pr.1 pr.2 ch.2
        have top := (mem_filter.mp (iS m)).2
        rw [pow_succ] at top
        exact mem_filter.mpr ⟨ch.1,by omega⟩
      · intro p pm r rm eq
        have ch:=prop pm
        have cp:=hP _ ch.1
        exact f.2.2.1 _ cp.1 cp.2 (fun h => h3 ((mem_singleton.mp h) ▸ ch.1))
          _ (sP (iS pm)) _ (sP (iS rm)) ch.2 (eq ▸ (prop rm).2)
    have bud := budget (fun p pm => ⟨(hP p pm).1,fun e => h3 (e ▸ pm)⟩) ho bal
    have c7:C.card≤7 := le_trans (b:=∑ p ∈ C,(p+1).factorization 3) (by
      calc C.card = ∑ _p ∈ C, 1 := by simp
           _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd
             (Nat.succ_ne_zero _) (mem_filter.mp hp).2)
      ((sum_le_sum_of_subset_of_nonneg (cL.trans (lS.trans sP)) (fun _ _ _ => Nat.zero_le _)).trans bud)
    have pure (p:ℕ) (m:p∈M) : ∃k:ℕ,p+1=2^k := two_pow_of_no_odd_prime (by
      intro c pc c2 d
      have lm:=mL m
      have c3 : c∉({3}:Finset ℕ) := by
        intro s; have hd : 3∣p+1 := (mem_singleton.mp s) ▸ d
        exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨lm,hd⟩)
      have cm:=f.1 c pc c2 c3 p (sP (lS lm)) d
      exact (mem_filter.mp lm).2 ⟨c,cm,d⟩)
    choose expo powers using pure
    let k:=fun p => if m:p∈M then expo p m else 0
    have eq {p} (m:p∈M):p+1=2^(k p) := by simpa [k,m] using powers p m
    have mcard:M.card≤census t := by
      have card:M.card≤((Icc 2 (t+1)).filter fun j => (2^j-1).Prime ∧ 3<2^j-1 ∧ 2^j-1≠7).card := by
        apply card_le_card_of_injOn k
        · intro p m
          have pm:=sP (lS (mL m))
          have top:=(mem_filter.mp (lS (mL m))).2
          have p2:=(hP p pm).1.two_le
          have e:=eq m
          have lb:2≤k p := by by_contra! low; interval_cases h:k p <;> simp at e <;> omega
          have a : 1<2^(t+1) := Nat.one_lt_pow (by omega) (by decide)
          have ub:k p≤t+1 := by
            by_contra! bad
            have hi := Nat.pow_le_pow_right (by decide : 0<2) (show (t+1)+1≤k p by omega)
            rw [pow_succ (2:ℕ) (t+1),←e] at hi; omega
          have val : 2^(k p)-1=p := by omega
          have p3:p≠3 := fun z => h3 (z ▸ pm)
          have p7:p≠7 := fun z => h7 (z ▸ pm)
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨lb,ub⟩,?_⟩
          rw [val]
          exact ⟨(hP p pm).1,by have := (hP p pm).2; omega,p7⟩
        · intro p pm r rm e; have v:=eq pm; rw [e,←eq rm] at v; omega
      exact card
    have a1 := card_sdiff_add_card_eq_card aS
    have a2 := card_sdiff_add_card_eq_card lS
    have a3 := card_sdiff_add_card_eq_card cL
    have sh:S\A=shell P t := by ext p; simp [S,A,shell]; tauto
    rw [sh] at a1
    change I.card+L.card=S.card at a2
    change M.card+C.card=L.card at a3
    omega
  have census_next (t : ℕ) : census (t+1) ≤ census t+1 := by
    let pred := fun k : ℕ => (2^k-1).Prime ∧ 3<2^k-1 ∧ 2^k-1≠7
    have sub : (Icc 2 (t+1+1)).filter pred ⊆ insert (t+2) ((Icc 2 (t+1)).filter pred) := by
      intro k hk
      obtain ⟨hi,hp⟩ := mem_filter.mp hk
      obtain ⟨lo,up⟩ := mem_Icc.mp hi
      by_cases h : k=t+2
      · exact h ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,hp⟩)
    exact (card_le_card sub).trans (card_insert_le ..)
  let sizePot (t : ℕ) : ℚ := (2*(census t:ℚ)+16)/2^t

  have first_shell (P : Finset ℕ) (t : ℕ) (bound : (shell P t).card≤census t+7) :
      (∑p∈shell P t,1/(p:ℚ)) ≤ ((census t:ℚ)+7)/2^t := calc
    _ ≤ ∑_p∈shell P t,1/(2:ℚ)^t := by
      apply sum_le_sum; intro p m
      have le : 2^t≤p := (mem_filter.mp m).2.1.le
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]; rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)

  have size_tail (P : Finset ℕ) (T : ℕ) (bound : ∀t,(shell P t).card≤census t+7) :
      (∑p∈P.filter (fun p => 2^T<p),1/(p:ℚ)) ≤ (2*(census T:ℚ)+16)/2^T := by
    have aux (N t : ℕ) : (∀p∈P,p≤2^(t+N)) →
        (∑p∈P.filter (fun p => 2^t<p),1/(p:ℚ)) ≤ sizePot t := by
      induction N generalizing t with
      | zero =>
        intro h
        have e : P.filter (fun p => 2^t<p)=∅ := eq_empty_iff_forall_notMem.mpr (by
          intro p m; obtain ⟨pm,hi⟩:=mem_filter.mp m; have:=h p pm; simp at this; omega)
        rw [e,sum_empty]; unfold sizePot; positivity
      | succ N ih =>
        intro h
        have next:=ih (t+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
        have subset : P.filter (fun p => 2^(t+1)<p) ⊆ P.filter (fun p => 2^t<p) := by
          intro p m; obtain ⟨pm,lt⟩:=mem_filter.mp m
          exact mem_filter.mpr ⟨pm,(Nat.pow_le_pow_right (by decide) (Nat.le_succ t)).trans_lt lt⟩
        have diff : P.filter (fun p => 2^t<p) \ P.filter (fun p => 2^(t+1)<p) = shell P t := by
          ext p; simp [shell]; tauto
        have e:=sum_sdiff (f:=fun p:ℕ => 1/(p:ℚ)) subset
        rw [diff] at e
        have s:=first_shell P t (bound t)
        have iden : ((census t:ℚ)+7)/2^t+sizePot (t+1) ≤ sizePot t := by
          have diff : (census (t+1):ℚ) ≤ (census t:ℚ)+1 := by exact_mod_cast census_next t
          unfold sizePot
          rw [pow_succ]
          field_simp
          linarith
        linarith
    apply aux (P.sup id) T
    intro p m
    have le : p≤P.sup id := le_sup (f:=id) m
    exact le.trans ((by omega : P.sup id≤T+P.sup id).trans (Nat.le_of_lt (Nat.lt_two_pow_self)))
  have lost (H : Finset ℕ) :
      abundance H*(1-(∑p∈H,1/(p:ℚ))) ≤ 1 := by
    classical
    induction H using Finset.induction_on with
    | empty => simp [abundance]
    | @insert p H m ih =>
      rw [sum_insert m]
      have prod : abundance (insert p H)=(1+1/(p:ℚ))*abundance H := prod_insert m
      rw [prod]
      have x : 0≤1/(p:ℚ) := by positivity
      have y : 0≤∑p∈H,1/(p:ℚ) := sum_nonneg fun _ _ => by positivity
      have h : 0≤abundance H := prod_nonneg fun _ _ => by positivity
      nlinarith [mul_nonneg h (mul_nonneg x (add_nonneg x y))]
  let L:=P.filter (·≤2^T)
  let H:=P.filter (fun p => 2^T<p)
  let s:=∑p∈H,1/(p:ℚ)
  have diff : P\L=H := by ext p; simp [L,H]; tauto
  have split : abundance H*abundance L=abundance P := by rw [←diff]; exact prod_sdiff (filter_subset _ _)
  have hs:=lost H
  change abundance H*(1-s)≤1 at hs
  have one (U:Finset ℕ):1≤abundance U := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity : 0≤1/(p:ℚ)))
  have a1:=one P
  have a2:=one L
  have a3:=one H
  have pp:0<(2:ℚ)^a := by positivity
  have eq:=full_abundance hP bal
  have total:abundance P<6561/4096 := by
    by_contra! hc
    nlinarith [mul_nonneg pp.le (show 0≤4096*abundance P-6561 by linarith)]
  have lower:abundance L≤abundance P := by rw [←split]; nlinarith [mul_nonneg (sub_nonneg.mpr a3) (show 0≤abundance L by linarith)]
  have err:abundance P*(1-s)≤abundance L := by
    have z:=mul_le_mul_of_nonneg_right hs (show 0≤abundance L by linarith)
    nlinarith [show abundance P*s=abundance H*abundance L*s by rw [split]]
  have exactR : 1-abundance P/(6561/4096)=1/((2:ℚ)^a+1) := by
    apply (eq_div_iff (by positivity : (2:ℚ)^a+1≠0)).mpr; linarith
  have budget := size_tail P T (fun t => shell_count hP h3 h7 ho bal t)
  change s≤_ at budget
  have b : 1/((2:ℚ)^a+1)≤1/(2:ℚ)^T := one_div_le_one_div_of_le (by positivity)
    (by linarith [pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) large])
  have sn:0 ≤ s := sum_nonneg (fun _ _ => by positivity)
  change 0<1-abundance L/(6561/4096) ∧ _
  refine ⟨by linarith,?_⟩
  change 1-abundance L/(6561/4096)≤_
  have sum:(2*(census T:ℚ)+17)/2^T=(2*(census T:ℚ)+16)/2^T+1/2^T := by ring
  rw [sum]
  linarith [mul_nonneg (sub_nonneg.mpr total.le) sn]

theorem decays (gap:ℚ) (pos:0<gap) (B:ℕ) :
    ∃ T:ℕ, B≤2^T ∧ (2*(T:ℚ)+17)/2^T<gap := by
  obtain ⟨n,hn⟩:=exists_nat_gt (1/gap)
  let T:=max 12 (max n B)
  have t10:12≤T:=le_max_left _ _
  have nt:n≤T:=(le_max_left _ _).trans (le_max_right _ _)
  have bt:B≤T:=(le_max_right _ _).trans (le_max_right _ _)
  have bound (t:ℕ) (ht:12≤t) : (2*t+17)*(t+1)≤2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; nlinarith
  refine ⟨T,bt.trans (Nat.lt_two_pow_self.le),?_⟩
  have tpos : (0:ℚ)<(T:ℚ)+1 := by positivity
  have bp : (2*(T:ℚ)+17)*((T:ℚ)+1)≤2^T := by exact_mod_cast bound T t10
  have aux : (2*(T:ℚ)+17)/2^T≤1/((T:ℚ)+1) := (div_le_div_iff₀ (by positivity) tpos).mpr (by linarith)
  apply aux.trans_lt
  have nreal:(n:ℚ)≤T:=by exact_mod_cast nt
  rw [div_lt_iff₀ pos] at hn
  exact (div_lt_iff₀ tpos).mpr (by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr nreal)])

open Finset Filter
open scoped Classical Topology
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime two_mul_le)
/-- Isolated odd primes and branching can occur only finitely often when Mersenne leaves are finite. -/
theorem forest {U:Set ℕ} (pr:∀p∈U,p.Prime ∧ p≠2 ∧ p≠3)
    (f3:({p | p∈U ∧ 3∣p+1}:Set ℕ).Finite)
    (cl:∀{p c:ℕ},p∈U → c.Prime → c≠2 → c≠3 → c∣p+1 → c∈U ∧ ¬c*c∣p+1)
    (un:∀{c p r:ℕ},c∈U → p∈U → r∈U → c∣p+1 → c∣r+1 → p=r)
    (fm:({p | p∈U ∧ ∃k:ℕ,p+1=2^k}:Set ℕ).Finite) :
    ∃ E:Finset ℕ,∀p∈U,p∉E → ∃c∈U,∃k:ℕ,0<k ∧ p+1=2^k*c := by
  classical
  let cut (A:Set ℕ) (B:ℕ) := (range (B+1)).filter (·∈A)
  let mersenne (U:Set ℕ) : Set ℕ := {p | p∈U ∧ ∃ k:ℕ,p+1=2^k}
  let leaves (U:Set ℕ) : Set ℕ := {p | p∈U ∧ ¬∃c∈U,c∣p+1}
  let branches (U:Set ℕ) : Set ℕ := {p | p∈U ∧ ∃c∈U,∃d∈U,c≠d ∧ c∣p+1 ∧ d∣p+1}
  let charged (U:Set ℕ) : Set ℕ := {p | p∈U ∧ 3∣p+1}
  have finite_leaves (hm:(mersenne U).Finite) : (leaves U).Finite := by
    apply (hm.union (f3)).subset
    rintro p ⟨pm,empty⟩
    by_cases d:3∣p+1
    · exact Or.inr ⟨pm,d⟩
    apply Or.inl
    refine ⟨pm,two_pow_of_no_odd_prime ?_⟩
    intro c pc c2 hit
    have c3:c≠3:=fun e => d (e ▸ hit)
    exact empty ⟨c,(cl pm pc c2 c3 hit).1,hit⟩

  have cut_mem {U:Set ℕ} {p B:ℕ} : p∈cut U B ↔ p∈U ∧ p≤B := by
    classical
    simp only [cut,mem_filter,mem_range,Nat.lt_succ_iff]; tauto

  -- One child for every nonleaf and an extra child for every branch fit in the prefix.
  have branch_budget (B:ℕ) :
      (cut (branches U) B).card ≤ (cut (leaves U) B).card := by
    classical
    let S:=cut U B
    let L:=cut (leaves U) B
    let I:=S\L
    let J:=cut (branches U) B
    have ls:L⊆S :=fun p m => cut_mem.mpr ⟨(cut_mem.mp m).1.1,(cut_mem.mp m).2⟩
    have get (p:ℕ) (pm:p∈I) : ∃c∈U,c∣p+1 := by
      obtain ⟨s,l⟩:=mem_sdiff.mp pm
      obtain ⟨u,b⟩:=cut_mem.mp s
      by_contra no; exact l (cut_mem.mpr ⟨⟨u,no⟩,b⟩)
    choose child valid divides using get
    let g:=fun p => if h:p∈I then child p h else 0
    have gh {p:ℕ} (m:p∈I) : g p∈U ∧ g p∣p+1 := by simpa [g,m] using And.intro (valid p m) (divides p m)
    have ji:J⊆I := by
      intro p m
      obtain ⟨⟨pm,c,cm,d,dm,_,dvd,_⟩,b⟩:=cut_mem.mp m
      exact mem_sdiff.mpr ⟨cut_mem.mpr ⟨pm,b⟩,fun l => (cut_mem.mp l).1.2 ⟨c,cm,dvd⟩⟩
    have other (p:ℕ) (m:p∈J) : ∃d∈U,d∣p+1 ∧ d≠g p := by
      obtain ⟨⟨_,c,cm,d,dm,ne,h,k⟩,_⟩:=cut_mem.mp m
      by_cases eq:c=g p
      · exact ⟨d,dm,k,fun ed => ne (eq.trans ed.symm)⟩
      · exact ⟨c,cm,h,eq⟩
    choose extra val oth using other
    let h:=fun p => if m:p∈J then extra p m else 0
    have hh {p:ℕ} (m:p∈J) : h p∈U ∧ h p∣p+1 ∧ h p≠g p := by simpa [h,m] using And.intro (val p m) (oth p m)
    have into {p c:ℕ} (m:p∈I) (u:c∈U) (d:c∣p+1) : c∈S := by
      obtain ⟨pm,b⟩:=cut_mem.mp (mem_sdiff.mp m).1
      have cp:=pr c u
      have pp:=pr p pm
      have a:=two_mul_le cp.1 cp.2.1 pp.1 pp.2.1 d
      exact cut_mem.mpr ⟨u,by omega⟩
    have A:I.image g⊆S := by
      intro c m; obtain ⟨p,pm,rfl⟩:=mem_image.mp m
      exact into pm (gh pm).1 (gh pm).2
    have E:J.image h⊆S := by
      intro c m; obtain ⟨p,pm,rfl⟩:=mem_image.mp m
      exact into (ji pm) (hh pm).1 (hh pm).2.1
    have ps {p:ℕ} (m:p∈I):p∈U:=(cut_mem.mp (mem_sdiff.mp m).1).1
    have gi:Set.InjOn g (I:Set ℕ):=by
      intro p pm r rm eq
      exact un (gh pm).1 (ps pm) (ps rm) (gh pm).2 (eq ▸ (gh rm).2)
    have hi:Set.InjOn h (J:Set ℕ):=by
      intro p pm r rm eq
      exact un (hh pm).1 (ps (ji pm)) (ps (ji rm)) (hh pm).2.1 (eq ▸ (hh rm).2.1)
    have dis:Disjoint (I.image g) (J.image h):=by
      apply disjoint_left.mpr
      intro c a b
      obtain ⟨p,pm,rfl⟩:=mem_image.mp a
      obtain ⟨r,rm,eq⟩:=mem_image.mp b
      have pr:=un (gh pm).1 (ps pm) (ps (ji rm)) (gh pm).2 (eq ▸ (hh rm).2.1)
      subst r; exact (hh rm).2.2 eq
    have count := card_le_card (union_subset A E)
    rw [card_union_of_disjoint dis,card_image_of_injOn gi,card_image_of_injOn hi] at count
    have sum:=card_sdiff_add_card_eq_card ls
    change I.card+L.card=S.card at sum
    change J.card≤L.card
    omega

  have finite_branches (fl:(leaves U).Finite) : (branches U).Finite := by
    classical
    by_contra inf
    obtain ⟨S,sub,sz⟩:=Set.Infinite.exists_subset_card_eq inf (fl.toFinset.card+1)
    let B:=S.sup id
    have a:S⊆cut (branches U) B:=fun p m => cut_mem.mpr ⟨sub m,le_sup (f:=id) m⟩
    have b:cut (leaves U) B⊆fl.toFinset:=fun p m => fl.mem_toFinset.mpr (cut_mem.mp m).1
    have bad:=(card_le_card a).trans ((branch_budget B).trans (card_le_card b))
    omega
  have fl:=finite_leaves fm
  have fe:=(fl.union (finite_branches fl)).union (f3)
  refine ⟨fe.toFinset,?_⟩
  intro p pm exc
  have outside := fun h => exc (fe.mem_toFinset.mpr h)
  have noLeaf:p∉leaves U:=fun h => outside (Or.inl (Or.inl h))
  have noBranch:p∉branches U:=fun h => outside (Or.inl (Or.inr h))
  have noThree:¬3∣p+1:=fun h => outside (Or.inr ⟨pm,h⟩)
  have has : ∃c∈U,c∣p+1:=by by_contra no; exact noLeaf ⟨pm,no⟩
  obtain ⟨c,cm,hit⟩:=has
  obtain ⟨pc,c2,c3⟩:=pr c cm
  obtain ⟨v,hv⟩:=hit
  obtain ⟨k,ek⟩ : ∃ k:ℕ,v=2^k := two_pow_of_no_odd_prime (by
    intro d pd d2 hd
    have dh:d∣p+1:=hv ▸ dvd_mul_of_dvd_right hd c
    have d3:d≠3:=fun e => noThree (e ▸ dh)
    by_cases eq:d=c
    · subst d
      exact (cl pm pc c2 c3 (hv ▸ dvd_mul_right c v)).2 (hv ▸ mul_dvd_mul_left c hd)
    · exact noBranch ⟨pm,d,(cl pm pd d2 d3 dh).1,c,cm,eq,dh,hv ▸ dvd_mul_right c v⟩)
  have eq:p+1=2^k*c:=by rw [hv,ek,mul_comm]
  refine ⟨c,cm,k,?_,eq⟩
  by_contra! zero
  have z:k=0:=by omega
  rw [z,pow_zero,one_mul] at eq
  have pp:=pr p pm
  have le:=two_mul_le pc c2 pp.1 pp.2.1 (hv ▸ dvd_mul_right c v)
  omega

open Finset Filter
open scoped Classical Topology
theorem infinite_pure_ray (S : Set ℕ) (inf : S.Infinite) (pr : ∀p∈S, p.Prime)
    (unique : ∀{c p r : ℕ}, c∈S → p∈S → r∈S → c∣p+1 → c∣r+1 → p=r)
    (E : Finset ℕ) (ordinary : ∀p∈S,p∉E → ∃c∈S,∃k:ℕ,0<k ∧ p+1=2^k*c) :
    ∃(u s : ℕ → ℕ), StrictMono u ∧ (∀i, u i∈S) ∧
      (∀i,0<s i ∧ u (i+1)+1=2^(s i)*u i) := by
  classical
  let link (p q : ℕ) : Prop := ∃k:ℕ,0<k ∧ q+1=2^k*p
  have link_less {p q : ℕ} (p2 : 2≤p) (h : link p q) : p<q := by
    obtain ⟨s,hs,eq⟩:=h
    have big : 2≤2^s := by
      calc 2=2^1 := rfl
           _ ≤ _ := Nat.pow_le_pow_right (by decide) hs
    nlinarith only [Nat.mul_le_mul_right p big,eq,p2]
  let orbit (f : ℕ→ℕ) (x : ℕ) : Set ℕ := Set.range (fun i : ℕ => f^[i] x)
  have graph_orbits (S : Set ℕ) (R : ℕ→ℕ→Prop)
      (smaller : ∀{p q},p∈S → q∈S → R p q → p<q)
      (unique : ∀p∈S,∀q∈S,∀r∈S,R p q → R p r → q=r) :
      ∃f : ℕ→ℕ, (∀p∈S,f p∈S) ∧ (∀p∈S,f p=p ∨ R p (f p)) ∧
        ∀p∈S,∃b,b∈S ∧ (∀c∈S,¬R c b) ∧ p∈orbit f b := by
    classical
    let f (p : ℕ) := if h : ∃q∈S,R p q then h.choose else p
    have defn {p q : ℕ} (sp : p∈S) (sq : q∈S) (edge : R p q) : f p=q := by
      have h : ∃q∈S,R p q := ⟨q,sq,edge⟩
      dsimp only [f];rw [dif_pos h];exact unique p sp _ h.choose_spec.1 q sq h.choose_spec.2 edge
    have morph (p : ℕ) (sp : p∈S) : f p∈S ∧ (f p=p ∨ R p (f p)) := by
      dsimp only [f]
      split
      next h => exact ⟨h.choose_spec.1,Or.inr h.choose_spec.2⟩
      next => exact ⟨sp,Or.inl rfl⟩
    refine ⟨f,fun p h => (morph p h).1,fun p h => (morph p h).2,?_⟩
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro sp
      by_cases bot : ∀c∈S,¬R c p
      · exact ⟨p,sp,bot,0,rfl⟩
      push Not at bot
      obtain ⟨c,sc,ed⟩:=bot
      obtain ⟨b,sb,bot,k,hit⟩:=ih c (smaller sc sp ed) sc
      exact ⟨b,sb,bot,k+1,by change f^[k+1] b=p;change f^[k] b=c at hit;rw [Function.iterate_succ_apply',hit,defn sc sp ed]⟩
  have infinite_orbit_chain {S : Set ℕ} {R : ℕ→ℕ→Prop} {f : ℕ→ℕ} {b : ℕ}
      (mem : b∈S) (stay : ∀p∈S,f p∈S) (step : ∀p∈S,f p=p ∨ R p (f p))
      (inf : (orbit f b).Infinite) :
      (∀k,f^[k] b∈S) ∧ (∀k,R (f^[k] b) (f^[k+1] b)) := by
    have all (k : ℕ) : f^[k] b∈S := by
      induction k with
      | zero => exact mem
      | succ k ih => rw [Function.iterate_succ_apply'];exact stay _ ih
    refine ⟨all,fun k => ?_⟩
    rw [Function.iterate_succ_apply']
    rcases step _ (all k) with fix|edge
    · exfalso;apply inf
      apply ((range (k+1)).finite_toSet.image (fun i : ℕ => f^[i] b)).subset
      rintro p ⟨i,rfl⟩
      by_cases early : i≤k
      · exact ⟨i,mem_range.mpr (by omega),rfl⟩
      · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k ≤ i)
        refine ⟨k,mem_range.mpr (by omega),?_⟩
        change f^[k] b=f^[k+t] b
        rw [Nat.add_comm k t,Function.iterate_add_apply]
        exact ((show Function.IsFixedPt f (f^[k] b) from fix).iterate t).symm
    · exact edge

  have un : ∀p∈S,∀q∈S,∀r∈S,link p q → link p r → q=r := by
    rintro p hp q hq r hr ⟨k,_,eq⟩ ⟨j,_,er⟩
    exact unique hp hq hr (eq ▸ dvd_mul_left p _) (er ▸ dvd_mul_left p _)
  obtain ⟨f,stay,step,reach⟩ := graph_orbits S link (fun hp _ e => link_less (pr _ hp).two_le e) un
  let L:= E.filter (·∈S)
  have reach' (p:ℕ) (hp:p∈S) : ∃b∈L,p∈orbit f b := by
    obtain ⟨b,sb,hb,path⟩:=reach p hp
    have inside : b∈E := by
      by_contra h
      obtain ⟨c,sc,k,hk,ed⟩:=ordinary b sb h
      exact hb c sc ⟨k,hk,ed⟩
    exact ⟨b,mem_filter.mpr ⟨inside,sb⟩,path⟩
  obtain ⟨b,bm,bi⟩ : ∃b∈L,(orbit f b).Infinite := by
    by_contra! finite
    apply inf
    apply (L.finite_toSet.biUnion (fun b bm => finite b bm)).subset
    intro p hp
    obtain ⟨b,bm,hp⟩ := reach' p hp
    exact Set.mem_iUnion₂.mpr ⟨b,bm,hp⟩
  obtain ⟨inside,edges⟩ := infinite_orbit_chain (mem_filter.mp bm).2 stay step bi
  choose s pos eq using edges
  refine ⟨fun j => f^[j] b,s,strictMono_nat_of_lt_succ (fun j =>
    link_less (pr _ (inside j)).two_le ⟨s j,pos j,eq j⟩),inside,fun j => ⟨pos j,eq j⟩⟩

lemma constant_jump_impossible (f : ℕ → ℕ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ n, (f n).Prime) (hl : ∀ n, 5 < f n)
    (step : ∀ n, f (n + 1) + 1 = 2 ^ j * f n) : False := by
  let p := f 0
  let : Fact p.Prime := ⟨hp 0⟩
  let z (n : ℕ) : ZMod p := f n
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hl 0
    dsimp [p] at *
    omega
  have transition n : z (n + 1) + 1 = 2 ^ j * z n := by
    simpa only [z, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
      using congrArg (fun t : ℕ => (t : ZMod p)) (step n)
  have undo (n t : ℕ) (he : z (n + t) = z n) : z t = z 0 := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      apply ih
      apply mul_left_cancel₀ (pow_ne_zero j htwo)
      rw [← transition, ← transition]
      rw [Nat.succ_add] at he
      rw [he]
  obtain ⟨i, k, hik, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := z) (fun n => Set.mem_univ (z n)) (Set.toFinite Set.univ)
  let t := k - i
  have ht : 0 < t := by dsimp [t]; omega
  have zero : z t = 0 := (undo i t (by rwa [show i + t = k by dsimp [t]; omega, eq_comm])).trans
    (ZMod.natCast_self p)
  have hd := (ZMod.natCast_eq_zero_iff (f t) p).mp zero
  have eq := ((hp t).dvd_iff_eq (hp 0).ne_one).mp hd
  have multi : 2 ≤ (2 : ℕ) ^ j := Nat.le_pow hj
  have increasing : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    have := Nat.mul_le_mul_right (f n) multi
    have := step n
    have := hl n
    omega
  exact (increasing ht).ne eq.symm

open Finset

private theorem cycle_power (m d k : ℕ) (h : (2:ℕ)^d ≡ 1 [MOD m]) :
    (2:ℕ)^k ≡ 2^(k%d) [MOD m] := by
  have e : 2^((k%d)+d*(k/d)) ≡ 2^(k%d) [MOD m] := by
    rw [pow_add,pow_mul]
    simpa using (Nat.ModEq.refl (n:=m) (2^(k%d))).mul (h.pow (k/d))
  rwa [Nat.mod_add_div] at e

theorem never_divides {p m : ℕ} (hp : p.Prime) (hm : m.Prime) (lt : m<p) :
    p%m ≠ 0 := by
  intro h
  exact (Nat.ne_of_lt lt) ((Nat.prime_dvd_prime_iff_eq hm hp).mp (Nat.dvd_of_mod_eq_zero h))

theorem modular_ray (u s : ℕ → ℕ) (pr : ∀i,(u i).Prime) (large : ∀i,7<u i)
    (one : ∀i,u i%3=1) (edge : ∀i,u (i+1)+1=2^(s i)*u i) :
    ∃ B : ℕ, ( (∀i ≥ B,u i%15=1 ∧ s i%4=1) ∧ (∀N,∃i ≥ N,5 ≤ s i)) ∨
      ( (∀i ≥ B,u i%15=13 ∧ s i%4=3) ∧
        (∀ N : ℕ, B ≤ N → ∃ i : ℕ, (N ≤ i) ∧ (i < N+5) ∧ (s i%12=7 ∨ s i%12=11))) := by
  have nz (i : ℕ) : u i%5 ≠ 0 := never_divides (pr i) (by decide) (by have := large i; omega)
  have odd (i : ℕ) : s i%2=1 := by
    have e := congrArg (fun x : ℕ => x%3) (edge i)
    simp only [Nat.add_mod (u (i+1)),Nat.mul_mod (2^s i),one] at e
    have c := cycle_power 3 2 (s i) (by decide)
    change (2^s i)%3 = (2^(s i%2))%3 at c
    by_contra h
    have z : s i%2=0 := by omega
    rw [z] at c
    simp at c
    omega
  have transition (i : ℕ) : u (i+1)%5 = (if s i%4=1 then (2*(u i%5)+4)%5 else (3*(u i%5)+4)%5) := by
    have e := congrArg (fun x : ℕ => x%5) (edge i)
    simp only [Nat.add_mod (u (i+1)),Nat.mul_mod (2^s i)] at e
    have c := cycle_power 5 4 (s i) (by decide)
    change (2^s i)%5 = (2^(s i%4))%5 at c
    have o:=odd i
    by_cases a:s i%4=1
    · rw [a] at c
      norm_num at c
      rw [if_pos a]
      rw [c] at e
      omega
    · have b:s i%4=3 := by omega
      rw [b] at c
      norm_num at c
      rw [if_neg a]
      rw [c] at e
      omega
  have n4 (i : ℕ) : u (i+1)%5 ≠ 4 := by
    have t:=transition i
    have n:=nz i
    by_cases a:s i%4=1 <;> simp [a] at t <;> omega
  have rules (i : ℕ) (hi : 1 ≤ i) :
      (u i%5=1 ∧ u (i+1)%5=1 ∧ s i%4=1) ∨
      (u i%5=1 ∧ u (i+1)%5=2 ∧ s i%4=3) ∨
      (u i%5=2 ∧ u (i+1)%5=3 ∧ s i%4=1) ∨
      (u i%5=3 ∧ u (i+1)%5=3 ∧ s i%4=3) := by
    have t:=transition i
    have n:=nz i
    have n':=nz (i+1)
    have h4:u i%5 ≠ 4 := by obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0); exact n4 j
    have o:=odd i
    have possible : u i%5=1 ∨ u i%5=2 ∨ u i%5=3 := by omega
    rcases possible with h|h|h <;> by_cases a:s i%4=1 <;>
      simp [a,h] at t <;> omega
  by_cases hit : ∃i ≥ 1,u i%5=3
  · obtain ⟨B,b1,hb⟩:=hit
    have stable (i : ℕ) (hi:B ≤ i) : u i%5=3 := by
      induction i, hi using Nat.le_induction with
      | base => exact hb
      | succ i hi ih => rcases rules i (by omega) with h|h|h|h <;> omega
    have res (i : ℕ) (hi:B ≤ i) : u i%15=13 ∧ s i%4=3 := by
      have := stable i hi
      have := one i
      rcases rules i (by omega) with h|h|h|h <;> omega
    refine ⟨B,Or.inr ⟨res,?_⟩⟩
    intro N hN
    by_contra! short
    have skip (i : ℕ) : u (i+1)%7 ≠ 6 := by
      intro h
      have d : 7 ∣ u (i+1)+1 := by omega
      rw [edge i] at d
      rcases (show Nat.Prime 7 by decide).dvd_mul.mp d with d|d
      · exact (by decide : ¬7 ∣ 2) ((show Nat.Prime 7 by decide).dvd_of_dvd_pow d)
      · exact never_divides (pr i) (by decide) (large i) (Nat.mod_eq_zero_of_dvd d)
    have boundResidue : u N%7 ≤ 5 := by
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      change u (j+1)%7 ≤ 5
      have := skip j
      omega
    have run (j : ℕ) (hj:j<5) : s (N+j)%3=0 := by
      have h := (res (N+j) (by omega)).2
      have h' := short (N+j) (by omega) (by omega)
      omega
    have march (j : ℕ) (hj:j ≤ 5) : u (N+j)+j ≡ u N [MOD 7] := by
      induction j with
      | zero => simp only [Nat.add_zero]; rfl
      | succ j ih =>
        have e:=edge (N+j)
        have pow := cycle_power 7 3 (s (N+j)) (by decide)
        rw [run j (by omega),pow_zero] at pow
        have m : u (N+j+1)+1 ≡ u (N+j) [MOD 7] := by
          rw [e]
          simpa only [one_mul] using pow.mul_right (u (N+j))
        have f:=m.add_right j
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using f.trans (ih (by omega))
    let r:=u N%7
    have h := march r (by dsimp [r]; omega)
    change (u (N+r)+r)%7 = u N%7 at h
    have z := never_divides (pr (N+r)) (by decide : Nat.Prime 7) (large (N+r))
    dsimp [r] at h z
    omega
  · have stable (i : ℕ) (hi:1 ≤ i) : u i%5=1 := by
      have h0 : u i%5 ≠ 3 := fun h => hit ⟨i,hi,h⟩
      have h1 : u (i+1)%5 ≠ 3 := fun h => hit ⟨i+1,by omega,h⟩
      rcases rules i hi with h|h|h|h <;> omega
    have res (i : ℕ) (hi:1 ≤ i) : u i%15=1 ∧ s i%4=1 := by
      have := stable i hi
      have := stable (i+1) (by omega)
      have := one i
      rcases rules i hi with h|h|h|h <;> omega
    refine ⟨1,Or.inl ⟨res,?_⟩⟩
    intro N
    by_contra! short
    let M:=max N 1
    apply constant_jump_impossible (fun i => u (M+i)) 1 (by decide)
      (fun i => pr _) (fun i => by have := large (M+i); omega)
    intro i
    have k:= (res (M+i) (by dsimp [M]; omega)).2
    have l:=short (M+i) (by dsimp [M]; omega)
    have e:=edge (M+i)
    rwa [show s (M+i)=1 by omega] at e

open Finset Filter
open scoped Classical Topology
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
theorem exclude_unbounded (h1 : H1) (h2 : H2) (h3 : H3)
    (unbounded : ∀K:ℕ,∃a:ℕ,∃P:Finset ℕ, K<a ∧ a%8=1 ∧
      (∀p∈P,p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p∉({7,17,67,83,331,661}:Finset ℕ)) ∧
      (2^a+1)*8192*(∏p∈P,(p+1))=2^(a+1)*6561*(∏p∈P,p)) : False := by
  classical
  let cut (U:Set ℕ) (B:ℕ) := (range (B+1)).filter (·∈U)
  let abundance (W:Finset ℕ) : ℚ := ∏p∈W,(1+1/(p:ℚ))
  let census (T:ℕ) := ((Icc 2 (T+1)).filter fun k : ℕ => (2^k-1).Prime ∧ 3<2^k-1 ∧ 2^k-1 ≠ 7).card
  let fixed : Finset ℕ := {7,17,67,83,331,661}
  have cut_eq {U:Set ℕ} {P:Finset ℕ} {B:ℕ} (e:∀p ≤ B,(p∈P ↔ p∈U)) :
      cut U B=P.filter (· ≤ B) := by
    classical
    ext p; simp only [cut,mem_filter,mem_range]
    by_cases h:p ≤ B
    · simp [h,show p<B+1 by omega,e p h]
    · simp [h,show ¬p<B+1 by omega]

  have cut_eq_self (S:Finset ℕ) {B:ℕ} (top : ∀p∈S,p ≤ B) :
      cut (S:Set ℕ) B=S := by
    rw [cut_eq (P:=S) (fun _ _ => Iff.rfl),filter_eq_self.mpr top]

  choose a P big mod8 primes bal using unbounded
  obtain ⟨U,f,mono,stable⟩:=diagonal P
  have localAt (B K:ℕ) : ∃a:ℕ,∃P:Finset ℕ,K<a ∧ a%8=1 ∧
      (∀p∈P,p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p∉fixed) ∧
      (2^a+1)*8192*(∏p∈P,(p+1))=2^(a+1)*6561*(∏p∈P,p) ∧ ∀p ≤ B,(p∈P ↔ p∈U) := by
    obtain ⟨i,hi⟩:= eventually_atTop.1 (stable B)
    let j:=max i K
    exact ⟨a (f j),P (f j),((le_max_right i K).trans (mono.id_le j)).trans_lt (big _),
      mod8 _,primes _,bal _,hi j (le_max_left i K)⟩
  have pr (p:ℕ) (h:p∈U) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p∉fixed := by
    obtain ⟨_,W,_,_,hp,_,eq⟩:=localAt p 0
    exact hp p ((eq p le_rfl).mpr h)
  have acc (T:ℕ) : 0<1-abundance (cut U (2^T))/(6561/4096) ∧
      1-abundance (cut U (2^T))/(6561/4096) ≤ (2*(census T:ℚ)+17)/2^T := by
    obtain ⟨a,W,big,mod,hp,eq,same⟩:=localAt (2^T) T
    rw [cut_eq same]
    apply window (fun p m => ⟨(hp p m).1,(hp p m).2.1⟩) (fun m => (hp 3 m).2.2.1 rfl)
      (fun m => (hp 7 m).2.2.2 (by decide)) (by omega) eq (by omega)
  have infinite : U.Infinite := by
    intro finite
    let S:=finite.toFinset
    have co : (S:Set ℕ)=U := finite.coe_toFinset
    have bound (T:ℕ) (h:S.sup id ≤ 2^T) : cut U (2^T)=S := by
      rw [←co]; apply cut_eq_self
      intro p m; exact (le_sup (f:=id) m).trans h
    obtain ⟨T,hT,_⟩:=decays 1 (by decide) (S.sup id)
    have pos:= (acc T).1
    rw [bound T hT] at pos
    obtain ⟨t,ht,small⟩:=decays _ pos (S.sup id)
    have fail:=(acc t).2
    rw [bound t ht] at fail
    have mc : census t ≤ t := by
      unfold census
      exact (card_le_card (filter_subset _ _)).trans (by simp)
    have mcq : (census t:ℚ) ≤ t := by exact_mod_cast mc
    have le : (2*(census t:ℚ)+17)/2^t ≤ (2*(t:ℚ)+17)/2^t :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (not_lt_of_ge (fail.trans le)) small
  by_cases fm:({p | p∈U ∧ ∃k:ℕ,p+1=2^k}:Set ℕ).Finite
  case neg => exact h1 ⟨U,infinite,pr,acc,fun B=>localAt B B,fm⟩
  let charged : Set ℕ := {p | p∈U ∧ 3∣p+1}
  have chargedFinite : charged.Finite := by
    by_contra inf
    obtain ⟨F,sub,count⟩:=Set.Infinite.exists_subset_card_eq inf 8
    obtain ⟨a,P,_,mod,hp,eq,same⟩:=localAt (F.sup id) 0
    have inside : F⊆P := fun p m => (same p (le_sup (f:=id) m)).mpr (sub m).1
    have bud := budget (fun p m => ⟨(hp p m).1,(hp p m).2.2.1⟩) (by omega) eq
    have one : F.card ≤ ∑ p ∈ F,(p+1).factorization 3 := by
      calc F.card = ∑ _p ∈ F,1 := by simp
           _ ≤ _ := sum_le_sum fun p m => Nat.prime_three.factorization_pos_of_dvd
             (Nat.succ_ne_zero _) (sub m).2
    have := one.trans ((sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => Nat.zero_le _)).trans bud)
    omega
  have closed {p c:ℕ} (pm:p∈U) (pc:c.Prime) (c2:c ≠ 2) (c3:c ≠ 3) (d:c∣p+1) :
      c∈U ∧ ¬c*c∣p+1 := by
    obtain ⟨a,P,_,_,pr,eq,same⟩:=localAt (max p c) 0
    have z:=facts (m:=a) (K':=8192) (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩)
      (prime_dvd_prime_pow (e:=8) Nat.prime_three) eq
    have hp:=(same p (le_max_left _ _)).mpr pm
    have nz:c∉({3}:Finset ℕ):=by simpa using c3
    exact ⟨(same c (le_max_right _ _)).mp (z.1 c pc c2 nz p hp d),z.2.2.2.2.2.1 c pc c2 nz p hp⟩
  have unique {c p r:ℕ} (cm:c∈U) (pm:p∈U) (rm:r∈U) (d:c∣p+1) (h:c∣r+1) : p=r := by
    obtain ⟨a,P,_,_,pp,eq,same⟩:=localAt (max p r) 0
    obtain ⟨pc,c2,c3,_⟩:=pr c cm
    have z:=facts (m:=a) (K':=8192) (fun p m => ⟨(pp p m).1,(pp p m).2.1⟩)
      (prime_dvd_prime_pow (e:=8) Nat.prime_three) eq
    exact z.2.2.1 c pc c2 (by simpa using c3) p ((same _ (le_max_left _ _)).mpr pm)
      r ((same _ (le_max_right _ _)).mpr rm) d h
  obtain ⟨E,ordinary⟩:=forest (fun p m => ⟨(pr p m).1,(pr p m).2.1,(pr p m).2.2.1⟩)
    chargedFinite (@closed) (@unique) fm
  obtain ⟨u,s,inc,mem,edges⟩:=infinite_pure_ray U infinite (fun p m => (pr p m).1) (@unique) E ordinary
  let J:=chargedFinite.toFinset.sup id+8
  let v (i:ℕ):=u (J+i)
  let k (i:ℕ):=s (J+i)
  have large (i:ℕ) : 7<v i := by have := inc.id_le (J+i); dsimp [J,v] at *; omega
  have one (i:ℕ) : v i%3=1 := by
    have h : v i∉charged := by
      intro m
      have hb := le_sup (f:=id) (chargedFinite.mem_toFinset.mpr m)
      have hh:=inc.id_le (J+i)
      change v i ≤ chargedFinite.toFinset.sup id at hb
      dsimp [J,v] at *; omega
    have nod : ¬3∣v i+1 := fun d => h ⟨mem _,d⟩
    have hp:=(pr _ (mem (J+i))).1
    have nz:= never_divides hp (by decide : Nat.Prime 3) (by have := large i; omega : 3<v i)
    change v i % 3 ≠ 0 at nz
    have noTwo : v i % 3 ≠ 2 := by omega
    omega
  have edge (i:ℕ) : v (i+1)+1=2^(k i)*v i := (edges (J+i)).2
  obtain ⟨B,alt⟩:=modular_ray v k (fun i=>(pr _ (mem (J+i))).1) large one edge
  let x (i:ℕ):=v (B+i)
  let t (i:ℕ):=k (B+i)
  have grow : StrictMono x := fun i j lt => inc (Nat.add_lt_add_left (Nat.add_lt_add_left lt B) J)
  have xin (i:ℕ) : x i∈U := mem _
  have xedge (i:ℕ) : x (i+1)+1=2^(t i)*x i := edge (B+i)
  rcases alt with ⟨res,often⟩|⟨res,often⟩
  · apply h2 ⟨U,infinite,pr,acc,fun B=>localAt B B,x,t,grow,xin,xedge,fun i=>res _ (by omega),?_⟩
    intro N
    obtain ⟨i,hi,hk⟩:=often (B+N)
    refine ⟨i-B,by omega,?_⟩
    simpa [t,show B+(i-B)=i by omega] using hk
  · apply h3 ⟨U,infinite,pr,acc,fun B=>localAt B B,x,t,grow,xin,xedge,fun i=>res _ (by omega),?_⟩
    intro N
    obtain ⟨i,hi,hj,hk⟩:=often (B+N) (by omega)
    refine ⟨i-B,by omega,by omega,?_⟩
    simpa [t,show B+(i-B)=i by omega] using hk

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1.H2
  by_contra! fail
  apply exclude_unbounded h1 h2 h3
  intro K
  obtain ⟨n,hn,uniq,he,_,_,_,_,_,_,_,mod8,big⟩:=fail K
  obtain ⟨P,pr,bal⟩:=normalized hn uniq he
  exact ⟨padicValNat 2 n,P,big,mod8,pr,bal⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1_H2_R2
