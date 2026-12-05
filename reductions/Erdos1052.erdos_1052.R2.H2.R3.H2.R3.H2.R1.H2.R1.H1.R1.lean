import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Group the large binary exponents by their least prime divisor. For a fixed
prime r, choose the least prime p dividing 2^r - 1. On a stretch where r
divides every exponent, every multiplier is one modulo p, even if all the
multipliers are different. The chain advances by one modulo p. No p such
edges can be consecutive: their prime sources exceed p. For example, even
mixed exponents drawn from 15, 27 and 39 cannot persist for seven edges,
because 7 divides 2^3 - 1.

Charge each large jump with least exponent divisor r to the next index where
r stops dividing the exponent, or to the end of the chain. Each boundary
receives at most p-1 charges. This leaves two independent estimates: the tail
of least divisors above one cutoff, and for each fixed prime the number of
internal boundaries following a stretch containing a relevant large jump.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1

open Nat Finset
open scoped BigOperators Classical

/-- Uniformly bound the high jumps whose exponent has no prime divisor up to a fixed cutoff. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B K : ℕ, 3 ≤ B ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)) →
      (∀ i < L, f i%480=223 ∧ f (i+1)%480=223 ∧ (1+f i).factorization 2 % 4 = 3) →
      let e (i : ℕ) := (1+f i).factorization 2
      ((range L).filter (fun i => 32768 ∣ 1+f i ∧ B < (e i).minFac)).card ≤ K

/-- For each fixed prime divisor, bound the exits of divisible stretches containing a high jump assigned to it. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ r : ℕ, r.Prime → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)) →
      (∀ i < L, f i%480=223 ∧ f (i+1)%480=223 ∧ (1+f i).factorization 2 % 4 = 3) →
      let e (i : ℕ) := (1+f i).factorization 2
      ((range L).filter (fun j => ¬ r ∣ e j ∧
        ∃ i < j, (32768 ∣ 1+f i ∧ (e i).minFac=r) ∧
          ∀ k : ℕ, i ≤ k → k < j → r ∣ e k)).card ≤ K

theorem no_divisible_stretch {r L : ℕ} (hr : r.Prime) (f e : ℕ → ℕ)
    (nodes : ∀ i ≤ L, (f i).Prime) (pos : ∀ i < L, 0 < e i)
    (edges : ∀ i < L, 1+f i = 2^(e i)*f (i+1))
    (start : ℕ) (room : start+(2^r-1).minFac ≤ L) :
    ¬ ∀ j < (2^r-1).minFac, r ∣ e (start+j) := by
  intro allDiv
  let p : ℕ := (2^r-1).minFac
  have four : 4 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr.two_le
  have nontrivial : 2^r-1 ≠ 1 := by omega
  have hp : p.Prime := Nat.minFac_prime nontrivial
  let : Fact p.Prime := ⟨hp⟩
  have small : p ≤ 2^r-1 := Nat.minFac_le (by omega)
  have divides : p ∣ 2^r-1 := Nat.minFac_dvd _
  have unit : (2:ZMod p)^r = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^r-1) p).mpr divides
    rw [Nat.cast_sub (by omega : 1 ≤ 2^r),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have advance (j : ℕ) (hj : j < p) :
      (f (start+(j+1)) : ZMod p) = (f (start+j) : ZMod p) + 1 := by
    obtain ⟨t,ht⟩ := allDiv j hj
    have ix : start+j < L := by change start+p ≤ L at room; omega
    have cast := congrArg (Nat.cast : ℕ → ZMod p) (edges (start+j) ix)
    push_cast at cast
    rw [show start+(j+1) = start+j+1 by omega]
    simpa only [ht,pow_mul,unit,one_pow,one_mul,add_comm] using cast.symm
  obtain ⟨j,hj,multiple⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.hit (fun j => f (start+j)) 1 one_ne_zero advance
  change start+p ≤ L at room
  have ix : start+j < L := by omega
  have er := Nat.le_of_dvd (pos _ ix) (allDiv j hj)
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) er
  have big := Nat.mul_le_mul_left (2^(e (start+j))) (nodes (start+j+1) (by omega)).two_le
  rw [←edges _ ix] at big
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.avoids hp.one_lt (nodes _ ix.le) (by omega) multiple

theorem charge_bound (L p : ℕ) (marked aligned : ℕ → Prop)
    [DecidablePred marked] [DecidablePred aligned]
    (covered : ∀ i < L, marked i → aligned i)
    (short : ∀ i, i+p ≤ L → ¬ ∀ t < p, aligned (i+t)) :
    ((range L).filter marked).card ≤ (p-1)*(1+((range L).filter (fun j => ¬ aligned j ∧
      ∃ i < j, marked i ∧ ∀ k : ℕ, i ≤ k → k < j → aligned k)).card) := by
  classical
  let ends := (range L).filter (fun j => ¬ aligned j ∧
    ∃ i < j, marked i ∧ ∀ k : ℕ, i ≤ k → k < j → aligned k)
  let marks := (range L).filter marked
  have pick (i : ℕ) (hm : i ∈ marks) : ∃ j ∈ insert L ends, i < j ∧ j < i+p := by
    obtain ⟨hi,tag⟩ := mem_filter.mp hm
    have hL := mem_range.mp hi
    let boundary (k : ℕ) := i ≤ k ∧ (k=L ∨ ¬aligned k)
    have existsEnd : ∃ k, boundary k := ⟨L,hL.le,Or.inl rfl⟩
    let j := Nat.find existsEnd
    have spec : boundary j := Nat.find_spec existsEnd
    have below : j ≤ L := Nat.find_min' existsEnd ⟨hL.le,Or.inl rfl⟩
    have strict : i < j := by
      rcases spec with ⟨hle,done|off⟩
      · omega
      · exact lt_of_le_of_ne hle (fun eq => off (eq ▸ covered i hL tag))
    have within {k : ℕ} (lo : i ≤ k) (hi' : k < j) : aligned k := by
      by_contra absent
      exact Nat.find_min existsEnd hi' ⟨lo,Or.inr absent⟩
    have near : j < i+p := by
      by_contra! far
      exact short i (by omega) (fun t ht => within (by omega) (by omega))
    refine ⟨j,?_,strict,near⟩
    rcases spec.2 with done|off
    · exact mem_insert.mpr (Or.inl done)
    · by_cases last : j=L
      · exact mem_insert.mpr (Or.inl last)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),off,i,strict,tag,
          fun _ lo hi' => within lo hi'⟩)
  choose! dest inside after near using pick
  have sub : marks.card ≤ ((insert L ends) ×ˢ (range (p-1))).card := by
    apply card_le_card_of_injOn (fun i => (dest i,dest i-i-1))
    · intro i hi
      have := after i hi
      have := near i hi
      exact mem_product.mpr ⟨inside i hi,mem_range.mpr (show dest i-i-1 < p-1 by omega)⟩
    · intro i hi j hj eq
      obtain ⟨same,gap⟩ := Prod.mk.inj eq
      have := after i hi
      have := after j hj
      omega
  rw [card_product,card_range,mul_comm] at sub
  exact sub.trans (Nat.mul_le_mul_left (p-1) (by simpa only [add_comm] using card_insert_le L ends))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  intro tail exits c odd repeatPowers
  obtain ⟨B,K,_,roughBound⟩ := tail c odd repeatPowers
  choose! cap exitBound using exits c odd repeatPowers
  let primes := (Icc 2 B).filter Nat.Prime
  let modulus (r : ℕ) := (2^r-1).minFac
  refine ⟨K + ∑ r ∈ primes, (modulus r - 1) * (1+cap r), ?_⟩
  intro a S b u a5 four inside prime balance L f member jump residues
  let e (i : ℕ) := (1+f i).factorization 2
  let high (i : ℕ) := 32768 ∣ 1+f i
  let rough (i : ℕ) := high i ∧ B < (e i).minFac
  let mark (r i : ℕ) := high i ∧ (e i).minFac=r
  have five (i : ℕ) (hi : i < L) : 5 ≤ e i := by
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+f i ≠ 0)).mp (jump i hi).1
  have edge (i : ℕ) (hi : i < L) : 1+f i = 2^(e i)*f (i+1) := by
    rw [←(jump i hi).2]
    exact (Nat.ordProj_mul_ordCompl_eq_self (1+f i) 2).symm
  have factorBudget (r : ℕ) (hr : r ∈ primes) :
      ((range L).filter (mark r)).card ≤ (modulus r - 1)*(1+cap r) := by
    have rp := (mem_filter.mp hr).2
    have h := charge_bound L (modulus r) (mark r) (fun i => r ∣ e i)
      (fun i _ hi => hi.2 ▸ Nat.minFac_dvd (e i))
      (fun start room => no_divisible_stretch rp f e (fun i hi => (prime _ (member i hi)).1)
        (fun i hi => lt_of_lt_of_le (by decide : 0 < 5) (five i hi)) edge start room)
    have bound := exitBound r rp a S a5 four inside prime balance L f member jump residues
    exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left bound 1))
  have cover : (range L).filter high ⊆ (range L).filter rough ∪ primes.biUnion
      (fun r => (range L).filter (mark r)) := by
    intro i hi
    obtain ⟨mem,large⟩ := mem_filter.mp hi
    by_cases late : B < (e i).minFac
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,large,late⟩)
    · have many := five i (mem_range.mp mem)
      have rp := Nat.minFac_prime (by omega : e i ≠ 1)
      have hr : (e i).minFac ∈ primes :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨rp.two_le,by omega⟩,rp⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,hr,mem_filter.mpr ⟨mem,large,rfl⟩⟩)
  have roughCount := roughBound a S a5 four inside prime balance L f member jump residues
  have smallCount := (card_biUnion_le (s:=primes) (t:=fun r => (range L).filter (mark r))).trans
    (sum_le_sum factorBudget)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add roughCount smallCount))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1
